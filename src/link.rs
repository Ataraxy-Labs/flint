// link.rs: many crates -> one flint program.
//
// Input: every crate of a cargo build as rustc's fully macro-expanded source (`-Zunpretty=expanded`: derives,
// macro_rules, proc macros and build-script outputs already applied), with each crate's `--extern` edges.
// Output: one flat source file. Every crate's modules are resolved the way rustc resolves them (items, `use`
// imports and re-exports, globs, enum variants, `crate`/`self`/`super`, extern crates, the 2015 edition's
// crate-relative `use` paths), then every item is hoisted to the top level under a name that is unique in the
// whole build, and every path that names an item is rewritten to that name. What flint then compiles has no
// modules, no `use` and no name collisions between crates. Paths into std/core/alloc are left for flint.
//
//   flint link GRAPH -o OUT.rs        GRAPH lines: `crate KEY NAME EDITION PATH` then its `extern ALIAS KEY`s
//
// Resolution works on tokens: an item is found by its keyword at a statement start; a path is a run of
// `ident (:: ident)*` not preceded by `.` or `::`. Single-segment names are only rewritten when they name an
// item that had to be renamed, and never when the enclosing item binds the same name as a generic parameter
// or a local.

use crate::syntax::{lex, Tok};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Ns {
    Type,
    Value,
    Both,
}

#[derive(Clone, Debug)]
enum Res {
    Def(usize),
    Module(usize),
    Std(String),
    Variant(usize, String),
}

struct Def {
    name: String,
    global: String,
    ns: Ns,
    is_enum: bool,
    keep: bool, // extern / #[no_mangle] / the root's main: its name is its link name
    is_pub: bool,
    module: usize,
    variants: Vec<String>,
}

#[derive(Default)]
struct Module {
    krate: usize,
    parent: Option<usize>, // the enclosing module (a block scope's parent is the module around its fn)
    is_block: bool,
    path: Vec<String>,
    defs: HashMap<String, Vec<usize>>,
    mods: HashMap<String, usize>,
    imports: Vec<(String, Vec<String>, bool, bool)>, // (local name, path, path is absolute `::x`, pub)
    globs: Vec<(Vec<String>, bool, bool)>,            // (path, absolute, pub)
}

pub struct CrateIn {
    pub key: String,
    pub name: String,
    pub edition: u32,
    pub path: String,
    pub externs: Vec<(String, String)>,
}

struct Crate {
    name: String,
    edition: u32,
    src: String,
    toks: Vec<Tok>,
    pos: Vec<usize>,
    root: usize,
    externs: HashMap<String, usize>,
}

struct Linker {
    crates: Vec<Crate>,
    mods: Vec<Module>,
    defs: Vec<Def>,
    block_mods: HashMap<(usize, usize), usize>, // (crate, token index of a fn body's `{`) -> its block scope
    def_at: HashMap<(usize, usize), usize>,     // (crate, token index of a defined name) -> def
    cur_pub: bool,                               // the item being collected is `pub`
    variant_at: HashSet<(usize, usize)>,         // (crate, token index) of enum variant names where they are declared
    cache: std::cell::RefCell<HashMap<(usize, String, u8), Option<Res>>>,
    busy: std::cell::RefCell<HashSet<(usize, String, u8)>>,
}

const STD_ROOTS: &[&str] = &["std", "core", "alloc", "proc_macro", "test"];

// names flint gives a meaning of its own (std types, traits and prelude items): a crate's item of that name is
// always renamed, so it can never be mistaken for the std one
const STD_NAMES: &[&str] = &[
    "Option", "Some", "None", "Result", "Ok", "Err", "Vec", "String", "Box", "Rc", "Arc", "Weak", "Cell", "RefCell", "HashMap", "HashSet", "BTreeMap", "BTreeSet", "VecDeque", "BinaryHeap", "LinkedList", "Mutex", "RwLock", "Condvar", "Duration", "Instant", "SystemTime", "Formatter", "Ordering", "Error", "Display", "Debug", "Clone", "Copy", "Default", "Iterator", "IntoIterator", "DoubleEndedIterator", "ExactSizeIterator", "Extend", "FromIterator", "From", "Into", "TryFrom", "TryInto", "AsRef", "AsMut", "PartialEq", "Eq", "PartialOrd", "Ord", "Hash", "Hasher", "Drop", "Deref", "DerefMut", "Fn", "FnMut", "FnOnce", "Send", "Sync", "Sized", "Unpin", "Path", "PathBuf", "File", "Write", "Read", "BufRead", "Seek", "Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not", "Index", "IndexMut", "Range", "Borrow", "BorrowMut", "ToOwned", "ToString", "Cow", "Pin", "Future", "Poll", "Context", "Waker", "Any", "TypeId", "PhantomData", "ManuallyDrop", "MaybeUninit", "NonNull", "Once", "OnceCell", "OnceLock", "LazyLock", "Wrapping", "Reverse", "FromStr", "Termination", "ExitCode", "Stdin", "Stdout", "Stderr", "Chars", "Bytes", "Lines", "Iter", "IterMut", "IntoIter", "Entry", "Keys", "Values", "Drain", "Peekable", "Rev", "Map", "Filter", "Zip", "Chain", "Enumerate", "Take", "Skip", "Cycle", "Sum", "Product", "Step", "Location", "Arguments", "Alignment", "Layout", "Global", "Allocator", "Thread", "JoinHandle", "Sender", "Receiver", "SyncSender", "Barrier", "AtomicBool", "AtomicUsize", "AtomicIsize", "AtomicU8", "AtomicU16", "AtomicU32", "AtomicU64", "AtomicI32", "AtomicI64", "AtomicPtr", "Infallible", "ParseIntError", "ParseFloatError", "Utf8Error", "FromUtf8Error", "OsString", "OsStr", "CString", "CStr", "Command", "Child", "Output", "Stdio", "SocketAddr", "IpAddr", "TcpStream", "TcpListener", "main", "drop", "FmtError", "Self",
 "UnsafeCell", "ChildStdin", "ChildStdout", "ChildStderr", "DirEntry", "ReadDir", "FileType", "Metadata", "ExitStatus", "Backtrace", "BacktraceStatus", "ThreadId", "ErrorKind", "Sink", "WaitTimeoutResult", "RawFd", "LocalKey",];

fn sanitize(s: &str) -> String {
    s.chars().map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' }).collect()
}

fn ident(t: &Tok) -> Option<&str> {
    match t {
        Tok::Ident(s) => Some(s.as_str()),
        _ => None,
    }
}

fn is_p(t: Option<&Tok>, p: &str) -> bool {
    matches!(t, Some(Tok::P(x)) if *x == p)
}

fn is_kw(t: Option<&Tok>, k: &str) -> bool {
    matches!(t, Some(Tok::Ident(x)) if x == k)
}

// index just past the group opening at `i` (`(`, `[`, `{`)
fn group_end(t: &[Tok], i: usize) -> usize {
    let mut d = 0i32;
    let mut j = i;
    while j < t.len() {
        match &t[j] {
            Tok::P("(") | Tok::P("[") | Tok::P("{") => d += 1,
            Tok::P(")") | Tok::P("]") | Tok::P("}") => {
                d -= 1;
                if d == 0 {
                    return j + 1;
                }
            }
            _ => {}
        }
        j += 1;
    }
    t.len()
}

// skip `#[..]` / `#![..]` attributes; returns (index after, attribute idents seen)
fn skip_attrs(t: &[Tok], mut i: usize, seen: &mut Vec<String>) -> usize {
    loop {
        if is_p(t.get(i), "#") && is_p(t.get(i + 1), "[") {
            if let Some(n) = t.get(i + 2).and_then(ident) {
                seen.push(n.to_string());
            }
            i = group_end(t, i + 1);
        } else if is_p(t.get(i), "#") && is_p(t.get(i + 1), "!") && is_p(t.get(i + 2), "[") {
            i = group_end(t, i + 2);
        } else {
            return i;
        }
    }
}

fn skip_vis(t: &[Tok], mut i: usize) -> usize {
    if is_kw(t.get(i), "pub") {
        i += 1;
        if is_p(t.get(i), "(") {
            i = group_end(t, i);
        }
    }
    i
}

#[derive(Debug, PartialEq, Clone, Copy)]
enum Kind {
    Fn,
    Struct,
    Enum,
    Union,
    Trait,
    TypeAlias,
    Const,
    Static,
    Mod,
    Use,
    ExternCrate,
    ExternBlock,
    Impl,
    MacroRules,
}

struct Item {
    start: usize, // first token (attributes included)
    kw: usize,    // the item keyword (after attributes, visibility and qualifiers)
    end: usize,   // one past the last token
    kind: Kind,
    name: Option<usize>, // token index of the defined name
    body: Option<usize>, // token index of the body's `{` (fn, impl, trait, mod, const/static initializer block)
    attrs: Vec<String>,
}

// the item starting at token i, if any
fn item_at(t: &[Tok], i: usize) -> Option<Item> {
    let mut attrs = Vec::new();
    let a = skip_attrs(t, i, &mut attrs);
    let mut k = skip_vis(t, a);
    // qualifiers
    loop {
        match t.get(k).and_then(ident) {
            Some("unsafe") if !is_p(t.get(k + 1), "{") => k += 1,
            Some("async") if is_kw(t.get(k + 1), "fn") || is_kw(t.get(k + 1), "unsafe") => k += 1,
            Some("default") if matches!(t.get(k + 1).and_then(ident), Some("fn" | "unsafe" | "const" | "async" | "type" | "impl")) => k += 1,
            Some("const") if matches!(t.get(k + 1).and_then(ident), Some("fn" | "unsafe" | "async" | "extern")) => k += 1,
            Some("safe") if matches!(t.get(k + 1).and_then(ident), Some("fn" | "static")) => k += 1,
            Some("extern") if matches!(t.get(k + 1), Some(Tok::Str(_))) && matches!(t.get(k + 2).and_then(ident), Some("fn" | "unsafe")) => k += 2,
            Some("extern") if matches!(t.get(k + 1).and_then(ident), Some("fn")) => k += 1,
            _ => break,
        }
    }
    let kw = k;
    let semi_or_block = |mut j: usize| -> usize {
        // to the `;` at depth 0, or through a `{..}` body
        while j < t.len() {
            match &t[j] {
                Tok::P(";") => return j + 1,
                Tok::P("{") => return group_end(t, j),
                Tok::P("(") | Tok::P("[") => j = group_end(t, j),
                _ => j += 1,
            }
        }
        t.len()
    };
    let to_semi = |mut j: usize| -> usize {
        while j < t.len() {
            match &t[j] {
                Tok::P(";") => return j + 1,
                Tok::P("(") | Tok::P("[") | Tok::P("{") => j = group_end(t, j),
                _ => j += 1,
            }
        }
        t.len()
    };
    let w = t.get(kw).and_then(ident)?;
    let mk = |kind, name: Option<usize>, end, body| Some(Item { start: i, kw, end, kind, name, body, attrs: attrs.clone() });
    let find_body = |mut j: usize| -> Option<usize> {
        // the `{` of a fn/impl/trait body, skipping `( .. )`, `[ .. ]` and generic `< .. >` (whose const
        // arguments may be `{ .. }` blocks)
        let mut angle = 0i32;
        while j < t.len() {
            match &t[j] {
                Tok::P("{") if angle == 0 => return Some(j),
                Tok::P(";") if angle == 0 => return None,
                Tok::P("(") | Tok::P("[") | Tok::P("{") => {
                    j = group_end(t, j);
                    continue;
                }
                Tok::P("<") => angle += 1,
                Tok::P(">") => angle = (angle - 1).max(0),
                Tok::P(">>") => angle = (angle - 2).max(0),
                _ => {}
            }
            j += 1;
        }
        None
    };
    match w {
        "fn" => {
            let b = find_body(kw + 1);
            let end = match b {
                Some(b) => group_end(t, b),
                None => to_semi(kw + 1),
            };
            mk(Kind::Fn, Some(kw + 1), end, b)
        }
        "struct" | "union" if matches!(t.get(kw + 1), Some(Tok::Ident(_))) && (w == "struct" || matches!(t.get(kw + 2), Some(Tok::P("{")) | Some(Tok::P("<")))) => {
            // `struct S;` / `struct S(..);` / `struct S<..> where .. { .. }`
            let mut j = kw + 2;
            if is_p(t.get(j), "<") {
                // the generics (`struct S<T, F = fn() -> T>`)
                let mut angle = 0i32;
                while j < t.len() {
                    match &t[j] {
                        Tok::P("(") | Tok::P("[") | Tok::P("{") => {
                            j = group_end(t, j);
                            continue;
                        }
                        Tok::P("<") => angle += 1,
                        Tok::P(">") => angle -= 1,
                        Tok::P(">>") => angle -= 2,
                        _ => {}
                    }
                    j += 1;
                    if angle <= 0 {
                        break;
                    }
                }
            }
            let end = if is_p(t.get(j), "(") {
                // a tuple struct: `struct S(..) where ..;`
                to_semi(group_end(t, j))
            } else {
                match find_body(j) {
                    Some(b) => group_end(t, b),
                    None => to_semi(j),
                }
            };
            mk(if w == "struct" { Kind::Struct } else { Kind::Union }, Some(kw + 1), end, None)
        }
        "enum" => {
            let b = find_body(kw + 1)?;
            mk(Kind::Enum, Some(kw + 1), group_end(t, b), Some(b))
        }
        "trait" => {
            let b = find_body(kw + 1)?;
            mk(Kind::Trait, Some(kw + 1), group_end(t, b), Some(b))
        }
        "auto" if is_kw(t.get(kw + 1), "trait") => {
            let b = find_body(kw + 2)?;
            mk(Kind::Trait, Some(kw + 2), group_end(t, b), Some(b))
        }
        "impl" => {
            let b = find_body(kw + 1)?;
            mk(Kind::Impl, None, group_end(t, b), Some(b))
        }
        "type" if matches!(t.get(kw + 1), Some(Tok::Ident(_))) => mk(Kind::TypeAlias, Some(kw + 1), to_semi(kw + 1), None),
        "const" | "static" if !is_p(t.get(kw + 1), "{") && !is_p(t.get(kw + 1), "|") && !is_p(t.get(kw + 1), "||") && !is_kw(t.get(kw + 1), "move") => {
            let mut n = kw + 1;
            if is_kw(t.get(n), "mut") {
                n += 1;
            }
            if !matches!(t.get(n), Some(Tok::Ident(_))) || !is_p(t.get(n + 1), ":") {
                return None;
            }
            let end = to_semi(n);
            // an initializer that is a block (`const _: () = { .. };`) can hold items
            let body = (n..end).find(|&j| is_p(t.get(j), "=")).and_then(|j| if is_p(t.get(j + 1), "{") { Some(j + 1) } else if is_kw(t.get(j + 1), "unsafe") && is_p(t.get(j + 2), "{") { Some(j + 2) } else { None });
            let name = if ident(&t[n]) == Some("_") { None } else { Some(n) };
            mk(if w == "const" { Kind::Const } else { Kind::Static }, name, end, body)
        }
        "mod" if matches!(t.get(kw + 1), Some(Tok::Ident(_))) => {
            if is_p(t.get(kw + 2), "{") {
                mk(Kind::Mod, Some(kw + 1), group_end(t, kw + 2), Some(kw + 2))
            } else {
                mk(Kind::Mod, Some(kw + 1), to_semi(kw + 1), None)
            }
        }
        "use" => mk(Kind::Use, None, to_semi(kw + 1), None),
        "extern" if is_kw(t.get(kw + 1), "crate") => mk(Kind::ExternCrate, None, to_semi(kw + 1), None),
        "extern" if matches!(t.get(kw + 1), Some(Tok::Str(_))) && is_p(t.get(kw + 2), "{") => mk(Kind::ExternBlock, None, group_end(t, kw + 2), Some(kw + 2)),
        "extern" if is_p(t.get(kw + 1), "{") => mk(Kind::ExternBlock, None, group_end(t, kw + 1), Some(kw + 1)),
        "macro_rules" if is_p(t.get(kw + 1), "!") => mk(Kind::MacroRules, None, semi_or_block(kw + 2), None),
        _ => None,
    }
}

// the statement-level items anywhere inside the block [b, end) (a fn body or a const initializer), not
// descending into the items themselves
fn block_items(t: &[Tok], b: usize, end: usize) -> Vec<Item> {
    // the items directly in this block; a nested block (`if c { fn f() {} }`) is a scope of its own
    let mut out = Vec::new();
    let mut j = b + 1;
    let mut at_stmt = true;
    let mut depth = 0i32;
    while j < end.saturating_sub(1) {
        if at_stmt && depth == 0 {
            if let Some(it) = item_at(t, j) {
                j = it.end;
                out.push(it);
                at_stmt = true;
                continue;
            }
        }
        match &t[j] {
            Tok::P("{") => depth += 1,
            Tok::P("}") => depth -= 1,
            _ => {}
        }
        at_stmt = matches!(&t[j], Tok::P("{") | Tok::P(";") | Tok::P("}"));
        j += 1;
    }
    out
}

// the `{` of every block nested directly in b's body (not inside items), with its end
fn nested_blocks(t: &[Tok], b: usize, end: usize, items: &[Item]) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut j = b + 1;
    while j < end.saturating_sub(1) {
        if let Some(it) = items.iter().find(|it| it.start == j) {
            j = it.end;
            continue;
        }
        if matches!(&t[j], Tok::P("{")) {
            let e = group_end(t, j);
            out.push((j, e));
            j = e;
            continue;
        }
        j += 1;
    }
    out
}

// the use tree starting at i: (local name, path) pairs; a `*` entry has local name "*"
fn use_tree(t: &[Tok], i: &mut usize, prefix: Vec<String>, out: &mut Vec<(String, Vec<String>)>) {
    let mut path = prefix;
    if is_p(t.get(*i), "::") {
        *i += 1;
    }
    loop {
        match t.get(*i) {
            Some(Tok::P("{")) => {
                *i += 1;
                while !is_p(t.get(*i), "}") && *i < t.len() {
                    use_tree(t, i, path.clone(), out);
                    if is_p(t.get(*i), ",") {
                        *i += 1;
                    }
                }
                *i += 1;
                return;
            }
            Some(Tok::P("*")) => {
                *i += 1;
                out.push(("*".into(), path));
                return;
            }
            Some(Tok::Ident(n)) => {
                let n = n.clone();
                *i += 1;
                if is_p(t.get(*i), "::") {
                    *i += 1;
                    path.push(n);
                    continue;
                }
                let local = if is_kw(t.get(*i), "as") {
                    *i += 1;
                    let a = t.get(*i).and_then(ident).unwrap_or("_").to_string();
                    *i += 1;
                    a
                } else if n == "self" {
                    path.last().cloned().unwrap_or_default()
                } else {
                    n.clone()
                };
                if n != "self" {
                    path.push(n);
                }
                out.push((local, path));
                return;
            }
            _ => {
                *i += 1;
                return;
            }
        }
    }
}

impl Linker {
    fn new_mod(&mut self, krate: usize, parent: Option<usize>, path: Vec<String>, is_block: bool) -> usize {
        self.mods.push(Module { krate, parent, is_block, path, ..Default::default() });
        self.mods.len() - 1
    }

    // pass 1: the items of tokens [from, to) into module m
    fn collect(&mut self, c: usize, m: usize, from: usize, to: usize) {
        let mut j = from;
        while j < to {
            let it = {
                let t = &self.crates[c].toks;
                if matches!(t[j], Tok::Eof) {
                    break;
                }
                item_at(t, j)
            };
            let Some(it) = it else {
                j += 1; // not an item (a stray `;`, or something this scanner does not know): skip a token
                continue;
            };
            j = it.end.max(j + 1);
            self.collect_item(c, m, &it);
        }
    }

    fn add_def(&mut self, c: usize, m: usize, name_at: usize, ns: Ns, keep: bool) -> usize {
        let name = ident(&self.crates[c].toks[name_at]).unwrap_or("_").to_string();
        self.defs.push(Def { name: name.clone(), global: name.clone(), ns, is_enum: false, keep, is_pub: self.cur_pub, module: m, variants: vec![] });
        let d = self.defs.len() - 1;
        self.mods[m].defs.entry(name).or_default().push(d);
        self.def_at.insert((c, name_at), d);
        d
    }

    fn collect_item(&mut self, c: usize, m: usize, it: &Item) {
        // foreign items count as public (their declarations are usually `pub`, and they are link names anyway)
        self.cur_pub = it.kind == Kind::ExternBlock || (it.start..it.kw).any(|k| is_kw(self.crates[c].toks.get(k), "pub"));
        let keep_name = it.attrs.iter().any(|a| a == "no_mangle" || a == "export_name");
        match it.kind {
            Kind::Fn => {
                self.add_def(c, m, it.name.unwrap(), Ns::Value, keep_name);
                if let Some(b) = it.body {
                    self.collect_block(c, m, b, it.end);
                }
            }
            Kind::Struct | Kind::Union => {
                let t = &self.crates[c].toks;
                // a tuple or unit struct is also a value
                let n = it.name.unwrap();
                let mut j = n + 1;
                if is_p(t.get(j), "<") {
                    let mut d = 0;
                    while j < it.end {
                        match &t[j] {
                            Tok::P("<") => d += 1,
                            Tok::P(">") => d -= 1,
                            Tok::P(">>") => d -= 2,
                            _ => {}
                        }
                        j += 1;
                        if d <= 0 {
                            break;
                        }
                    }
                }
                let ns = if is_p(t.get(j), "{") || is_kw(t.get(j), "where") { Ns::Type } else { Ns::Both };
                self.add_def(c, m, n, ns, false);
            }
            Kind::Enum => {
                let d = self.add_def(c, m, it.name.unwrap(), Ns::Type, false);
                self.defs[d].is_enum = true;
                let t = self.crates[c].toks.clone();
                let t = &t;
                let b = it.body.unwrap();
                let mut vs = Vec::new();
                let mut j = b + 1;
                let mut expect = true;
                while j < it.end - 1 {
                    let mut _a = vec![];
                    let k = skip_attrs(t, j, &mut _a);
                    if k != j {
                        j = k;
                        continue;
                    }
                    match &t[j] {
                        Tok::Ident(v) if expect => {
                            vs.push(v.clone());
                            self.variant_at.insert((c, j));
                            expect = false;
                            j += 1;
                        }
                        Tok::P("(") | Tok::P("{") | Tok::P("[") => j = group_end(t, j),
                        Tok::P(",") => {
                            expect = true;
                            j += 1;
                        }
                        _ => j += 1,
                    }
                }
                self.defs[d].variants = vs;
            }
            Kind::Trait => {
                self.add_def(c, m, it.name.unwrap(), Ns::Type, false);
                self.collect_bodies(c, m, it);
            }
            Kind::TypeAlias => {
                self.add_def(c, m, it.name.unwrap(), Ns::Type, false);
            }
            Kind::Const | Kind::Static => {
                if let Some(n) = it.name {
                    self.add_def(c, m, n, Ns::Value, keep_name);
                }
                if let Some(b) = it.body {
                    self.collect_block(c, m, b, it.end);
                }
            }
            Kind::Mod => {
                let name = ident(&self.crates[c].toks[it.name.unwrap()]).unwrap().to_string();
                let mut p = self.mods[m].path.clone();
                p.push(name.clone());
                let parent_mod = self.real_mod(m);
                let sub = self.new_mod(c, Some(parent_mod), p, false);
                self.mods[m].mods.insert(name, sub);
                if let Some(b) = it.body {
                    self.collect(c, sub, b + 1, it.end - 1);
                }
            }
            Kind::Use => {
                let t = &self.crates[c].toks;
                let is_pub = (it.start..it.kw).any(|k| is_kw(t.get(k), "pub"));
                let mut i = it.kw + 1;
                let abs = is_p(t.get(i), "::");
                let mut out = Vec::new();
                use_tree(t, &mut i, vec![], &mut out);
                for (local, path) in out {
                    if local == "*" {
                        self.mods[m].globs.push((path, abs, is_pub));
                    } else if local != "_" {
                        self.mods[m].imports.push((local, path, abs, is_pub));
                    }
                }
            }
            Kind::ExternCrate => {
                let t = &self.crates[c].toks;
                let is_pub = (it.start..it.kw).any(|k| is_kw(t.get(k), "pub"));
                let n = t.get(it.kw + 2).and_then(ident).unwrap_or("_").to_string();
                let alias = if is_kw(t.get(it.kw + 3), "as") { t.get(it.kw + 4).and_then(ident).unwrap_or("_").to_string() } else { n.clone() };
                if alias != "_" {
                    // `extern crate serde as _serde;` makes `_serde::x` name serde's items
                    self.mods[m].imports.push((alias, vec!["::extern".into(), n], true, is_pub));
                }
            }
            Kind::ExternBlock => {
                // foreign functions and statics keep their names: they are link names
                let b = it.body.unwrap();
                let mut j = b + 1;
                while j < it.end - 1 {
                    let fi = item_at(&self.crates[c].toks, j);
                    match fi {
                        Some(fi) => {
                            if let Some(n) = fi.name {
                                self.add_def(c, m, n, Ns::Value, true);
                            } else if matches!(fi.kind, Kind::TypeAlias) {
                            }
                            j = fi.end.max(j + 1);
                        }
                        None => {
                            // `type Opaque;` / `static X: T;`
                            let t = &self.crates[c].toks;
                            let mut _a = vec![];
                            let k = skip_vis(t, skip_attrs(t, j, &mut _a));
                            if matches!(t.get(k).and_then(ident), Some("static" | "type")) {
                                let mut n = k + 1;
                                if is_kw(t.get(n), "mut") {
                                    n += 1;
                                }
                                let ns = if ident(&t[k]) == Some("type") { Ns::Type } else { Ns::Value };
                                let mut e = n;
                                while e < it.end && !is_p(t.get(e), ";") {
                                    e += 1;
                                }
                                if matches!(t.get(n), Some(Tok::Ident(_))) {
                                    self.add_def(c, m, n, ns, true);
                                }
                                j = e + 1;
                            } else {
                                j += 1;
                            }
                        }
                    }
                }
            }
            Kind::Impl => self.collect_bodies(c, m, it),
            Kind::MacroRules => {}
        }
    }

    // the fns of an impl or trait body: items inside their bodies
    fn collect_bodies(&mut self, c: usize, m: usize, it: &Item) {
        let b = it.body.unwrap();
        let mut j = b + 1;
        while j < it.end - 1 {
            let fi = item_at(&self.crates[c].toks, j);
            match fi {
                Some(fi) => {
                    if let (Kind::Fn | Kind::Const, Some(fb)) = (fi.kind, fi.body) {
                        self.collect_block(c, m, fb, fi.end);
                    }
                    j = fi.end.max(j + 1);
                }
                None => j += 1,
            }
        }
    }

    fn real_mod(&self, mut m: usize) -> usize {
        while self.mods[m].is_block {
            m = self.mods[m].parent.unwrap();
        }
        m
    }

    // the items inside a fn body / const initializer block get a scope of their own
    fn collect_block(&mut self, c: usize, m: usize, b: usize, end: usize) {
        let items = block_items(&self.crates[c].toks, b, end);
        let nested = nested_blocks(&self.crates[c].toks, b, end, &items);
        if items.is_empty() {
            // no items here: blocks inside may still have some, scoped under m
            for (nb, ne) in nested {
                self.collect_block(c, m, nb, ne);
            }
            return;
        }
        if std::env::var_os("FLINT_LINK_DEBUG").is_some() {
            for it in &items {
                eprintln!("block item at byte {} kind {:?} (body at byte {})", self.crates[c].pos[it.start], it.kind, self.crates[c].pos[b]);
            }
        }
        let p = self.mods[m].path.clone();
        let bm = self.new_mod(c, Some(m), p, true);
        self.block_mods.insert((c, b), bm);
        for it in &items {
            self.collect_item(c, bm, it);
        }
        for (nb, ne) in nested {
            self.collect_block(c, bm, nb, ne);
        }
    }

    fn ns_ok(d: Ns, want: Ns) -> bool {
        want == Ns::Both || d == Ns::Both || d == want
    }

    // a name in module m's scope (its items, imports, globs; a block scope then its enclosing scopes; then the
    // extern prelude)
    fn lookup(&self, m: usize, name: &str, ns: Ns) -> Option<Res> {
        self.lookup_p(m, name, ns, true, true)
    }

    // prelude: false for what a module exports to a path or glob (its items and imports, not the names every
    // module of its crate can see)
    // private: whether the module's private imports count (looked up from inside it or a module within it;
    // a glob or path from elsewhere only sees `pub use`)
    fn lookup_p(&self, m: usize, name: &str, ns: Ns, prelude: bool, private: bool) -> Option<Res> {
        let key = (m, name.to_string(), ns as u8 | if prelude { 8 } else { 0 } | if private { 16 } else { 0 });
        if let Some(r) = self.cache.borrow().get(&key) {
            return r.clone();
        }
        if !self.busy.borrow_mut().insert(key.clone()) {
            return None; // a cycle of imports
        }
        let r = self.lookup_uncached(m, name, ns, prelude, private);
        self.busy.borrow_mut().remove(&key);
        // a miss may only be a cut import cycle (`pub use self::unix::*` / `use crate::*`): only hits are final
        if r.is_some() {
            self.cache.borrow_mut().insert(key, r.clone());
        }
        r
    }

    fn lookup_uncached(&self, m: usize, name: &str, ns: Ns, prelude: bool, private: bool) -> Option<Res> {
        let md = &self.mods[m];
        if let Some(ds) = md.defs.get(name) {
            if let Some(&d) = ds.iter().find(|&&d| Self::ns_ok(self.defs[d].ns, ns) && (private || self.defs[d].is_pub)) {
                return Some(Res::Def(d));
            }
        }
        if ns != Ns::Value {
            if let Some(&s) = md.mods.get(name) {
                return Some(Res::Module(s));
            }
        }
        for (local, path, abs, is_pub) in &md.imports {
            if local == name && (private || *is_pub) {
                if let Some(r) = self.resolve_use_path(m, path, *abs, ns) {
                    return Some(r);
                }
            }
        }
        for (path, abs, is_pub) in &md.globs {
            if !private && !*is_pub {
                continue;
            }
            match self.resolve_use_path(m, path, *abs, Ns::Type) {
                Some(Res::Module(g)) if g != m => {
                    if let Some(r) = self.lookup_local(g, name, ns, m) {
                        return Some(r);
                    }
                }
                Some(Res::Def(e)) if self.defs[e].is_enum => {
                    if self.defs[e].variants.iter().any(|v| v == name) {
                        return Some(Res::Variant(e, name.to_string()));
                    }
                }
                Some(Res::Std(p)) => {
                    // a glob of std (`mod core { pub use std::*; }`): a path through this module names std's
                    // item; as a plain name in scope it stays as it is (flint knows std items by name)
                    if !prelude && STD_ROOTS.contains(&p.as_str()) && name.chars().next().map_or(false, |c| c.is_alphabetic()) {
                        return Some(Res::Std(format!("{}::{}", p, name)));
                    }
                }
                _ => {}
            }
        }
        if md.is_block {
            return self.lookup_p(md.parent.unwrap(), name, ns, prelude, private);
        }
        if prelude {
            self.extern_prelude(md.krate, name)
        } else {
            None
        }
    }

    // what a path step or glob import into module g finds: its own items, imports and globs
    fn lookup_local(&self, g: usize, name: &str, ns: Ns, from: usize) -> Option<Res> {
        if self.mods[g].is_block {
            return None;
        }
        self.lookup_p(g, name, ns, false, self.within(from, g))
    }

    // module m is g or inside it (so g's private names are visible from m)
    fn within(&self, mut m: usize, g: usize) -> bool {
        loop {
            if m == g {
                return true;
            }
            match self.mods[m].parent {
                Some(p) => m = p,
                None => return false,
            }
        }
    }

    fn extern_prelude(&self, c: usize, name: &str) -> Option<Res> {
        if let Some(&dc) = self.crates[c].externs.get(name) {
            return Some(Res::Module(self.crates[dc].root));
        }
        if STD_ROOTS.contains(&name) {
            return Some(Res::Std(name.to_string()));
        }
        None
    }

    fn resolve_use_path(&self, m: usize, path: &[String], abs: bool, ns: Ns) -> Option<Res> {
        if path.is_empty() {
            return None;
        }
        let c = self.mods[m].krate;
        let first = path[0].as_str();
        let mut r = if first == "::extern" {
            // `extern crate x`
            let n = path.get(1)?;
            let r = self.extern_prelude(c, n).or_else(|| if n == &self.crates[c].name { Some(Res::Module(self.crates[c].root)) } else { None })?;
            return self.walk(r, &path[2..], ns, m);
        } else if abs {
            if self.crates[c].edition < 2018 {
                // `::x` in 2015 is the crate root's x
                self.lookup(self.crates[c].root, first, if path.len() > 1 { Ns::Type } else { ns }).or_else(|| self.extern_prelude(c, first))?
            } else {
                self.extern_prelude(c, first)?
            }
        } else {
            match first {
                "crate" => Res::Module(self.crates[c].root),
                "self" => Res::Module(self.real_mod(m)),
                "super" => Res::Module(self.mods[self.real_mod(m)].parent.unwrap_or(self.crates[c].root)),
                "$crate" => Res::Module(self.crates[c].root),
                _ if self.crates[c].edition < 2018 && !self.mods[m].is_block => {
                    // 2015: `use a::b` is relative to the crate root
                    self.lookup(self.crates[c].root, first, if path.len() > 1 { Ns::Type } else { ns }).or_else(|| self.extern_prelude(c, first))?
                }
                _ => {
                    let want = if path.len() > 1 { Ns::Type } else { ns };
                    self.lookup(m, first, want)?
                }
            }
        };
        let mut rest = &path[1..];
        while let Some(s) = rest.first() {
            if s == "super" {
                if let Res::Module(x) = r {
                    r = Res::Module(self.mods[x].parent.unwrap_or(x));
                    rest = &rest[1..];
                    continue;
                }
            }
            break;
        }
        self.walk(r, rest, ns, m)
    }

    // follow the remaining segments from r
    fn walk(&self, mut r: Res, rest: &[String], ns: Ns, from: usize) -> Option<Res> {
        for (k, s) in rest.iter().enumerate() {
            let last = k + 1 == rest.len();
            let want = if last { ns } else { Ns::Type };
            r = match r {
                Res::Module(x) => {
                    if s == "super" {
                        Res::Module(self.mods[x].parent.unwrap_or(x))
                    } else {
                        self.lookup_local(x, s, want, from)?
                    }
                }
                Res::Std(p) => Res::Std(format!("{}::{}", p, s)),
                Res::Def(d) if self.defs[d].is_enum && self.defs[d].variants.contains(s) => Res::Variant(d, s.clone()),
                _ => return None, // an associated item: not a path step this resolver follows
            };
        }
        Some(r)
    }
}

impl Linker {
    // a crate's source and tokens are only held while it is being scanned or written: the whole build's
    // expanded source never sits in memory at once
    fn load(&mut self, c: usize, path: &str) -> Result<(), String> {
        let src = std::fs::read_to_string(path).map_err(|e| format!("{}: {}", path, e))?;
        let src = if src.contains("\r\n") { src.replace("\r\n", "\n") } else { src };
        let lx = lex(&src).map_err(|e| format!("{}: {}", self.crates[c].name, e))?;
        let cr = &mut self.crates[c];
        cr.src = src;
        cr.toks = lx.toks;
        cr.pos = lx.pos;
        Ok(())
    }

    fn unload(&mut self, c: usize) {
        let cr = &mut self.crates[c];
        cr.src = String::new();
        cr.toks = Vec::new();
        cr.pos = Vec::new();
    }
}

pub fn link(crates_in: &[CrateIn], out_path: &str) -> Result<(), String> {
    use std::io::Write;
    let mut l = Linker { crates: vec![], mods: vec![], defs: vec![], block_mods: HashMap::new(), def_at: HashMap::new(), cur_pub: true, variant_at: HashSet::new(), cache: Default::default(), busy: Default::default() };
    let mut key_ix: HashMap<String, usize> = HashMap::new();
    for ci in crates_in {
        let c = l.crates.len();
        let root = l.new_mod(c, None, vec![], false);
        key_ix.insert(ci.key.clone(), c);
        l.crates.push(Crate { name: ci.name.clone(), edition: ci.edition, src: String::new(), toks: vec![], pos: vec![], root, externs: HashMap::new() });
    }
    for (c, ci) in crates_in.iter().enumerate() {
        for (alias, k) in &ci.externs {
            if let Some(&d) = key_ix.get(k) {
                l.crates[c].externs.insert(alias.clone(), d);
            }
        }
    }
    for c in 0..l.crates.len() {
        l.load(c, &crates_in[c].path)?;
        let root = l.crates[c].root;
        let n = l.crates[c].toks.len();
        l.collect(c, root, 0, n);
        l.unload(c);
    }
    // unique names: an item keeps its name unless another item anywhere has it too, or std has it
    let mut count: HashMap<&str, usize> = HashMap::new();
    for d in &l.defs {
        if !d.keep {
            *count.entry(d.name.as_str()).or_default() += 1;
        }
    }
    let mut name_count: HashMap<&str, usize> = HashMap::new();
    for c in &l.crates {
        *name_count.entry(c.name.as_str()).or_default() += 1;
    }
    let root_crate = l.crates.len() - 1;
    let mut globals: Vec<String> = Vec::with_capacity(l.defs.len());
    let mut taken: HashSet<String> = l.defs.iter().map(|d| d.name.clone()).collect();
    for d in &l.defs {
        let m = &l.mods[d.module];
        let is_root_main = d.name == "main" && m.krate == root_crate && m.parent.is_none() && !m.is_block;
        if d.keep || is_root_main || (count[d.name.as_str()] == 1 && !STD_NAMES.contains(&d.name.as_str())) {
            globals.push(d.name.clone());
            continue;
        }
        let cn = &l.crates[m.krate].name;
        let mut g = format!("{}__{}", d.name, sanitize(cn));
        if name_count[cn.as_str()] > 1 {
            g.push_str(&format!("{}", m.krate));
        }
        for p in &m.path {
            g.push('_');
            g.push_str(&sanitize(p));
        }
        if m.is_block {
            g.push_str("_blk");
        }
        let base = g.clone();
        let mut k = 2;
        while taken.contains(&g) {
            g = format!("{}{}", base, k);
            k += 1;
        }
        taken.insert(g.clone());
        globals.push(g);
    }
    for (d, g) in globals.into_iter().enumerate() {
        l.defs[d].global = g;
    }
    // pass 2: emit
    let tmp = format!("{}.tmp{}", out_path, std::process::id());
    let f = std::fs::File::create(&tmp).map_err(|e| format!("{}: {}", tmp, e))?;
    let mut out = std::io::BufWriter::new(f);
    let mut seen_externs: HashSet<String> = HashSet::new();
    for c in 0..l.crates.len() {
        l.load(c, &crates_in[c].path)?;
        let mut top: Vec<String> = Vec::new();
        let root = l.crates[c].root;
        let n = l.crates[c].toks.len();
        let mut e = Emitter { l: &l, c, top: &mut top, generics: vec![], locals: vec![], seen_externs: &mut seen_externs };
        e.items(root, 0, n);
        let w = |out: &mut std::io::BufWriter<std::fs::File>, s: &str| out.write_all(s.as_bytes()).map_err(|e| format!("{}: {}", out_path, e));
        w(&mut out, &format!("// ---- crate {} ----\n", l.crates[c].name))?;
        for s in top {
            w(&mut out, &s)?;
            w(&mut out, "\n")?;
        }
        l.unload(c);
    }
    out.flush().map_err(|e| format!("{}: {}", out_path, e))?;
    drop(out);
    std::fs::rename(&tmp, out_path).map_err(|e| format!("{}: {}", out_path, e))
}

struct Emitter<'a> {
    l: &'a Linker,
    c: usize,
    top: &'a mut Vec<String>,
    generics: Vec<HashSet<String>>,
    locals: Vec<HashSet<String>>,
    seen_externs: &'a mut HashSet<String>,
}

impl<'a> Emitter<'a> {
    fn toks(&self) -> &'a [Tok] {
        &self.l.crates[self.c].toks
    }

    fn items(&mut self, m: usize, from: usize, to: usize) {
        let mut j = from;
        while j < to {
            let t = self.toks();
            if matches!(t[j], Tok::Eof) {
                break;
            }
            let Some(it) = item_at(t, j) else {
                j += 1;
                continue;
            };
            j = it.end.max(j + 1);
            self.item(m, &it);
        }
    }

    fn item(&mut self, m: usize, it: &Item) {
        match it.kind {
            Kind::Use | Kind::ExternCrate | Kind::MacroRules => {}
            Kind::Mod => {
                let name = ident(&self.toks()[it.name.unwrap()]).unwrap();
                if let (Some(&sub), Some(b)) = (self.l.mods[self.l.real_mod(m)].mods.get(name).or_else(|| self.l.mods[m].mods.get(name)), it.body) {
                    self.items(sub, b + 1, it.end - 1);
                }
            }
            Kind::ExternBlock => {
                // each foreign item once in the whole build
                let t = self.toks();
                let b = it.body.unwrap();
                let mut s = self.text(m, it.start, b + 1);
                let mut j = b + 1;
                while j < it.end - 1 {
                    let mut k = j;
                    while k < it.end - 1 && !is_p(t.get(k), ";") {
                        if is_p(t.get(k), "{") || is_p(t.get(k), "(") || is_p(t.get(k), "[") {
                            k = group_end(t, k);
                        } else {
                            k += 1;
                        }
                    }
                    let k = (k + 1).min(it.end - 1);
                    let name = (j..k).find_map(|x| match (t.get(x).and_then(ident), t.get(x + 1)) {
                        (Some("fn" | "static" | "type"), Some(Tok::Ident(n))) => Some(n.clone()),
                        (Some("mut"), Some(Tok::Ident(n))) => Some(n.clone()),
                        _ => None,
                    });
                    if name.as_ref().map_or(true, |n| self.seen_externs.insert(n.clone())) {
                        s.push_str(&self.text(m, j, k));
                        s.push('\n');
                    }
                    j = k;
                }
                s.push('}');
                self.top.push(s);
            }
            _ => {
                if std::env::var_os("FLINT_LINK_DEBUG").is_some() {
                    let cr = &self.l.crates[self.c];
                    eprintln!("item {:?} bytes {}..{}", it.kind, cr.pos[it.start], cr.pos.get(it.end).copied().unwrap_or(cr.src.len()));
                }
                let s = self.text_item(m, it);
                self.top.push(s);
            }
        }
    }

    fn text_item(&mut self, m: usize, it: &Item) -> String {
        let g = self.generic_names(it.kw, it.end);
        self.generics.push(g);
        let s = self.text(m, it.start, it.end);
        self.generics.pop();
        s
    }

    // the generic parameter names declared in an item header `<..>` right after the keyword / name
    fn generic_names(&self, kw: usize, end: usize) -> HashSet<String> {
        let t = self.toks();
        let mut out = HashSet::new();
        let mut j = kw + 1;
        // `struct Name<T>` declares after the name; `impl<T> Name<X>` only right after the keyword: the `<X>` of
        // `impl Name<X>` is a use, not a declaration
        let is_impl = matches!(t.get(kw), Some(Tok::Ident(k)) if k == "impl");
        if !is_impl && matches!(t.get(j), Some(Tok::Ident(_))) && !is_p(t.get(j), "<") {
            j += 1;
        }
        if !is_p(t.get(j), "<") {
            return out;
        }
        let mut d = 0i32;
        let mut expect = true;
        while j < end {
            match &t[j] {
                Tok::P("<") => {
                    d += 1;
                    if d == 1 {
                        expect = true;
                    }
                }
                Tok::P(">") => d -= 1,
                Tok::P(">>") => d -= 2,
                Tok::P(",") if d == 1 => expect = true,
                Tok::P("(") | Tok::P("[") => {
                    j = group_end(t, j);
                    continue;
                }
                Tok::Ident(k) if k == "const" && d == 1 => {}
                Tok::Ident(n) if d == 1 && expect => {
                    out.insert(n.clone());
                    expect = false;
                }
                Tok::Lifetime(_) if d == 1 => expect = false,
                _ => {}
            }
            if d <= 0 {
                break;
            }
            j += 1;
        }
        out
    }

    // names bound inside a fn (parameters, lets, closure parameters, `x @`, `for x in`): never items
    fn local_names(&self, from: usize, to: usize) -> HashSet<String> {
        let t = self.toks();
        let mut out = HashSet::new();
        let mut in_closure = false;
        for j in from..to {
            if let Tok::Ident(n) = &t[j] {
                let prev = if j > 0 { t.get(j - 1) } else { None };
                let next = t.get(j + 1);
                // `for x in` binds x; `impl Tr for T` does not (there `for` follows a type, not a statement start)
                let loop_for = matches!(prev, Some(Tok::Ident(k)) if k == "for") && (j < 2 || matches!(t.get(j - 2), Some(Tok::P("{") | Tok::P(";") | Tok::P("}") | Tok::P(":") | Tok::P("=>") | Tok::P(",") | Tok::P("("))));
                let bound = matches!(prev, Some(Tok::Ident(k)) if k == "let" || k == "mut" || k == "ref") || loop_for
                    || is_p(next, "@")
                    || (is_p(next, ":") && !is_p(t.get(j + 2), ":"))
                    || (in_closure && (is_p(next, ",") || is_p(next, "|")));
                if bound && n.chars().next().map_or(false, |c| c.is_lowercase() || c == '_') {
                    out.insert(n.clone());
                }
            }
            match &t[j] {
                Tok::P("|") if !in_closure && matches!(t.get(j.wrapping_sub(1)), Some(Tok::P("(") | Tok::P(",") | Tok::P("=")) | Some(Tok::Ident(_))) => in_closure = true,
                Tok::P("|") if in_closure => in_closure = false,
                _ => {}
            }
        }
        out
    }

    // the source text of tokens [from, to) with item paths rewritten and nested items hoisted out
    fn text(&mut self, m: usize, from: usize, to: usize) -> String {
        let cr = &self.l.crates[self.c];
        let t = &cr.toks;
        let src = &cr.src;
        let mut out = String::new();
        let mut j = from;
        let mut cursor = cr.pos.get(from).copied().unwrap_or(src.len());
        let end_byte = |k: usize| -> usize { cr.pos.get(k).copied().unwrap_or(src.len()) };
        let mut scope = m;
        while j < to {
            // a fn body or const block with items of its own: switch to its scope and hoist the items
            if let Some(&bm) = self.l.block_mods.get(&(self.c, j)) {
                let body_end = group_end(t, j);
                let items = block_items(t, j, body_end);
                let locals = self.local_names(from, body_end);
                self.locals.push(locals);
                // copy the body, skipping the items
                let mut k = j;
                for it in &items {
                    out.push_str(&src[cursor..end_byte(k)]);
                    let s = self.text_body(bm, k, it.start);
                    out.push_str(&s);
                    // hoist
                    let saved = std::mem::take(&mut self.generics);
                    self.locals.push(HashSet::new());
                    self.item(bm, it);
                    self.locals.pop();
                    self.generics = saved;
                    k = it.end;
                    cursor = end_byte(k);
                }
                out.push_str(&src[cursor..end_byte(k)]);
                let s = self.text_body(bm, k, body_end);
                out.push_str(&s);
                self.locals.pop();
                j = body_end;
                cursor = end_byte(j);
                continue;
            }
            if let Some((len, rep)) = self.path_at(scope, j, to) {
                out.push_str(&src[cursor..end_byte(j)]);
                out.push_str(&rep);
                j += len;
                // the rest of the last replaced token's text
                cursor = end_byte(j - 1) + tok_len(&t[j - 1], &src[end_byte(j - 1)..]);
                continue;
            }
            // fn bodies without items: their locals still shadow item names
            if matches!(&t[j], Tok::Ident(k) if k == "fn") {
                if let Some(b) = (j..to).find(|&x| is_p(t.get(x), "{") || is_p(t.get(x), ";")) {
                    if is_p(t.get(b), "{") && !self.l.block_mods.contains_key(&(self.c, b)) {
                        let g = self.generic_names(j, b);
                        let locals = self.local_names(j, group_end(t, b));
                        let body_end = group_end(t, b);
                        self.generics.push(g);
                        self.locals.push(locals);
                        let s = self.text_inner(scope, j, body_end.min(to), &mut cursor);
                        out.push_str(&s);
                        self.locals.pop();
                        self.generics.pop();
                        j = body_end.min(to);
                        continue;
                    }
                }
            }
            j += 1;
        }
        let _ = &mut scope;
        out.push_str(&src[cursor..end_byte(to)]);
        out
    }

    // text of [from, to) whose first byte is already at `cursor` handling: used for an item-less fn
    fn text_inner(&mut self, m: usize, from: usize, to: usize, cursor: &mut usize) -> String {
        let cr = &self.l.crates[self.c];
        let src = &cr.src;
        let start = *cursor;
        let s = self.text_body(m, from, to);
        let end_byte = cr.pos.get(to).copied().unwrap_or(src.len());
        *cursor = end_byte;
        let pre = &src[start..cr.pos.get(from).copied().unwrap_or(src.len())];
        format!("{}{}", pre, s)
    }

    // like text() for a stretch with no hoisting; paths only
    fn text_body(&mut self, m: usize, from: usize, to: usize) -> String {
        let cr = &self.l.crates[self.c];
        let t = &cr.toks;
        let src = &cr.src;
        let end_byte = |k: usize| -> usize { cr.pos.get(k).copied().unwrap_or(src.len()) };
        let mut out = String::new();
        let mut cursor = end_byte(from);
        let mut j = from;
        while j < to {
            if j != from && self.l.block_mods.contains_key(&(self.c, j)) {
                out.push_str(&src[cursor..end_byte(j)]);
                let e = group_end(t, j).min(to);
                let s = self.text(m, j, e);
                out.push_str(&s);
                j = e;
                cursor = end_byte(j);
                continue;
            }
            if let Some((len, rep)) = self.path_at(m, j, to) {
                out.push_str(&src[cursor..end_byte(j)]);
                out.push_str(&rep);
                j += len;
                cursor = end_byte(j - 1) + tok_len(&t[j - 1], &src[end_byte(j - 1)..]);
                continue;
            }
            j += 1;
        }
        out.push_str(&src[cursor..end_byte(to)]);
        out
    }

    // a path starting at token j that names an item to rewrite: (tokens consumed, replacement text)
    fn path_at(&self, m: usize, j: usize, to: usize) -> Option<(usize, String)> {
        let t = self.toks();
        // `::name::..`: an absolute path (the extern prelude; in 2015 the crate root)
        let joins = |x: Option<&Tok>| matches!(x, Some(Tok::Ident(_)) | Some(Tok::P(">")) | Some(Tok::P(">>")) | Some(Tok::P(")")));
        if is_p(t.get(j), "::") && matches!(t.get(j + 1), Some(Tok::Ident(_))) && !joins(if j > 0 { t.get(j - 1) } else { None }) {
            let c = self.l.mods[m].krate;
            let first = ident(&t[j + 1]).unwrap();
            let r = if self.l.crates[c].edition < 2018 {
                self.l.lookup_local(self.l.crates[c].root, first, Ns::Type, m).or_else(|| self.l.extern_prelude(c, first))
            } else {
                self.l.extern_prelude(c, first)
            }?;
            let (len, rep) = self.finish_path(m, j + 1, to, r)?;
            return Some((len + 1, rep));
        }
        if self.l.variant_at.contains(&(self.c, j)) {
            return None;
        }
        let first = ident(&t[j])?;
        // the defining name of a renamed item
        if let Some(&d) = self.l.def_at.get(&(self.c, j)) {
            let g = &self.l.defs[d].global;
            return if g != first { Some((1, g.clone())) } else { None };
        }
        let prev = if j > 0 { t.get(j - 1) } else { None };
        // an attribute's name (`#[doc = ..]`, which every doc comment becomes) is never a path to an item
        if is_p(prev, "[") && (is_p(t.get(j.wrapping_sub(2)), "#") || (is_p(t.get(j.wrapping_sub(2)), "!") && is_p(t.get(j.wrapping_sub(3)), "#"))) {
            return None;
        }
        // `::krate::path` from the root (what `$crate::` becomes in another crate): resolve the first segment as an
        // extern crate; the leading `::` stays, so only a path into std is rewritten (to `::std::..`)
        let kw_before = matches!(t.get(j.wrapping_sub(2)), Some(Tok::Ident(k)) if matches!(k.as_str(), "impl" | "for" | "mut" | "dyn" | "as" | "in" | "return" | "where" | "const" | "static" | "let" | "move" | "unsafe" | "else" | "match" | "if" | "while" | "use" | "pub" | "crate" | "type" | "break"));
        if is_p(prev, "::") && (kw_before || !matches!(t.get(j.wrapping_sub(2)), Some(Tok::Ident(_)) | Some(Tok::P(">")) | Some(Tok::P(">>")) | Some(Tok::P(")")))) {
            let krate = self.l.mods[m].krate;
            // `$crate` of a macro from a crate this one does not depend on directly is printed by that crate's name
            let by_name = || self.l.crates.iter().position(|c| c.name == first).map(|dc| Res::Module(self.l.crates[dc].root));
            if let Some(r) = self.l.extern_prelude(krate, first).or_else(by_name) {
                if !matches!(r, Res::Std(_)) {
                    if let Some((n, rep)) = self.finish_path(m, j, to, r) {
                        if rep.starts_with("std::") {
                            return Some((n, rep));
                        }
                    }
                }
            }
            return None;
        }
        // `*const Arc` is a pointer type, not the definition of a const named Arc
        let ptr_const = matches!(prev, Some(Tok::Ident(k)) if k == "const") && is_p(t.get(j.wrapping_sub(2)), "*");
        if is_p(prev, ".") || is_p(prev, "::") || (!ptr_const && matches!(prev, Some(Tok::Ident(k)) if matches!(k.as_str(), "fn" | "struct" | "enum" | "union" | "trait" | "type" | "mod" | "let" | "const" | "static" | "macro_rules"))) {
            return None;
        }
        // `let mut x` / `ref mut x` bind; `&mut T` / `*mut T` are types
        let ref_before = |k: usize| matches!(t.get(k), Some(Tok::P("&")) | Some(Tok::P("*")) | Some(Tok::P("&&")));
        let type_mut = ref_before(j.wrapping_sub(2)) || (matches!(t.get(j.wrapping_sub(2)), Some(Tok::Lifetime(_))) && ref_before(j.wrapping_sub(3)));
        if matches!(prev, Some(Tok::Ident(k)) if k == "mut" || k == "ref") && !type_mut {
            return None;
        }
        if is_p(prev, "'") {
            return None;
        }
        if matches!(first, "self" | "Self" | "_" | "true" | "false" | "as" | "where" | "impl" | "dyn" | "for" | "in" | "if" | "else" | "match" | "return" | "break" | "continue" | "loop" | "while" | "unsafe" | "move" | "async" | "await" | "pub" | "use" | "extern" | "box" | "static" | "const" | "fn" | "let" | "mut" | "ref") && first != "self" {
            return None;
        }
        let (segs, k) = self.segs_at(j, to);
        let next = t.get(k);
        if is_p(next, "!") {
            return None; // a macro
        }
        if segs.len() == 1 {
            // a field name / struct literal field / named argument
            if is_p(next, ":") && !is_p(t.get(k + 1), ":") {
                return None;
            }
            if std::env::var("FLINT_LINK_TRACE").map_or(false, |v| v == first) {
                eprintln!("trace {} single: locals={} generics={}", first, self.locals.iter().any(|g| g.contains(first)), self.generics.iter().any(|g| g.contains(first)));
            }
            // a local shadows only values: `let mut ucred = ucred { .. }` and `size_of::<ucred>()` name the type
            // `{` after the name is a struct literal only where an expression starts (`= ucred {`, `(ucred {`),
            // not after `if` / `match` / `in` / an operator, where it opens a block
            let lit = is_p(next, "{") && matches!(prev, Some(Tok::P("=")) | Some(Tok::P("(")) | Some(Tok::P(",")) | Some(Tok::P("[")) | Some(Tok::P("{")) | Some(Tok::P(";")) | Some(Tok::P("=>")) | Some(Tok::P(":")));
            let type_pos = lit
                || matches!(prev, Some(Tok::P("<")) | Some(Tok::P("->")) | Some(Tok::P("<<")))
                || matches!(prev, Some(Tok::Ident(k)) if matches!(k.as_str(), "as" | "dyn" | "impl"))
                || (matches!(prev, Some(Tok::Ident(k)) if k == "mut" || k == "const") && type_mut)
                ;
            // `D { call: call }`: the value of a field init is an expression (the local scan took `call:` for a binding)
            let field_value = is_p(prev, ":") && !is_p(t.get(j.wrapping_sub(2)), ":") && (is_p(next, ",") || is_p(next, "}") || (is_p(next, "::") && is_p(t.get(k + 1), "<")));
            let shadowed = self.locals.iter().any(|g| g.contains(first)) && !type_pos && !field_value;
            if self.generics.iter().any(|g| g.contains(first)) || shadowed {
                return None;
            }
        } else if self.generics.iter().any(|g| g.contains(first)) {
            return None; // `T::Assoc`
        }
        let ns_last = if is_p(next, "(") { Ns::Value } else if is_p(next, "{") { Ns::Type } else { Ns::Both };
        if std::env::var("FLINT_LINK_TRACE").map_or(false, |v| v == first) {
            eprintln!("trace {} in module {} (block {}): {:?} locals={} generics={}", first, m, self.l.mods[m].is_block, self.l.lookup(m, first, ns_last), self.locals.iter().any(|g| g.contains(first)), self.generics.iter().any(|g| g.contains(first)));
        }
        // resolve the longest prefix
        let c = self.l.mods[m].krate;
        let first_ns = if segs.len() > 1 { Ns::Type } else { ns_last };
        let mut r = match first {
            "crate" | "$crate" => Res::Module(self.l.crates[c].root),
            "self" if segs.len() > 1 => Res::Module(self.l.real_mod(m)),
            "super" => Res::Module(self.l.mods[self.l.real_mod(m)].parent.unwrap_or(self.l.crates[c].root)),
            "self" => return None,
            _ => {
                let abs = is_p(prev, "::");
                let _ = abs;
                let r = self.l.lookup(m, first, first_ns).or_else(|| if segs.len() == 1 { self.l.lookup(m, first, Ns::Both) } else { None });
                r?
            }
        };
        self.finish_path(m, j, to, r)
    }

    // the segments `a::b::c` starting at j, and the index after them
    fn segs_at(&self, j: usize, to: usize) -> (Vec<String>, usize) {
        let t = self.toks();
        let mut segs: Vec<String> = vec![ident(&t[j]).unwrap_or("").to_string()];
        let mut k = j + 1;
        while k + 1 < to && is_p(t.get(k), "::") {
            match t.get(k + 1) {
                Some(Tok::Ident(n)) => {
                    segs.push(n.clone());
                    k += 2;
                }
                _ => break,
            }
        }
        (segs, k)
    }

    // follow the path at j from its first segment's resolution r; the replacement for what it names
    fn finish_path(&self, m: usize, j: usize, to: usize, mut r: Res) -> Option<(usize, String)> {
        let t = self.toks();
        let (segs, k) = self.segs_at(j, to);
        let first = segs[0].as_str();
        let next = t.get(k);
        let ns_last = if is_p(next, "(") { Ns::Value } else if is_p(next, "{") { Ns::Type } else { Ns::Both };
        let mut used = 1;
        while used < segs.len() {
            let s = &segs[used];
            let last = used + 1 == segs.len();
            let want = if last { ns_last } else { Ns::Type };
            let nr = match &r {
                Res::Module(x) => {
                    if s == "super" {
                        Some(Res::Module(self.l.mods[*x].parent.unwrap_or(*x)))
                    } else {
                        self.l.lookup_local(*x, s, want, m).or_else(|| self.l.lookup_local(*x, s, Ns::Both, m))
                    }
                }
                Res::Std(p) => Some(Res::Std(format!("{}::{}", p, s))),
                Res::Def(d) if self.l.defs[*d].is_enum && self.l.defs[*d].variants.contains(s) => Some(Res::Variant(*d, s.clone())),
                _ => None,
            };
            match nr {
                Some(x) => {
                    r = x;
                    used += 1;
                }
                None => break,
            }
        }
        let consumed = if used == 1 { 1 } else { 2 * used - 1 };
        let rep = match &r {
            Res::Def(d) => {
                let g = &self.l.defs[*d].global;
                if used == 1 && g == first {
                    return None;
                }
                g.clone()
            }
            Res::Variant(d, v) => format!("{}::{}", self.l.defs[*d].global, v),
            Res::Std(p) => {
                let p = p.replacen("core::", "std::", 1).replacen("alloc::", "std::", 1);
                let p = if p == "core" || p == "alloc" { "std".to_string() } else { p };
                let spelled = segs[..used].join("::");
                // `use std::collections::HashMap;` then `HashMap` stays as it is; but a prelude name imported
                // from elsewhere (`use core::fmt::Result;`) is not the prelude's item: spelled out in full
                let prelude_path = match first {
                    "Option" | "Some" | "None" => Some("std::option::"),
                    "Result" | "Ok" | "Err" => Some("std::result::"),
                    "Vec" => Some("std::vec::"),
                    "String" | "ToString" => Some("std::string::"),
                    "Box" => Some("std::boxed::"),
                    "Iterator" | "IntoIterator" | "DoubleEndedIterator" | "ExactSizeIterator" | "Extend" | "FromIterator" => Some("std::iter::"),
                    "Clone" => Some("std::clone::"),
                    "Copy" | "Send" | "Sized" | "Sync" | "Unpin" => Some("std::marker::"),
                    "Default" => Some("std::default::"),
                    "Drop" | "Fn" | "FnMut" | "FnOnce" => Some("std::ops::"),
                    "From" | "Into" | "AsRef" | "AsMut" | "TryFrom" | "TryInto" => Some("std::convert::"),
                    "PartialEq" | "Eq" | "PartialOrd" | "Ord" => Some("std::cmp::"),
                    "ToOwned" => Some("std::borrow::"),
                    _ => None,
                };
                let is_prelude_item = prelude_path.map_or(true, |pp| p.starts_with(pp));
                // an imported enum variant (`use ..::Ordering::{Relaxed, ..}`, then `Relaxed`) is spelled with its
                // enum, which flint knows; a bare `Relaxed` it does not
                let variant = p.rsplit("::").nth(1).map_or(false, |e| e.chars().next().map_or(false, |c| c.is_ascii_uppercase())) && prelude_path.is_none();
                // std names that mean two things (atomic vs cmp `Ordering`) keep their module
                let ambiguous = p.ends_with("atomic::Ordering");
                if ambiguous && used == 1 {
                    return Some((consumed, p));
                }
                if spelled == p || (used == 1 && p.rsplit("::").next() == Some(first) && is_prelude_item && !variant) {
                    return None;
                }
                p
            }
            Res::Module(_) => return None, // a module path left unfinished (rest unresolved)
        };
        if used < segs.len() && matches!(r, Res::Module(_)) {
            return None;
        }
        Some((consumed, rep))
    }
}

// the length in bytes of a token's text at the start of s (identifiers and keywords only need this)
fn tok_len(t: &Tok, s: &str) -> usize {
    match t {
        Tok::Ident(n) => {
            if s.starts_with(n.as_str()) {
                n.len()
            } else if s.starts_with("r#") {
                2 + s[2..].find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(s.len() - 2)
            } else {
                s.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(s.len())
            }
        }
        Tok::P(p) => p.len(),
        _ => s.find(char::is_whitespace).unwrap_or(s.len()),
    }
}

// `flint link GRAPH -o OUT`
pub fn main(args: &[String]) {
    let mut graph = None;
    let mut out = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == "-o" {
            out = args.get(i + 1).cloned();
            i += 2;
            continue;
        }
        graph = Some(args[i].clone());
        i += 1;
    }
    let (Some(graph), Some(out)) = (graph, out) else {
        eprintln!("usage: flint link GRAPH -o OUT.rs");
        std::process::exit(2)
    };
    let text = std::fs::read_to_string(&graph).unwrap_or_else(|e| {
        eprintln!("flint link: {}: {}", graph, e);
        std::process::exit(1)
    });
    let mut crates: Vec<CrateIn> = Vec::new();
    for line in text.lines() {
        let w: Vec<&str> = line.splitn(5, ' ').collect();
        match w.as_slice() {
            ["crate", key, name, ed, path] => crates.push(CrateIn { key: key.to_string(), name: name.to_string(), edition: ed.parse().unwrap_or(2015), path: path.to_string(), externs: vec![] }),
            ["extern", alias, key] => {
                if let Some(c) = crates.last_mut() {
                    c.externs.push((alias.to_string(), key.to_string()));
                }
            }
            _ => {}
        }
    }
    match link(&crates, &out) {
        Ok(()) => {}
        Err(e) => {
            eprintln!("flint link: {}", e);
            std::process::exit(1)
        }
    }
}
