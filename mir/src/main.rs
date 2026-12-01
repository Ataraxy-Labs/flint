//! flint-mir: rustc's front end, flint's back end. Runs rustc on a crate (exact semantics, the real std), then
//! turns the MIR of the crate's functions into C, one C function per Rust function. Functions of other crates
//! (std) are called by the symbol rustc gave them, so the program links against rustc's own libstd.
//!
//!   flint-mir FILE.rs --sysroot SYSROOT [-o OUT.c] [--chunks N --dir DIR]
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
#[macro_use]
extern crate rustc_public;

use rustc_public::mir::mono::Instance;
use rustc_public::mir::{AggregateKind, BinOp, Body, ConstOperand, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp};
use rustc_public::ty::{IntTy, RigidTy, Ty, TyKind, UintTy};
use rustc_public::{CrateDef, CrateDefType};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;
use std::ops::ControlFlow;

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    // our own options, taken out before rustc sees the rest
    let mut take = |flag: &str| -> Option<String> {
        let i = args.iter().position(|a| a == flag)?;
        let v = args.get(i + 1).cloned();
        args.drain(i..(i + 2).min(args.len()));
        v
    };
    let out = take("-o");
    let chunks: usize = take("--chunks").and_then(|v| v.parse().ok()).unwrap_or(0);
    let dir = take("--dir");
    let r = run!(&args, || emit_crate(out.clone(), chunks, dir.clone()));
    if let Err(e) = r {
        if !matches!(e, rustc_public::CompilerError::Interrupted(_)) {
            eprintln!("flint-mir: {:?}", e);
            std::process::exit(1);
        }
    }
}

/// what the C file needs before any function: type definitions and every function's prototype
struct Cx {
    decls: String,
    defined: HashSet<String>,
    externs: BTreeMap<String, String>,
}

fn emit_crate(out: Option<String>, chunks: usize, dir: Option<String>) -> ControlFlow<()> {
    let mut cx = Cx { decls: String::new(), defined: HashSet::new(), externs: BTreeMap::new() };
    let mut protos = String::new();
    let mut bodies: Vec<String> = Vec::new();
    let mut failed = 0;
    let t0 = std::time::Instant::now();
    let items: Vec<_> = rustc_public::all_local_items().into_iter().filter_map(|it| it.body().map(|b| (it, b))).collect();
    let t_bodies = t0.elapsed();
    for (item, body) in &items {
        match sig(&item.name(), body, &mut cx) {
            Ok(p) => { let _ = writeln!(protos, "{};", p); }
            Err(e) => { failed += 1; eprintln!("flint-mir: {}: not yet: {}", item.name(), e); }
        }
    }
    let t_sigs = t0.elapsed();
    for (item, body) in &items {
        match emit_fn(&item.name(), body, &mut cx) {
            Ok(c) => bodies.push(c),
            Err(e) => { failed += 1; eprintln!("flint-mir: {}: not yet: {}", item.name(), e); }
        }
    }
    let mut head = String::from("#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n#include <stdlib.h>\n");
    head.push_str(&cx.decls);
    for p in cx.externs.values() {
        let _ = writeln!(head, "{};", p);
    }
    head.push_str(&protos);
    // the program's entry: the function rustc calls main
    let main_name = rustc_public::entry_fn().map(|f| cname(&f.name())).unwrap_or_else(|| "main".into());
    let entry = format!("int main(void) {{ f_{}(); return 0; }}\n", main_name);
    let entry = entry.as_str();
    if chunks > 0 {
        // one header, the functions spread over `chunks` C files (compiled in parallel), the entry in its own
        let d = dir.unwrap_or_else(|| ".".into());
        let _ = std::fs::create_dir_all(&d);
        let _ = std::fs::write(format!("{}/fl.h", d), &head);
        // a very large function gets a file of its own, compiled at -O0 by the build (optimizers are superlinear
        // in function size: the 5,000-call main alone took 14.5 s at -O1); the rest share `chunks` files
        let (big, small): (Vec<&String>, Vec<&String>) = bodies.iter().partition(|b| b.len() > 64 * 1024);
        for (k, b) in big.iter().enumerate() {
            let _ = std::fs::write(format!("{}/big{:04}.c", d, k), format!("#include \"fl.h\"\n{}", b));
        }
        let per = small.len().div_ceil(chunks).max(1);
        for (k, part) in small.chunks(per).enumerate() {
            let text: String = part.iter().map(|s| s.as_str()).collect();
            let _ = std::fs::write(format!("{}/c{:04}.c", d, k), format!("#include \"fl.h\"\n{}", text));
        }
        let _ = std::fs::write(format!("{}/entry.c", d), format!("#include \"fl.h\"\n{}", entry));
    } else {
        let all = format!("{}{}{}", head, bodies.concat(), entry);
        match out {
            Some(p) => { let _ = std::fs::write(p, all); }
            None => print!("{}", all),
        }
    }
    eprintln!("flint-mir: {} functions, {} not yet | bodies {:?}, sigs {:?}, emit+write {:?}", items.len(), failed, t_bodies, t_sigs - t_bodies, t0.elapsed() - t_sigs);
    ControlFlow::Break(())
}

fn cname(n: &str) -> String {
    n.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

// the C type of a MIR type: integers, bool, unit, tuples, references and raw pointers, and structs
fn cty(t: Ty, cx: &mut Cx) -> Result<String, String> {
    Ok(match t.kind() {
        TyKind::RigidTy(RigidTy::Bool) => "bool".into(),
        TyKind::RigidTy(RigidTy::Char) => "uint32_t".into(),
        TyKind::RigidTy(RigidTy::Int(i)) => match i { IntTy::I8 => "int8_t", IntTy::I16 => "int16_t", IntTy::I32 => "int32_t", IntTy::I64 | IntTy::Isize => "int64_t", IntTy::I128 => "__int128" }.into(),
        TyKind::RigidTy(RigidTy::Uint(u)) => match u { UintTy::U8 => "uint8_t", UintTy::U16 => "uint16_t", UintTy::U32 => "uint32_t", UintTy::U64 | UintTy::Usize => "uint64_t", UintTy::U128 => "unsigned __int128" }.into(),
        TyKind::RigidTy(RigidTy::Never) => "void".into(),
        TyKind::RigidTy(RigidTy::Tuple(ts)) if ts.is_empty() => "uint8_t".into(), // () as a byte nobody reads
        TyKind::RigidTy(RigidTy::Tuple(ts)) => {
            let fs: Vec<String> = ts.iter().map(|t| cty(*t, cx)).collect::<Result<_, _>>()?;
            let name = format!("T_{}", cname(&fs.join("_")));
            if cx.defined.insert(name.clone()) {
                let body: String = fs.iter().enumerate().map(|(k, f)| format!("{} f{}; ", f, k)).collect();
                let _ = writeln!(cx.decls, "typedef struct {{ {}}} {};", body, name);
            }
            name
        }
        TyKind::RigidTy(RigidTy::Ref(_, inner, _)) | TyKind::RigidTy(RigidTy::RawPtr(inner, _)) => {
            match inner.kind() {
                TyKind::RigidTy(RigidTy::Slice(_) | RigidTy::Str | RigidTy::Dynamic(..)) => return Err(format!("fat pointer {:?}", inner)),
                _ => format!("{}*", cty(inner, cx)?),
            }
        }
        TyKind::RigidTy(RigidTy::Adt(def, args)) if def.kind() == rustc_public::ty::AdtKind::Struct => {
            let name = format!("A_{}", cname(&def.name()));
            if args.0.iter().any(|a| matches!(a, rustc_public::ty::GenericArgKind::Type(_))) {
                return Err(format!("generic struct {}", def.name()));
            }
            if !cx.defined.contains(&name) {
                let v = &def.variants()[0];
                let fs: Vec<String> = v.fields().iter().map(|f| cty(f.ty_with_args(&args), cx)).collect::<Result<_, _>>()?;
                cx.defined.insert(name.clone());
                let body: String = fs.iter().enumerate().map(|(k, f)| format!("{} f{}; ", f, k)).collect();
                let _ = writeln!(cx.decls, "typedef struct {{ {}}} {};", if body.is_empty() { "uint8_t f_; ".into() } else { body }, name);
            }
            name
        }
        k => return Err(format!("type {:?}", k)),
    })
}

fn place(p: &Place) -> Result<String, String> {
    let mut s = format!("_{}", p.local);
    for e in &p.projection {
        match e {
            ProjectionElem::Field(i, _) => s = format!("{}.f{}", s, i),
            ProjectionElem::Deref => s = format!("(*{})", s),
            e => return Err(format!("projection {:?}", e)),
        }
    }
    Ok(s)
}

fn constant(c: &ConstOperand, cx: &mut Cx) -> Result<String, String> {
    let t = c.ty();
    if let TyKind::RigidTy(RigidTy::Tuple(ts)) = t.kind() {
        if ts.is_empty() {
            return Ok("((uint8_t)0)".into());
        }
    }
    let ct = cty(t, cx)?;
    // a scalar constant: its bytes, little-endian
    let bytes = (|| {
        let alloc = match c.const_.kind() { rustc_public::ty::ConstantKind::Allocated(a) => Some(a.clone()), _ => None }?;
        let mut v: u128 = 0;
        for (k, b) in alloc.bytes.iter().enumerate() {
            v |= (b.unwrap_or(0) as u128) << (8 * k);
        }
        Some(v)
    })().ok_or_else(|| format!("constant {:?}", c))?;
    Ok(format!("(({}){}ULL)", ct, bytes as u64))
}

fn operand(o: &Operand, cx: &mut Cx) -> Result<String, String> {
    match o {
        Operand::Copy(p) | Operand::Move(p) => place(p),
        Operand::Constant(c) => constant(c, cx),
        o => Err(format!("operand {:?}", o)),
    }
}

fn binop(op: &BinOp) -> Result<&'static str, String> {
    Ok(match op {
        BinOp::Add | BinOp::AddUnchecked => "+",
        BinOp::Sub | BinOp::SubUnchecked => "-",
        BinOp::Mul | BinOp::MulUnchecked => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::BitXor => "^",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::Shl | BinOp::ShlUnchecked => "<<",
        BinOp::Shr | BinOp::ShrUnchecked => ">>",
        BinOp::Eq => "==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Ne => "!=",
        BinOp::Ge => ">=",
        BinOp::Gt => ">",
        op => return Err(format!("binop {:?}", op)),
    })
}

fn sig(name: &str, body: &Body, cx: &mut Cx) -> Result<String, String> {
    let locals = body.locals();
    let ret = cty(locals[0].ty, cx)?;
    let nargs = body.arg_locals().len();
    let params: Vec<String> = (1..=nargs).map(|i| Ok(format!("{} _{}", cty(locals[i].ty, cx)?, i))).collect::<Result<_, String>>()?;
    Ok(format!("{} f_{}({})", if ret == "void" { "__attribute__((noreturn)) void".to_string() } else { ret }, cname(name), if params.is_empty() { "void".into() } else { params.join(", ") }))
}

// the callee of a call: a function of this crate by its flint name, or another crate's by rustc's symbol (declared
// once, with the C types of its signature)
fn callee(func: &Operand, args: &[Operand], dest_ty: Ty, cx: &mut Cx, body: &Body) -> Result<String, String> {
    let Operand::Constant(cst) = func else { return Err(format!("indirect call {:?}", func)) };
    let TyKind::RigidTy(RigidTy::FnDef(def, gargs)) = cst.ty().kind() else { return Err(format!("callee {:?}", cst.ty())) };
    if def.krate().is_local {
        return Ok(format!("f_{}", cname(&def.name())));
    }
    let inst = Instance::resolve(def, &gargs).map_err(|e| format!("resolve {}: {:?}", def.name(), e))?;
    if inst.has_body() && !gargs.0.is_empty() {
        return Err(format!("generic std fn {} (needs its MIR compiled here)", def.name()));
    }
    let sym = inst.mangled_name();
    if !cx.externs.contains_key(&sym) {
        let ret = cty(dest_ty, cx)?;
        let ps: Vec<String> = args.iter().map(|a| a.ty(body.locals()).map_err(|e| format!("{:?}", e)).and_then(|t| cty(t, cx))).collect::<Result<_, _>>()?;
        let p = format!("extern {}{} {}({})", if ret == "void" { "__attribute__((noreturn)) " } else { "" }, ret, sym, if ps.is_empty() { "void".into() } else { ps.join(", ") });
        cx.externs.insert(sym.clone(), p);
    }
    Ok(sym)
}

fn emit_fn(name: &str, body: &Body, cx: &mut Cx) -> Result<String, String> {
    let locals = body.locals();
    let nargs = body.arg_locals().len();
    let ret = cty(locals[0].ty, cx)?;
    let mut c = format!("{} {{\n", sig(name, body, cx)?);
    if ret != "void" {
        let _ = writeln!(c, "  {} _0;", ret);
    }
    for (i, l) in locals.iter().enumerate().skip(nargs + 1) {
        let t = cty(l.ty, cx)?;
        if t != "void" {
            let _ = writeln!(c, "  {} _{};", t, i);
        }
    }
    for (bi, bb) in body.blocks.iter().enumerate() {
        let _ = writeln!(c, " bb{}:;", bi);
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(p, rv) => {
                    let lhs = place(p)?;
                    let rhs = match rv {
                        Rvalue::Use(o, _) => operand(o, cx)?,
                        Rvalue::BinaryOp(op, a, b) => format!("({} {} {})", operand(a, cx)?, binop(op)?, operand(b, cx)?),
                        // checked arithmetic: (value, overflowed), which MIR's assert then reads
                        Rvalue::CheckedBinaryOp(op, a, b) => {
                            let (a, b) = (operand(a, cx)?, operand(b, cx)?);
                            let pt = cty(rv.ty(body.locals()).map_err(|e| format!("{:?}", e))?, cx)?;
                            let f = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "mul", o => return Err(format!("checked {:?}", o)) };
                            format!("({{ {} __r; __r.f1 = __builtin_{}_overflow({}, {}, &__r.f0); __r; }})", pt, f, a, b)
                        }
                        Rvalue::UnaryOp(UnOp::Not, o) => {
                            // `!` on a bool is logical, on an integer bitwise
                            let ot = o.ty(body.locals()).map_err(|e| format!("{:?}", e))?;
                            if matches!(ot.kind(), TyKind::RigidTy(RigidTy::Bool)) { format!("(!{})", operand(o, cx)?) } else { format!("(~{})", operand(o, cx)?) }
                        }
                        Rvalue::UnaryOp(UnOp::Neg, o) => format!("(-{})", operand(o, cx)?),
                        Rvalue::Cast(_, o, t) => format!("(({}){})", cty(*t, cx)?, operand(o, cx)?),
                        Rvalue::Ref(_, _, p) | Rvalue::AddressOf(_, p) => format!("(&{})", place(p)?),
                        Rvalue::Aggregate(kind, ops) => {
                            let t = rv.ty(body.locals()).map_err(|e| format!("{:?}", e))?;
                            let ct = cty(t, cx)?;
                            match kind {
                                AggregateKind::Tuple | AggregateKind::Adt(..) => {
                                    let fs: Vec<String> = ops.iter().enumerate().map(|(k, o)| Ok(format!(".f{} = {}", k, operand(o, cx)?))).collect::<Result<_, String>>()?;
                                    format!("(({}){{ {} }})", ct, fs.join(", "))
                                }
                                k => return Err(format!("aggregate {:?}", k)),
                            }
                        }
                        rv => return Err(format!("rvalue {:?}", rv)),
                    };
                    let _ = writeln!(c, "  {} = {};", lhs, rhs);
                }
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop | StatementKind::FakeRead(..) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_) | StatementKind::ConstEvalCounter => {}
                s => return Err(format!("statement {:?}", s)),
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Goto { target } => { let _ = writeln!(c, "  goto bb{};", target); }
            TerminatorKind::Return => { c.push_str(if ret == "void" { "  __builtin_unreachable();\n" } else { "  return _0;\n" }); }
            TerminatorKind::Unreachable => c.push_str("  __builtin_unreachable();\n"),
            TerminatorKind::Resume | TerminatorKind::Abort => c.push_str("  abort();\n"),
            // values with no drop glue so far: dropping them does nothing
            TerminatorKind::Drop { target, .. } => { let _ = writeln!(c, "  goto bb{};", target); }
            TerminatorKind::SwitchInt { discr, targets } => {
                let d = operand(discr, cx)?;
                c.push_str(&format!("  switch ((uint64_t){}) {{", d));
                for (v, t) in targets.branches() {
                    let _ = write!(c, " case {}: goto bb{};", v, t);
                }
                let _ = writeln!(c, " default: goto bb{}; }}", targets.otherwise());
            }
            TerminatorKind::Assert { cond, expected, target, .. } => {
                let k = operand(cond, cx)?;
                let _ = writeln!(c, "  if (({}) != {}) {{ fputs(\"thread 'main' panicked: assertion in arithmetic\\n\", stderr); exit(101); }} goto bb{};", k, *expected as u8, target);
            }
            TerminatorKind::Call { func, args, destination, target, .. } => {
                let dest_ty = destination.ty(body.locals()).map_err(|e| format!("{:?}", e))?;
                let f = callee(func, args, dest_ty, cx, body)?;
                let a: Vec<String> = args.iter().map(|o| operand(o, cx)).collect::<Result<_, _>>()?;
                let call = format!("{}({})", f, a.join(", "));
                if target.is_none() || cty(dest_ty, cx)? == "void" {
                    let _ = writeln!(c, "  {};", call);
                } else {
                    let _ = writeln!(c, "  {} = {};", place(destination)?, call);
                }
                match target { Some(t) => { let _ = writeln!(c, "  goto bb{};", t); } None => c.push_str("  __builtin_unreachable();\n") }
            }
            t => return Err(format!("terminator {:?}", t)),
        }
    }
    c.push_str("}\n");
    Ok(c)
}
