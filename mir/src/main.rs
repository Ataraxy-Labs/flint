//! flint-mir: rustc's front end, flint's back end. Runs rustc on a crate (exact semantics, real std), then turns
//! the MIR of the crate's functions into C, one C function per Rust function.
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
#[macro_use]
extern crate rustc_public;

use rustc_public::mir::{BinOp, Body, ConstOperand, Operand, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind, UnOp};
use rustc_public::ty::{IntTy, RigidTy, Ty, TyKind, UintTy};
use rustc_public::CrateDef;
use std::fmt::Write;
use std::ops::ControlFlow;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let r = run!(&args, || emit_crate());
    if let Err(e) = r {
        eprintln!("flint-mir: {:?}", e);
    }
}

fn emit_crate() -> ControlFlow<()> {
    let mut out = String::from("#include <stdint.h>\n#include <stdbool.h>\n#include <stdio.h>\n#include <stdlib.h>\n");
    let mut tuples = String::new();
    for item in rustc_public::all_local_items() {
        let Some(body) = item.body() else { continue };
        match emit_fn(&item.name(), &body, &mut tuples) {
            Ok(c) => out.push_str(&c),
            Err(e) => out.push_str(&format!("/* {}: not yet: {} */\n", item.name(), e)),
        }
    }
    print!("{}", out.replacen("#include <stdlib.h>\n", &format!("#include <stdlib.h>\n{}", tuples), 1));
    ControlFlow::Break(())
}

fn cname(n: &str) -> String {
    n.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect()
}

// the C type of a MIR type (the subset so far: integers, bool, unit, tuples of those)
fn cty(t: Ty, tuples: &mut String) -> Result<String, String> {
    Ok(match t.kind() {
        TyKind::RigidTy(RigidTy::Bool) => "bool".into(),
        TyKind::RigidTy(RigidTy::Int(i)) => match i { IntTy::I8 => "int8_t", IntTy::I16 => "int16_t", IntTy::I32 => "int32_t", IntTy::I64 | IntTy::Isize => "int64_t", IntTy::I128 => "__int128" }.into(),
        TyKind::RigidTy(RigidTy::Uint(u)) => match u { UintTy::U8 => "uint8_t", UintTy::U16 => "uint16_t", UintTy::U32 => "uint32_t", UintTy::U64 | UintTy::Usize => "uint64_t", UintTy::U128 => "unsigned __int128" }.into(),
        TyKind::RigidTy(RigidTy::Tuple(ts)) if ts.is_empty() => "uint8_t".into(), // () as a byte nobody reads
        TyKind::RigidTy(RigidTy::Tuple(ts)) => {
            let fs: Vec<String> = ts.iter().map(|t| cty(*t, tuples)).collect::<Result<_, _>>()?;
            let name = format!("T_{}", cname(&fs.join("_")));
            if !tuples.contains(&format!("}} {};", name)) {
                let body: String = fs.iter().enumerate().map(|(k, f)| format!("{} f{}; ", f, k)).collect();
                let _ = writeln!(tuples, "typedef struct {{ {}}} {};", body, name);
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

fn constant(c: &ConstOperand, tuples: &mut String) -> Result<String, String> {
    let t = c.ty();
    let ct = cty(t, tuples)?;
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

fn operand(o: &Operand, tuples: &mut String) -> Result<String, String> {
    match o {
        Operand::Copy(p) | Operand::Move(p) => place(p),
        Operand::Constant(c) => constant(c, tuples),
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

fn emit_fn(name: &str, body: &Body, tuples: &mut String) -> Result<String, String> {
    let locals = body.locals();
    let ret = cty(locals[0].ty, tuples)?;
    let nargs = body.arg_locals().len();
    let params: Vec<String> = (1..=nargs).map(|i| Ok(format!("{} _{}", cty(locals[i].ty, tuples)?, i))).collect::<Result<_, String>>()?;
    let mut c = format!("{} f_{}({}) {{\n  {} _0;\n", ret, cname(name), if params.is_empty() { "void".into() } else { params.join(", ") }, ret);
    for (i, l) in locals.iter().enumerate().skip(nargs + 1) {
        let _ = writeln!(c, "  {} _{};", cty(l.ty, tuples)?, i);
    }
    for (bi, bb) in body.blocks.iter().enumerate() {
        let _ = writeln!(c, " bb{}:;", bi);
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(p, rv) => {
                    let lhs = place(p)?;
                    let rhs = match rv {
                        Rvalue::Use(o, _) => operand(o, tuples)?,
                        Rvalue::BinaryOp(op, a, b) => format!("({} {} {})", operand(a, tuples)?, binop(op)?, operand(b, tuples)?),
                        // checked arithmetic: (value, overflowed), which MIR's assert then reads
                        Rvalue::CheckedBinaryOp(op, a, b) => {
                            let (a, b) = (operand(a, tuples)?, operand(b, tuples)?);
                            let pt = cty(rv.ty(body.locals()).map_err(|e| format!("{:?}", e))?, tuples)?;
                            let f = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "mul", o => return Err(format!("checked {:?}", o)) };
                            format!("({{ {} __r; __r.f1 = __builtin_{}_overflow({}, {}, &__r.f0); __r; }})", pt, f, a, b)
                        }
                        Rvalue::UnaryOp(UnOp::Not, o) => format!("(!{})", operand(o, tuples)?),
                        Rvalue::UnaryOp(UnOp::Neg, o) => format!("(-{})", operand(o, tuples)?),
                        Rvalue::Cast(_, o, t) => format!("(({}){})", cty(*t, tuples)?, operand(o, tuples)?),
                        rv => return Err(format!("rvalue {:?}", rv)),
                    };
                    let _ = writeln!(c, "  {} = {};", lhs, rhs);
                }
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => {}
                s => return Err(format!("statement {:?}", s)),
            }
        }
        match &bb.terminator.kind {
            TerminatorKind::Goto { target } => { let _ = writeln!(c, "  goto bb{};", target); }
            TerminatorKind::Return => { c.push_str("  return _0;\n"); }
            TerminatorKind::SwitchInt { discr, targets } => {
                let d = operand(discr, tuples)?;
                c.push_str(&format!("  switch ((uint64_t){}) {{", d));
                for (v, t) in targets.branches() {
                    let _ = write!(c, " case {}: goto bb{};", v, t);
                }
                let _ = writeln!(c, " default: goto bb{}; }}", targets.otherwise());
            }
            TerminatorKind::Assert { cond, expected, target, .. } => {
                let k = operand(cond, tuples)?;
                let _ = writeln!(c, "  if (({}) != {}) {{ fputs(\"panicked: arithmetic overflow\\n\", stderr); exit(101); }} goto bb{};", k, *expected as u8, target);
            }
            TerminatorKind::Call { func, args, destination, target, .. } => {
                let callee = match func {
                    Operand::Constant(cst) => match cst.ty().kind() {
                        TyKind::RigidTy(RigidTy::FnDef(def, _)) => format!("f_{}", cname(&def.name())),
                        k => return Err(format!("callee {:?}", k)),
                    },
                    o => return Err(format!("indirect call {:?}", o)),
                };
                let a: Vec<String> = args.iter().map(|o| operand(o, tuples)).collect::<Result<_, _>>()?;
                let _ = writeln!(c, "  {} = {}({});", place(destination)?, callee, a.join(", "));
                match target { Some(t) => { let _ = writeln!(c, "  goto bb{};", t); } None => c.push_str("  __builtin_unreachable();\n") }
            }
            t => return Err(format!("terminator {:?}", t)),
        }
    }
    c.push_str("}\n");
    Ok(c)
}
