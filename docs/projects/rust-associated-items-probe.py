"""Probe the #6113 Rust phase and public syntax boundaries for associated types."""

import os
from pathlib import Path
import subprocess
import tempfile


RUSTC = ["rustc", "+1.85.0"]
PHASES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]
CASES = [
    ("mixed trait and impl", "trait T { fn f(); type A; fn g() {} } struct S; "
        "impl T for S { fn f() {} type A = u8; fn g() {} }", "111", None),
    ("generic supported heads", "trait T<X> { type A; } struct S<X>(X); "
        "impl<X> T<X> for S<X> { type A = X; }", "111", None),
    ("trait default", "trait T { type A = u8; }", "110", "error[E0658]"),
    ("inherent type", "struct S; impl S { type A = u8; }", "110", "error[E0658]"),
    ("impl missing definition", "trait T { type A; } struct S; impl T for S { type A; }",
        "100", "associated type in `impl` without body"),
    ("visibility", "trait T { pub type A; }", "100", "error[E0449]"),
    ("missing terminator", "trait T { type A }", "000", None),
    ("missing rhs", "struct S; impl T for S { type A = ; }", "000", None),
    ("stable bound outside scope", "trait T { type A: Copy; }", "111", None),
    ("stable GAT outside scope", "trait T { type A<X>; } struct S; impl T for S { type A<X> = X; }", "111", None),
]


def public_shapes(root, env):
    (root / "Cargo.toml").write_text('''[package]
name = "associated_probe"
version = "0.0.0"
edition = "2024"
[lib]
proc-macro = true
[dependencies]
syn = { version = "=2.0.98", features = ["full"] }
proc-macro2 = "=1.0.107"
''')
    (root / "src").mkdir()
    (root / "tests").mkdir()
    (root / "src/lib.rs").write_text(r'''
use proc_macro::{Delimiter, TokenStream, TokenTree};

#[proc_macro]
pub fn check(input: TokenStream) -> TokenStream {
    let xs: Vec<_> = input.clone().into_iter().collect();
    let [TokenTree::Group(g), TokenTree::Group(h)] = xs.as_slice() else { panic!() };
    for group in [g, h] {
        assert_eq!(group.delimiter(), Delimiter::Brace);
        assert_eq!(group.span_close().source_text().as_deref(), Some("}"));
    }
    let tr = g.stream();
    let im = h.stream();
    let body = |ts: TokenStream| ts.into_iter().find_map(|t| match t {
        TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => Some(g.stream()),
        _ => None,
    }).unwrap();
    assert!(body(tr.clone()).into_iter().any(|t| t.span().source_text().as_deref() == Some(";")));
    assert!(body(im.clone()).into_iter().any(|t| t.span().source_text().as_deref() == Some("=")));
    let tr: syn::ItemTrait = syn::parse(tr).unwrap();
    let im: syn::ItemImpl = syn::parse(im).unwrap();
    assert!(matches!(tr.items.as_slice(), [syn::TraitItem::Fn(_), syn::TraitItem::Type(t), syn::TraitItem::Fn(_)]
        if t.ident == "A" && t.default.is_none()));
    assert!(matches!(im.items.as_slice(), [syn::ImplItem::Fn(_), syn::ImplItem::Type(t), syn::ImplItem::Fn(_)]
        if t.ident == "A" && matches!(t.ty, syn::Type::Path(_))));
    let fallback: proc_macro2::TokenStream = "type A = u8;".parse().unwrap();
    assert!(syn::parse2::<syn::ImplItemType>(fallback).is_ok());
    assert!(syn::parse_str::<syn::TraitItemType>("type A").is_err());
    TokenStream::new()
}
''')
    (root / "tests/check.rs").write_text('''associated_probe::check!(
        {trait T { fn f(); type A; fn g() {} }}
        {impl T for S { fn f() {} type A = u8; fn g() {} }}
    );
''')
    result = subprocess.run(["cargo", "+1.85.0", "test", "--offline"], text=True, capture_output=True,
        env=env, cwd=root)
    assert result.returncode == 0, result.stdout + result.stderr
    print("live stable proc_macro and pinned syn/proc-macro2 assertions passed")


def main():
    env = dict(os.environ)
    env.pop("RUSTC_BOOTSTRAP", None)
    version = subprocess.check_output(RUSTC + ["-vV"], text=True, env=env)
    assert "commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688" in version, version
    print(version, end="")
    with tempfile.TemporaryDirectory(prefix="rust-associated-items-") as cwd:
        for name, source, expected, metadata_diagnostic in CASES:
            observed = ""
            for phase in PHASES:
                phase_env = env | ({"RUSTC_BOOTSTRAP": "1"} if phase.startswith("-Z") else {})
                result = subprocess.run(RUSTC + ["--edition=2024", "--crate-type=lib", "-Adead_code",
                    phase, "-o", "probe.rmeta", "-"], input=source, text=True, capture_output=True,
                    env=phase_env, cwd=cwd)
                accepted = result.returncode == 0
                observed += str(int(accepted))
                print(name, phase, "accepted" if accepted else result.stderr.splitlines()[0])
                if phase == "--emit=metadata" and metadata_diagnostic is not None:
                    assert metadata_diagnostic in result.stderr, result.stderr
            assert observed == expected, (name, expected, observed)
        public_shapes(Path(cwd), env)


if __name__ == "__main__":
    main()
