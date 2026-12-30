# HOL4 backend

Run these commands from the top of a SpecTec checkout.

```sh
cd spectec
opam exec -- make exe
output=$(mktemp -d)
cp src/backend-hol4/specTecPreludeScript.sml "$output/"
./spectec ../specification/wasm-2.0/*.spectec \
  --hol4 --hol4-bindings src/backend-hol4/wasm-2.0.bindings.sml \
  -o "$output/WasmScript.sml"
```

Build `WasmTheory` in a HOL4 project containing both scripts. The output
filename supplies the theory name. The default is `SpecTec` when writing
to standard output. The generated theory imports `specTecPrelude`, which
provides rational conversion, list operations, and monotonicity lemmas.

The optional bindings file contains HOL4 fragments delimited by marker
comments. Use `(* after type T *)` to insert definitions after the generated
HOL type for SpecTec type `T`. Use `(* bind def f *)` to supply the HOL
constant for SpecTec function `$f` when it requires an external definition.
Write each marker on its own line. The generated script checks the constant
against the translated function signature. Missing and unused bindings
produce errors. Generated names follow the SpecTec names wherever HOL4
allows them. For example, constructors with the same name in different
types are qualified by their type.

The Wasm 2.0 bindings use HOL4 integer, bit, and IEEE float libraries.
Computational floating-point operations retain both signs and all
payloads permitted by the spec's NaN rules. The membership lemmas let
proofs reason about those sets without enumerating the lists.

The prototype emits semantic definitions and inductive rules, including
well-formedness relations. It omits grammars and auxiliary well-formedness
lemma obligations. HOL functions are total, so the bindings are intended
for inputs satisfying the SpecTec types' well-formedness conditions.
Unsupported constructs and functions requiring additional bindings produce
translation errors.

`make test-hol4` in `spectec/` generates
`_build/default/src/backend-hol4/test/TranslationScript.sml` and checks it
against the expected output. To check bounded iteration in HOL4, build
`IterationChecksTheory` in a HOL4 project containing that generated script,
`test/IterationChecksScript.sml`, and `specTecPreludeScript.sml`.
