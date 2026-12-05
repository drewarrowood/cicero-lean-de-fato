# Axiom dependencies

Toolchain: `leanprover/lean4:v4.34.0` (Lean 4.34.0, commit `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`).

Transcript of `DeFato/PrintAxioms.lean`, from:

```bash
lake env lean DeFato/PrintAxioms.lean
```

`lake build` runs the same prints, because the library root imports that file.

Every theorem below is classical-free. The compiler reports no axioms at all: not `Classical.choice`, not `propext`, and not `Quot.sound`. `BivalentNow` is a hypothesis of `chrysippus`, not an appeal to `Classical.em`.

```
'DeFato.fated_not_contingent' does not depend on any axioms
'DeFato.chrysippus' does not depend on any axioms
'DeFato.chrysippus_no_contingent' does not depend on any axioms
'DeFato.chrysippus_fatalism' does not depend on any axioms
'DeFato.no_truth_fixes_if_free_and_bivalent' does not depend on any axioms
'DeFato.decided_hypotheses_satisfiable' does not depend on any axioms
'DeFato.epicurus_exit' does not depend on any axioms
'DeFato.freedom_without_bivalence' does not depend on any axioms
'DeFato.truth_fixes_does_not_imply_fatalism' does not depend on any axioms
'DeFato.TwoBranch.truth_fixes' does not depend on any axioms
'DeFato.TwoBranch.laterFact_fated_or_contingent' does not depend on any axioms
```
