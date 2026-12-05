import DeFato.Frame

/-
# Chrysippus' step

If present truth settles a future proposition, and every future proposition
is now either true or false, then every future proposition is fated.

The proof is the case split on `BivalentNow`. That hypothesis is the only
bivalence used. The file does not import `Classical`.
-/

namespace DeFato

/-- A proposition that is settled one way or the other is not contingent.

Intuitionistically valid. The converse, `¬ Contingent → Fated`, is an
excluded-middle step on the two settledness predicates, and it is not proved. -/
theorem fated_not_contingent {Φ : Frame} {φ : Φ.Future}
    (h : Φ.Fated φ) : ¬ Φ.Contingent φ := by
  intro hC
  cases h with
  | inl hTrue => exact hC.1 hTrue
  | inr hFalse => exact hC.2 hFalse

/-- **Chrysippus.** Truth-fixes-outcome and present bivalence yield fate.

Dependence on bivalence is the case split `hBiv φ`: the left horn settles
`φ`, the right horn settles its negation. -/
theorem chrysippus (Φ : Frame) (hFix : Φ.TruthFixesOutcome) (hBiv : Φ.BivalentNow)
    (φ : Φ.Future) : Φ.Fated φ := by
  cases hBiv φ with
  | inl hTrue => exact Or.inl (hFix φ hTrue)
  | inr hFalse => exact Or.inr (hFix (Φ.negate φ) hFalse)

/-- The same hypotheses rule out contingency, because what is fated is not contingent. -/
theorem chrysippus_no_contingent (Φ : Frame) (hFix : Φ.TruthFixesOutcome)
    (hBiv : Φ.BivalentNow) (φ : Φ.Future) : ¬ Φ.Contingent φ :=
  fated_not_contingent (chrysippus Φ hFix hBiv φ)

/-- **Fatalism from bivalence.** No parameter is left open: every future
proposition is fated. -/
theorem chrysippus_fatalism (Φ : Frame) (hFix : Φ.TruthFixesOutcome)
    (hBiv : Φ.BivalentNow) : Φ.Fatalism :=
  fun φ => chrysippus Φ hFix hBiv φ

/-- The other horn of the same dilemma.

Contingency together with present bivalence rejects the bridge from present
truth to settledness. On the paraphrase this repository follows, Cicero
mocked the denial of bivalence and still argued against fate; this lemma is
only that contrapositive shape. It is not a formalization of his positive
argument. -/
theorem no_truth_fixes_if_free_and_bivalent (Φ : Frame) (φ : Φ.Future)
    (hFree : Φ.Contingent φ) (hBiv : Φ.BivalentNow) : ¬ Φ.TruthFixesOutcome := by
  intro hFix
  exact chrysippus_no_contingent Φ hFix hBiv φ hFree

/-! ## The hypotheses are satisfiable

A one-bit frame in which the future is already decided. Present truth and
settledness are the same judgment, bivalence holds by cases on `Bool`, and
`chrysippus_fatalism` applies. The fatalist implication is not vacuous. -/

namespace Decided

def frame : Frame where
  Future := Bool
  negate := Bool.not
  trueNow := fun b => b = true
  settledTrue := fun b => b = true

theorem truth_fixes : frame.TruthFixesOutcome :=
  fun _ h => h

theorem bivalent : frame.BivalentNow := by
  intro b
  cases b with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem fatalism : frame.Fatalism :=
  chrysippus_fatalism frame truth_fixes bivalent

theorem no_contingent (b : Bool) : ¬ frame.Contingent b :=
  chrysippus_no_contingent frame truth_fixes bivalent b

end Decided

/-- There is a frame in which the bridge and present bivalence both hold,
and in which fatalism holds. -/
theorem decided_hypotheses_satisfiable :
    ∃ Φ : Frame, Φ.TruthFixesOutcome ∧ Φ.BivalentNow ∧ Φ.Fatalism :=
  ⟨Decided.frame, Decided.truth_fixes, Decided.bivalent, Decided.fatalism⟩

end DeFato
