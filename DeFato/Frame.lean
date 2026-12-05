/-
# Branching-time vocabulary

Future-tensed propositions, a present truth-judgment, and what is already
settled. The predicates are not identified: a frame may prove that present
truth settles the outcome, or it may not.

No Mathlib. This file does not import `Classical`.
-/

namespace DeFato

/-- Claims about what happens on the continuations still open at the present.

`negate` is sentential negation of such a claim.
`trueNow` is a truth-judgment made at the present.
`settledTrue` is truth on every open continuation (fated to hold). -/
structure Frame where
  Future : Type
  negate : Future → Future
  trueNow : Future → Prop
  settledTrue : Future → Prop

/-- The negation is settled true: the claim is fated not to hold. -/
def Frame.settledFalse (Φ : Frame) (φ : Φ.Future) : Prop :=
  Φ.settledTrue (Φ.negate φ)

/-- Settled at the present, one way or the other. -/
def Frame.Fated (Φ : Frame) (φ : Φ.Future) : Prop :=
  Φ.settledTrue φ ∨ Φ.settledFalse φ

/-- Neither settled true nor settled false.

This is freedom read as contingency: still open at the present. It is not a
practical-freedom postulate, and it is not a claim about agents. -/
def Frame.Contingent (Φ : Frame) (φ : Φ.Future) : Prop :=
  ¬ Φ.settledTrue φ ∧ ¬ Φ.settledFalse φ

/-- Same predicate as `Contingent`. The name marks the reading under test. -/
abbrev Frame.Free (Φ : Frame) (φ : Φ.Future) : Prop :=
  Φ.Contingent φ

/-- Present truth settles the outcome.

Kept as a premise, not as a definition. Chrysippus' inference uses it as a
bridge from "true now" to "fated". -/
def Frame.TruthFixesOutcome (Φ : Frame) : Prop :=
  ∀ φ, Φ.trueNow φ → Φ.settledTrue φ

/-- Bivalence at the present for future propositions.

Every future proposition is true now, or its negation is. This is the
excluded-middle shape the fatalist step consumes. It is a hypothesis, not
`Classical.em`. -/
def Frame.BivalentNow (Φ : Frame) : Prop :=
  ∀ φ, Φ.trueNow φ ∨ Φ.trueNow (Φ.negate φ)

/-- Every future proposition is fated. -/
def Frame.Fatalism (Φ : Frame) : Prop :=
  ∀ φ, Φ.Fated φ

end DeFato
