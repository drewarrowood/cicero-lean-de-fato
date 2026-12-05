import DeFato.Chrysippus

/-
# Epicurus' exit

A concrete branching-time model. Two continuations are open at the present.
A future proposition is a fact about the later moment on each continuation.

It is affirmed *now* only when both continuations make it true later (a
supervaluation across the open branches). That is enough to prove the bridge
premise: present truth settles the outcome. It is not enough for bivalence.
The sea-battle fact holds on one branch and fails on the other, so at the
present it is open, and it is contingent.

The sea battle is a label for that unsettled future event, the traditional
example in this dispute. It is not a quotation.

This file does not import `Classical`.
-/

namespace DeFato.TwoBranch

inductive Moment
  | now
  | later
  deriving DecidableEq, Repr

/-- A continuation still open at the present. The branch is what happens later. -/
inductive Branch
  | left
  | right
  deriving DecidableEq, Repr

/-- A future-tensed proposition: whether the event occurs later, on each branch. -/
abbrev LaterFact := Branch → Bool

def negate (φ : LaterFact) : LaterFact :=
  fun b => !φ b

inductive Truth3
  | affirmed
  | denied
  | open
  deriving DecidableEq, Repr

def bothTrue (φ : LaterFact) : Bool :=
  φ .left && φ .right

def bothFalse (φ : LaterFact) : Bool :=
  !φ .left && !φ .right

/-- Supervaluation of a future proposition across the two open branches. -/
def truthValue (φ : LaterFact) : Truth3 :=
  if bothTrue φ then .affirmed else if bothFalse φ then .denied else .open

/-- Evaluation at a moment.

At `later`, the branch decides the fact.
At `now`, the branch has not been taken, so the value is the supervaluation
and does not depend on which branch argument is supplied. -/
def eval (φ : LaterFact) : Moment → Branch → Truth3
  | .later, b => if φ b then .affirmed else .denied
  | .now, _ => truthValue φ

theorem eval_now (φ : LaterFact) (b : Branch) :
    eval φ .now b = truthValue φ :=
  rfl

theorem eval_now_ignores_branch (φ : LaterFact) (b₁ b₂ : Branch) :
    eval φ .now b₁ = eval φ .now b₂ :=
  rfl

def trueNow (φ : LaterFact) : Prop :=
  eval φ .now .left = .affirmed

/-- Settled true: every continuation affirms the fact at the later moment. -/
def settledTrue (φ : LaterFact) : Prop :=
  ∀ b, eval φ .later b = .affirmed

def frame : Frame where
  Future := LaterFact
  negate := negate
  trueNow := trueNow
  settledTrue := settledTrue

/-- Holds later on the left branch only. -/
def seaBattle : LaterFact
  | .left => true
  | .right => false

/-- Holds later on both branches. -/
def sureThing : LaterFact :=
  fun _ => true

def OpenNow (φ : LaterFact) : Prop :=
  truthValue φ = .open

theorem trueNow_iff_affirmed (φ : LaterFact) :
    trueNow φ ↔ truthValue φ = .affirmed := by
  unfold trueNow
  rw [eval_now]

theorem truthValue_affirmed_of_both {φ : LaterFact}
    (hL : φ .left = true) (hR : φ .right = true) :
    truthValue φ = .affirmed := by
  unfold truthValue bothTrue
  rw [hL, hR]
  rfl

theorem truthValue_denied_of_both {φ : LaterFact}
    (hL : φ .left = false) (hR : φ .right = false) :
    truthValue φ = .denied := by
  unfold truthValue bothTrue bothFalse
  rw [hL, hR]
  rfl

theorem truthValue_open_of_split {φ : LaterFact}
    (hL : φ .left = true) (hR : φ .right = false) :
    truthValue φ = .open := by
  unfold truthValue bothTrue bothFalse
  rw [hL, hR]
  rfl

theorem truthValue_open_of_split' {φ : LaterFact}
    (hL : φ .left = false) (hR : φ .right = true) :
    truthValue φ = .open := by
  unfold truthValue bothTrue bothFalse
  rw [hL, hR]
  rfl

theorem not_trueNow_of_open {φ : LaterFact} (h : OpenNow φ) : ¬ trueNow φ := by
  intro hT
  have hA : truthValue φ = .affirmed := (trueNow_iff_affirmed φ).mp hT
  rw [h] at hA
  nomatch hA

theorem negate_left_of_false {φ : LaterFact} (h : φ .left = false) :
    negate φ .left = true := by
  unfold negate
  rw [h]
  rfl

theorem negate_right_of_false {φ : LaterFact} (h : φ .right = false) :
    negate φ .right = true := by
  unfold negate
  rw [h]
  rfl

theorem negate_left_of_true {φ : LaterFact} (h : φ .left = true) :
    negate φ .left = false := by
  unfold negate
  rw [h]
  rfl

theorem negate_right_of_true {φ : LaterFact} (h : φ .right = true) :
    negate φ .right = false := by
  unfold negate
  rw [h]
  rfl

theorem open_of_open_negate {φ : LaterFact} (h : OpenNow φ) :
    OpenNow (negate φ) := by
  unfold OpenNow at h
  match hL : φ .left, hR : φ .right with
  | true, true =>
      have hA : truthValue φ = .affirmed := truthValue_affirmed_of_both hL hR
      rw [hA] at h
      nomatch h
  | false, false =>
      have hD : truthValue φ = .denied := truthValue_denied_of_both hL hR
      rw [hD] at h
      nomatch h
  | true, false =>
      exact truthValue_open_of_split'
        (negate_left_of_true hL) (negate_right_of_false hR)
  | false, true =>
      exact truthValue_open_of_split
        (negate_left_of_false hL) (negate_right_of_true hR)

theorem open_neither {φ : LaterFact} (h : OpenNow φ) :
    ¬ trueNow φ ∧ ¬ trueNow (negate φ) :=
  ⟨not_trueNow_of_open h, not_trueNow_of_open (open_of_open_negate h)⟩

theorem settled_of_both {φ : LaterFact}
    (hL : φ .left = true) (hR : φ .right = true) : settledTrue φ := by
  intro b
  cases b with
  | left =>
      show eval φ .later .left = .affirmed
      rw [show eval φ .later .left = if φ .left then .affirmed else .denied from rfl, hL]
      rfl
  | right =>
      show eval φ .later .right = .affirmed
      rw [show eval φ .later .right = if φ .right then .affirmed else .denied from rfl, hR]
      rfl

theorem branch_true_of_settled {φ : LaterFact} (h : settledTrue φ) :
    φ .left = true ∧ φ .right = true := by
  have hL : eval φ .later .left = .affirmed := h .left
  have hR : eval φ .later .right = .affirmed := h .right
  constructor
  · match hφ : φ .left with
    | true => rfl
    | false =>
        rw [show eval φ .later .left = if φ .left then .affirmed else .denied from rfl, hφ] at hL
        nomatch hL
  · match hφ : φ .right with
    | true => rfl
    | false =>
        rw [show eval φ .later .right = if φ .right then .affirmed else .denied from rfl, hφ] at hR
        nomatch hR

/-- **Truth fixes the outcome** in this model.

Present affirmation is the supervaluation, so it holds only when both later
branches affirm the fact, which is settledness. -/
theorem truth_fixes (φ : LaterFact) (h : trueNow φ) : settledTrue φ := by
  have hA : truthValue φ = .affirmed := (trueNow_iff_affirmed φ).mp h
  match hL : φ .left, hR : φ .right with
  | true, true => exact settled_of_both hL hR
  | false, false =>
      rw [truthValue_denied_of_both hL hR] at hA
      nomatch hA
  | true, false =>
      rw [truthValue_open_of_split hL hR] at hA
      nomatch hA
  | false, true =>
      rw [truthValue_open_of_split' hL hR] at hA
      nomatch hA

theorem frame_truth_fixes : frame.TruthFixesOutcome :=
  fun φ h => truth_fixes φ h

theorem seaBattle_open : OpenNow seaBattle := by
  unfold OpenNow
  exact truthValue_open_of_split rfl rfl

theorem seaBattle_negate_open : OpenNow (negate seaBattle) :=
  open_of_open_negate seaBattle_open

theorem not_bivalent : ¬ frame.BivalentNow := by
  intro hBiv
  have hNeither := open_neither seaBattle_open
  cases hBiv seaBattle with
  | inl hT => exact hNeither.1 hT
  | inr hF => exact hNeither.2 hF

theorem seaBattle_not_settled : ¬ settledTrue seaBattle := by
  intro h
  have hR : seaBattle .right = true := (branch_true_of_settled h).2
  rw [show seaBattle .right = false from rfl] at hR
  nomatch hR

theorem seaBattle_not_settledFalse : ¬ settledTrue (negate seaBattle) := by
  intro h
  have hBoth := branch_true_of_settled h
  have hL : negate seaBattle .left = false := negate_left_of_true rfl
  rw [hL] at hBoth
  nomatch hBoth.1

theorem seaBattle_contingent : frame.Contingent seaBattle :=
  ⟨seaBattle_not_settled, seaBattle_not_settledFalse⟩

theorem seaBattle_free : frame.Free seaBattle :=
  seaBattle_contingent

theorem sureThing_settled : settledTrue sureThing :=
  settled_of_both rfl rfl

theorem sureThing_fated : frame.Fated sureThing :=
  Or.inl sureThing_settled

theorem sureThing_trueNow : trueNow sureThing :=
  (trueNow_iff_affirmed sureThing).mpr (truthValue_affirmed_of_both rfl rfl)

/-- In this concrete model every later fact is either fated or contingent,
by cases on the two branches, not by `Classical.em`. -/
theorem laterFact_fated_or_contingent (φ : LaterFact) :
    frame.Fated φ ∨ frame.Contingent φ := by
  match hL : φ .left, hR : φ .right with
  | true, true =>
      exact Or.inl (Or.inl (settled_of_both hL hR))
  | false, false =>
      exact Or.inl (Or.inr (settled_of_both (negate_left_of_false hL) (negate_right_of_false hR)))
  | true, false =>
      refine Or.inr ⟨?_, ?_⟩
      · intro h
        have hR' : φ .right = true := (branch_true_of_settled h).2
        rw [hR] at hR'
        nomatch hR'
      · intro h
        have hL' : negate φ .left = true := (branch_true_of_settled h).1
        rw [negate_left_of_true hL] at hL'
        nomatch hL'
  | false, true =>
      refine Or.inr ⟨?_, ?_⟩
      · intro h
        have hL' : φ .left = true := (branch_true_of_settled h).1
        rw [hL] at hL'
        nomatch hL'
      · intro h
        have hR' : negate φ .right = true := (branch_true_of_settled h).2
        rw [negate_right_of_true hR] at hR'
        nomatch hR'

end DeFato.TwoBranch

namespace DeFato

/-- **Epicurus' exit / the case that isolates bivalence.**

The two-branch frame proves the bridge premise, the sea battle is open now
and contingent, and present bivalence fails. The fatalist conclusion of
`chrysippus` therefore uses the bivalence premise: the bridge alone does not
yield it.

Cicero, on the paraphrase in the README, mocked this price (denying
bivalence) and still argued against fate. The witness below is Epicurus'
exit. It shows that this fatalist inference needs bivalence. It does not
formalize a positive argument of Cicero's. The other horn is
`no_truth_fixes_if_free_and_bivalent`. -/
theorem epicurus_exit :
    TwoBranch.frame.TruthFixesOutcome ∧
    TwoBranch.OpenNow TwoBranch.seaBattle ∧
    TwoBranch.frame.Free TwoBranch.seaBattle ∧
    ¬ TwoBranch.frame.BivalentNow :=
  ⟨TwoBranch.frame_truth_fixes, TwoBranch.seaBattle_open,
    TwoBranch.seaBattle_free, TwoBranch.not_bivalent⟩

/-- **Constructive freedom result.**

A future proposition is contingent, the bridge premise holds, and bivalence
at the present fails. The statement does not assume `Classical.em` or
`Classical.choice`, and the proof does not use them. -/
theorem freedom_without_bivalence :
    TwoBranch.frame.Free TwoBranch.seaBattle ∧
    TwoBranch.frame.TruthFixesOutcome ∧
    ¬ TwoBranch.frame.BivalentNow :=
  ⟨epicurus_exit.2.2.1, epicurus_exit.1, epicurus_exit.2.2.2⟩

/-- The bridge premise does not imply fatalism. The two-branch frame is a witness. -/
theorem truth_fixes_does_not_imply_fatalism :
    ∃ Φ : Frame, Φ.TruthFixesOutcome ∧ ¬ Φ.Fatalism := by
  refine ⟨TwoBranch.frame, TwoBranch.frame_truth_fixes, ?_⟩
  intro hFate
  exact fated_not_contingent (hFate TwoBranch.seaBattle) TwoBranch.seaBattle_contingent

end DeFato
