# De Fato

A small Lean 4 formalization of one step in the discussion Cicero gives in *De Fato* (about sections 20–21), in paraphrase.

Chrysippus held that every proposition, including those about the future, is true or false, and took that bivalence to imply that everything happens by fate. Epicurus denied bivalence for future contingents, to leave room for freedom. Cicero mocked that price and still argued against fate. The question isolated here is whether bivalence is what turns a premise that present truth settles the outcome into fatalism.

**What is proved.** Present truth that settles a future proposition, together with bivalence for future propositions at the present, implies that no future proposition is contingent, and a two-branch model satisfies the settling premise while a future proposition remains contingent because bivalence fails there.

**What this does not show.** The Lean certificate checks that these proofs follow from the definitions in this repository; it does not show that those definitions capture Chrysippus, Epicurus, or Cicero, and it does not show that the premises are true.

## How to build

[Lean 4](https://lean-lang.org/) **4.34.0**, pinned in `lean-toolchain`. No Mathlib.

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
source "$HOME/.elan/env"
lake build
```

`lake build` succeeds with no `sorry`. It also runs `#print axioms` via `DeFato/PrintAxioms.lean`. The transcript is committed in `AXIOMS.md`.

## The two-branch model

`Moment` is `now` or `later`. Two branches are still open now. A future proposition says, of each branch, whether an event holds later. It is affirmed now only when it holds later on both branches, and it is settled when every later evaluation affirms it. The sea battle holds on the left branch only, so now it is open: neither it nor its negation is true now, and it is neither settled true nor settled false. A proposition that holds on both branches is settled. The sea battle is a label for that unsettled future event, not a quotation.

`epicurus_exit` is Epicurus' exit in this vocabulary: keep the settling premise, drop present bivalence, and a future proposition stays contingent. That shows this fatalist inference uses the bivalence premise. Cicero, on the paraphrase above, did not take that exit. `no_truth_fixes_if_free_and_bivalent` is only the other horn (contingency together with bivalence rejects the settling premise). It is not a formalization of his positive argument.

## Main theorems

| Theorem | What it says |
| --- | --- |
| `chrysippus` | From `TruthFixesOutcome` and `BivalentNow`, each future proposition is `Fated` (settled true or settled false). The proof is the case split on bivalence. |
| `chrysippus_no_contingent` | Those hypotheses rule out `Contingent`. What is fated is not contingent, and that direction does not need excluded middle. |
| `chrysippus_fatalism` | Those hypotheses yield `Fatalism`: every future proposition is fated. |
| `epicurus_exit` | In the two-branch frame the settling premise holds, the sea battle is open now and `Free`, and `BivalentNow` fails. |
| `freedom_without_bivalence` | The same freedom witness, stated with no bivalence hypothesis and no use of `Classical.em` or `Classical.choice`. |
| `truth_fixes_does_not_imply_fatalism` | Some frame validates the settling premise and is not fatalist. |
| `no_truth_fixes_if_free_and_bivalent` | A contingent proposition together with present bivalence rejects the settling premise. |
| `decided_hypotheses_satisfiable` | Some frame validates the settling premise, present bivalence, and fatalism, so `chrysippus` is not vacuous. |

`Free` is the same predicate as `Contingent`: neither settled true nor settled false at the present. The converse implication, from "not contingent" back to "fated one way or the other", is not proved. It would be a further excluded-middle step, and `chrysippus` does not need it: bivalence already supplies the disjunction.

## Axioms

Lean 4.34.0. Every theorem in the table, together with `TwoBranch.truth_fixes` and `TwoBranch.laterFact_fated_or_contingent`, prints as depending on no axioms. See `AXIOMS.md`.

## Layout

```
DeFato.lean                  library root
DeFato/Frame.lean            future propositions, settled, contingent, the two premises
DeFato/Chrysippus.lean       the fatalist inference, and a decided frame where it applies
DeFato/Epicurus.lean         the two-branch model and the freedom witness
DeFato/PrintAxioms.lean      #print axioms for the main theorems
```

## Pages

`docs/index.html` mirrors this page for GitHub Pages from the `/docs` folder.

## Related

The separate package [god-freedom-immortality](https://github.com/drewarrowood/god-freedom-immortality) shows that freedom read as contingency is incompatible with one classical modal package: universal accessibility together with Scott's premises. This repository does not import that package. It asks a different question, about present bivalence for future propositions.
