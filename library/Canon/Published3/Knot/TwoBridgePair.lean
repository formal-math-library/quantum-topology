/-
Pairs of meridians with the presentation of a two-bridge knot group.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Pairs of meridians of a two-bridge knot

The two bridges of a two-bridge knot give two meridians `a` and `b` which generate the group of the
knot. All relations between them follow from one relation `w a = b w`, where the word `w` depends on
the knot.

## Main definition

* `Published3.IsTwoBridgePair w a b`: a group has the presentation `⟨a, b | w a = b w⟩`.
-/

namespace Published3

/-- Two elements `a` and `b` of a group are a **pair of two-bridge meridians** with the word `w`
when the group has the presentation `⟨a, b | w a = b w⟩`: they generate the group, and the relations
between them are the consequences of `w a = b w`. The letters `of 0` and `of 1` of the word stand
for `a` and `b`.

See more: friedl-vidussi-survey-twisted-alexander p.24
See more: le-tran-aj-conjecture p.33
Convention: the word is arbitrary; the group is that of the two-bridge knot `b(p, m)` when `w` is the word of this knot, `Published3.twoBridgeWord p m`. -/
def IsTwoBridgePair {G : Type*} [Group G] (w : FreeGroup (Fin 2)) (a b : G) : Prop :=
  Function.Surjective (FreeGroup.lift ![a, b]) ∧
    (FreeGroup.lift ![a, b]).ker = Subgroup.normalClosure {w * .of 0 * (.of 1 * w)⁻¹}

end Published3
