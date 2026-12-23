/-
Two grading shifts of p-DG modules make one.
-/
import Canon.Lemmas.PDG.Derived.ModCategory

/-!
# Two grading shifts make one

The shift `M{t}` of a graded module is the same module with its grading moved up by `t`, so the
shift by `s` followed by the shift by `t` is the shift by `t + s`.

## Main definitions

* `Published5.PDG.shiftFunctorCompIso A s t r h`: the shift of p-DG modules by `s` followed by the
  shift by `t` is the shift by `r`, when `t + s = r`.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- Two grading shifts make one: for `t + s = r` the natural isomorphism `(M{s}){t} ≅ M{r}` of
functors of the p-DG module `M` that is the identity of the underlying module.

See more: qi-hopfological-algebra p.14
See more: khovanov-qi-approach-categorification-some p.7 -/
def shiftFunctorCompIso (A : Alg k p δ) (s t r : ℤ) (h : t + s = r) :
    Mod.shiftFunctor A s ⋙ Mod.shiftFunctor A t ≅ Mod.shiftFunctor A r :=
  NatIso.ofComponents fun M => Mod.shiftShiftIso M s t r h

end Published5.PDG
