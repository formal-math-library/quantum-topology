/-
The grading shift of a p-DG module in the derived category.
-/
import Canon.Published3.PDG.GradingShift

/-!
# Shifted p-DG modules in the derived category

The image of a shifted p-DG module `M{t}` in the derived category is the shift by `t` of the image
of `M`.

## Main definitions

* `Published3.PDG.derivedShiftIso M t`: the isomorphism between the two.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ}

attribute [local instance] derivedGradingShift

/-- The isomorphism between the shift by `t` of the image of a p-DG module `M` in the derived
category and the image of the p-DG module `M{t}` with shifted grading: it comes from the grading
shift on p-DG modules inducing the one on the localisation.

See more: standard textbooks -/
def derivedShiftIso (M : _root_.PDG.Mod A) (t : ℤ) :
    (shiftFunctor (_root_.PDG.DerivedCategory A) t).obj (_root_.PDG.toDerived M) ≅
      _root_.PDG.toDerived (M.shift t) :=
  _root_.PDG.derivedShiftIso M t

end Published3.PDG

end
