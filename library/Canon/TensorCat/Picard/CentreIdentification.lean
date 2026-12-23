/-
The automorphisms of the unit of the Brauer–Picard categorical group as invertible objects of the
centre.
-/
import Canon.TensorCat.BimoduleEndCentre
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Picard.BrauerPicard
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# `π₁` of the Brauer–Picard categorical group

An invertible object `z` of the centre of `C` gives the autoequivalence `m ↦ z ⊗ m` of the
bimodule category `C`, with the half-braiding as left lineator.

* `TensorCat.BrauerPicardPresentation.IsCentreIdentification S θ`: the isomorphism
  `θ : (Skeleton Z(C))ˣ ≃* Aut (𝟙_ P)` is the one given by these autoequivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- In a presentation `S` of the categorical group `BrPic(C)`, the isomorphism `θ` identifies the
classes of invertible objects of the centre `Z(C)` with the automorphisms of the unit object:
carried to `C` by an equivalence `F` of the unit object with the bimodule category `C`, the
automorphism `θ z` is the functor `m ↦ z ⊗ m`, whose left lineator is the half-braiding of `z`.

Convention: one equivalence `F` is asked for; two of them differ by an autoequivalence of `C`, and these commute up to isomorphism, so the condition is the same for each.

See more: egno-tensor-categories p.282 -/
def BrauerPicardPresentation.IsCentreIdentification {P : Type*} [Category P] [MonoidalCategory P]
    (S : BrauerPicardPresentation k C P)
    (θ : (Skeleton (DrinfeldCenter C.carrier))ˣ ≃* Aut (𝟙_ P)) : Prop :=
  ∃ F : (brauerPicardClass k C).toBimod (S.obj (𝟙_ P)) ⟶ FinBimodCat.regular C,
    F.toFunctor.IsEquivalence ∧
      ∀ (z : DrinfeldCenter C.carrier) (z' : (Skeleton (DrinfeldCenter C.carrier))ˣ),
        (z' : Skeleton (DrinfeldCenter C.carrier)) = toSkeleton z →
          Nonempty (S.map (θ z').hom ≫ F ≅
            F ≫ ((FurtherTheory.leftCentreModule (FinBimodCat.regular C)).functor.obj z).1)

end TensorCat

end
