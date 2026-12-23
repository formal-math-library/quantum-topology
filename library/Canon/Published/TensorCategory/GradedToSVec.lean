import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Published.TensorCategory.ForgetGrading
import Canon.TensorCat.SVec

/-!
# Graded vector spaces as representations of the group with two elements

A complex vector space graded by `ℤ/2` is the same as a representation of the group `ℤ/2`: the
generator of the group acts by `1` on the even part and by `-1` on the odd part.

## Main definition

* `Published.TensorCategory.gradedToSVec`: the functor from the graded vector spaces to the
  representations.
-/

noncomputable section

open CategoryTheory TensorCat groupCohomology

namespace Published.TensorCategory

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- The action of the group `ℤ/2` on the space of a `ℤ/2`-graded space `X`: an element `a`
multiplies the coordinate of a basis vector of degree `d` by `(-1)^(a * d)`. -/
def degreeAction (X : VecG ℂ ω) :
    Multiplicative (ZMod 2) →* End ((forgetGrading ℂ ω).obj X) where
  toFun a := FGModuleCat.ofHom (LinearMap.pi fun i =>
    (VecG.zsign ℂ (a.toAdd * (X.deg i).toAdd) : ℂ) • LinearMap.proj i)
  map_one' := FGModuleCat.hom_ext <| LinearMap.ext fun (x : X.ι → ℂ) => funext fun i => by
    change (VecG.zsign ℂ (0 * _) : ℂ) * x i = x i
    rw [zero_mul, VecG.zsign_zero, Units.val_one, one_mul]
  map_mul' a b := FGModuleCat.hom_ext <| LinearMap.ext fun (x : X.ι → ℂ) => funext fun i => by
    change (VecG.zsign ℂ ((a.toAdd + b.toAdd) * (X.deg i).toAdd) : ℂ) * x i =
      (VecG.zsign ℂ (a.toAdd * (X.deg i).toAdd) : ℂ) *
        ((VecG.zsign ℂ (b.toAdd * (X.deg i).toAdd) : ℂ) * x i)
    rw [add_mul, VecG.zsign_add, Units.val_mul, mul_assoc]

/-- The representation of the group `ℤ/2` on the space of a `ℤ/2`-graded space `X`. -/
def degreeRep (X : VecG ℂ ω) : SVec.Rep :=
  ⟨(forgetGrading ℂ ω).obj X, degreeAction X⟩

/-- The functor from the `ℤ/2`-graded complex vector spaces, with associator `ω`, to the
representations of the group `ℤ/2`. A graded space goes to its underlying vector space, on which the
generator of the group acts by `1` on the even and by `-1` on the odd basis vectors; a morphism goes
to the linear map with the same matrix. The functor does not depend on `ω`. It identifies the
categories; `Published.TensorCategory.superVecToSVec` is the identification with tensor products and
braidings.

See more: lan-kong-wen-modular-extensions p.12
See more: standard textbooks -/
def gradedToSVec (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) : VecG ℂ ω ⥤ SVec.1 where
  obj X := degreeRep X
  map {X Y} f :=
    { hom := (forgetGrading ℂ ω).map f
      comm := fun a => FGModuleCat.hom_ext <| LinearMap.ext fun (x : X.ι → ℂ) => funext fun j => by
        change ∑ i, ((VecG.zsign ℂ (a.toAdd * (X.deg i).toAdd) : ℂ) * x i) * VecG.mat f i j =
          (VecG.zsign ℂ (a.toAdd * (Y.deg j).toAdd) : ℂ) * ∑ i, x i * VecG.mat f i j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : X.deg i = Y.deg j
        · rw [h, mul_assoc]
        · rw [VecG.mat_eq_zero f h, mul_zero, mul_zero, mul_zero] }
  map_id X := Action.Hom.ext ((forgetGrading ℂ ω).map_id X)
  map_comp f g := Action.Hom.ext ((forgetGrading ℂ ω).map_comp f g)

end Published.TensorCategory

end
