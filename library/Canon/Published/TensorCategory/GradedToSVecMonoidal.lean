import Canon.Published.TensorCategory.ForgetGradingMonoidal
import Canon.Published.TensorCategory.GradedToSVec

/-!
# Graded vector spaces as representations of the group with two elements: tensor products

The identification of the `ℤ/2`-graded complex vector spaces with the representations of the group
`ℤ/2` respects tensor products: the generator of the group acts on a tensor product of homogeneous
vectors by the product of the two signs.

## Main definition

* `Published.TensorCategory.gradedToSVecMonoidal`: the monoidal structure on the functor from the
  graded vector spaces, with the trivial associator, to the representations.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

open Functor.Monoidal Functor.LaxMonoidal in
/-- For the trivial 3-cocycle `ω = 1` the functor from the `ℤ/2`-graded complex vector spaces to the
category `SVec` of the representations of the group `ℤ/2` is monoidal: the isomorphisms of the
monoidal forgetful functor to vector spaces, which send the tensor of two basis vectors to their
pair, commute with the actions of `ℤ/2`.

See more: egno-tensor-categories p.308
See more: standard textbooks -/
@[instance_reducible]
def gradedToSVecMonoidal (h : ω = 1) : (gradedToSVec ω).Monoidal :=
  letI := forgetGradingMonoidal h
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (εIso (forgetGrading ℂ ω)) fun a => FGModuleCat.hom_ext <|
        LinearMap.ext fun (c : ℂ) => funext fun _ => by
          change c = (VecG.zsign ℂ (a.toAdd * 0) : ℂ) * c
          rw [mul_zero, VecG.zsign_zero, Units.val_one, one_mul]
      μIso := fun X Y => Action.mkIso (μIso (forgetGrading ℂ ω) X Y) fun a => FGModuleCat.hom_ext <|
        TensorProduct.ext' fun (x : X.ι → ℂ) (y : Y.ι → ℂ) => funext fun p => by
          change tensorCoordinates ℂ X.ι Y.ι
              ((fun i => (VecG.zsign ℂ (a.toAdd * (X.deg i).toAdd) : ℂ) * x i) ⊗ₜ
                fun j => (VecG.zsign ℂ (a.toAdd * (Y.deg j).toAdd) : ℂ) * y j) p =
            (VecG.zsign ℂ (a.toAdd * ((X.deg p.1).toAdd + (Y.deg p.2).toAdd)) : ℂ) *
              tensorCoordinates ℂ X.ι Y.ι (x ⊗ₜ y) p
          rw [tensorCoordinates_tmul, tensorCoordinates_tmul, mul_add, VecG.zsign_add,
            Units.val_mul]
          ring
      μIso_hom_natural_left := fun f Z => Action.Hom.ext (μ_natural_left (forgetGrading ℂ ω) f Z)
      μIso_hom_natural_right := fun Z f => Action.Hom.ext (μ_natural_right (forgetGrading ℂ ω) Z f)
      associativity := fun X Y Z => Action.Hom.ext <| by
        change μ (forgetGrading ℂ ω) X Y ▷ (forgetGrading ℂ ω).obj Z ≫
            μ (forgetGrading ℂ ω) (X ⊗ Y) Z ≫ (forgetGrading ℂ ω).map (α_ X Y Z).hom =
          (α_ (degreeRep X) (degreeRep Y) (degreeRep Z)).hom.hom ≫
            (forgetGrading ℂ ω).obj X ◁ μ (forgetGrading ℂ ω) Y Z ≫ μ (forgetGrading ℂ ω) X (Y ⊗ Z)
        rw [Action.associator_hom_hom]
        exact associativity (forgetGrading ℂ ω) X Y Z
      left_unitality := fun X => Action.Hom.ext <| by
        change (λ_ (degreeRep X)).hom.hom =
          ε (forgetGrading ℂ ω) ▷ (forgetGrading ℂ ω).obj X ≫
            μ (forgetGrading ℂ ω) (𝟙_ (VecG ℂ ω)) X ≫ (forgetGrading ℂ ω).map (λ_ X).hom
        rw [Action.leftUnitor_hom_hom]
        exact left_unitality (forgetGrading ℂ ω) X
      right_unitality := fun X => Action.Hom.ext <| by
        change (ρ_ (degreeRep X)).hom.hom =
          (forgetGrading ℂ ω).obj X ◁ ε (forgetGrading ℂ ω) ≫
            μ (forgetGrading ℂ ω) X (𝟙_ (VecG ℂ ω)) ≫ (forgetGrading ℂ ω).map (ρ_ X).hom
        rw [Action.rightUnitor_hom_hom]
        exact right_unitality (forgetGrading ℂ ω) X }

end Published.TensorCategory

end
