import Canon.PrTensor.Presentation.Proofs.Duals.Dual

/-!
# Labelled inverses of zigzags

In a presented BrTens let `R` be a sub-4-category with the braiding reverses and the algebras on
its objects. The zigzags of a labelled evaluation and coevaluation of an object of `R` and its
reverse fix points and copoints, so their inverses label identities restricted along braided
functors, which are 1-morphisms of `R`.

* `BraidedDualizability.BrTensModel.Duals.exists_inverse_zigzags`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

attribute [local instance] brBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {R : SubBrTens k}

/-- The inverse of an automorphism fixing the point and the copoint of an object is the label of
a 1-morphism of every sub-4-category with the algebras on that object. -/
theorem exists_arrLabel_eq_inv (hR : DualLabels.HasBopCells R) (X : R.Obj)
    (f : obj P X.1 ⟶ obj P X.1) [IsIso f] (hp : pointHom P X.1 ≫ f = pointHom P X.1)
    (hq : f ≫ copointHom P X.1 = copointHom P X.1) :
    ∃ D : R.One X X,
      Objects.arrLabel P (X := ⟨X.1, trivial⟩) (Y := ⟨X.1, trivial⟩) ⟨D.1, trivial⟩ = inv f := by
  obtain ⟨φ, _, hφ, -, h⟩ := exists_restrictSource_of_fixing P (X := X.1) (inv f)
    ((IsIso.comp_inv_eq f).2 hp.symm) ((IsIso.inv_comp_eq f).2 hq.symm)
  exact ⟨⟨_, hR.one_of_toTensCat_eq X.2 X.2 X.2 rfl⟩, h.symm⟩

/-- For every object of a sub-4-category with the reverses, the zigzags of a labelled evaluation
and coevaluation of it and its reverse have inverses labelled by 1-morphisms of it. -/
theorem exists_inverse_zigzags (hR : DualLabels.HasBopCells R) :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    let L := DualLabels.Labels.ofPresentation P (R := R) (fun _ => trivial)
    ∀ X : R.Obj, ∃ (W W' : R.Obj)
      (π : BrTensCat.Product X.1 (DualLabels.bopObj hR X).1 W.1)
      (ρ : BrTensCat.Product (DualLabels.bopObj hR X).1 X.1 W'.1)
      (D : R.One X X) (E : R.One (DualLabels.bopObj hR X) (DualLabels.bopObj hR X)),
      (rightSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr D = 𝟙 _ ∧
        L.arr D ≫ rightSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _) ∧
      (leftSnake (L.unit hR ρ) (L.counit hR π) ≫ L.arr E = 𝟙 _ ∧
        L.arr E ≫ leftSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  intro L X
  obtain ⟨W, W', π, ρ, hr, hl⟩ := exists_isIso_zigzags P ⟨X.1, trivial⟩
  let W₀ : R.Obj := ⟨W.1, R.obj_product π X.2 (hR.obj_bop X.2)⟩
  let W₁ : R.Obj := ⟨W'.1, R.obj_product ρ (hR.obj_bop X.2) X.2⟩
  have hr' : IsIso (rightSnake (L.unit hR (W := W₁) ρ) (L.counit hR (W := W₀) π)) := hr
  have hl' : IsIso (leftSnake (L.unit hR (W := W₁) ρ) (L.counit hR (W := W₀) π)) := hl
  obtain ⟨⟨r₁, r₂⟩, l₁, l₂⟩ := L.zigzags_fix hR (X := X) (W := W₀) (W' := W₁) π ρ
  obtain ⟨D, hD⟩ := @exists_arrLabel_eq_inv _ _ _ P R hR X _ hr' r₁ r₂
  obtain ⟨E, hE⟩ := @exists_arrLabel_eq_inv _ _ _ P R hR (DualLabels.bopObj hR X) _ hl' l₁ l₂
  exact ⟨W₀, W₁, π, ρ, D, E,
    ⟨(congrArg (_ ≫ ·) hD).trans (@IsIso.hom_inv_id _ _ _ _ _ hr'),
      (congrArg (· ≫ _) hD).trans (@IsIso.inv_hom_id _ _ _ _ _ hr')⟩,
    (congrArg (_ ≫ ·) hE).trans (@IsIso.hom_inv_id _ _ _ _ _ hl'),
    (congrArg (· ≫ _) hE).trans (@IsIso.inv_hom_id _ _ _ _ _ hl')⟩

end BraidedDualizability.BrTensModel.Duals
