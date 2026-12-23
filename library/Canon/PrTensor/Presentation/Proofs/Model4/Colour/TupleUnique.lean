import Canon.PrTensor.Presentation.Proofs.Model.TupleConstraint

/-!
# Uniqueness of the constraints of a tupling

The associator, the symmetry and the unit isomorphism of a tupling are the only natural families
that take the values prescribed on pure cells. This identifies the constraints that two tuplings
with the same pure cells and products give to a box.

## Main results

* `BraidedDualizability.TensModel.Tupling.α_unique`, `Tupling.σ_unique`, `Tupling.υ_unique`.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace Tupling

variable (M : Tupling B) {E S T U V TU UV W : Fin m → Bool} {i j : P}

/-- A natural family with the prescribed values on pure cells is the associator. -/
theorem α_unique (d₁ : IsColourSum T U TU) (d₂ : IsColourSum TU V W) (d₃ : IsColourSum U V UV)
    (d₄ : IsColourSum T UV W) (h : i ≤ j)
    (β : ∀ X Y Z, (M.product d₂).obj h ((M.product d₁).obj h X Y) Z ⟶
      (M.product d₄).obj h X ((M.product d₃).obj h Y Z))
    (hβ : ∀ {X X' : (M.span T).collage.Cell i j h} (f : X ⟶ X')
      {Y Y' : (M.span U).collage.Cell i j h} (g : Y ⟶ Y')
      {Z Z' : (M.span V).collage.Cell i j h} (e : Z ⟶ Z'),
      (M.product d₂).map h ((M.product d₁).map h f g) e ≫ β X' Y' Z' =
        β X Y Z ≫ (M.product d₄).map h f ((M.product d₃).map h g e))
    (hpure : ∀ x : TupleCell B W i j h,
      β (M.cell T h ((TupleCell.left d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)))
          (M.cell U h ((TupleCell.right d₁ i j h).obj ((TupleCell.left d₂ i j h).obj x)))
          (M.cell V h ((TupleCell.right d₂ i j h).obj x)) ≫
        (M.product d₄).map h (𝟙 _) ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)).hom ≫
          ((M.pairing d₄).ν h x).hom =
      (M.product d₂).map h ((M.pairing d₁).ν h ((TupleCell.left d₂ i j h).obj x)).hom (𝟙 _) ≫
        ((M.pairing d₂).ν h x).hom)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h)
    (Z : (M.span V).collage.Cell i j h) :
    (M.α d₁ d₂ d₃ d₄ h X Y Z).hom = β X Y Z := by
  refine M.hom_ext₃ d₁ d₂ (G := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩
    fun x a b c ↦ ?_
  change (M.product d₂).map h ((M.product d₁).map h a b) c ≫ _ =
    (M.product d₂).map h ((M.product d₁).map h a b) c ≫ _
  rw [M.α_naturality, hβ]
  refine congrArg (· ≫ _) ((cancel_mono
    ((M.product d₄).mapIso h (Iso.refl _)
      ((M.pairing d₃).ν h ((TupleCell.right d₄ i j h).obj x)) ≪≫ (M.pairing d₄).ν h x).hom).1 ?_)
  exact (M.α_pure d₁ d₂ d₃ d₄ h x).trans (hpure x).symm

/-- A natural family with the prescribed values on pure cells is the symmetry. -/
theorem σ_unique (d₁ : IsColourSum T U W) (d₂ : IsColourSum U T W) (h : i ≤ j)
    (β : ∀ X Y, (M.product d₁).obj h X Y ⟶ (M.product d₂).obj h Y X)
    (hβ : ∀ {X X' : (M.span T).collage.Cell i j h} (f : X ⟶ X')
      {Y Y' : (M.span U).collage.Cell i j h} (g : Y ⟶ Y'),
      (M.product d₁).map h f g ≫ β X' Y' = β X Y ≫ (M.product d₂).map h g f)
    (hpure : ∀ x : TupleCell B W i j h,
      β (M.cell T h ((TupleCell.left d₁ i j h).obj x))
          (M.cell U h ((TupleCell.right d₁ i j h).obj x)) ≫ ((M.pairing d₂).ν h x).hom =
        ((M.pairing d₁).ν h x).hom)
    (X : (M.span T).collage.Cell i j h) (Y : (M.span U).collage.Cell i j h) :
    (M.σ d₁ d₂ h X Y).hom = β X Y := by
  refine M.hom_ext₂ d₁ (G := 𝟭 _) ⟨inferInstance, inferInstance, inferInstance⟩ fun x a b ↦ ?_
  change (M.product d₁).map h a b ≫ _ = (M.product d₁).map h a b ≫ _
  rw [M.σ_naturality, hβ]
  refine congrArg (· ≫ _) ((cancel_mono ((M.pairing d₂).ν h x).hom).1 ?_)
  exact (M.σ_pure d₁ d₂ h x).trans (hpure x).symm

/-- A natural family with the prescribed values on pure cells is the unit isomorphism. -/
theorem υ_unique (hE : IsColourEmpty E) (d : IsColourSum E S S) (h : i ≤ j)
    (β : ∀ X, (M.product d).obj h (M.cell E h (TupleCell.nil B hE i j h)) X ⟶ X)
    (hβ : ∀ {X X' : (M.span S).collage.Cell i j h} (f : X ⟶ X'),
      (M.product d).map h (𝟙 _) f ≫ β X' = β X ≫ f)
    (hpure : ∀ x : TupleCell B S i j h,
      β (M.cell S h x) = (M.product d).map h (M.cellMap E h
          (TupleCell.emptyIso hE _ ((TupleCell.left d i j h).obj x)).hom) (𝟙 _) ≫
        ((M.pairing d).ν h x).hom)
    (X : (M.span S).collage.Cell i j h) : (M.υ hE d h X).hom = β X := by
  refine ((M.span S).isSpanningBase i j h).hom_ext
    ((M.product d).cocontinuous_left i j h _) fun x a ↦ ?_
  rw [CollageProduct.obj_map, M.υ_naturality, hβ, M.υ_pure, hpure]

end Tupling

end BraidedDualizability.TensModel

end
