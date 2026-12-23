import Canon.Published3.Category.LinearTensorDagger
import Canon.CategoryTheory.Monoidal.Center.Unitary
import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.DeligneProductDagger
import Canon.Published3.TensorCat.Hilb
import Mathlib.Algebra.Star.TensorProduct

/-!
# Tests of the dagger on the linear product of two categories

The dagger is the only additive map with `(f ⊗ g)† = f† ⊗ g†`, and the linear product is a dagger
category in one way with these values. For unitary monoidal categories the dagger respects the
tensor product, and the structural isomorphisms are unitary; for semisimple C*-categories it is
positive. With one object in each category it is the involution of the tensor product of two
∗-algebras, and for finite-dimensional Hilbert spaces it is the adjoint of a linear map of tensor
products.
-/

namespace Published3.LinearTensorDaggerSanity

universe v v' u u'

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

section Dagger

variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear ℂ K] [TensorCat.DaggerCategory K]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear ℂ L] [TensorCat.DaggerCategory L]

/-- The dagger of a tensor is the tensor of the daggers. -/
theorem dagger_tmul {X Y : LinearTensor ℂ K L} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd) :
    LinearTensor.dagger X Y (f ⊗ₜ g) =
      TensorCat.DaggerCategory.dagger f ⊗ₜ TensorCat.DaggerCategory.dagger g :=
  rfl

/-- The values on the tensors determine the dagger. -/
theorem eq_dagger {X Y : LinearTensor ℂ K L} (d : (X ⟶ Y) →+ (Y ⟶ X))
    (hd : ∀ (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd), d (f ⊗ₜ[ℂ] g) =
      TensorCat.DaggerCategory.dagger f ⊗ₜ[ℂ] TensorCat.DaggerCategory.dagger g) (s : X ⟶ Y) :
    d s = LinearTensor.dagger X Y s := by
  induction s using TensorProduct.induction_on with
  | zero => exact (map_zero d).trans (map_zero (LinearTensor.dagger X Y)).symm
  | add s t hs ht =>
    exact (map_add d _ _).trans ((congrArg₂ (· + ·) hs ht).trans
      (map_add (LinearTensor.dagger X Y) _ _).symm)
  | tmul f g => exact hd f g

/-- **The tensor product of two ∗-categories** is determined by its values on tensors: among the
daggers of the linear product it is the only one with `(f ⊗ g)† = f† ⊗ g†`. -/
theorem eq_daggerCategory_iff (D : TensorCat.DaggerCategory (LinearTensor ℂ K L)) :
    D = LinearTensor.daggerCategory ↔
      ∀ (X Y : LinearTensor ℂ K L) (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
        D.dagger (X := X) (Y := Y) (f ⊗ₜ[ℂ] g) =
          TensorCat.DaggerCategory.dagger f ⊗ₜ[ℂ] TensorCat.DaggerCategory.dagger g := by
  refine ⟨fun h X Y f g => h ▸ rfl, fun hD => ?_⟩
  have h : ∀ {X Y : LinearTensor ℂ K L}, D.dagger (X := X) (Y := Y) = LinearTensor.dagger X Y :=
    fun {X Y} => LinearMap.ext fun s => eq_dagger (D.dagger (X := X) (Y := Y)).toAddMonoidHom
      (hD X Y) s
  cases D
  congr
  funext X Y
  exact h

end Dagger

/-- The linear product `TensorCat.LinearProduct`, from which the Deligne product is constructed, has
the same morphisms between pairs of objects, and the same dagger. -/
theorem dagger_linearProduct {K : Type u} [Category.{v} K] [Preadditive K] [Linear ℂ K]
    [TensorCat.DaggerCategory K] {L : Type u'} [Category.{v} L] [Preadditive L] [Linear ℂ L]
    [TensorCat.DaggerCategory L] (P Q : LinearProduct ℂ K L) (f : P ⟶ Q) :
    TensorCat.DaggerCategory.dagger f = LinearTensor.dagger ⟨P.1, P.2⟩ ⟨Q.1, Q.2⟩ f :=
  rfl

/-- For semisimple C*-categories the dagger of the linear product is positive: `f` followed by `f†`
is zero only for `f = 0`. -/
theorem eq_zero_of_comp_dagger_self {K : Type u} [Category.{v} K] [Preadditive K] [Linear ℂ K]
    [IsLocallyFinite ℂ K] [IsSemisimple K] [TensorCat.DaggerCategory K] [IsCStarCat K]
    {L : Type u'} [Category.{v} L] [Preadditive L] [Linear ℂ L] [IsLocallyFinite ℂ L]
    [IsSemisimple L] [TensorCat.DaggerCategory L] [IsCStarCat L] {X Y : LinearTensor ℂ K L}
    (f : X ⟶ Y) (h : f ≫ LinearTensor.dagger X Y f = 0) : f = 0 := by
  let P : LinearProduct ℂ K L := (X.fst, X.snd)
  let Q : LinearProduct ℂ K L := (Y.fst, Y.snd)
  have hcomp (s : P ⟶ Q) (t : Q ⟶ P) :
      s ≫ t = CategoryTheory.LinearTensor.compₗ X Y X s t := by
    induction s using LinearProduct.hom_induction with
    | add s s' hs hs' =>
      rw [Preadditive.add_comp, hs, hs']
      exact (LinearMap.map_add₂ _ _ _ _).symm
    | homMk a b =>
      induction t using LinearProduct.hom_induction with
      | add t t' ht ht' =>
        rw [Preadditive.comp_add, ht, ht']
        exact (map_add _ _ _).symm
      | homMk c d => rfl
  let g : P ⟶ Q := f
  have hg : g ≫ TensorCat.DaggerCategory.dagger g = 0 := (hcomp _ _).trans h
  rcases LinearProduct.forall_eq_zero_or_exists_pos (fun _ : Unit => Q) (fun _ => g) 0
    (by rw [Fintype.sum_unique, zero_smul, hg]) with h0 | ⟨r, hr, h0⟩
  · exact h0 ()
  · exact absurd (Complex.ofReal_eq_zero.1 h0.symm) hr.ne'

/-- With one object in each category, the morphisms form the tensor product of two ∗-algebras, and
the dagger is the involution of their tensor product. -/
theorem dagger_oneObject (A B : Type) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [Ring B]
    [Algebra ℂ B] [StarRing B] [StarModule ℂ B] (x : A ⊗[ℂ] B) :
    let X : LinearTensor ℂ (OneObject A) (OneObject B) := ⟨⟨⟩, ⟨⟩⟩
    LinearTensor.dagger X X x = star x :=
  rfl

attribute [local instance] Hilb.adjoint in
/-- For finite-dimensional Hilbert spaces the dagger is, as a linear map of the tensor products, the
adjoint. -/
theorem homTensorHomMap_dagger (X Y : LinearTensor ℂ Hilb Hilb) (s : X ⟶ Y) :
    TensorProduct.homTensorHomMap (RingHom.id ℂ) Y.fst.space Y.snd.space X.fst.space X.snd.space
        (LinearTensor.dagger X Y s) =
      LinearMap.adjoint (TensorProduct.homTensorHomMap (RingHom.id ℂ) X.fst.space X.snd.space
        Y.fst.space Y.snd.space s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]
  | tmul f g => exact (TensorProduct.adjoint_map f g).symm

/-- If both ∗-algebras are the complex numbers, the dagger of the tensor of `a` and `b` is the
tensor of their conjugates. -/
theorem dagger_complex (a b : ℂ) (X : LinearTensor ℂ (OneObject ℂ) (OneObject ℂ)) :
    LinearTensor.dagger X X (TensorProduct.tmul ℂ (OneObject.ofElem X.fst X.fst a)
      (OneObject.ofElem X.snd X.snd b)) =
        TensorProduct.tmul ℂ (OneObject.ofElem X.fst X.fst (star a))
          (OneObject.ofElem X.snd X.snd (star b)) :=
  rfl

/-- The identity is its own dagger. -/
theorem dagger_id (X : LinearTensor ℂ (OneObject ℂ) (OneObject ℂ)) :
    LinearTensor.dagger X X (𝟙 X) = 𝟙 X :=
  congrArg₂ (TensorProduct.tmul ℂ) (star_one ℂ) (star_one ℂ)

section Monoidal

variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] [IsFusion ℂ K] [TensorCat.DaggerCategory K]
  {L : Type u'} [Category.{v'} L] [Preadditive L] [Linear ℂ L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear ℂ L] [IsFusion ℂ L] [TensorCat.DaggerCategory L]

omit [IsFusion ℂ K] [TensorCat.DaggerCategory K] [IsFusion ℂ L] [TensorCat.DaggerCategory L] in
/-- The tensor product of two morphisms of the linear product is formed factor by factor. -/
theorem tmul_tensorHom_tmul {W X Y Z : LinearTensor ℂ K L} (a : W.fst ⟶ X.fst) (b : W.snd ⟶ X.snd)
    (c : Y.fst ⟶ Z.fst) (d : Y.snd ⟶ Z.snd) :
    MonoidalCategory.tensorHom (X₁ := W) (Y₁ := X) (X₂ := Y) (Y₂ := Z)
      (TensorProduct.tmul ℂ a b) (TensorProduct.tmul ℂ c d) =
        TensorProduct.tmul ℂ (a ⊗ₘ c) (b ⊗ₘ d) := by
  rw [MonoidalCategory.tensorHom_def a c, MonoidalCategory.tensorHom_def b d]
  rfl

section Fusion

variable [IsUnitaryFusion K] [IsUnitaryFusion L]

/-- The dagger of a tensor product of morphisms is the tensor product of their daggers. -/
theorem dagger_tensorHom {W X Y Z : LinearTensor ℂ K L} (f : W ⟶ X) (g : Y ⟶ Z) :
    LinearTensor.dagger (W ⊗ Y) (X ⊗ Z) (f ⊗ₘ g) =
      LinearTensor.dagger W X f ⊗ₘ LinearTensor.dagger Y Z g := by
  have hadd {W X Y Z : LinearTensor ℂ K L} (f f' : W ⟶ X) (g : Y ⟶ Z) :
      (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp]
  have hadd' {W X Y Z : LinearTensor ℂ K L} (f : W ⟶ X) (g g' : Y ⟶ Z) :
      f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g' := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add]
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' =>
    rw [hadd, map_add, map_add, hf, hf']
    exact (hadd _ _ _).symm
  | tmul a b =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' =>
      rw [hadd', map_add, map_add, hg, hg']
      exact (hadd' _ _ _).symm
    | tmul c d =>
      rw [tmul_tensorHom_tmul, dagger_tmul, dagger_tmul, dagger_tmul, tmul_tensorHom_tmul]
      exact congrArg₂ (TensorProduct.tmul ℂ) (IsUnitaryFusion.dagger_tensorHom a c)
        (IsUnitaryFusion.dagger_tensorHom b d)

/-- The associator is unitary. -/
theorem dagger_associator (X Y Z : LinearTensor ℂ K L) :
    LinearTensor.dagger ((X ⊗ Y) ⊗ Z) (X ⊗ Y ⊗ Z) (α_ X Y Z).hom = (α_ X Y Z).inv :=
  congrArg₂ (TensorProduct.tmul ℂ) (IsUnitaryFusion.dagger_associator X.fst Y.fst Z.fst)
    (IsUnitaryFusion.dagger_associator X.snd Y.snd Z.snd)

/-- The left unitor is unitary. -/
theorem dagger_leftUnitor (X : LinearTensor ℂ K L) :
    LinearTensor.dagger (𝟙_ _ ⊗ X) X (λ_ X).hom = (λ_ X).inv :=
  congrArg₂ (TensorProduct.tmul ℂ) (IsUnitaryFusion.dagger_leftUnitor X.fst)
    (IsUnitaryFusion.dagger_leftUnitor X.snd)

/-- The right unitor is unitary. -/
theorem dagger_rightUnitor (X : LinearTensor ℂ K L) :
    LinearTensor.dagger (X ⊗ 𝟙_ _) X (ρ_ X).hom = (ρ_ X).inv :=
  congrArg₂ (TensorProduct.tmul ℂ) (IsUnitaryFusion.dagger_rightUnitor X.fst)
    (IsUnitaryFusion.dagger_rightUnitor X.snd)

end Fusion

/-- If the braidings of the two categories are unitary, then so is that of the linear product. -/
theorem dagger_braiding [BraidedCategory K] [BraidedCategory L] [IsUnitaryBraidedFusion K]
    [IsUnitaryBraidedFusion L] (X Y : LinearTensor ℂ K L) :
    LinearTensor.dagger (X ⊗ Y) (Y ⊗ X) (β_ X Y).hom = (β_ X Y).inv :=
  congrArg₂ (TensorProduct.tmul ℂ) (IsUnitaryBraidedFusion.dagger_braiding X.fst Y.fst)
    (IsUnitaryBraidedFusion.dagger_braiding X.snd Y.snd)

end Monoidal

end Published3.LinearTensorDaggerSanity
