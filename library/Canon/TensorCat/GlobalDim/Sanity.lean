import Canon.TensorCat.GlobalDim
import Canon.TensorCat.Modular
import Canon.TensorCat.PivotalCover
import Canon.TensorCat.SemisimpleSpherical
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.Lemmas.SharedLemmasB.RibbonFusionDimensions
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.Equivalence.Trace
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.PivotalCoverEquivalence
import Canon.Lemmas.TensorCat.RepDihedral
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.SquaredNormIso
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for squared norms and the global dimension

* The definitions unfolded: the scalar `d₊ d₋` of an isomorphism `ψ : X ≅ Xᘁᘁ` is the product
  of the quantum trace of `ψ` and of that of the dual of `ψ⁻¹`; the squared norm of a simple
  object is this scalar when all the isomorphisms give the same one, and `0` when there is no
  isomorphism or when two of them give different scalars; the global dimension of a fusion
  category is the sum of the squared norms of the representatives, and it is `0` outside
  fusion categories. Over any field, isomorphic simple objects have the same squared norm, so
  that the global dimension is the sum of the squared norms over any system of
  representatives. In a pivotal fusion category the two loops made with the pivotal
  isomorphism are the right and the left trace of the identity.
* General rules, for a fusion category over an algebraically closed field: on a simple object
  the scalar `d₊ d₋` does not depend on the isomorphism to the double dual, on the
  representative of the isomorphism class, or on the right duals chosen for the category; it
  is the product of the left and the right trace of the identity for any two-sided dual; it is
  not zero; it is `1` for the unit object and for invertible objects, and the same for an
  object and its dual. The global dimension is the sum of the scalars `d₊ d₋` for any
  isomorphisms of the representatives with their double duals. In characteristic zero both are
  algebraic integers, and over the complex numbers squared norms are positive and the global
  dimension is at least `1`.
  For a ribbon structure or a spherical structure the squared norm is the square of the
  dimension, so that the global dimension is the dimension of a pre-modular category and the
  sum of the squares of the dimensions of a spherical one.
* Equivalences and the pivotal cover: a linear monoidal equivalence of fusion categories over
  an algebraically closed field preserves the squared norms of the simple objects and the
  global dimension, whatever right duals the two categories carry. The pivotal cover of a
  fusion category, the spherical extension of Drinfeld, Gelaki, Nikshych and Ostrik, has twice
  its global dimension when `2 ≠ 0`: a simple object has two lifts, both of its squared norm.
* Vector spaces, over any field: for an automorphism `e` of a line `V` and the canonical
  isomorphism `j : V ≅ Vᘁᘁ`, the scalar `d₊ d₋` computed with `j ∘ e` is `tr e · tr e⁻¹`; on
  the line `ℚ` twice the canonical isomorphism gives `2 · (1 / 2) = 1`. Every line has squared
  norm `1` and the global dimension of the category of vector spaces is `1`. The complex
  vector spaces are not a fusion category over the real numbers, and their global dimension
  over the real numbers is `0`.
* Representations of the group with two elements: both simple objects have squared norm `1`
  and the global dimension is `2`.
* Representations of a finite group `G` over an algebraically closed field in which the order
  of `G` is not zero: the squared norm of a simple representation is the square of its
  dimension and the global dimension is the order of `G`. The plane of the dihedral group of
  order six has squared norm `4`, and the global dimension is `6 = 1 + 1 + 4`.
-/

namespace TensorCat

namespace GlobalDimSanity

universe w v u v' u'

open CategoryTheory MonoidalCategory Module

/-! ### The definitions unfolded -/

section Unfold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The scalar `d₊ d₋` computed with `ψ : X ≅ Xᘁᘁ` is the product of the quantum trace of `ψ`
and of the quantum trace of the dual `Xᘁ ⟶ Xᘁᘁᘁ` of `ψ⁻¹`: the second loop, made with `ψ⁻¹`
and the evaluation of `X`, is the quantum trace of that dual. -/
theorem squaredNormOf_eq_quantumTrace_mul [IsFusion k C] {X : C} [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k ψ =
      endScalar k (quantumTraceB ψ.hom) * endScalar k (quantumTraceB (ψ.invᘁ)) := by
  unfold squaredNormOf quantumTraceB
  rw [rightAdjointMate_comp_evaluation]

/-- If every isomorphism of `X` with its double dual gives the same scalar `d₊ d₋` as `ψ`, the
squared norm of `X` is that scalar. -/
theorem squaredNorm_eq_of_forall [IsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k φ = squaredNormOf k ψ) :
    squaredNorm k X = squaredNormOf k ψ := by
  unfold squaredNorm
  exact dite_range_eq_singleton_of_forall _ ψ h

/-- A simple object with two isomorphisms to its double dual that give different scalars
`d₊ d₋` has squared norm `0`. -/
theorem squaredNorm_of_ne [IsFusion k C] {X : C} [Simple X] (ψ φ : X ≅ ((Xᘁ : C)ᘁ : C))
    (h : squaredNormOf k ψ ≠ squaredNormOf k φ) : squaredNorm k X = 0 := by
  unfold squaredNorm
  exact dite_range_eq_singleton_of_ne _ h

/-- A simple object that is not isomorphic to its double dual has squared norm `0`. -/
theorem squaredNorm_of_isEmpty [IsFusion k C] (X : C) [Simple X]
    [IsEmpty (X ≅ ((Xᘁ : C)ᘁ : C))] : squaredNorm k X = 0 := by
  unfold squaredNorm
  exact dite_range_eq_singleton_of_isEmpty _

/-- A squared norm that is not zero is the scalar `d₊ d₋` of every isomorphism with the double
dual. -/
theorem squaredNormOf_eq_squaredNorm [IsFusion k C] {X : C} [Simple X]
    (h : squaredNorm k X ≠ 0) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    squaredNormOf k ψ = squaredNorm k X := by
  by_contra hne
  have hall : ¬ ∀ φ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k φ = squaredNormOf k ψ := fun hall =>
    hne (squaredNorm_eq_of_forall k ψ hall).symm
  obtain ⟨φ, hφ⟩ := not_forall.1 hall
  exact h (squaredNorm_of_ne k φ ψ hφ)

/-- A nonzero scalar `c` is the squared norm of `X` exactly when `X` is isomorphic to its double
dual and every such isomorphism gives the scalar `c`. -/
theorem squaredNorm_eq_iff [IsFusion k C] {X : C} [Simple X] {c : k} (hc : c ≠ 0) :
    squaredNorm k X = c ↔
      Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) ∧ ∀ ψ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k ψ = c := by
  constructor
  · intro h
    have h0 : squaredNorm k X ≠ 0 := h ▸ hc
    refine ⟨?_, fun ψ => (squaredNormOf_eq_squaredNorm k h0 ψ).trans h⟩
    by_contra hempty
    have : IsEmpty (X ≅ ((Xᘁ : C)ᘁ : C)) := not_nonempty_iff.1 hempty
    exact h0 (squaredNorm_of_isEmpty k X)
  · rintro ⟨⟨ψ⟩, h⟩
    rw [squaredNorm_eq_of_forall k ψ fun φ => (h φ).trans (h ψ).symm, h ψ]

/-- Isomorphic simple objects of a fusion category over any field have the same squared norm:
an isomorphism `e : X ≅ Y` carries the isomorphisms of `X` with its double dual to those of
`Y`, and the two loops do not change. -/
theorem squaredNorm_eq_of_iso [IsFusion k C] {X Y : C} [Simple X] [Simple Y] (e : X ≅ Y) :
    squaredNorm k X = squaredNorm k Y := by
  unfold squaredNorm
  rw [range_squaredNormOf_eq_of_iso k e]

/-- In a pivotal fusion category the two loops of the definition, made with the pivotal
isomorphism of a simple object `X`, are the right and the left trace of the identity of `X`:
the scalar `d₊ d₋` is the product of the two dimensions of `X` for the pivotal structure. -/
theorem squaredNormOf_pivotalIso [IsFusion k C] [PivotalCategoryB C] (X : C) [Simple X] :
    squaredNormOf k (PivotalCategoryB.pivotalIso X) =
      endScalar k (PivotalCategoryB.rightTrace (𝟙 X)) *
        endScalar k (PivotalCategoryB.leftTrace (𝟙 X)) := by
  have hl : quantumTraceB ((PivotalCategoryB.pivotalIso X).invᘁ) =
      PivotalCategoryB.leftTrace (𝟙 X) := by
    unfold quantumTraceB PivotalCategoryB.leftTrace
    rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have hr : quantumTraceB (PivotalCategoryB.pivotalIso X).hom =
      PivotalCategoryB.rightTrace (𝟙 X) := by
    unfold quantumTraceB PivotalCategoryB.rightTrace
    rw [Category.id_comp]
  rw [squaredNormOf_eq_quantumTrace_mul, hl, hr]

variable (C) in
/-- The global dimension of a fusion category is the sum of the squared norms of the
representatives of the classes of simple objects. -/
theorem globalDim_eq_finsum [IsFusion k C] :
    globalDim k C = ∑ᶠ a : SimpleClass C, squaredNorm k a.out := by
  unfold globalDim
  exact dif_pos ‹IsFusion k C›

/-- The representatives chosen in the classes of simple objects do not matter, over any field:
for a finite family of pairwise non-isomorphic simple objects containing a copy of every simple
object, the global dimension of a fusion category is the sum of their squared norms. -/
theorem globalDim_eq_sum_of_complete [IsFusion k C] {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    globalDim k C = ∑ i, squaredNorm k (S i) := by
  rw [globalDim_eq_finsum,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun a => squaredNorm k a.out]
  exact Finset.sum_congr rfl fun i _ =>
    squaredNorm_eq_of_iso k (SimpleClass.nonempty_out_mk_iso (S i)).some

variable (C) in
/-- The global dimension of a category that is not a fusion category is `0`. -/
theorem globalDim_of_not_isFusion (h : ¬ IsFusion k C) : globalDim k C = 0 := by
  unfold globalDim
  exact dif_neg h

end Unfold

/-! ### General rules -/

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- For isomorphic simple objects of a fusion category over an algebraically closed field,
the scalars `d₊ d₋` computed with any two isomorphisms to the double duals agree: the scalar
does not depend on the isomorphism, nor on the representative. -/
theorem squaredNormOf_eq_of_iso [RightRigidCategory C] [IsFusion k C] {X Y : C} [Simple X]
    [Simple Y] (e : X ≅ Y) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) (φ : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    squaredNormOf k φ = squaredNormOf k ψ := by
  rw [squaredNormOf_eq_quantumTrace_mul, squaredNormOf_eq_quantumTrace_mul]
  exact endScalar_quantumTrace_mul_eq_of_iso k e ψ φ

/-- The squared norm of a simple object of a fusion category over an algebraically closed
field is the scalar `d₊ d₋` computed with any isomorphism to the double dual: the default `0`
is not used. -/
theorem squaredNorm_eq_squaredNormOf [RightRigidCategory C] [IsFusion k C] (X : C) [Simple X]
    (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) : squaredNorm k X = squaredNormOf k ψ :=
  squaredNorm_eq_of_forall k ψ fun φ => squaredNormOf_eq_of_iso k (Iso.refl X) ψ φ

/-- The squared norm of a simple object of a fusion category over an algebraically closed
field is not zero. -/
theorem squaredNorm_ne_zero [RightRigidCategory C] [IsFusion k C] (X : C) [Simple X] :
    squaredNorm k X ≠ 0 := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq_quantumTrace_mul]
  exact endScalar_quantumTrace_mul_ne_zero k ψ

/-- The squared norm from any two-sided dual: for a simple object `X` of a fusion category
over an algebraically closed field and an object `X'` that is both a right and a left dual of
`X`, the squared norm of `X` is the product of the scalars of the left and the right trace of
the identity of `X`. -/
theorem squaredNorm_eq_mul_of_exactPairing [RightRigidCategory C] [IsFusion k C] (X : C)
    [Simple X] (X' : C) [ExactPairing X X'] [ExactPairing X' X] {dL dR : k}
    (hL : Pivotal.leftTrace X X' (𝟙 X) = dL • 𝟙 (𝟙_ C))
    (hR : Pivotal.rightTrace X X' (𝟙 X) = dR • 𝟙 (𝟙_ C)) : squaredNorm k X = dL * dR := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  have hX : SquaredNorm.IsSplit k X := isSplit_of_simple k X
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  have key := @SquaredNorm.rightTrace_mul_leftTrace_eq_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X X'
    _ (exactPairingCongrRight ψ) _ _ hX h1 (Iso.refl X)
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq_quantumTrace_mul,
    quantumTrace_hom_eq_rightTrace, quantumTrace_mate_inv_eq_leftTrace,
    ← coeff_eq_endScalar h1, ← coeff_eq_endScalar h1, ← key, hL, hR, h1.coeff_smul_id,
    h1.coeff_smul_id, mul_comm]

/-- The right duals chosen for the category are harmless: two structures of right duals on a
fusion category over an algebraically closed field give the same squared norm of a simple
object. -/
theorem squaredNorm_eq_of_rightRigidCategory [IsFusion k C] (R₁ R₂ : RightRigidCategory C)
    (X : C) [Simple X] :
    @squaredNorm k _ C _ _ _ _ R₁ _ X _ = @squaredNorm k _ C _ _ _ _ R₂ _ X _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  let := R₂
  have hne : Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := nonempty_iso_rightDual_rightDual k X
  let : ExactPairing (Xᘁ : C) X := exactPairingCongrRight hne.some
  rw [@squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ R₁ _ X _ (Xᘁ : C) _ _ _ _
      (h1.eq_smul _) (h1.eq_smul _),
    @squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ R₂ _ X _ (Xᘁ : C) _ _ _ _
      (h1.eq_smul _) (h1.eq_smul _)]

/-- Two structures of right duals on a fusion category over an algebraically closed field
give the same global dimension. -/
theorem globalDim_eq_of_rightRigidCategory [IsFusion k C] (R₁ R₂ : RightRigidCategory C) :
    @globalDim k _ C _ _ _ _ R₁ = @globalDim k _ C _ _ _ _ R₂ := by
  unfold globalDim
  rw [dif_pos ‹IsFusion k C›, dif_pos ‹IsFusion k C›]
  exact finsum_congr fun a => squaredNorm_eq_of_rightRigidCategory k R₁ R₂ a.out

/-- The global dimension as the source writes it: for any isomorphisms `ψ a` of the
representatives of the classes of simple objects with their double duals, the global dimension
of a fusion category over an algebraically closed field is the sum of the scalars `d₊ d₋`. -/
theorem globalDim_eq_finsum_squaredNormOf [RightRigidCategory C] [IsFusion k C]
    (ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C)) :
    globalDim k C = ∑ᶠ a : SimpleClass C, squaredNormOf k (ψ a) := by
  rw [globalDim_eq_finsum]
  exact finsum_congr fun a => squaredNorm_eq_squaredNormOf k a.out (ψ a)

/-- The unit object of a fusion category over an algebraically closed field has squared norm
`1`. -/
theorem squaredNorm_unit [RightRigidCategory C] [IsFusion k C] [Simple (𝟙_ C)] :
    squaredNorm k (𝟙_ C) = 1 := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k (𝟙_ C)
  rw [squaredNorm_eq_squaredNormOf k _ ψ, squaredNormOf_eq_quantumTrace_mul]
  exact endScalar_quantumTrace_mul_eq_one_of_iso_tensorUnit k (Iso.refl _) ψ

/-- An invertible simple object of a fusion category over an algebraically closed field has
squared norm `1`. -/
theorem squaredNorm_of_isInvertible [RightRigidCategory C] [IsFusion k C] (X : C) [Simple X]
    (hX : IsInvertible X) : squaredNorm k X = 1 := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq_quantumTrace_mul]
  exact endScalar_quantumTrace_mul_eq_one_of_isInvertible k hX ψ

/-- A simple object of a fusion category over an algebraically closed field and its dual have
the same squared norm. -/
theorem squaredNorm_rightDual [RightRigidCategory C] [IsFusion k C] (X : C) [Simple X]
    [Simple (Xᘁ : C)] : squaredNorm k (Xᘁ : C) = squaredNorm k X := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  obtain ⟨ψ'⟩ := nonempty_iso_rightDual_rightDual k (Xᘁ : C)
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNorm_eq_squaredNormOf k _ ψ',
    squaredNormOf_eq_quantumTrace_mul, squaredNormOf_eq_quantumTrace_mul]
  exact endScalar_quantumTrace_mul_rightDual k ψ ψ'

/-- In characteristic zero the squared norm of a simple object of a fusion category over an
algebraically closed field is an algebraic integer. -/
theorem isIntegral_squaredNorm [CharZero k] [RightRigidCategory C] [IsFusion k C] (X : C)
    [Simple X] : IsIntegral ℤ (squaredNorm k X) := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq_quantumTrace_mul]
  obtain ⟨P, hP, h0, -⟩ := exists_monic_aeval_endScalar_quantumTrace_mul k ψ
  exact ⟨P, hP, by rwa [← Polynomial.aeval_def]⟩

/-- In characteristic zero the global dimension of a fusion category over an algebraically
closed field is an algebraic integer. -/
theorem isIntegral_globalDim [CharZero k] [RightRigidCategory C] [IsFusion k C] :
    IsIntegral ℤ (globalDim k C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
  exact IsIntegral.sum _ fun a _ => isIntegral_squaredNorm k a.out

/-- For a ribbon structure `θ` on a fusion category over an algebraically closed field, the
squared norm of a simple object is the square of its dimension with respect to `θ`. -/
theorem squaredNorm_eq_ribbonScalarDim_sq [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (X : C) [Simple X] :
    squaredNorm k X = ribbonScalarDim k θ X ^ 2 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_eq_quantumTrace_mul]
  exact h.endScalar_quantumTrace_mul_eq k IsTensor.unit_end
    (IsLocallyFinite.bijective_algebraMap_end k X) ψ

/-- The two dimensions of a category agree: for a ribbon structure on a fusion category over
an algebraically closed field, the global dimension is the dimension of the pre-modular
category, the sum of the squares of the dimensions of the simple objects. -/
theorem globalDim_eq_premodularDim [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) : globalDim k C = premodularDim k θ := by
  rw [globalDim_eq_finsum, premodularDim, if_pos ⟨inferInstance, h⟩]
  exact finsum_congr fun a => squaredNorm_eq_ribbonScalarDim_sq k h a.out

/-- In a spherical fusion category over an algebraically closed field, the squared norm of a
simple object is the square of its dimension. -/
theorem squaredNorm_eq_scalarDim_sq [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
    [IsSpherical C] (X : C) [Simple X] :
    squaredNorm k X = PivotalCategoryB.scalarDim k X ^ 2 := by
  have hl : quantumTraceB ((PivotalCategoryB.pivotalIso X).invᘁ) = PivotalCategoryB.dim X := by
    unfold quantumTraceB PivotalCategoryB.dim PivotalCategoryB.leftTrace
    rw [rightAdjointMate_comp_evaluation, Category.comp_id]
  have hr : quantumTraceB (PivotalCategoryB.pivotalIso X).hom = PivotalCategoryB.dim X := by
    unfold PivotalCategoryB.dim
    rw [IsSpherical.leftTrace_eq_rightTrace]
    unfold quantumTraceB PivotalCategoryB.rightTrace
    rw [Category.id_comp]
  rw [squaredNorm_eq_squaredNormOf k X (PivotalCategoryB.pivotalIso X),
    squaredNormOf_eq_quantumTrace_mul]
  unfold PivotalCategoryB.scalarDim
  rw [hl, hr, sq]

/-- The global dimension of a spherical fusion category over an algebraically closed field is
the sum of the squares of the dimensions of the simple objects, one from each class. -/
theorem globalDim_eq_categoryDim [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
    [IsSpherical C] :
    globalDim k C = PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  rw [globalDim_eq_finsum]
  unfold PivotalCategoryB.categoryDim
  exact finsum_congr fun a => squaredNorm_eq_scalarDim_sq k a.out

end General

/-- Over the complex numbers the global dimension of a fusion category that is a ribbon category is
its dimension as a ribbon category, the sum of the squares of the quantum dimensions of the simple
objects. -/
theorem globalDim_eq_ribbonCategory_globalDim {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [IsFusion ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)] :
    globalDim ℂ C = RibbonCategory.globalDim C :=
  (SharedLemmasB.RibbonFusionDimensions.globalDim_ribbonCategory C).symm

/-! ### Linear monoidal equivalences and the pivotal cover -/

section Equivalence

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [IsFusion k D]

/-- A linear monoidal equivalence of fusion categories over an algebraically closed field
preserves the squared norms of the simple objects. The functor need not respect the right
duals chosen for the two categories. -/
theorem squaredNorm_map (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence]
    (X : C) [Simple X] :
    @squaredNorm k _ D _ _ _ _ _ _ (F.obj X) (simple_obj F X) = squaredNorm k X := by
  have hFX : Simple (F.obj X) := simple_obj F X
  have h1 : SquaredNorm.IsSplit k (𝟙_ C) := isSplit_unit k
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  let : ExactPairing (Xᘁ : C) X := exactPairingCongrRight ψ
  obtain ⟨dL, hL⟩ : ∃ d : k, Pivotal.leftTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  obtain ⟨dR, hR⟩ : ∃ d : k, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = d • 𝟙 (𝟙_ C) :=
    ⟨_, h1.eq_smul _⟩
  let : ExactPairing (F.obj X) (F.obj (Xᘁ : C)) := Functor.Monoidal.mapExactPairing F X _
  let : ExactPairing (F.obj (Xᘁ : C)) (F.obj X) := Functor.Monoidal.mapExactPairing F _ X
  have hL' : Pivotal.leftTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dL • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.leftTrace_map, hL, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  have hR' : Pivotal.rightTrace (F.obj X) (F.obj (Xᘁ : C)) (𝟙 (F.obj X)) = dR • 𝟙 (𝟙_ D) := by
    rw [← F.map_id, Functor.Monoidal.rightTrace_map, hR, F.map_smul, F.map_id,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η]
  rw [squaredNorm_eq_mul_of_exactPairing k X (Xᘁ : C) hL hR,
    squaredNorm_eq_mul_of_exactPairing k (F.obj X) (F.obj (Xᘁ : C)) hL' hR']

/-- The global dimension is an invariant of linear monoidal equivalence: fusion categories
over an algebraically closed field that are equivalent by a linear monoidal functor have the
same global dimension. -/
theorem globalDim_eq_of_equivalence (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence] : globalDim k D = globalDim k C := by
  rw [globalDim_eq_finsum k D, globalDim_eq_finsum k C,
    ← finsum_comp_equiv (SimpleClass.equivOfEquivalence F.asEquivalence)]
  refine finsum_congr fun a => ?_
  obtain ⟨f⟩ := SimpleClass.nonempty_out_map_iso F a
  have hFX : Simple (F.obj a.out) := simple_obj F a.out
  exact (squaredNorm_eq_of_iso k f).trans (squaredNorm_map k F a.out)

omit [RightRigidCategory D] [IsFusion k D] in
/-- The pivotal cover of a fusion category `C` over an algebraically closed field in which
`2 ≠ 0`, the spherical extension of Drinfeld, Gelaki, Nikshych and Ostrik, has twice the
global dimension of `C`: a simple object of `C` has two lifts to the cover, and each has the
squared norm of the object. -/
theorem globalDim_pivotalCover (h2 : (2 : k) ≠ 0) :
    globalDim k (PivotalCover k C).1 = 2 * globalDim k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hS : IsFusion k (SphericalCover C) := SphericalCover.isFusion k h2
  have hP : IsFusion k (PivotalCover k C).1 := PivotalCover.isFusion k h2
  obtain ⟨q, d, hN, hsimple, hsurj⟩ := SphericalCover.exists_simple_signObj k h2 (C := C)
  have hC : globalDim k C = ∑ a : SimpleClass C, d a * d a := by
    rw [globalDim_eq_sum_of_complete k (fun a : SimpleClass C => a.out)
      (fun a b h => SimpleClass.eq_of_nonempty_out_iso h)
      (fun X hX => SimpleClass.exists_nonempty_iso_out X hX)]
    refine Finset.sum_congr rfl fun a _ => ?_
    let := q a
    exact squaredNorm_eq_mul_of_exactPairing k a.out (a.outᘁ : C) (hN.leftTrace_id a)
      (hN.rightTrace_id a)
  have hcover : globalDim k (SphericalCover C) = ∑ t : SimpleClass C × Bool,
      ((if t.2 = true then (1 : k) else -1)⁻¹ * d t.1) *
        ((if t.2 = true then (1 : k) else -1) * d t.1) := by
    rw [globalDim_eq_sum_of_complete k (SphericalCover.signObj hN)
      (SphericalCover.signObj_injective hN h2) hsurj]
    exact Finset.sum_congr rfl fun t _ =>
      squaredNorm_eq_mul_of_exactPairing k (SphericalCover.signObj hN t)
        (SphericalCover.dualObj (SphericalCover.signObj hN t))
        (SphericalCover.leftTrace_frameObj hN t.1 _ _)
        (SphericalCover.rightTrace_frameObj hN t.1 _ _)
  rw [← globalDim_eq_of_equivalence k
      (PivotalCover.toSphericalCover k (canonicalFourthDual.family k C)),
    hcover, hC, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, inv_one, inv_neg_one]
  ring

end Equivalence

/-! ### Fusion categories over the complex numbers -/

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]

/-- Over the complex numbers the squared norm of a simple object of a fusion category is a
positive real number. -/
theorem squaredNorm_complex_pos (X : C) [Simple X] :
    ∃ r : ℝ, 0 < r ∧ squaredNorm ℂ X = r := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual ℂ X
  have hne := squaredNorm_ne_zero ℂ X
  rw [squaredNorm_eq_squaredNormOf ℂ X ψ, squaredNormOf_eq_quantumTrace_mul] at hne ⊢
  obtain ⟨P, -, h0, hroots⟩ := exists_monic_aeval_endScalar_quantumTrace_mul ℂ ψ
  obtain ⟨r, hr, hz⟩ := hroots _ h0
  refine ⟨r, lt_of_le_of_ne hr fun h => hne ?_, hz⟩
  rw [hz, ← h, Complex.ofReal_zero]

/-- Over the complex numbers the global dimension of a fusion category is a real number, at
least `1`. -/
theorem globalDim_complex_ge_one : ∃ r : ℝ, 1 ≤ r ∧ globalDim ℂ C = r := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hunit : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  choose r hr hrz using fun a : SimpleClass C => squaredNorm_complex_pos a.out
  refine ⟨∑ a, r a, ?_, ?_⟩
  · have h1 : r (SimpleClass.mk (𝟙_ C)) = 1 := by
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
      have h := hrz (SimpleClass.mk (𝟙_ C))
      rw [squaredNorm_eq_of_iso ℂ e, squaredNorm_unit] at h
      exact_mod_cast h.symm
    rw [← h1]
    exact Finset.single_le_sum (fun a _ => (hr a).le) (Finset.mem_univ _)
  · rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => hrz a

end Complex

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion fgModuleCat_simple_field

/-- In the category of finite-dimensional vector spaces, let `j : V ≅ Vᘁᘁ` be the canonical
isomorphism, a vector going to the evaluation at it, and `e` an automorphism of a line `V`.
The scalar `d₊ d₋` computed with `j ∘ e` is `tr e · tr e⁻¹`. -/
theorem squaredNormOf_vec (V : FGModuleCat.{u} K) [Simple V] (e : V ≅ V) :
    squaredNormOf K (e ≪≫ fgModuleCatDoubleDualIso K V) =
      LinearMap.trace K V e.hom.hom.hom * LinearMap.trace K V e.inv.hom.hom := by
  rw [squaredNormOf_eq_quantumTrace_mul, Iso.trans_hom, Iso.trans_inv,
    fgModuleCat_endScalar_quantumTrace, fgModuleCat_endScalar_quantumTrace_rightAdjointMate]

/-- The scalar `d₊ d₋` of a line computed with the canonical isomorphism to the double dual
is the square of its dimension. -/
theorem squaredNormOf_vec_doubleDualIso (V : FGModuleCat.{u} K) [Simple V] :
    squaredNormOf K (fgModuleCatDoubleDualIso K V) = (finrank K V : K) ^ 2 := by
  have h := squaredNormOf_vec K V (Iso.refl V)
  rw [Iso.refl_trans] at h
  rw [h, sq]
  change LinearMap.trace K V LinearMap.id * LinearMap.trace K V LinearMap.id = _
  rw [LinearMap.trace_id]

/-- A line, a simple object of the category of vector spaces, has squared norm `1`, over any
field: every isomorphism to the double dual gives the scalar `1`. -/
theorem squaredNorm_vec (V : FGModuleCat.{u} K) [Simple V] : squaredNorm K V = 1 := by
  have h1 : ∀ ψ : V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K), squaredNormOf K ψ = 1 :=
    fun ψ => (squaredNormOf_eq_quantumTrace_mul K ψ).trans
      (fgModuleCat_endScalar_quantumTrace_mul_of_finrank_eq_one K V
        (fgModuleCat_finrank_eq_one_of_simple V) ψ)
  rw [squaredNorm_eq_of_forall K (fgModuleCatDoubleDualIso K V) fun φ => (h1 φ).trans (h1 _).symm,
    h1]

/-- The global dimension of the category of finite-dimensional vector spaces is `1`, over any
field. -/
theorem globalDim_vec : globalDim K (FGModuleCat.{u} K) = 1 := by
  let _ := fgModuleCatSimpleClassUnique K
  rw [globalDim_eq_finsum, finsum_unique]
  exact squaredNorm_vec K _

/-- On the line `ℚ`, the isomorphism to the double dual that is twice the canonical one gives
the scalar `2 · (1 / 2) = 1`, not `2 · 2`. -/
theorem squaredNormOf_two_smul :
    squaredNormOf ℚ ((LinearEquiv.smulOfNeZero ℚ ℚ (2 : ℚ) two_ne_zero).toFGModuleCatIso ≪≫
      fgModuleCatDoubleDualIso ℚ (FGModuleCat.of ℚ ℚ)) = 1 := by
  rw [squaredNormOf_eq_quantumTrace_mul, fgModuleCat_endScalar_quantumTrace_linearEquiv,
    fgModuleCat_endScalar_quantumTrace_rightAdjointMate_linearEquiv, trace_smulOfNeZero,
    trace_smulOfNeZero_symm]
  norm_num

/-- The line `ℚ` has squared norm `1`. -/
theorem squaredNorm_rat_line : squaredNorm ℚ (FGModuleCat.of ℚ ℚ) = 1 :=
  squaredNorm_vec ℚ _

/-- The finite-dimensional complex vector spaces are not a fusion category over the real
numbers, the endomorphisms of the unit object being the complex numbers; their global
dimension over the real numbers is `0`. -/
theorem globalDim_real_complex : globalDim ℝ (FGModuleCat.{0} ℂ) = 0 :=
  globalDim_of_not_isFusion ℝ (FGModuleCat.{0} ℂ) fun h =>
    not_surjective_algebraMap_real_complex
      ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.unit_end).2

end Vec

/-! ### Representations of the group with two elements -/

section Rep

variable (K : Type) [Field K]

/-- Every simple representation of the group `ℤˣ` with two elements has squared norm `1`,
over any field over which these representations form a fusion category: its tensor square is
the trivial representation. -/
theorem squaredNorm_fdRep_intUnits [IsFusion K (FDRep K ℤˣ)] (X : FDRep K ℤˣ) [Simple X] :
    squaredNorm K X = 1 := by
  have h1 : ∀ ψ : X ≅ ((Xᘁ : FDRep K ℤˣ)ᘁ : FDRep K ℤˣ), squaredNormOf K ψ = 1 :=
    fun ψ => (squaredNormOf_eq_quantumTrace_mul K ψ).trans
      (fdRep_intUnits_endScalar_quantumTrace_mul K X ψ)
  rw [squaredNorm_eq_of_forall K
    (PivotalCategoryB.isoOfLeftDualPairing (twistedPairing (Iso.refl (𝟭 (FDRep K ℤˣ))) X))
    fun φ => (h1 φ).trans (h1 _).symm, h1]

/-- The global dimension of the category of representations of the group `ℤˣ` with two
elements over a field in which `2 ≠ 0` is `2`: there are two classes of simple objects, the
trivial line and the sign line, each of squared norm `1`. -/
theorem globalDim_fdRep_intUnits (h2 : (2 : K) ≠ 0) : globalDim K (FDRep K ℤˣ) = 2 := by
  let S : Fin 2 → FDRep K ℤˣ := ![characterLine (1 : ℤˣ →* K), characterLine (intUnitsSign K)]
  have hS : ∀ i, Simple (S i) := fun i => by
    fin_cases i
    · exact characterLine_simple (1 : ℤˣ →* K)
    · exact characterLine_simple (intUnitsSign K)
  have hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · rintro ⟨e⟩
      exact ((characterLine_intUnitsSign_not_iso K h2).false e.symm).elim
    · rintro ⟨e⟩
      exact ((characterLine_intUnitsSign_not_iso K h2).false e).elim
    · exact fun _ => rfl
  have hsurj : ∀ X : FDRep K ℤˣ, Simple X → ∃ i, Nonempty (X ≅ S i) := by
    intro X hX
    rcases fdRep_intUnits_simple_iso K X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have := fdRep_intUnits_isFusion K h2
  rw [globalDim_eq_finsum,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun a => squaredNorm K a.out,
    Fin.sum_univ_two, squaredNorm_fdRep_intUnits K _, squaredNorm_fdRep_intUnits K _]
  exact one_add_one_eq_two

/-- The global dimension of the category of rational representations of the group with two
elements is `2`. -/
theorem globalDim_fdRep_intUnits_rat : globalDim ℚ (FDRep ℚ ℤˣ) = 2 :=
  globalDim_fdRep_intUnits ℚ two_ne_zero

end Rep

/-! ### Representations of a finite group -/

section FiniteGroup

variable (k : Type u) [Field k] [IsAlgClosed k] (G : Type u) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

attribute [local instance] fdRep_isFusion

/-- For a simple representation `X` of a finite group, over an algebraically closed field in
which the order of the group is not zero, every isomorphism of `X` with its double dual gives
the scalar `d₊ d₋ = (dim X)^2`. -/
theorem squaredNormOf_fdRep (X : FDRep k G) [Simple X]
    (ψ : X ≅ ((Xᘁ : FDRep k G)ᘁ : FDRep k G)) :
    squaredNormOf k ψ = (finrank k X : k) ^ 2 := by
  rw [squaredNormOf_eq_quantumTrace_mul]
  exact fdRep_endScalar_quantumTrace_mul k G X ψ

/-- The squared norm of a simple representation of a finite group, over an algebraically closed
field in which the order of the group is not zero, is the square of its dimension. -/
theorem squaredNorm_fdRep (X : FDRep k G) [Simple X] :
    squaredNorm k X = (finrank k X : k) ^ 2 := by
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k X
  rw [squaredNorm_eq_squaredNormOf k X ψ, squaredNormOf_fdRep]

/-- The global dimension of the category of representations of a finite group, over an
algebraically closed field in which the order of the group is not zero, is the order of the
group. -/
theorem globalDim_fdRep : globalDim k (FDRep k G) = (Nat.card G : k) := by
  rw [globalDim_eq_finsum, ← fdRep_finsum_sq_finrank k G]
  exact finsum_congr fun a => squaredNorm_fdRep k G a.out

end FiniteGroup

section Dihedral

attribute [local instance] fdRep_isFusion dihedralThreeRep_simple

/-- The plane representation of the dihedral group of order six, a simple object that is not
invertible, has squared norm `4`. -/
theorem squaredNorm_dihedralThree_plane :
    squaredNorm ℂ (FDRep.of dihedralThreeRep) = 4 := by
  rw [squaredNorm_fdRep ℂ (DihedralGroup 3), dihedralThreeRep_finrank]
  norm_num

/-- The global dimension of the category of complex representations of the dihedral group of
order six is `6`: its simple objects have squared norms `1`, `1` and `4`. -/
theorem globalDim_fdRep_dihedralThree : globalDim ℂ (FDRep ℂ (DihedralGroup 3)) = 6 := by
  rw [globalDim_fdRep ℂ (DihedralGroup 3), Nat.card_eq_fintype_card, DihedralGroup.card]
  norm_num

end Dihedral

end GlobalDimSanity

end TensorCat
