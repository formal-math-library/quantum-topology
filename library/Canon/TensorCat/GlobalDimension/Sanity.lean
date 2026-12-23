/-
Tests for the global dimension `D` of a spherical fusion category.
-/
import Canon.TensorCat.GlobalDimension
import Canon.TensorCat.GlobalDim
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FDRepSphericalDim
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for the global dimension `D` of a spherical fusion category

* Forms: the sum is finite; it may be taken over any system of representatives of the classes
  of simple objects; over an algebraically closed field it is the global dimension
  `TensorCat.globalDim` of the fusion category and the dimension of the spherical category in the
  sense of Barrett and Westbury, so `D` is a square root of these.
* Properties: the opposite of a global dimension is one, and two global dimensions agree up to
  sign; over an algebraically closed field a global dimension exists, and in characteristic
  zero it is not zero.
* Examples: for vector spaces the global dimensions are `1` and `-1`, and the rational vector
  spaces are a fusion category with a spherical structure for which `1` is one; for the
  vector spaces graded by a finite group `G` they are the square roots of the order of `G`, so
  that the rational vector spaces graded by the group of order two have none and `2` is not
  one; for the spherical structure on these in which the non-trivial line has dimension `-1`
  they are the square roots of `2` again, the dimensions being squared; the complex
  representations of the dihedral group of order six, with simple objects of dimensions `1`,
  `1`, `2`, have the square roots of `6`, not those of the number `3` of classes.
-/

namespace TensorCat

namespace GlobalDimensionSanity

open CategoryTheory MonoidalCategory Module groupCohomology

universe w v u

/-! ### Forms and first properties -/

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
  [IsSpherical C]

/-- The sum is finite: with the classes of simple objects enumerated, `D` is a global dimension
when `D ^ 2` is the sum of the squares of the dimensions of their representatives. -/
theorem isGlobalDimension_iff_sum [Fintype (SimpleClass C)] (D : k) :
    IsGlobalDimension k C D ↔
      D ^ 2 = ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 := by
  unfold IsGlobalDimension
  rw [finsum_eq_sum_of_fintype]

omit [IsSpherical C] in
/-- No default value is reached in a fusion category: the classes of simple objects are
finitely many, so the sum is a finite sum, and the dimension of every object is a multiple of
the identity of the unit object by exactly one scalar, which is its scalar dimension. -/
theorem finite_simpleClass_and_existsUnique_smul_id_eq_dim :
    Finite (SimpleClass C) ∧ ∀ X : C,
      (∃! a : k, a • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X) ∧
        PivotalCategoryB.scalarDim k X • 𝟙 (𝟙_ C) = PivotalCategoryB.dim X := by
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  refine ⟨SimpleClass.finite_of_isFiniteAbelian k C, fun X => ⟨?_, endScalar_smul_id_eq hu _⟩⟩
  obtain ⟨a, ha⟩ := exists_smul_id_eq hu (PivotalCategoryB.dim X)
  refine ⟨a, ha, fun b hb => hu.1 ?_⟩
  rw [algebraMap_end_apply, algebraMap_end_apply, hb, ha]

/-- Any system `S` of representatives of the classes of simple objects may be used for
`Irr(C)`: isomorphic objects have the same dimension. -/
theorem isGlobalDimension_iff_of_representatives (S : SimpleClass C → C)
    (hS : ∀ a, Nonempty (S a ≅ a.out)) (D : k) :
    IsGlobalDimension k C D ↔
      D ^ 2 = ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k (S a) ^ 2 := by
  have h : ∀ a : SimpleClass C, PivotalCategoryB.scalarDim k (S a) ^ 2 =
      PivotalCategoryB.scalarDim k a.out ^ 2 := fun a => by
    rw [PivotalCategoryB.scalarDim_eq_of_iso k (hS a).some]
  unfold IsGlobalDimension
  rw [finsum_congr h]

/-- Over an algebraically closed field, `D` is a global dimension exactly when `D ^ 2` is the
global dimension `TensorCat.globalDim` of the fusion category, the sum of the squared norms of
the simple objects: in a spherical category the squared norm of a simple object is the square
of its dimension. -/
theorem isGlobalDimension_iff_sq_eq_globalDim [IsAlgClosed k] (D : k) :
    IsGlobalDimension k C D ↔ D ^ 2 = globalDim k C := by
  rw [globalDim_eq_categoryDim]
  rfl

variable {k C}

/-- The opposite of a global dimension is a global dimension. -/
theorem IsGlobalDimension.neg {D : k} (h : IsGlobalDimension k C D) :
    IsGlobalDimension k C (-D) := by
  unfold IsGlobalDimension at h ⊢
  rw [neg_sq, h]

/-- Two global dimensions agree up to sign. -/
theorem IsGlobalDimension.eq_or_eq_neg {D D' : k} (h : IsGlobalDimension k C D)
    (h' : IsGlobalDimension k C D') : D' = D ∨ D' = -D :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (h'.trans h.symm)

variable (k C)

/-- Over an algebraically closed field a global dimension exists. -/
theorem exists_isGlobalDimension [IsAlgClosed k] : ∃ D : k, IsGlobalDimension k C D :=
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

variable {k C}

/-- **Etingof–Nikshych–Ostrik.** Over an algebraically closed field of characteristic zero, a
global dimension is not zero. -/
theorem IsGlobalDimension.ne_zero [IsAlgClosed k] [CharZero k] {D : k}
    (h : IsGlobalDimension k C D) : D ≠ 0 := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rintro rfl
  rw [isGlobalDimension_iff_sum] at h
  have hsum : ∑ a : SimpleClass C,
      endScalar k (quantumTraceB (PivotalCategoryB.pivotalIso a.out).hom) *
        endScalar k (quantumTraceB ((PivotalCategoryB.pivotalIso a.out).invᘁ)) =
      ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 :=
    Finset.sum_congr rfl fun a _ => by
      rw [← squaredNormOf_pivotalIso k a.out, squaredNormOf_eq]
  refine sum_endScalar_quantumTrace_mul_ne_zero k
    (fun a : SimpleClass C => PivotalCategoryB.pivotalIso a.out) ?_
  rw [hsum, ← h]
  norm_num

end General

/-- Over an algebraically closed field, `D` is a global dimension of the spherical fusion category
`C` exactly when `D ^ 2` is the dimension of the additive spherical category `C` in the sense of
Barrett and Westbury. -/
theorem isGlobalDimension_iff_sq_eq_categoryDim (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C] [PivotalCategoryB C]
    [IsAdditiveSpherical k C] (D : k) :
    IsGlobalDimension k C D ↔ D ^ 2 = IsAdditiveSpherical.categoryDim k C := by
  rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass]
  rfl

/-! ### Examples -/

section Vec

variable (K : Type u) [Field K]

/-- Finite-dimensional vector spaces, with any pivotal structure: there is one class of simple
objects, of dimension `1`, and the global dimensions are `1` and `-1`. -/
theorem isGlobalDimension_vec_iff [IsFusion K (FGModuleCat.{u} K)]
    [PivotalCategoryB (FGModuleCat.{u} K)] [IsSpherical (FGModuleCat.{u} K)] (D : K) :
    IsGlobalDimension K (FGModuleCat.{u} K) D ↔ D = 1 ∨ D = -1 := by
  let _ := fgModuleCatSimpleClassUnique K
  rw [isGlobalDimension_iff_sum, Fintype.sum_unique, fgModuleCat_scalarDim,
    fgModuleCat_finrank_simpleClass_out, Nat.cast_one, one_pow, ← one_pow (M := K) 2,
    sq_eq_sq_iff_eq_or_eq_neg, one_pow]

/-- The source's example: `1` is a global dimension of the rational vector spaces. -/
theorem isGlobalDimension_vec_rat_one [IsFusion ℚ (FGModuleCat.{0} ℚ)]
    [PivotalCategoryB (FGModuleCat.{0} ℚ)] [IsSpherical (FGModuleCat.{0} ℚ)] :
    IsGlobalDimension ℚ (FGModuleCat.{0} ℚ) 1 :=
  (isGlobalDimension_vec_iff ℚ 1).2 (Or.inl rfl)

/-- The source's example with nothing assumed: the rational vector spaces are a fusion
category, their symmetry gives a spherical structure, and for it `1` is a global dimension and
`2` is not. -/
theorem exists_isSpherical_fgModuleCat_rat_isGlobalDimension_one :
    ∃ (hF : IsFusion ℚ (FGModuleCat.{0} ℚ)) (P : PivotalCategoryB (FGModuleCat.{0} ℚ))
      (hP : @IsSpherical (FGModuleCat.{0} ℚ) _ _ _ P),
      @IsGlobalDimension ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ hF P hP 1 ∧
        ¬ @IsGlobalDimension ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ hF P hP 2 := by
  let hF : IsFusion ℚ (FGModuleCat.{0} ℚ) := fgModuleCat_isFusion
  let P : PivotalCategoryB (FGModuleCat.{0} ℚ) :=
    twistPivotal (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) isTwist_refl_of_symmetric
  have hP : IsSpherical (FGModuleCat.{0} ℚ) :=
    isSpherical_twistPivotal isRibbon_refl_of_symmetric
  refine ⟨hF, P, hP, (isGlobalDimension_vec_iff ℚ 1).2 (Or.inl rfl), fun h => ?_⟩
  rcases (isGlobalDimension_vec_iff ℚ 2).1 h with h | h <;> norm_num at h

end Vec

section Graded

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)

/-- The vector spaces graded by a finite group `G`, with the associator of a 3-cocycle: the
simple objects are the `|G|` lines, of dimension `1`, and the global dimensions are the square
roots of the order of `G`. -/
theorem isGlobalDimension_vecG_iff (D : k) :
    IsGlobalDimension k (VecG k ω) D ↔ D ^ 2 = (Nat.card G : k) := by
  unfold IsGlobalDimension
  rw [VecG.finsum_comp_scalarDim_out_eq_card fun x => x ^ 2, one_pow, mul_one]

/-- The same spaces with the spherical structure twisted by a character `χ` of `G` with values
`1` and `-1`: the line of degree `g` has dimension `χ g`, and the global dimensions are again
the square roots of the order of `G`, the dimensions being squared. -/
theorem isGlobalDimension_characterPivotal_iff (χ : G →* kˣ) (hχ : ∀ g, χ g * χ g = 1)
    (D : k) :
    @IsGlobalDimension k _ (VecG k ω) _ _ _ _ _ _ (VecG.characterPivotal χ)
        (VecG.isSpherical_characterPivotal_of_sq_eq_one χ hχ) D ↔
      D ^ 2 = (Nat.card G : k) := by
  have := Fintype.ofFinite G
  have h1 : ∀ g : G, ((((χ g)⁻¹ : kˣ) : k)) ^ 2 = 1 := fun g => by
    rw [← Units.val_pow_eq_pow_val, inv_pow, sq, hχ g, inv_one, Units.val_one]
  change D ^ 2 = ∑ᶠ a : SimpleClass (VecG k ω),
    (@PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (VecG.characterPivotal χ) a.out) ^ 2 ↔ _
  rw [VecG.finsum_comp_characterPivotal_scalarDim_out χ fun x => x ^ 2, finsum_congr h1,
    finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

end Graded

section ZModTwo

/-- For the rational vector spaces graded by the group of order two, `2`, the sum of the
squares of the dimensions, is not a global dimension. -/
theorem not_isGlobalDimension_vecG_zmodTwo_two :
    ¬ IsGlobalDimension ℚ (VecG ℚ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) 2 := by
  rw [isGlobalDimension_vecG_iff, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card]
  norm_num

/-- The rational vector spaces graded by the group of order two have no global dimension: `2`
has no rational square root. Over an algebraically closed field there is one. -/
theorem not_exists_isGlobalDimension_vecG_zmodTwo_rat :
    ¬ ∃ D : ℚ,
      IsGlobalDimension ℚ (VecG ℚ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) D := by
  rintro ⟨D, hD⟩
  rw [isGlobalDimension_vecG_iff, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card] at hD
  have h2 : (D : ℝ) ^ 2 = 2 := by exact_mod_cast hD
  refine irrational_sqrt_two ⟨|D|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h2]

/-- The complex vector spaces graded by the group of order two have the global dimension
`√2`. -/
theorem isGlobalDimension_vecG_zmodTwo_sqrt_two
    (ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) :
    IsGlobalDimension ℂ (VecG ℂ ω) ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [isGlobalDimension_vecG_iff, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The rational vector spaces graded by the group of order two, with the spherical structure
of the sign character, in which the non-trivial line has dimension `-1`: the global dimensions
are the square roots of `(1) ^ 2 + (-1) ^ 2 = 2`, not those of `1 + (-1) = 0`. -/
theorem isGlobalDimension_characterPivotal_toricSignChar_iff (D : ℚ) :
    @IsGlobalDimension ℚ _ (VecG ℚ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ))
        _ _ _ _ _ _ (VecG.characterPivotal (VecG.toricSignChar ℚ))
        (VecG.isSpherical_characterPivotal_of_sq_eq_one _ (VecG.toricSignChar_mul_self ℚ)) D ↔
      D ^ 2 = 2 := by
  rw [isGlobalDimension_characterPivotal_iff _ _ (VecG.toricSignChar_mul_self ℚ),
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

end ZModTwo

section Dihedral

/-- With nothing assumed: the complex representations of the dihedral group of order six are a
fusion category with a spherical structure, that of the symmetry, for which the simple objects
have dimensions `1`, `1` and `2`; its global dimensions are the square roots of
`1 + 1 + 4 = 6`. -/
theorem exists_isSpherical_fdRep_dihedralThree_isGlobalDimension_iff :
    ∃ (hF : IsFusion ℂ (FDRep ℂ (DihedralGroup 3)))
      (P : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)))
      (hP : @IsSpherical (FDRep ℂ (DihedralGroup 3)) _ _ _ P),
      ∀ D : ℂ, @IsGlobalDimension ℂ _ (FDRep ℂ (DihedralGroup 3)) _ _ _ _ _ hF P hP D ↔
        D ^ 2 = 6 := by
  have hF : IsFusion ℂ (FDRep ℂ (DihedralGroup 3)) := fdRep_isFusion ℂ (DihedralGroup 3)
  refine ⟨hF, twistPivotal (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) isTwist_refl_of_symmetric,
    isSpherical_twistPivotal isRibbon_refl_of_symmetric, fun D => ?_⟩
  change D ^ 2 = ∑ᶠ a : SimpleClass (FDRep ℂ (DihedralGroup 3)),
    (@PivotalCategoryB.scalarDim _ _ _ _ ℂ _ _ _
      (twistPivotal (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) isTwist_refl_of_symmetric)
      a.out) ^ 2 ↔ _
  rw [fdRep_dihedralThree_finsum_scalarDim fun x => x ^ 2]
  norm_num

end Dihedral

end GlobalDimensionSanity

end TensorCat
