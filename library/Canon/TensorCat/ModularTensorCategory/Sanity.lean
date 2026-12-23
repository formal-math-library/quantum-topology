import Canon.TensorCat.ModularTensorCategory
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PointedSimples
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Tests for modular tensor categories

* The notion is `TensorCat.IsModular`: invertibility of the S-matrix is its non-degeneracy,
  and it does not depend on how the classes of simple objects are enumerated
  (`isModularTensorCategory_iff_isModular`, `isModularTensorCategory_iff_isUnit`,
  `isModularTensorCategory_iff_det_ne_zero`).
* Examples: vector spaces; graded vector spaces of a finite abelian group with an abelian
  3-cocycle whose double braiding is non-degenerate, among them the toric code, the three
  fermion category, and the cyclic group of order `n` with a root of unity `ξ` for which `ξ²`
  has order `n` (for `n = 2` the semion category); the Drinfeld centre of the graded vector
  spaces of a finite group.
* Non-examples: super vector spaces and the graded vector spaces of a non-trivial group with
  trivial braiding, which are pre-modular with a degenerate S-matrix; the three simple objects
  of the pointed category of `ℤ/3` alone, whose S-matrix is invertible but which is not a
  fusion category; rational vector spaces with multiplication by `2` in place of a twist, whose
  S-matrix `(2)` is invertible.
* Properties of the source: `S⁴ = (dim C)²`, `(S T)³ = τ⁻ S²`, `τ⁺ τ⁻ = dim C`, the twists are
  roots of unity, and the criterion that a pre-modular category is modular exactly when its
  dimension is not zero and its Müger centre is trivial.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ModularTensorCategorySanity

open CategoryTheory MonoidalCategory

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A modular tensor category is a modular category in the sense of `TensorCat.IsModular`: a
square matrix over a field is invertible exactly when it is non-degenerate. -/
theorem isModularTensorCategory_iff_isModular :
    IsModularTensorCategory k θ ↔ IsModular k θ := by
  classical
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hF, hS⟩
    refine ⟨Finite.of_fintype _, ?_⟩
    rw [Matrix.nondegenerate_iff_det_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero
  · rintro ⟨hF, hS⟩
    let _ := Fintype.ofFinite (SimpleClass C)
    refine ⟨inferInstance, (Matrix.isUnit_iff_isUnit_det _).2 ?_⟩
    exact isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS)

/-- For any enumeration of the finitely many classes of simple objects: a modular tensor
category is a pre-modular category whose S-matrix has non-zero determinant. -/
theorem isModularTensorCategory_iff_det_ne_zero [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] :
    IsModularTensorCategory k θ ↔ IsPremodular k θ ∧ (sMatrix k θ).det ≠ 0 := by
  rw [isModularTensorCategory_iff_isModular]
  refine and_congr_right fun _ => ⟨fun ⟨_, h⟩ => Matrix.nondegenerate_iff_det_ne_zero.1 h,
    fun h => ⟨Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2 h⟩⟩

/-- For any enumeration of the finitely many classes of simple objects: a modular tensor
category is a pre-modular category whose S-matrix is an invertible matrix. -/
theorem isModularTensorCategory_iff_isUnit [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] :
    IsModularTensorCategory k θ ↔ IsPremodular k θ ∧ IsUnit (sMatrix k θ) := by
  rw [isModularTensorCategory_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- In a modular tensor category some matrix is a two-sided inverse of the S-matrix. -/
theorem exists_mul_eq_one [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (h : IsModularTensorCategory k θ) :
    ∃ M : Matrix (SimpleClass C) (SimpleClass C) k, sMatrix k θ * M = 1 ∧ M * sMatrix k θ = 1 := by
  obtain ⟨u, hu⟩ := ((isModularTensorCategory_iff_isUnit k θ).1 h).2
  exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul]⟩

variable {θ}

/-- In a modular tensor category over an algebraically closed field, `S⁴ = (dim C)²`. -/
theorem sMatrix_pow_four [IsAlgClosed k] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (h : IsModularTensorCategory k θ) :
    sMatrix k θ ^ 4 = premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) :=
  ((isModularTensorCategory_iff_isModular k θ).1 h).sMatrix_pow_four k

/-- In a modular tensor category over an algebraically closed field, `(S T)³ = τ⁻ S²`, with
`T` the diagonal matrix of the inverse twists and `τ⁻` the Gauss sum of the inverse twists. -/
theorem sMatrix_mul_tMatrix_pow_three [IsAlgClosed k] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (h : IsModularTensorCategory k θ) :
    (sMatrix k θ * tMatrix k θ) ^ 3 = gaussSum k θ (-1) • sMatrix k θ ^ 2 :=
  ((isModularTensorCategory_iff_isModular k θ).1 h).sMatrix_mul_tMatrix_pow_three k

/-- In a modular tensor category over an algebraically closed field the product of the two
Gauss sums is the dimension of the category. -/
theorem gaussSum_mul_gaussSum [IsAlgClosed k] (h : IsModularTensorCategory k θ) :
    gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ :=
  ((isModularTensorCategory_iff_isModular k θ).1 h).gaussSum_mul_gaussSum k

/-- In a modular tensor category over an algebraically closed field of characteristic zero the
twist of every simple object is a root of unity. -/
theorem exists_twistScalar_pow_eq_one [IsAlgClosed k] [CharZero k] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (h : IsModularTensorCategory k θ) (a : SimpleClass C) :
    ∃ n : ℕ, 0 < n ∧ twistScalar k θ a.out ^ n = 1 :=
  ((isModularTensorCategory_iff_isModular k θ).1 h).exists_twistScalar_pow_eq_one k a

/-- A pre-modular category whose simple objects have only scalar endomorphisms is a modular
tensor category exactly when its dimension is not zero and its Müger centre is trivial. -/
theorem isModularTensorCategory_iff_hasTrivialMugerCenter (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsModularTensorCategory k θ ↔ premodularDim k θ ≠ 0 ∧ HasTrivialMugerCenter C := by
  rw [isModularTensorCategory_iff_isModular]
  exact isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hC hsplit

end General

section Vec

/-- Finite-dimensional vector spaces with the trivial twist are a modular tensor category:
the S-matrix is the matrix `(1)`. -/
theorem isModularTensorCategory_vec (k : Type u) [Field k] :
    IsModularTensorCategory k (Iso.refl (𝟭 (FGModuleCat.{u} k))) := by
  classical
  let _ := fgModuleCatSimpleClassUnique k
  rw [isModularTensorCategory_iff_det_ne_zero]
  refine ⟨⟨fgModuleCat_isFusion, isRibbon_refl_of_symmetric⟩, ?_⟩
  rw [Matrix.det_unique, sMatrix, fgModuleCat_endScalar_sPairing_refl,
    fgModuleCat_finrank_simpleClass_out]
  simp

/-- For the automorphism of the identity functor of vector spaces that multiplies every object
by the unit `u`, the only entry of the S-matrix is `u`. -/
theorem sMatrix_vec_smulAut (k : Type u) [Field k] (u : kˣ)
    (a b : SimpleClass (FGModuleCat.{u} k)) :
    sMatrix k (smulAut k (FGModuleCat.{u} k) u) a b = u := by
  have h : sPairing (smulAut k (FGModuleCat.{u} k) u) a.out b.out =
      (u : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    rw [← Iso.refl_trans (smulAut k (FGModuleCat.{u} k) u), sPairing, ribbonTrace_trans,
      smulAut_hom_app, Linear.comp_smul, Category.comp_id, ribbonTrace_smul]
    change (u : k) • sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) a.out b.out = _
    rw [fgModuleCat_sPairing_refl, fgModuleCat_finrank_simpleClass_out,
      fgModuleCat_finrank_simpleClass_out]
    simp
  rw [sMatrix, h]
  exact endScalar_smul_id k (fgModuleCat_id_tensorUnit_ne_zero k) _

/-- Multiplication by `2` on rational vector spaces has the invertible S-matrix `(2)`, but it
is not a twist, so vector spaces with it are not a modular tensor category. -/
theorem not_isModularTensorCategory_vec_smulAut :
    ¬ IsModularTensorCategory ℚ (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) := by
  rintro ⟨⟨-, h, -⟩, -⟩
  refine not_isTwist_smulAut (fgModuleCat_id_tensorUnit_ne_zero ℚ) (fun h2 => ?_) h
  have h3 := congrArg Units.val h2
  norm_num at h3

end Vec

section VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃ VecG

attribute [local instance] Pointed.fact_prime_seven

/-- Graded vector spaces of a finite abelian group with an abelian 3-cocycle `(ω, c)` are a
modular tensor category exactly when no element other than `1` has trivial double braiding
`c g h * c h g` with every element `h`. -/
theorem isModularTensorCategory_vecG_iff (k : Type) [Field k] (G : Type) [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G kˣ) :
    IsModularTensorCategory k (VecG.twist ζ) ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [isModularTensorCategory_iff_isModular, isModular_twist_iff]

/-- The toric code, graded vector spaces of `ℤ/2 × ℤ/2` with the braiding `(-1)^(a b')`, is a
modular tensor category over a field in which `2 ≠ 0`. -/
theorem isModularTensorCategory_toric (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsModularTensorCategory k (VecG.twist (toricCocycle k)) :=
  (isModularTensorCategory_vecG_iff k _ _).2 (toricCocycle_nondegenerate h2)

/-- The three fermion category is a modular tensor category over a field in which `2 ≠ 0`. -/
theorem isModularTensorCategory_threeFermion (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    IsModularTensorCategory k (VecG.twist (threeFermionCocycle k)) :=
  (isModularTensorCategory_vecG_iff k _ _).2 (threeFermionCocycle_nondegenerate h2)

/-- Graded vector spaces of the cyclic group of order `n` with the cyclic abelian 3-cocycle of
`ξ`, with braiding `c(a, b) = ξ^(a b)`, are a modular tensor category exactly when `ξ²` has
order `n`; for `n = 2` and `ξ² = -1` this is the semion category. -/
theorem isModularTensorCategory_cyclic_iff (k : Type) [Field k] {n : ℕ} [NeZero n] (ξ : kˣ)
    (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1) :
    IsModularTensorCategory k (VecG.twist (cyclic ξ h₁ h₂)) ↔ orderOf (ξ ^ 2) = n := by
  rw [isModularTensorCategory_iff_isModular, isModular_twist_cyclic_iff]

/-- The graded vector spaces of `ℤ/3` over `ℤ/7` with the braiding `2^(x y)` are a modular
tensor category. -/
theorem isModularTensorCategory_cyclicThree :
    IsModularTensorCategory (ZMod 7) (VecG.twist cyclicThree) :=
  (isModularTensorCategory_iff_isModular _ _).2 isModular_cyclicThree

/-- Super vector spaces, with the Koszul braiding and the parity twist, are pre-modular but
not a modular tensor category: the double braiding of the odd line with everything is
trivial. -/
theorem not_isModularTensorCategory_sVec (k : Type) [Field k] :
    IsPremodular k (VecG.twist (sVecCocycle k)) ∧
      ¬ IsModularTensorCategory k (VecG.twist (sVecCocycle k)) := by
  refine ⟨isPremodular_twist _, fun h => ?_⟩
  have h1 := (isModularTensorCategory_vecG_iff k _ _).1 h (Multiplicative.ofAdd 1) fun g => by
    rw [sVecCocycle_braid, sVecCocycle_braid, ← zsign_add, mul_comm g.toAdd,
      CharTwo.add_self_eq_zero, zsign_zero]
  exact absurd (Multiplicative.ofAdd.injective h1) (by decide)

/-- With the trivial associator and braiding, graded vector spaces of a finite abelian group
with more than one element are not a modular tensor category. -/
theorem not_isModularTensorCategory_vecG_one (k : Type) [Field k] (G : Type) [CommGroup G]
    [Finite G] [Nontrivial G] :
    ¬ IsModularTensorCategory k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) := by
  rw [isModularTensorCategory_vecG_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g fun _ => one_mul 1)

/-- The Drinfeld centre of the graded vector spaces of a finite group `G` with a 3-cocycle, over
an algebraically closed field in which the order of `G` is invertible, is a modular tensor
category. -/
theorem isModularTensorCategory_drinfeldCenter (k : Type u) [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) (hG : (Nat.card G : k) ≠ 0) :
    IsModularTensorCategory k (pivotalTwist (DrinfeldCenter (VecG k ω))
      pivotalIso pivotalIso_naturality) :=
  (isModularTensorCategory_iff_isModular _ _).2 (isModular_pivotalTwist_drinfeldCenter k ω hG)

end VecG

section PointedThree

open Pointed

attribute [local instance] fact_prime_seven

/-- The three simple objects of the pointed category of `ℤ/3` over `ℤ/7` have an invertible
S-matrix, `(4^(x y))`, for the twist of the quadratic form. -/
theorem isUnit_sMatrix_twistThree : IsUnit (sMatrix (ZMod 7) twistThree) := by
  have h : sMatrix (ZMod 7) twistThree =
      (Matrix.of fun x y : ZMod 3 => (4 : ZMod 7) ^ (x.val * y.val)).submatrix
        simpleClassEquiv simpleClassEquiv := by
    funext a c
    rw [twistThree, sMatrix_autOfUnits]
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    generalize simpleClassEquiv a = x
    generalize simpleClassEquiv c = y
    revert x y
    decide
  rw [Matrix.isUnit_iff_isUnit_det, h, Matrix.det_submatrix_equiv_self]
  decide

/-- The simple objects of the pointed category of `ℤ/3` alone, with no direct sums, are not a
fusion category, hence not a modular tensor category, although their S-matrix is invertible. -/
theorem not_isModularTensorCategory_twistThree :
    ¬ IsModularTensorCategory (ZMod 7) twistThree := by
  rintro ⟨⟨hF, -⟩, -⟩
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := ZMod 7) (C := Pointed bicharThree)
  exact not_hasBinaryProduct (⟨0⟩ : Pointed bicharThree) inferInstance

end PointedThree

end ModularTensorCategorySanity

end TensorCat
