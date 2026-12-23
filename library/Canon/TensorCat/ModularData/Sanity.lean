import Canon.TensorCat.ModularData
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the modular data

The pair `TensorCat.modularData k θ = (S, T)` of a modular category is computed on

* the semion category, the graded vector spaces of the group with two elements with twists
  `1` and `i`: `S` has the entry `-1` at the pair of semions and `1` elsewhere, and `T` is
  `diag (1, i)`;
* the graded vector spaces of `ℤ/3` over `ℤ/7` with braiding `2 ^ (x y)`, a modular category
  with simple objects that are not self-dual: `S = (2 ^ (x y))` and `T = diag (2 ^ (x ^ 2))`;
  there `S` is not the matrix `(s_{x, y}) = (2 ^ (2 x y))` and `T` is not the diagonal matrix of
  the inverse twists;
* super vector spaces, a pre-modular category that is not modular, where the matrix of the Hopf
  link invariants has all entries `1` and is singular: there the modular data is the default
  pair of zero matrices.

The general tests are those of the source: in a modular category over an algebraically closed
field the pair satisfies `(S T)³ = τ⁺ S²` and `S⁴ = dim(C)²`, both matrices are invertible, and
exactly one homomorphism from `SL(2, ℤ)` to the projective general linear group sends
`!![0, -1; 1, 0]` to the class of `S` and `!![1, 1; 0, 1]` to the class of `T`; in
characteristic zero `T` has finite order `N`, and the entries of `S` and of `T` lie in the
field generated over `ℚ` by the `N`-th roots of unity.  A pre-modular category is modular
exactly when the first matrix of its modular data is invertible.  The pair is compared with the
S-matrix `(s_{a, b})` and the T-matrix of the inverse twists of EGNO.
-/

namespace TensorCat

namespace ModularDataSanity

universe w v u

open CategoryTheory MonoidalCategory Matrix MatrixGroups

/-! ### The two matrices -/

section Matrices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [DecidableEq (SimpleClass C)]

/-- The modular data of a modular category is the pair of the S-matrix with the dual on its
first index and of the T-matrix of the twists. -/
theorem modularData_eq {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    modularData k θ = (dualSMatrix k θ, twistMatrix k θ) :=
  if_pos h

/-- Outside the domain of the source, for a twist that does not make the category modular, the
modular data is the pair of zero matrices. -/
theorem modularData_eq_zero {θ : 𝟭 C ≅ 𝟭 C} (h : ¬ IsModular k θ) :
    modularData k θ = (0, 0) :=
  if_neg h

/-- In a modular category the entry of the first matrix at the classes `a` and `b` is the entry
`s_{a^*, b}` of the S-matrix at the dual class of `a` and `b`. -/
theorem modularData_fst_apply [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a b : SimpleClass C) :
    (modularData k θ).1 a b = sMatrix k θ (SimpleClass.dual k a) b := by
  rw [modularData_eq k h]
  exact dualSMatrix_apply_eq_sMatrix k θ a b

/-- In a modular category the first matrix is symmetric, and its row and its column at the unit
class consist of the dimensions of the simple objects. -/
theorem modularData_fst_symm [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (a b : SimpleClass C) :
    (modularData k θ).1 a b = (modularData k θ).1 b a ∧
      (modularData k θ).1 (SimpleClass.unit k C) b = ribbonScalarDim k θ b.out ∧
      (modularData k θ).1 a (SimpleClass.unit k C) = ribbonScalarDim k θ a.out := by
  rw [modularData_eq k h]
  exact ⟨h.1.2.dualSMatrix_symm k a b, dualSMatrix_unit_left k θ b,
    h.1.2.dualSMatrix_unit_right k a⟩

/-- In a modular category the second matrix is diagonal, with the twist of a class at its
diagonal entry. -/
theorem modularData_snd_apply {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (a b : SimpleClass C) :
    (modularData k θ).2 a b = if a = b then twistScalar k θ a.out else 0 := by
  rw [modularData_eq k h]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact twistMatrix_apply_self k θ a
  · rw [if_neg hab]
    exact twistMatrix_apply_ne k θ hab

variable [Fintype (SimpleClass C)]

/-- The pair of EGNO.  In a modular category over an algebraically closed field the second
matrix is inverse to the T-matrix of EGNO, the diagonal matrix of the inverse twists, and the
first matrix is the S-matrix `(s_{a, b})` multiplied by the permutation matrix of the duality
of the classes. -/
theorem modularData_eq_egno [IsAlgClosed k] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) :
    (modularData k θ).2 * tMatrix k θ = 1 ∧
      (modularData k θ).1 = ModularData.dualMatrix k (SimpleClass.dual k) * sMatrix k θ := by
  rw [modularData_eq k h]
  exact ⟨twistMatrix_mul_tMatrix k θ (twistScalar_out_ne_zero k θ),
    dualSMatrix_eq_dualMatrix_mul k θ⟩

/-- A pre-modular category is modular exactly when the first matrix of its modular data is
invertible: for a modular category it is the invertible matrix of the Hopf link invariants, and
otherwise it is the zero matrix, indexed by a set that contains the class of the unit object. -/
theorem isModular_iff_isUnit_modularData_fst {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsModular k θ ↔ IsUnit (modularData k θ).1 := by
  have := h.1
  refine ⟨fun hm => ?_, fun hu => ?_⟩
  · rw [modularData_eq k hm]
    exact hm.isUnit_dualSMatrix k
  · by_contra hm
    rw [modularData_eq_zero k hm] at hu
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 hu
    have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
    rw [Matrix.det_zero] at h1
    exact not_isUnit_zero h1

end Matrices

/-! ### The projective representation of the modular group -/

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The relations of the modular group.**  The modular data `(S, T)` of a modular category
over an algebraically closed field satisfies `(S T)³ = τ⁺ S²`, with the Gauss sum `τ⁺` of the
twists, and `S⁴ = dim(C)²`. -/
theorem modularData_relations (h : IsModular k θ) :
    ((modularData k θ).1 * (modularData k θ).2) ^ 3 =
        gaussSum k θ 1 • (modularData k θ).1 ^ 2 ∧
      (modularData k θ).1 ^ 4 =
        premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
  rw [modularData_eq k h]
  exact ⟨h.dualSMatrix_mul_twistMatrix_pow_three k, h.dualSMatrix_pow_four k⟩

/-- **The projective representation.**  The two matrices of the modular data of a modular
category over an algebraically closed field are invertible, and exactly one homomorphism from
`SL(2, ℤ)` to the projective general linear group sends `s = !![0, -1; 1, 0]` to the class of
`S` and `t = !![1, 1; 0, 1]` to the class of `T`. -/
theorem existsUnique_projRep_modularData (h : IsModular k θ) :
    IsUnit (modularData k θ).1 ∧ IsUnit (modularData k θ).2 ∧
      ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k, ∃ A B : GL (SimpleClass C) k,
        (A : Matrix (SimpleClass C) (SimpleClass C) k) = (modularData k θ).1 ∧
        (B : Matrix (SimpleClass C) (SimpleClass C) k) = (modularData k θ).2 ∧
        ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  rw [modularData_eq k h]
  exact ⟨h.isUnit_dualSMatrix k, h.1.isUnit_twistMatrix k,
    h.existsUnique_projRep_dualSMatrix_twistMatrix k⟩

variable [CharZero k]

/-- **Vafa's theorem.**  The T-matrix of the modular data of a modular category over an
algebraically closed field of characteristic zero has finite order. -/
theorem isOfFinOrder_modularData_snd (h : IsModular k θ) :
    IsOfFinOrder (modularData k θ).2 := by
  rw [modularData_eq k h]
  exact h.isOfFinOrder_diagonal_twistScalar k

/-- **The modular data is cyclotomic.**  Let `N` be the order of the T-matrix of a modular
category over an algebraically closed field of characteristic zero.  Every entry of `S` and
every entry of `T` lies in the subfield generated over `ℚ` by the `N`-th roots of unity. -/
theorem modularData_mem_adjoin (h : IsModular k θ) (a b : SimpleClass C) :
    (modularData k θ).1 a b ∈
        IntermediateField.adjoin ℚ {x : k | x ^ orderOf (modularData k θ).2 = 1} ∧
      (modularData k θ).2 a b ∈
        IntermediateField.adjoin ℚ {x : k | x ^ orderOf (modularData k θ).2 = 1} := by
  have := h.1.1
  have h2 : (modularData k θ).2 = twistMatrix k θ := by rw [modularData_eq k h]
  refine ⟨?_, ?_⟩
  · rw [modularData_fst_apply k h, h2]
    exact h.sMatrix_mem_adjoin k _ b
  · rw [modularData_snd_apply k h, h2]
    split_ifs
    · refine IntermediateField.subset_adjoin ℚ _ ?_
      exact (twistMatrix_pow_eq_one_iff k θ _).1 (pow_orderOf_eq_one (twistMatrix k θ)) a
    · exact zero_mem _

end Modular

/-! ### The semion category -/

section Semion

open scoped Classical

/-- **The semion.**  The modular data of the semion category, a modular category with the two
simple objects `1` and `s`: the S-matrix has the entry `-1` at `(s, s)` and `1` elsewhere, the
T-matrix is `diag (1, i)`. -/
theorem modularData_semion (g h : Multiplicative (ZMod 2)) :
    IsModular ℂ (VecG.twist VecG.semion) ∧
      (modularData ℂ (VecG.twist VecG.semion)).1 (VecG.semionClass g) (VecG.semionClass h) =
        (if g = VecG.genTwo ∧ h = VecG.genTwo then -1 else 1) ∧
      (modularData ℂ (VecG.twist VecG.semion)).2 (VecG.semionClass g) (VecG.semionClass h) =
        if g = h then (if g = VecG.genTwo then Complex.I else 1) else 0 := by
  refine ⟨VecG.isModular_semion, ?_, ?_⟩
  · rw [modularData_eq ℂ VecG.isModular_semion]
    exact VecG.endScalar_sPairing_rightDual_semionClass g h
  rw [modularData_snd_apply ℂ VecG.isModular_semion]
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, if_pos rfl, VecG.twistScalar_semionClass]
  · rw [if_neg hgh, if_neg fun h' => hgh (VecG.semionClass_injective h')]

end Semion

/-! ### Super vector spaces -/

section Fermion

open scoped Classical

attribute [local instance] VecG.fintypeFermionClass

/-- **Super vector spaces** are pre-modular and not modular: the matrix of the Hopf link
invariants has all entries `1` and is singular, and the modular data is the default pair of
zero matrices. -/
theorem modularData_fermion :
    ¬ IsModular ℂ (VecG.twist VecG.fermion) ∧
      (∀ a b : VecG.FermionClass, dualSMatrix ℂ (VecG.twist VecG.fermion) a b = 1) ∧
      modularData ℂ (VecG.twist VecG.fermion) = (0, 0) ∧
      ¬ IsUnit (modularData ℂ (VecG.twist VecG.fermion)).1 := by
  refine ⟨VecG.not_isModular_fermion, VecG.endScalar_sPairing_rightDual_fermion,
    modularData_eq_zero ℂ VecG.not_isModular_fermion, ?_⟩
  have : Nonempty VecG.FermionClass := ⟨VecG.simpleClassEquiv ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.fermion) 1⟩
  rw [modularData_eq_zero ℂ VecG.not_isModular_fermion, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_zero]
  exact not_isUnit_zero

end Fermion

/-! ### Graded vector spaces of `ℤ/3` over `ℤ/7` -/

section CyclicThree

open scoped Classical

attribute [local instance] Pointed.fact_prime_seven

/-- **Graded vector spaces of `ℤ/3`** over `ℤ/7` with braiding `2 ^ (x y)`: the modular data
is the pair of `S = (2 ^ (x y))` and `T = diag (2 ^ (x ^ 2))`, relabelled by `ℤ/3`. -/
theorem modularData_cyclicThree :
    modularData (ZMod 7) (VecG.twist VecG.cyclicThree) =
      ((Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (x * y).val).submatrix
          VecG.classEquivThree VecG.classEquivThree,
        (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (x * x).val).submatrix
          VecG.classEquivThree VecG.classEquivThree) := by
  rw [modularData_eq (ZMod 7) VecG.isModular_cyclicThree]
  exact Prod.ext VecG.dualS_cyclicThree VecG.diagonal_twistScalar_cyclicThree

/-- **The conventions matter.**  In the example the first matrix is not the S-matrix
`(s_{x, y})` of EGNO, which is `(2 ^ (2 x y))`, and the second is not the T-matrix of EGNO,
the diagonal matrix `diag (2 ^ (2 x ^ 2))` of the inverse twists. -/
theorem modularData_cyclicThree_ne :
    (modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).1 ≠
        sMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ∧
      (modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).2 ≠
        tMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) := by
  rw [modularData_cyclicThree]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [VecG.sMatrix_cyclicThree] at h
    have h1 := congrFun (congrFun h (VecG.classEquivThree.symm 1)) (VecG.classEquivThree.symm 1)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
    revert h1
    decide
  · rw [tMatrix, VecG.diagonal_inv_twistScalar_cyclicThree] at h
    have h1 := congrFun (congrFun h (VecG.classEquivThree.symm 1)) (VecG.classEquivThree.symm 1)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
    revert h1
    decide

attribute [local instance] VecG.fintypeClassThree

/-- The example is modular, and its modular data satisfies the relations of the modular group
with the scalars `5` and `2`: `(S T)³ = 5 S²` and `S⁴ = 2`. -/
theorem modularData_relations_cyclicThree :
    IsModular (ZMod 7) (VecG.twist VecG.cyclicThree) ∧
      ((modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).1 *
          (modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).2) ^ 3 =
        (5 : ZMod 7) • (modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).1 ^ 2 ∧
      (modularData (ZMod 7) (VecG.twist VecG.cyclicThree)).1 ^ 4 =
        (2 : ZMod 7) • (1 : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) := by
  rw [modularData_eq (ZMod 7) VecG.isModular_cyclicThree]
  exact ⟨VecG.isModular_cyclicThree, VecG.dualS_mul_twist_pow_three_cyclicThree,
    VecG.dualS_pow_four_cyclicThree⟩

end CyclicThree

end ModularDataSanity

end TensorCat
