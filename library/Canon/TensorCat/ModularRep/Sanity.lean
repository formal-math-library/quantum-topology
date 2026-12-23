import Canon.TensorCat.ModularRep
import Canon.TensorCat.Verlinde
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.PointedThree
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricDoubleModularData
import Canon.Lemmas.TensorCat.VecG.ToricModularData
import Canon.Lemmas.QuantumSl2.IsingModularData
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.Lemmas.TensorCat.ModularityCriterion
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the T-matrix and the S-matrix of Rowell and Wang

The T-matrix `TensorCat.twistMatrix` is the diagonal matrix of the twists; the S-matrix
`TensorCat.dualSMatrix` has the entries `s_{a^*, b}`, the traces of the double braiding of the
dual of `a` with `b`.

The first example is the toric code, the Drinfeld centre of the complex vector spaces graded
by the group with two elements: it is modular, its four classes of simple objects are labelled
by `ℤ/2 × ℤ/2`, its T-matrix is `diag (1, 1, 1, -1)`, of order two, and its S-matrix has the
entries `(-1) ^ (s₁ t₂ + s₂ t₁)`.  The model of the toric code on the vector spaces graded by
`ℤ/2 × ℤ/2` has the same two matrices.

The second example is the quotient category of quantum `sl₂` at a sixteenth root of unity `s`,
a modular category with the fusion rules of the Ising category, whose objects are not all
invertible: its T-matrix is `diag (1, s ^ 3, -1)`, of order sixteen, and its S-matrix has the
rows `(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`, where `d`, with `d ^ 2 = 2`, is the dimension of
the fundamental object; over the complex numbers, for `s = exp (2 π i / 16)`, `d = √2`.

The third example is the semion category: graded vector spaces over `ℂ` on the group with two
elements, with associator scalar `-1` and braiding scalar `i` on the generator.  It is modular,
its T-matrix is `diag (1, i)`, of order four, and its S-matrix has the entries `1, 1, 1, -1`.
Super vector spaces, with braiding scalar `-1`, are not modular: all entries of their S-matrix
are `1` and the matrix is singular.

The fourth example is the category of graded vector spaces of `ℤ/3` over the field `ℤ/7` with
the cyclic abelian 3-cocycle of `2`, whose braiding scalars are `2 ^ (x y)`, and the twist
`θ_x = 2 ^ (x ^ 2)`: it is modular, its matrices are `(s_{x^*, y}) = (2 ^ (x y))` and
`T = diag (2 ^ (x ^ 2))`, and the T-matrix has order three.  Here the duality `x ↦ -x` is not
the identity, and the matrix `(s_{x, y}) = (2 ^ (2 x y))` without the dual is another matrix.

Over the complex numbers, with `ω = exp (2 π i / 3)` in the place of `2`, the graded vector
spaces of `ℤ/3` have the matrices `(s_{x^*, y}) = (ω ^ (x y))` and `T = diag (1, ω, ω)`.

The skeletal pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` has the same two matrices
but no zero object, so that it is not a fusion category.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ModularRepSanity

universe w v u

open CategoryTheory MonoidalCategory Matrix MatrixGroups Pointed groupCohomology

/-! ### The T-matrix -/

section TwistMatrix

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DecidableEq (SimpleClass C)]

/-- The T-matrix is diagonal. -/
theorem twistMatrix_apply_of_ne (θ : 𝟭 C ≅ 𝟭 C) {a b : SimpleClass C} (h : a ≠ b) :
    twistMatrix k θ a b = 0 :=
  twistMatrix_apply_ne k θ h

/-- Over an algebraically closed field, the diagonal entry of the T-matrix at the class of a
simple object `X` is the scalar by which the twist acts on `X` itself: the entry does not
depend on the representative of the class. -/
theorem twistMatrix_smul_id [IsAlgClosed k] [IsLocallyFinite k C] (θ : 𝟭 C ≅ 𝟭 C) (X : C)
    [Simple X] :
    twistMatrix k θ (SimpleClass.mk X) (SimpleClass.mk X) • 𝟙 X = θ.hom.app X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [twistMatrix_apply_self, twistScalar_eq_of_iso k θ e]
  exact twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k X)

/-- The T-matrix of EGNO, with the inverse twists, is the entrywise inverse of the T-matrix. -/
theorem tMatrix_eq_map_inv_twistMatrix (θ : 𝟭 C ≅ 𝟭 C) :
    tMatrix k θ = (twistMatrix k θ).map fun x => x⁻¹ :=
  tMatrix_eq_map_twistMatrix k θ

/-- A power of the T-matrix is the identity exactly when that power of every twist is `1`: the
order of the T-matrix is the least common multiple of the orders of the twists. -/
theorem twistMatrix_pow_eq_one_iff_twists [Fintype (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (n : ℕ) :
    twistMatrix k θ ^ n = 1 ↔ ∀ a : SimpleClass C, twistMatrix k θ a a ^ n = 1 := by
  rw [twistMatrix_pow_eq_one_iff]
  exact forall_congr' fun a => by rw [twistMatrix_apply_self]

/-- Over a field of characteristic zero the entries of the T-matrix lie in the field generated by
the `N`-th roots of unity, `N` being the order of the T-matrix. -/
theorem twistMatrix_mem_adjoin_orderOf_twistMatrix [CharZero k] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (a b : SimpleClass C) :
    twistMatrix k θ a b ∈
      IntermediateField.adjoin ℚ {x : k | x ^ orderOf (twistMatrix k θ) = 1} := by
  by_cases h : a = b
  · subst h
    refine IntermediateField.subset_adjoin ℚ _ ?_
    exact (twistMatrix_pow_eq_one_iff_twists k θ _).mp (pow_orderOf_eq_one _) a
  · rw [twistMatrix_apply_ne k θ h]
    exact zero_mem _

variable [MonoidalCategory C] [BraidedCategory C]

/-- The entry of the T-matrix at the class of the unit object of a fusion category is `1`. -/
theorem twistMatrix_unit [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) :
    twistMatrix k θ (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 := by
  rw [twistMatrix_apply_self]
  exact h.twistScalar_unit_out k

variable [RightRigidCategory C]

/-- For a ribbon structure on a fusion category, a class and its dual class have the same entry
of the T-matrix. -/
theorem twistMatrix_dual [IsAlgClosed k] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a : SimpleClass C) :
    twistMatrix k θ (SimpleClass.dual k a) (SimpleClass.dual k a) = twistMatrix k θ a a := by
  rw [twistMatrix_apply_self, twistMatrix_apply_self]
  exact h.twistScalar_dual_out k a

/-- The trace of the twist of a simple object of a fusion category over an algebraically closed
field, the invariant of the unknot with one kink, is the entry of the T-matrix times the
dimension. -/
theorem ribbonTrace_twist_eq_twistMatrix_smul [IsAlgClosed k] [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C)
    (a : SimpleClass C) :
    ribbonTrace θ (θ.hom.app a.out) = twistMatrix k θ a a • ribbonDim θ a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [twistMatrix_apply_self]
  conv_lhs => rw [← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)]
  exact ribbonTrace_smul θ _ _

variable [Fintype (SimpleClass C)]

/-- In a pre-modular category over an algebraically closed field the T-matrix is invertible, and
its inverse is the T-matrix of EGNO. -/
theorem twistMatrix_mul_tMatrix_of_isPremodular [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) : twistMatrix k θ * tMatrix k θ = 1 := by
  have := h.1
  exact twistMatrix_mul_tMatrix k θ (twistScalar_out_ne_zero k θ)

/-- Vafa's theorem: in a modular category over an algebraically closed field of characteristic
zero the T-matrix has finite order. -/
theorem isOfFinOrder_twistMatrix [IsAlgClosed k] [CharZero k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) : IsOfFinOrder (twistMatrix k θ) :=
  h.isOfFinOrder_diagonal_twistScalar k

/-- In a modular category over an algebraically closed field, the matrix `S' = (s_{a^*, b})` and
the T-matrix satisfy the relation `(S' T)³ = c S'²` of the modular group up to a scalar. -/
theorem dualS_mul_twistMatrix_pow_three [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    ∃ c : k, ((Matrix.of fun a b : SimpleClass C => endScalar k (sPairing θ (a.out)ᘁ b.out)) *
        twistMatrix k θ) ^ 3 =
      c • (Matrix.of fun a b : SimpleClass C => endScalar k (sPairing θ (a.out)ᘁ b.out)) ^ 2 :=
  ⟨gaussSum k θ 1, h.dualSMatrix_mul_twistMatrix_pow_three k⟩

/-- In a modular category over an algebraically closed field of characteristic zero the entries
of the S-matrix lie in the field generated by the `N`-th roots of unity, `N` being the order of
the T-matrix. -/
theorem sMatrix_mem_adjoin_orderOf_twistMatrix [IsAlgClosed k] [CharZero k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) (a b : SimpleClass C) :
    sMatrix k θ a b ∈ IntermediateField.adjoin ℚ {x : k | x ^ orderOf (twistMatrix k θ) = 1} :=
  h.sMatrix_mem_adjoin k a b

/-- For a modular category over the complex numbers, with the pivotal structure of its twist,
the Frobenius–Schur exponent is the order of the T-matrix. -/
theorem exponent_eq_orderOf_twistMatrix {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    FrobeniusSchur.exponent ℂ C = orderOf (twistMatrix ℂ θ) :=
  FrobeniusSchur.exponent_eq_orderOf_diagonal_twistScalar h

/-- The formula of Bantay, Ng and Schauenburg for the Frobenius–Schur indicators of the simple
objects of a modular category over the complex numbers, in terms of the entries `θ_x` of the
T-matrix: `ν_n(X_c) = (1 / dim C) ∑_{x,y} N_{x,y}^c d_x d_y (θ_x / θ_y)^n` for `n ≥ 1`. -/
theorem indicator_eq_sum_twistMatrix {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (c : SimpleClass C)
    (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    FrobeniusSchur.indicator ℂ (n + 1) c.out =
      (premodularDim ℂ θ)⁻¹ * ∑ x : SimpleClass C, ∑ y : SimpleClass C,
        (fusionCoeff ℂ x.out y.out c.out : ℂ) *
          (ribbonScalarDim ℂ θ x.out * ribbonScalarDim ℂ θ y.out) *
            (twistMatrix ℂ θ x x / twistMatrix ℂ θ y y) ^ (n + 1) := by
  simp only [twistMatrix_apply_self]
  rw [← h.1.sum_fusionCoeff_twist_reindex ℂ (n + 1) c,
    ← FrobeniusSchur.premodularDim_mul_indicator ℂ h c.out n,
    inv_mul_cancel_left₀ (h.premodularDim_ne_zero ℂ)]

end TwistMatrix
/-! ### The S-matrix with a dual in its first index -/

section DualSMatrix

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a fusion category the entry at the classes of `a` and `b` is the entry of the S-matrix
`(s_{x, y})` of EGNO at the dual class of `a` and the class of `b`. -/
theorem dualSMatrix_eq_sMatrix_dual [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (a b : SimpleClass C) :
    dualSMatrix k θ a b = sMatrix k θ (SimpleClass.dual k a) b :=
  dualSMatrix_apply_eq_sMatrix k θ a b

/-- The entry at the classes of two simple objects `X` and `Y` of a fusion category is the
scalar of the trace of the double braiding of the dual of `X` with `Y`: the entry does not
depend on the representatives of the two classes, nor on the choice of the dual. -/
theorem dualSMatrix_smul_id [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) [Simple X] [Simple Y] :
    dualSMatrix k θ (SimpleClass.mk X) (SimpleClass.mk Y) • 𝟙 (𝟙_ C) = sPairing θ Xᘁ Y := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Y
  let p : ExactPairing (SimpleClass.mk X).out Xᘁ := exactPairingCongrLeft e
  have e₂ : ((SimpleClass.mk X).out)ᘁ ≅ Xᘁ := rightDualIso inferInstance p
  rw [dualSMatrix_apply, sPairing_congr θ e₂ e']
  exact endScalar_smul_id_eq (IsFusion.unit_end (k := k) (C := C)) _

/-- The S-matrix is symmetric for a ribbon structure on a fusion category. -/
theorem dualSMatrix_transpose [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) :
    (dualSMatrix k θ)ᵀ = dualSMatrix k θ := by
  ext a b
  exact h.dualSMatrix_symm k b a

/-- For a ribbon structure on a fusion category the dual may be put on the second index, or
on neither index if both classes are replaced by their duals: `s_{a^*, b} = s_{a, b^*}` and
`s_{a^{**}, b^*} = s_{a^*, b}`. -/
theorem dualSMatrix_dual [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (a b : SimpleClass C) :
    dualSMatrix k θ a b = sMatrix k θ a (SimpleClass.dual k b) ∧
      dualSMatrix k θ (SimpleClass.dual k a) (SimpleClass.dual k b) = dualSMatrix k θ a b := by
  refine ⟨h.dualSMatrix_apply_eq_sMatrix_dual_right k a b, ?_⟩
  rw [dualSMatrix_apply_eq_sMatrix, dualSMatrix_apply_eq_sMatrix, h.sMatrix_dual_dual k]

/-- The row and the column of the unit class consist of the dimensions of the simple objects,
`S_{0, a} = S_{a, 0} = d_a`, and the matrix is not normalised: `S_{0, 0} = 1`. -/
theorem dualSMatrix_unit [IsAlgClosed k] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a : SimpleClass C) :
    dualSMatrix k θ (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out ∧
      dualSMatrix k θ a (SimpleClass.unit k C) = ribbonScalarDim k θ a.out ∧
      dualSMatrix k θ (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 :=
  ⟨dualSMatrix_unit_left k θ a, h.dualSMatrix_unit_right k a, by
    rw [dualSMatrix_unit_left, ribbonScalarDim_unit_out k θ h.1]⟩

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- A pre-modular category is modular exactly when its S-matrix is invertible. -/
theorem isModular_iff_isUnit_dualSMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsModular k θ ↔ IsUnit (dualSMatrix k θ) := by
  have := h.1
  rw [isUnit_dualSMatrix_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← Matrix.nondegenerate_iff_det_ne_zero]
  exact ⟨fun hm => hm.2.2, fun hn => ⟨h, inferInstance, hn⟩⟩

end DualSMatrix

/-! ### The relations of the modular group -/

section Relations

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a modular category over an algebraically closed field the S-matrix and the T-matrix
satisfy the first relation of the modular group up to the Gauss sum `τ⁺ = ∑ θ_a d_a²` of the
twists: `(S T)³ = τ⁺ S²`. -/
theorem dualSMatrix_mul_twistMatrix_pow_three {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    (dualSMatrix k θ * twistMatrix k θ) ^ 3 = gaussSum k θ 1 • dualSMatrix k θ ^ 2 :=
  h.dualSMatrix_mul_twistMatrix_pow_three k

/-- In a modular category over an algebraically closed field the square of the S-matrix is
the dimension `∑ d_a²` of the category times the permutation matrix of the duality `a ↦ a^*`
of the classes of simple objects. -/
theorem dualSMatrix_sq [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    dualSMatrix k θ ^ 2 = premodularDim k θ •
      Matrix.of fun a b : SimpleClass C => if a = SimpleClass.dual k b then (1 : k) else 0 := by
  have hr := h.1.2
  have hdual := SimpleClass.dual_involutive (C := C) k
  have hSS := ModularData.S_mul_S_eq_smul_dualMatrix (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) hdual
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  rw [sq]
  nth_rewrite 1 [hr.dualSMatrix_eq_mul_dualMatrix k]
  rw [dualSMatrix_eq_dualMatrix_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (sMatrix k θ),
    ModularData.dualMatrix_mul_self hdual, Matrix.one_mul, hSS,
    IsPremodular.premodularDim_eq_sum k h.1]
  rfl

/-- In a modular category over an algebraically closed field the fourth power of the S-matrix
is the square of the dimension of the category. -/
theorem dualSMatrix_pow_four {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    dualSMatrix k θ ^ 4 =
      premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) :=
  h.dualSMatrix_pow_four k

/-- In a modular category over an algebraically closed field the S-matrix is, up to the
dimension of the category, the inverse of the S-matrix `(s_{a, b})` of EGNO. -/
theorem sMatrix_mul_dualSMatrix {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    sMatrix k θ * dualSMatrix k θ =
      premodularDim k θ • (1 : Matrix (SimpleClass C) (SimpleClass C) k) :=
  h.sMatrix_mul_dualSMatrix k

/-- Müger's criterion: the S-matrix of a pre-modular category over an algebraically closed
field is invertible exactly when the dimension of the category is not zero and no simple
object other than the unit object has trivial double braiding with all objects. -/
theorem isUnit_dualSMatrix_iff_hasTrivialMugerCenter {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) :
    IsUnit (dualSMatrix k θ) ↔ premodularDim k θ ≠ 0 ∧ HasTrivialMugerCenter C := by
  have := h.1
  rw [← isModular_iff_isUnit_dualSMatrix k h]
  exact isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X

/-- In a modular category over an algebraically closed field of characteristic zero the entries
of the S-matrix lie in the field generated by the `N`-th roots of unity, `N` being the order of
the T-matrix. -/
theorem dualSMatrix_mem_adjoin_orderOf_twistMatrix [CharZero k] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) (a b : SimpleClass C) :
    dualSMatrix k θ a b ∈
      IntermediateField.adjoin ℚ {x : k | x ^ orderOf (twistMatrix k θ) = 1} := by
  have := h.1.1
  rw [dualSMatrix_apply_eq_sMatrix]
  exact h.sMatrix_mem_adjoin k _ b

/-- The Verlinde formula: in a modular category over an algebraically closed field the fusion
multiplicities are given by the S-matrix,
`N_{ij}^l = (1 / dim C) ∑_r S_{ir} S_{jr} S_{l^* r} / S_{0r}`. -/
theorem fusionCoeff_eq_sum_dualSMatrix [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (i j l : SimpleClass C) :
    (fusionCoeff k i.out j.out l.out : k) = (premodularDim k θ)⁻¹ *
      ∑ r : SimpleClass C, dualSMatrix k θ i r * dualSMatrix k θ j r *
        dualSMatrix k θ (SimpleClass.dual k l) r / dualSMatrix k θ (SimpleClass.unit k C) r := by
  have hr := h.1.2
  have hdual := SimpleClass.dual_involutive (C := C) k
  have hV := ModularData.verlinde (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) hdual
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1) i j l
  rw [← IsPremodular.premodularDim_eq_sum k h.1] at hV
  rw [eq_inv_mul_iff_mul_eq₀ (h.premodularDim_ne_zero k), ← hV]
  refine (Fintype.sum_equiv hdual.toPerm _ _ fun r => ?_)
  change _ = dualSMatrix k θ i (SimpleClass.dual k r) *
      dualSMatrix k θ j (SimpleClass.dual k r) *
      dualSMatrix k θ (SimpleClass.dual k l) (SimpleClass.dual k r) /
      dualSMatrix k θ (SimpleClass.unit k C) (SimpleClass.dual k r)
  rw [hr.dualSMatrix_apply_eq_sMatrix_dual_right k i,
    hr.dualSMatrix_apply_eq_sMatrix_dual_right k j,
    hr.dualSMatrix_apply_eq_sMatrix_dual_right k (SimpleClass.dual k l),
    dualSMatrix_unit_left, hdual r, sMatrix_symm k θ i, sMatrix_symm k θ j,
    sMatrix_symm k θ (SimpleClass.dual k l), hr.ribbonScalarDim_dual_out k r]

/-- The columns of the S-matrix are simultaneous eigenvectors of the fusion matrices: for a
ribbon structure on a braided fusion category over an algebraically closed field, the column
of the class `r` is an eigenvector of the fusion matrix `N_a`, whose entry in row `l` and column
`j` is `N_{aj}^l`, with the eigenvalue `S_{a^*, r} / S_{0, r}`. -/
theorem fusionMatrix_mul_dualSMatrix [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (a : SimpleClass C) :
    fusionMatrix k k a * dualSMatrix k θ = dualSMatrix k θ *
      Matrix.diagonal fun r => dualSMatrix k θ (SimpleClass.dual k a) r /
        dualSMatrix k θ (SimpleClass.unit k C) r := by
  ext l r
  have hd := ribbonScalarDim_ne_zero k θ (SimpleClass.dual k r).out
  have hS := sMatrix_mul_sMatrix k θ h.1 (SimpleClass.dual k r) l (SimpleClass.dual k a)
  rw [Matrix.mul_apply, Matrix.mul_diagonal, h.dualSMatrix_apply_eq_sMatrix_dual_right k l r,
    h.dualSMatrix_apply_eq_sMatrix_dual_right k (SimpleClass.dual k a) r, dualSMatrix_unit_left,
    ← h.ribbonScalarDim_dual_out k r, sMatrix_symm k θ l, sMatrix_symm k θ (SimpleClass.dual k a),
    ← mul_div_assoc, hS, mul_div_cancel_left₀ _ hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h.dualSMatrix_apply_eq_sMatrix_dual_right k j r, sMatrix_symm k θ j,
    show fusionMatrix k k a l j = (fusionCoeff k a.out j.out l.out : k) from rfl,
    fusionCoeff_comm k a.out j.out l.out, SimpleClass.fusionCoeff_dual_frobenius k j a l]

/-- In a modular category over an algebraically closed field the S-matrix diagonalises all the
fusion matrices: `S⁻¹ N_a S` is the diagonal matrix of the values `S_{a^*, r} / S_{0, r}`. -/
theorem inv_dualSMatrix_mul_fusionMatrix_mul_dualSMatrix [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) (a : SimpleClass C) :
    (dualSMatrix k θ)⁻¹ * fusionMatrix k k a * dualSMatrix k θ =
      Matrix.diagonal fun r => dualSMatrix k θ (SimpleClass.dual k a) r /
        dualSMatrix k θ (SimpleClass.unit k C) r := by
  have hu : IsUnit (dualSMatrix k θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isModular_iff_isUnit_dualSMatrix k h.1).mp h)
  rw [Matrix.mul_assoc, fusionMatrix_mul_dualSMatrix k h.1.2 a, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end Relations

/-! ### The toric code -/

section ToricCode

open scoped Classical

/-- The modular data of the toric code, the Drinfeld centre of the complex vector spaces graded
by the group with two elements, with the twist of its pivotal structure.  It is modular; its
classes of simple objects are labelled by `ℤ/2 × ℤ/2`, the label `0` being the class of the
unit object and the tensor product adding the labels; in this labelling the T-matrix is
`diag (1, 1, 1, -1)`, the twist of the label `t` being `(-1) ^ (t₁ t₂)`, and the S-matrix has
the entries `(-1) ^ (s₁ t₂ + s₂ t₁)`.  The S-matrix of the source for this example is this
matrix divided by the square root `2` of the dimension `4` of the category. -/
theorem twistMatrix_dualSMatrix_toricDouble :
    IsModular ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) ∧
      ∃ e : ZMod 2 × ZMod 2 ≃ SimpleClass VecG.ToricDouble,
        Nonempty ((e 0).out ≅ 𝟙_ VecG.ToricDouble) ∧
        (∀ s t, Nonempty ((e (s + t)).out ≅ (e s).out ⊗ (e t).out)) ∧
        twistMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) =
          (Matrix.diagonal fun t : ZMod 2 × ZMod 2 =>
            (-1 : ℂ) ^ (t.1.val * t.2.val)).submatrix e.symm e.symm ∧
        dualSMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) =
          (Matrix.of fun s t : ZMod 2 × ZMod 2 =>
            (-1 : ℂ) ^ (s.1.val * t.2.val + s.2.val * t.1.val)).submatrix e.symm e.symm :=
  ⟨VecG.isModular_toricDouble, VecG.exists_twistMatrix_dualSMatrix_toricDouble⟩

/-- The T-matrix of the toric code has order two. -/
theorem orderOf_twistMatrix_toricDouble [Fintype (SimpleClass VecG.ToricDouble)] :
    orderOf (twistMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality)) = 2 :=
  VecG.orderOf_twistMatrix_toricDouble

/-- The two matrices of the toric code satisfy the relations of the modular group up to
scalars: `(S T)³ = 2 S²` and `S⁴ = 16`. -/
theorem dualSMatrix_mul_twistMatrix_toricDouble [Fintype (SimpleClass VecG.ToricDouble)] :
    (dualSMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) *
          twistMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality)) ^ 3 =
        (2 : ℂ) • dualSMatrix ℂ (pivotalTwist VecG.ToricDouble
          pivotalIso pivotalIso_naturality) ^ 2 ∧
      dualSMatrix ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) ^ 4 =
        (16 : ℂ) •
          (1 : Matrix (SimpleClass VecG.ToricDouble) (SimpleClass VecG.ToricDouble) ℂ) := by
  have h := VecG.isModular_toricDouble
  refine ⟨?_, ?_⟩
  · rw [h.dualSMatrix_mul_twistMatrix_pow_three ℂ, VecG.gaussSum_toricDouble]
  · rw [h.dualSMatrix_pow_four ℂ, VecG.premodularDim_toricDouble]
    norm_num

/-- The toric code in its model on graded vector spaces, the complex vector spaces graded by
`ℤ/2 × ℤ/2` with the braiding of the bicharacter `(-1) ^ (a b')`: the entry of the S-matrix at
the classes of the objects of degrees `(a, b)` and `(a', b')` is `(-1) ^ (a b' + a' b)`. -/
theorem dualSMatrix_toricCode (x y : ZMod 2 × ZMod 2) :
    dualSMatrix ℂ (VecG.twist ToricCode.cocycle) (VecG.toricClass x) (VecG.toricClass y) =
      if x.1 * y.2 + y.1 * x.2 = 0 then 1 else -1 :=
  VecG.dualSMatrix_toricCode x y

/-- In the same model the T-matrix is diagonal with the twists `1, 1, 1, -1`: the twist is `-1`
on the class of the object of degree `(1, 1)` and `1` on the three other classes. -/
theorem twistMatrix_toricCode (x y : ZMod 2 × ZMod 2) :
    twistMatrix ℂ (VecG.twist ToricCode.cocycle) (VecG.toricClass x) (VecG.toricClass y) =
      if x = y then (if x = (1, 1) then -1 else 1) else 0 :=
  VecG.twistMatrix_toricCode x y

end ToricCode

/-! ### Quantum `sl₂` at a sixteenth root of unity -/

section QuantumSl2

open scoped Classical

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}

/-- The modular data of the quotient category of quantum `sl₂` for `q = s ^ 2` with `q ^ 2` a
primitive fourth root of unity, so that `s` is a primitive sixteenth root of unity: a category
with the fusion rules of the Ising category, whose objects are not all invertible.  It is
modular; it has three classes of simple objects, the class of the unit object, the class of the
fundamental object, of dimension `d` with `d ^ 2 = 2`, and a third class; in this order the
T-matrix is `diag (1, s ^ 3, -1)` and the S-matrix has the rows `(1, d, 1)`, `(d, 0, -d)`,
`(1, -d, 1)`. -/
theorem twistMatrix_dualSMatrix_quantumSl2 (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    IsModular k (QuantumSl2.FundamentalQuotient.twist s) ∧
      ∃ d : k, d ^ 2 = 2 ∧ ∃ e : Fin 3 ≃ SimpleClass (QuantumSl2.FundamentalQuotient s),
        Nonempty ((e 0).out ≅ 𝟙_ (QuantumSl2.FundamentalQuotient s)) ∧
        Nonempty ((e 1).out ≅ QuantumSl2.FundamentalQuotient.fundamental s) ∧
        twistMatrix k (QuantumSl2.FundamentalQuotient.twist s) =
          (Matrix.diagonal ![1, (s : k) ^ 3, -1]).submatrix e.symm e.symm ∧
        dualSMatrix k (QuantumSl2.FundamentalQuotient.twist s) =
          (!![1, d, 1; d, 0, -d; 1, -d, 1]).submatrix e.symm e.symm :=
  ⟨QuantumSl2.FundamentalQuotient.isModular_twist_four hs,
    QuantumSl2.FundamentalQuotient.exists_twistMatrix_dualSMatrix_of_four hs⟩

/-- The T-matrix of the quotient category of quantum `sl₂`, for `q = s ^ 2` with `q ^ 2` a
primitive fourth root of unity, has order sixteen. -/
theorem orderOf_twistMatrix_quantumSl2 [Fintype (SimpleClass (QuantumSl2.FundamentalQuotient s))]
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    orderOf (twistMatrix k (QuantumSl2.FundamentalQuotient.twist s)) = 16 :=
  QuantumSl2.FundamentalQuotient.orderOf_twistMatrix_of_four hs

/-- Over the complex numbers, for `s = exp (2 π i / 16)`, the quotient category of quantum
`sl₂` is modular, its T-matrix is `diag (1, exp (2 π i · 3 / 16), -1)` and its S-matrix has the
rows `(1, √2, 1)`, `(√2, 0, -√2)`, `(1, -√2, 1)`: the dimension of the fundamental object is the
positive square root of `2`. -/
theorem twistMatrix_dualSMatrix_quantumSl2_complex {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    IsModular ℂ (QuantumSl2.FundamentalQuotient.twist s) ∧
      ∃ e : Fin 3 ≃ SimpleClass (QuantumSl2.FundamentalQuotient s),
        Nonempty ((e 0).out ≅ 𝟙_ (QuantumSl2.FundamentalQuotient s)) ∧
        Nonempty ((e 1).out ≅ QuantumSl2.FundamentalQuotient.fundamental s) ∧
        twistMatrix ℂ (QuantumSl2.FundamentalQuotient.twist s) =
          (Matrix.diagonal
            ![1, Complex.exp (2 * Real.pi * Complex.I * 3 / 16), -1]).submatrix e.symm e.symm ∧
        dualSMatrix ℂ (QuantumSl2.FundamentalQuotient.twist s) =
          (!![1, (Real.sqrt 2 : ℂ), 1;
            (Real.sqrt 2 : ℂ), 0, -(Real.sqrt 2 : ℂ);
            1, -(Real.sqrt 2 : ℂ), 1]).submatrix e.symm e.symm := by
  have h4 := QuantumSl2.FundamentalQuotient.isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs
  obtain ⟨e, h0, h1, hT, hS⟩ :=
    QuantumSl2.FundamentalQuotient.exists_simpleClass_equiv_of_four h4
  have h3 : (s : ℂ) ^ 3 = Complex.exp (2 * Real.pi * Complex.I * 3 / 16) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [QuantumSl2.FundamentalQuotient.sq_add_inv_sq_of_eq_exp_sixteenth hs] at hS
  rw [h3] at hT
  refine ⟨QuantumSl2.FundamentalQuotient.isModular_twist_four h4, e, h0, h1, ?_, ?_⟩
  · rw [Matrix.submatrix_diagonal_equiv]
    refine congrArg Matrix.diagonal (funext fun a => ?_)
    rw [Function.comp_apply, ← hT, Equiv.apply_symm_apply]
  · ext a b
    rw [dualSMatrix_apply, Matrix.submatrix_apply, ← hS, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

end QuantumSl2

/-! ### The semion category -/

section Semion

open scoped Classical

attribute [local instance] VecG.fintypeSemionClass

/-- The T-matrix of the semion category is diagonal, with the twists `1` of the unit object and
`i` of the semion. -/
theorem twistMatrix_semion (g h : Multiplicative (ZMod 2)) :
    twistMatrix ℂ (VecG.twist VecG.semion) (VecG.semionClass g) (VecG.semionClass h) =
      if g = h then (if g = VecG.genTwo then Complex.I else 1) else 0 := by
  by_cases hgh : g = h
  · subst hgh
    rw [if_pos rfl, twistMatrix_apply_self, VecG.twistScalar_semionClass]
  · rw [if_neg hgh, twistMatrix_apply_ne]
    exact fun h' => hgh (VecG.semionClass_injective h')

/-- The T-matrix of the semion category has order four. -/
theorem orderOf_twistMatrix_semion : orderOf (twistMatrix ℂ (VecG.twist VecG.semion)) = 4 := by
  have key : ∀ n : ℕ, twistMatrix ℂ (VecG.twist VecG.semion) ^ n = 1 ↔ Complex.I ^ n = 1 := by
    intro n
    rw [twistMatrix_pow_eq_one_iff]
    constructor
    · intro h
      have := h (VecG.semionClass VecG.genTwo)
      rwa [VecG.twistScalar_semionClass, if_pos rfl] at this
    · intro h a
      obtain ⟨g, rfl⟩ := VecG.semionClass_surjective a
      rw [VecG.twistScalar_semionClass]
      split_ifs
      · exact h
      · exact one_pow n
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(key 4).mpr Complex.I_pow_four, fun m hm hm0 => ?_⟩
  rw [Ne, key]
  interval_cases m
  · simp [Complex.ext_iff]
  · rw [Complex.I_sq]
    norm_num
  · rw [pow_succ, Complex.I_sq]
    simp [Complex.ext_iff]

/-- The S-matrix of the semion category has the entry `-1` at the pair of semions and `1`
elsewhere. -/
theorem dualSMatrix_semion (g h : Multiplicative (ZMod 2)) :
    dualSMatrix ℂ (VecG.twist VecG.semion) (VecG.semionClass g) (VecG.semionClass h) =
      if g = VecG.genTwo ∧ h = VecG.genTwo then -1 else 1 :=
  VecG.endScalar_sPairing_rightDual_semionClass g h

/-- The semion category is modular and its S-matrix is invertible. -/
theorem isUnit_dualSMatrix_semion :
    IsModular ℂ (VecG.twist VecG.semion) ∧ IsUnit (dualSMatrix ℂ (VecG.twist VecG.semion)) :=
  ⟨VecG.isModular_semion, VecG.isModular_semion.isUnit_dualSMatrix ℂ⟩

end Semion

/-! ### Super vector spaces are not modular -/

section Fermion

open scoped Classical

attribute [local instance] VecG.fintypeFermionClass

/-- All entries of the S-matrix of super vector spaces are `1`. -/
theorem dualSMatrix_fermion (a b : VecG.FermionClass) :
    dualSMatrix ℂ (VecG.twist VecG.fermion) a b = 1 :=
  VecG.endScalar_sPairing_rightDual_fermion a b

/-- Super vector spaces are not modular: their S-matrix is singular. -/
theorem not_isUnit_dualSMatrix_fermion :
    ¬ IsModular ℂ (VecG.twist VecG.fermion) ∧
      ¬ IsUnit (dualSMatrix ℂ (VecG.twist VecG.fermion)) := by
  refine ⟨VecG.not_isModular_fermion, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_zero_of_row_eq VecG.simpleClassEquiv_fermion_one_ne_genTwo]
  · exact not_isUnit_zero
  · funext c
    rw [dualSMatrix_fermion, dualSMatrix_fermion]

end Fermion

/-! ### Graded vector spaces of `ℤ/3` over the complex numbers -/

section CyclicThreeComplex

open scoped Classical

/-- The complex vector spaces graded by `ℤ/3` with braiding scalars `ω ^ (x y)`,
`ω = exp (2 π i / 3)`, form a modular category in which the class of degree `1` is not its own
dual.  The entry of the S-matrix at the classes of degrees `x` and `y` is `ω ^ (x y)`, while the
entry `s_{x, y}` of the S-matrix of EGNO, without the dual, is `ω ^ (2 x y)`; the T-matrix is
diagonal with the twists `ω ^ (x ^ 2)`, that is `diag (1, ω, ω)`. -/
theorem twistMatrix_dualSMatrix_cyclicThreeComplex :
    IsModular ℂ (VecG.twist VecG.cyclicThreeComplex) ∧
      SimpleClass.dual ℂ (VecG.classThreeComplex (Multiplicative.ofAdd 1)) ≠
        VecG.classThreeComplex (Multiplicative.ofAdd 1) ∧
      (∀ g h : Multiplicative (ZMod 3),
        dualSMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) (VecG.classThreeComplex g)
          (VecG.classThreeComplex h) = (VecG.cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val)) ∧
      (∀ g h : Multiplicative (ZMod 3),
        sMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) (VecG.classThreeComplex g)
          (VecG.classThreeComplex h) =
            (VecG.cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val))) ∧
      ∀ g h : Multiplicative (ZMod 3),
        twistMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) (VecG.classThreeComplex g)
          (VecG.classThreeComplex h) =
            if g = h then (VecG.cubeRootUnit : ℂ) ^ (g.toAdd.val * g.toAdd.val) else 0 :=
  ⟨VecG.isModular_cyclicThreeComplex, VecG.dual_classThreeComplex_ne,
    VecG.dualSMatrix_cyclicThreeComplex, VecG.sMatrix_cyclicThreeComplex,
    VecG.twistMatrix_cyclicThreeComplex⟩

/-- On the complex vector spaces graded by `ℤ/3` the S-matrix is not the S-matrix of EGNO: at
the class of degree `1`, twice, the first has the entry `ω` and the second the entry
`ω ^ 2`. -/
theorem dualSMatrix_cyclicThreeComplex_ne_sMatrix :
    dualSMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) ≠
      sMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) := by
  intro h
  have h1 := congrFun (congrFun h (VecG.classThreeComplex (Multiplicative.ofAdd 1)))
    (VecG.classThreeComplex (Multiplicative.ofAdd 1))
  rw [VecG.dualSMatrix_cyclicThreeComplex, VecG.sMatrix_cyclicThreeComplex,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    VecG.cubeRootUnit_pow_eq_pow_iff] at h1
  revert h1
  decide

end CyclicThreeComplex

/-! ### Graded vector spaces of `ℤ/3` over `ℤ/7` -/

section Example

attribute [local instance] fact_prime_seven

section CyclicThree

open scoped Classical

attribute [local instance] VecG.fintypeClassThree

/-- The T-matrix of the example is `diag (2 ^ (x ^ 2))`, relabelled by `ℤ/3`. -/
theorem twistMatrix_cyclicThree :
    twistMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) =
      (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (x * x).val).submatrix
        VecG.classEquivThree VecG.classEquivThree :=
  VecG.diagonal_twistScalar_cyclicThree

/-- The T-matrix of the example has order three. -/
theorem orderOf_twistMatrix_cyclicThree :
    orderOf (twistMatrix (ZMod 7) (VecG.twist VecG.cyclicThree)) = 3 := by
  rw [twistMatrix, VecG.diagonal_twistScalar_cyclicThree]
  refine orderOf_eq_prime ?_ ?_
  · rw [ModularData.submatrix_equiv_pow, ModularGroup.weilThreeT_pow_three,
      Matrix.submatrix_one_equiv]
  · intro h
    rw [← one_smul (ZMod 7) (1 : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)),
      ModularData.submatrix_equiv_eq_smul_one_iff] at h
    revert h
    decide

/-- The S-matrix of the example is `(2 ^ (x y))`, relabelled by `ℤ/3`. -/
theorem dualSMatrix_cyclicThree :
    dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) =
      (Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (x * y).val).submatrix
        VecG.classEquivThree VecG.classEquivThree :=
  VecG.dualS_cyclicThree

/-- The dual in the first index matters: in the example the matrix `(s_{x, y})` of EGNO is
`(2 ^ (2 x y))`, which is not the S-matrix `(2 ^ (x y))`. -/
theorem dualSMatrix_cyclicThree_ne_sMatrix :
    sMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) =
        (Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (2 * (x * y).val)).submatrix
          VecG.classEquivThree VecG.classEquivThree ∧
      dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ≠
        sMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) := by
  refine ⟨VecG.sMatrix_cyclicThree, fun h => ?_⟩
  rw [dualSMatrix_cyclicThree, VecG.sMatrix_cyclicThree] at h
  have h1 := congrFun (congrFun h (VecG.classEquivThree.symm 1)) (VecG.classEquivThree.symm 1)
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
  revert h1
  decide

/-- The example is modular, and its two matrices satisfy the relations of the modular group up
to the scalars `5` and `2`: `(S T)³ = 5 S²` and `S⁴ = 2`. -/
theorem dualSMatrix_mul_twistMatrix_cyclicThree :
    IsModular (ZMod 7) (VecG.twist VecG.cyclicThree) ∧
      (dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) *
          twistMatrix (ZMod 7) (VecG.twist VecG.cyclicThree)) ^ 3 =
        (5 : ZMod 7) • dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ^ 2 ∧
      dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ^ 4 =
        (2 : ZMod 7) • (1 : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) :=
  ⟨VecG.isModular_cyclicThree, VecG.dualS_mul_twist_pow_three_cyclicThree,
    VecG.dualS_pow_four_cyclicThree⟩

/-- The two matrices of the example define a projective representation of the modular group:
they are invertible, and exactly one homomorphism from `SL(2, ℤ)` to the projective general
linear group sends `S = !![0, -1; 1, 0]` to the class of the S-matrix and `T = !![1, 1; 0, 1]`
to the class of the T-matrix. -/
theorem existsUnique_projRep_cyclicThree :
    ∃ A B : GL VecG.ClassThree (ZMod 7),
      (A : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
        dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ∧
      (B : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
        twistMatrix (ZMod 7) (VecG.twist VecG.cyclicThree) ∧
      ∃! ρ : SL(2, ℤ) →* ProjGenLinGroup VecG.ClassThree (ZMod 7),
        ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B :=
  ModularGroup.exists_projLift_of_matrix _ _ 5 2 (by decide) (by decide)
    (IsUnit.of_mul_eq_one _
      (ModularData.diagonal_mul_diagonal_inv VecG.twistScalar_cyclicThree_ne_zero))
    dualSMatrix_mul_twistMatrix_cyclicThree.2.1 dualSMatrix_mul_twistMatrix_cyclicThree.2.2

/-- The congruence property on the example: a homomorphism from `SL(2, ℤ)` that sends `S` to
the class of the S-matrix and `T` to the class of the T-matrix has a kernel of level exactly
three, the order of the T-matrix: the kernel contains `Γ(n)` exactly when three divides `n`. -/
theorem Gamma_le_ker_iff_of_map_cyclicThree
    (ρ : SL(2, ℤ) →* ProjGenLinGroup VecG.ClassThree (ZMod 7))
    (A B : GL VecG.ClassThree (ZMod 7))
    (hA : (A : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
      dualSMatrix (ZMod 7) (VecG.twist VecG.cyclicThree))
    (hB : (B : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
      twistMatrix (ZMod 7) (VecG.twist VecG.cyclicThree))
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B) (n : ℕ) :
    CongruenceSubgroup.Gamma n ≤ ρ.ker ↔ 3 ∣ n := by
  have hA' : (A : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
      ModularGroup.weilThreeS.submatrix VecG.classEquivThree VecG.classEquivThree :=
    hA.trans dualSMatrix_cyclicThree
  have hB' : (B : Matrix VecG.ClassThree VecG.ClassThree (ZMod 7)) =
      ModularGroup.weilThreeT.submatrix VecG.classEquivThree VecG.classEquivThree :=
    hB.trans twistMatrix_cyclicThree
  have hle := ModularGroup.Gamma_three_le_ker_of_weilThree VecG.classEquivThree ρ A B hA' hB' hS hT
  have hne : ρ ModularGroup.T ≠ 1 := by
    rw [hT]
    intro h
    obtain ⟨c, hc⟩ := ModularData.exists_coe_eq_smul_one_of_mk_eq_one h
    rw [hB', ModularData.submatrix_equiv_eq_smul_one_iff] at hc
    revert c
    decide
  have hpow : ρ ModularGroup.T ^ 3 = 1 := by
    have hB3 : B ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hB', ModularData.submatrix_equiv_pow,
        ModularGroup.weilThreeT_pow_three, Matrix.submatrix_one_equiv, Units.val_one]
    rw [hT, ← map_pow, hB3, map_one]
  rw [ModularGroup.Gamma_le_ker_iff_orderOf_map_T_dvd _ (by norm_num : (3 : ℕ) ≠ 0) hle,
    orderOf_eq_prime hpow hne]

end CyclicThree

/-! ### The same matrices on a category that is not a fusion category -/

/-- The T-matrix of the skeletal pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` is
`diag (2 ^ (x ^ 2))`, relabelled by `ℤ/3`. -/
theorem twistMatrix_twistThree :
    twistMatrix (ZMod 7) twistThree =
      (Matrix.diagonal fun x : ZMod 3 => (2 : ZMod 7) ^ (x * x).val).submatrix
        simpleClassEquiv simpleClassEquiv :=
  diagonal_twistScalar_twistThree

/-- The S-matrix of the skeletal pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` is
`(2 ^ (x y))`, relabelled by `ℤ/3`: the entries are defined on any braided category with
duals, here one without a zero object. -/
theorem dualSMatrix_twistThree :
    dualSMatrix (ZMod 7) twistThree =
      (Matrix.of fun x y : ZMod 3 => (2 : ZMod 7) ^ (x * y).val).submatrix
        simpleClassEquiv simpleClassEquiv :=
  dualS_twistThree

/-- For the trivial bicharacter on `ℤ/3` all entries of the S-matrix are `1`. -/
theorem dualSMatrix_bicharOne (a c : SimpleClass (Pointed bicharOne)) :
    dualSMatrix (ZMod 7) (autOfUnits (b := bicharOne) fun _ => 1) a c = 1 :=
  dualS_bicharOne a c

end Example

end ModularRepSanity

end TensorCat
