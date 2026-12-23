import Canon.TensorCat.Verlinde.Statements
import Canon.Lemmas.ModularData.Normalized
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Verlinde formula: proofs

Proofs of the two statements of `Canon.TensorCat.Verlinde.Statements`.  The categorical input
is the formula `s_{XY} s_{XZ} = d(X) ∑_W N_{YZ}^W s_{XW}` (`TensorCat.sMatrix_mul_sMatrix`),
the symmetries of the S-matrix, of the dimensions and of the fusion multiplicities, and the
non-vanishing of the dimensions of simple objects; the rest is the linear algebra of
`Canon.Lemmas.ModularData`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The Verlinde formula in its pre-modular form.

Route: formula (8.49) of EGNO Proposition 8.13.10 is `TensorCat.sMatrix_mul_sMatrix`: the trace of
the hexagon identity (8.50) over one factor is `TensorCat.sPairing_tensor_comp_ribbonDim`, and the
additivity of the trace is `TensorCat.endScalar_sPairing_eq_sum`. EGNO Corollary 8.14.5 is
`ModularData.S_mul_fusionMatrix_mul_inv`; the eigenvalues, a remark in the proof of EGNO Proposition
8.13.11, are read off from the characteristic polynomial in `ModularData.spectrum_fusionMatrix`.
Departures: the source takes partial traces in a strict category with the pivotal structure, while
here the strands are closed in a non-strict category with the two-sided duals given by the twist
(`Pivotal.twistedSwap`), through `TensorCat.sPairing_eq_ribbonTrace_encircle` and
`TensorCat.encircle_tensor_twistedPairing`; the division by `d(X)` needs `d(X) ≠ 0`, implicit in the
source, which is `TensorCat.ribbonScalarDim_ne_zero`, proved by the multiplicity-one argument of
EGNO Proposition 4.8.4. -/
theorem verlinde_formula_premodular_proved
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsPremodular k θ) :
    (∀ X Y Z : SimpleClass C, sMatrix k θ X Y * sMatrix k θ X Z =
      ribbonScalarDim k θ X.out *
        ∑ W : SimpleClass C, (fusionCoeff k Y.out Z.out W.out : k) * sMatrix k θ X W) ∧
    (IsModular k θ →
      (∀ Y : SimpleClass C,
        sMatrix k θ *
            fusionMatrix k k Y * (sMatrix k θ)⁻¹ =
          Matrix.diagonal fun X : SimpleClass C =>
            sMatrix k θ X Y / ribbonScalarDim k θ X.out) ∧
      ∀ Y : SimpleClass C,
        spectrum k (fusionMatrix k k Y) =
          Set.range fun X : SimpleClass C => sMatrix k θ X Y / ribbonScalarDim k θ X.out) := by
  obtain ⟨hF, hR⟩ := hθ
  have hS := sMatrix_mul_sMatrix k θ hR.1
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  refine ⟨hS, fun hM => ?_⟩
  obtain ⟨-, _, hnd⟩ := hM
  have hdet : IsUnit (sMatrix k θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd)
  exact ⟨fun Y => ModularData.S_mul_fusionMatrix_mul_inv hdet hS hd Y,
    fun Y => ModularData.spectrum_fusionMatrix hdet hS hd Y⟩

/-- The Verlinde formula for a matrix `s` given with the equations `s a b = S a b / D`; the
statement `TensorCat.verlinde_formula` is the case of the matrix with these entries. -/
theorem verlinde_formula_of_entries
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k) (hD : D ^ 2 = premodularDim k θ)
    (s : Matrix (SimpleClass C) (SimpleClass C) k)
    (hs : ∀ a b : SimpleClass C, s a b = sMatrix k θ a b / D) :
    (∀ a : SimpleClass C,
      sMatrix k θ (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out) ∧
    premodularDim k θ ≠ 0 ∧
    (∀ x : SimpleClass C, s (SimpleClass.unit k C) x ≠ 0) ∧
    (∀ x : SimpleClass C,
      IsFusionCharacter k fun a => s a x / s (SimpleClass.unit k C) x) ∧
    Function.Injective
      (fun (x a : SimpleClass C) => s a x / s (SimpleClass.unit k C) x) ∧
    ∀ a b c : SimpleClass C, (fusionCoeff k a.out b.out c.out : k) =
      ∑ x : SimpleClass C,
        s a x * s b x * s (SimpleClass.dual k c) x / s (SimpleClass.unit k C) x := by
  classical
  obtain ⟨⟨-, hR⟩, _, hnd⟩ := hθ
  have hdet : IsUnit (sMatrix k θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd)
  have hdual := SimpleClass.dual_involutive k (C := C)
  have hN1 := SimpleClass.fusionCoeff_dual_unit k (C := C)
  have hfrob := SimpleClass.fusionCoeff_dual_frobenius k (C := C)
  have hcomm : ∀ x y z : SimpleClass C,
      fusionCoeff k x.out y.out z.out = fusionCoeff k y.out x.out z.out :=
    fun x y z => fusionCoeff_comm k x.out y.out z.out
  have hS := sMatrix_mul_sMatrix k θ hR.1
  have hsymm := sMatrix_symm k θ
  have hone := sMatrix_unit_right k θ
  have hSdual := hR.sMatrix_dual_dual k
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  have hddual := hR.ribbonScalarDim_dual_out k
  have hd1 := ribbonScalarDim_unit_out k θ hR.1
  have hdim : premodularDim k θ = ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 :=
    (if_pos ⟨inferInstance, hR⟩).trans (finsum_eq_sum_of_fintype _)
  have hdim0 : ∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2 ≠ 0 :=
    ModularData.sum_dim_sq_ne_zero hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd hddual hd1
  rw [hdim] at hD ⊢
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hdim0 (by rw [← hD]; ring)
  have hs' : s = D⁻¹ • sMatrix k θ := by
    ext a b
    rw [hs, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  subst hs'
  refine ⟨sMatrix_unit_left k θ, hdim0,
    ModularData.smul_S_one_apply_ne_zero hD0 hsymm hone hd, fun x => ⟨?_, fun a b => ?_⟩,
    ModularData.injective_smul_S_div hdet hD0 hsymm hone hd, fun a b c => ?_⟩
  · exact div_self (ModularData.smul_S_one_apply_ne_zero hD0 hsymm hone hd x)
  · exact ModularData.smul_S_div_mul_smul_S_div hD0 hS hsymm hone hd x a b
  · exact (ModularData.verlinde_normalized hdet hdual hN1 hfrob hcomm hS hsymm hone hSdual hd
      hddual hd1 hD a b c).symm

/-- The Verlinde formula.

Route: EGNO Lemma 8.14.1 (orthogonality of characters) is `ModularData.sum_mul_dual_eq_zero_of_ne`;
EGNO Proposition 8.14.2 (`S^2 = dim(C) E`) is `ModularData.S_mul_S_apply`; formula (8.49) is
`TensorCat.sMatrix_mul_sMatrix`; EGNO Corollary 8.14.4 is `ModularData.verlinde`, in the normalised
form `ModularData.verlinde_normalized`. The characters of EGNO Proposition 8.13.11 are
`ModularData.smul_S_div_mul_smul_S_div`, their injectivity is `ModularData.injective_smul_S_div`,
and `dim(C) ≠ 0` (EGNO Remark 8.14.3) is `ModularData.sum_dim_sq_ne_zero`. The facts
`s_{XY} = s_{YX}`, `s_{X𝟙} = d(X)`, `s_{X^*Y^*} = s_{XY}`, `d(X^*) = d(X)`, `d(𝟙) = 1`, which the
source takes from the ribbon structure, are `TensorCat.sMatrix_symm`,
`TensorCat.sMatrix_unit_right`, `TensorCat.IsRibbon.sMatrix_dual_dual`,
`TensorCat.IsRibbon.ribbonScalarDim_dual_out`, `TensorCat.ribbonScalarDim_unit_out`; the symmetries
of the fusion multiplicities are `TensorCat.SimpleClass.fusionCoeff_dual_unit`,
`TensorCat.SimpleClass.fusionCoeff_dual_frobenius`, `TensorCat.fusionCoeff_comm`. Departure: the
divisions by `d(X)` need `d(X) ≠ 0`, implicit in the source, which is
`TensorCat.ribbonScalarDim_ne_zero`, proved by the multiplicity-one argument of EGNO Proposition
4.8.4. -/
theorem verlinde_formula_proved
    {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k) (hD : D ^ 2 = premodularDim k θ) :
    (∀ a : SimpleClass C,
      sMatrix k θ (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out) ∧
    premodularDim k θ ≠ 0 ∧
    (∀ x : SimpleClass C, sMatrix k θ (SimpleClass.unit k C) x / D ≠ 0) ∧
    (∀ x : SimpleClass C,
      IsFusionCharacter k
        fun a => sMatrix k θ a x / D / (sMatrix k θ (SimpleClass.unit k C) x / D)) ∧
    Function.Injective
      (fun (x a : SimpleClass C) =>
        sMatrix k θ a x / D / (sMatrix k θ (SimpleClass.unit k C) x / D)) ∧
    ∀ a b c : SimpleClass C, (fusionCoeff k a.out b.out c.out : k) =
      ∑ x : SimpleClass C,
        sMatrix k θ a x / D * (sMatrix k θ b x / D) *
            (sMatrix k θ (SimpleClass.dual k c) x / D) /
          (sMatrix k θ (SimpleClass.unit k C) x / D) :=
  verlinde_formula_of_entries θ hθ D hD (fun a b => sMatrix k θ a b / D) fun _ _ => rfl

end TensorCat
