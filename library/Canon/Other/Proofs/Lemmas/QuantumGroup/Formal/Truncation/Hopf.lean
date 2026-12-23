import Canon.Other.Proofs.Lemmas.HopfAlgebra.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra structure of the truncated quantum group

For a symmetrised Cartan matrix the comultiplication, the counit and the antipode given on the
symbols make `U_ℏ / ℏ ^ N` a Hopf algebra over `k⟦ℏ⟧ / (ℏ ^ N)`, with `K` group-like.

## Main definitions

* `Canon.FormalQuantumGroup.IsSymmetrisedCartan`: the hypotheses on the matrix and scalings.
* The instance `HopfAlgebra (TruncScalar k N) (Truncation a d N)`.

## Main statements

* `Canon.FormalQuantumGroup.antipode_truncMk`: the operations
  on classes of series.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

/-- A Cartan matrix with diagonal `2` and non-positive entries off it, symmetrised by scalings. -/
class IsSymmetrisedCartan (a : I → I → ℤ) (d : I → kˣ) : Prop where
  symm : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k)
  diag : ∀ i, a i i = 2
  nonpos : ∀ i j, i ≠ j → a i j ≤ 0

variable (a : I → I → ℤ) (d : I → kˣ) (N : ℕ)

/-- The element `K i ^ ±1` of the truncation, at `h = ± H i`. -/
def truncK (i : I) (h : Free I k) : Truncation a d N := truncMk a d N (kSeries d i h)

theorem truncK_eq (i : I) (h : Free I k) :
    truncK a d N i h = truncExp (k := k) N (half d i • truncSym a d N h) := by
  rw [truncK, truncMk_eq_truncEval, kSeries, truncEval_expSeries, map_smul]

theorem truncK_mul_neg (i : I) :
    truncK a d N i (freeH i) * truncK a d N i (-freeH i) = 1 := by
  rw [truncK_eq, truncK_eq, map_neg, smul_neg, truncExp_mul_neg]

variable [IsSymmetrisedCartan a d]

/-- The comultiplication of the truncation. -/
def truncComul :
    Truncation a d N →ₐ[TruncScalar k N]
      Truncation a d N ⊗[TruncScalar k N] Truncation a d N :=
  truncLift ((truncSquare a d N).comp (comul d)) fun r hr ↦ by
    rw [truncSquare, ← truncEval_extend]
    exact truncSquare_eq_zero (extend_comul_rel IsSymmetrisedCartan.symm
      (IsSymmetrisedCartan.diag d) (IsSymmetrisedCartan.nonpos d) hr)

theorem truncComul_sym (x : Free I k) :
    truncComul a d N (truncSym a d N x) = truncSquare a d N (comul d x) :=
  truncEval_C _ x

theorem truncComul_H (i : I) : truncComul a d N (truncSym a d N (freeH i)) =
    truncSym a d N (freeH i) ⊗ₜ 1 + 1 ⊗ₜ truncSym a d N (freeH i) := by
  rw [truncComul_sym, show comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) +
    legSeries 1 (PowerSeries.C (freeH i)) by simp [comul, freeH], map_add,
    truncSquare_legSeries_zero, truncSquare_legSeries_one]
  rfl

theorem truncComul_E (i : I) : truncComul a d N (truncSym a d N (freeE i)) =
    truncSym a d N (freeE i) ⊗ₜ 1 + truncK a d N i (freeH i) ⊗ₜ truncSym a d N (freeE i) := by
  rw [truncComul_sym, show comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) +
    legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
      simp [comul, freeE], map_add, truncSquare_legs, truncSquare_legSeries_zero]
  rfl

theorem truncComul_F (i : I) : truncComul a d N (truncSym a d N (freeF i)) =
    truncSym a d N (freeF i) ⊗ₜ truncK a d N i (-freeH i) + 1 ⊗ₜ truncSym a d N (freeF i) := by
  rw [truncComul_sym, show comul d (freeF i) = legSeries 0 (PowerSeries.C (freeF i)) *
    legSeries 1 (kSeries d i (-freeH i)) + legSeries 1 (PowerSeries.C (freeF i)) by
      simp [comul, freeF], map_add, truncSquare_legs, truncSquare_legSeries_one]
  rfl

omit [IsSymmetrisedCartan a d] in
theorem truncExp_tmul_one (y : Truncation a d N) :
    truncExp (k := k) N y ⊗ₜ[TruncScalar k N] (1 : Truncation a d N) =
      truncExp (k := k) N (y ⊗ₜ[TruncScalar k N] (1 : Truncation a d N)) :=
  map_truncExp (Algebra.TensorProduct.includeLeft (R := TruncScalar k N)
    (S := TruncScalar k N) (A := Truncation a d N) (B := Truncation a d N)) y

omit [IsSymmetrisedCartan a d] in
theorem one_tmul_truncExp (y : Truncation a d N) :
    (1 : Truncation a d N) ⊗ₜ[TruncScalar k N] truncExp (k := k) N y =
      truncExp (k := k) N ((1 : Truncation a d N) ⊗ₜ[TruncScalar k N] y) :=
  map_truncExp (Algebra.TensorProduct.includeRight (R := TruncScalar k N)
    (A := Truncation a d N) (B := Truncation a d N)) y

/-- The exponential of a primitive element is group-like. -/
theorem truncComul_truncExp {y : Truncation a d N}
    (hy : truncComul a d N y = y ⊗ₜ 1 + 1 ⊗ₜ y) :
    truncComul a d N (truncExp (k := k) N y) =
      truncExp (k := k) N y ⊗ₜ truncExp (k := k) N y := by
  have hc : Commute (y ⊗ₜ[TruncScalar k N] (1 : Truncation a d N))
      ((1 : Truncation a d N) ⊗ₜ[TruncScalar k N] y) := by
    simp [Commute, SemiconjBy]
  rw [map_truncExp, hy, truncExp_add hc, ← truncExp_tmul_one, ← one_tmul_truncExp,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem truncComul_K (i j : I) :
    truncComul a d N (truncK a d N i (freeH j)) =
        truncK a d N i (freeH j) ⊗ₜ truncK a d N i (freeH j) ∧
      truncComul a d N (truncK a d N i (-freeH j)) =
        truncK a d N i (-freeH j) ⊗ₜ truncK a d N i (-freeH j) := by
  have h : truncComul a d N (half d i • truncSym a d N (freeH j)) =
      (half d i • truncSym a d N (freeH j)) ⊗ₜ 1 +
        1 ⊗ₜ (half d i • truncSym a d N (freeH j)) := by
    rw [← algebraMap_smul (TruncScalar k N) (half d i), map_smul, truncComul_H, smul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  rw [truncK_eq, truncK_eq, map_neg, smul_neg]
  refine ⟨truncComul_truncExp a d N h, truncComul_truncExp a d N ?_⟩
  rw [map_neg, h, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]

omit [IsSymmetrisedCartan a d] in
theorem truncCounit_freeGen (i : I) :
    truncCounit a d N (truncSym a d N (freeH i)) = 0 ∧
      truncCounit a d N (truncSym a d N (freeE i)) = 0 ∧
        truncCounit a d N (truncSym a d N (freeF i)) = 0 := by
  simp [counit, freeH, freeE, freeF]

omit [IsSymmetrisedCartan a d] in
theorem truncCounit_K (i j : I) :
    truncCounit a d N (truncK a d N i (freeH j)) = 1 ∧
      truncCounit a d N (truncK a d N i (-freeH j)) = 1 := by
  have hc : counit I k (freeH j) = 0 := by simp [counit, freeH]
  constructor <;>
    rw [truncK_eq, map_truncExp, ← algebraMap_smul (TruncScalar k N) (half d i), map_smul,
      truncCounit_truncSym] <;>
    simp [hc]

instance instBialgebraTruncation : Bialgebra (TruncScalar k N) (Truncation a d N) :=
  Bialgebra.ofAlgHom (truncComul a d N) (truncCounit a d N)
    (by
      refine truncation_algHom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
      · simp [truncComul_H, Algebra.TensorProduct.one_def, TensorProduct.tmul_add,
          TensorProduct.add_tmul, add_assoc]
      · simp [truncComul_E, (truncComul_K a d N i i).1, Algebra.TensorProduct.one_def,
          TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]
      · simp [truncComul_F, (truncComul_K a d N i i).2, Algebra.TensorProduct.one_def,
          TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc])
    (by
      refine truncation_algHom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
      · simp [truncComul_H, (truncCounit_freeGen a d N i).1]
      · simp [truncComul_E, (truncCounit_freeGen a d N i).2.1, (truncCounit_K a d N i i).1]
      · simp [truncComul_F, (truncCounit_freeGen a d N i).2.2])
    (by
      refine truncation_algHom_ext (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
      · simp [truncComul_H, (truncCounit_freeGen a d N i).1]
      · simp [truncComul_E, (truncCounit_freeGen a d N i).2.1]
      · simp [truncComul_F, (truncCounit_freeGen a d N i).2.2, (truncCounit_K a d N i i).2])

/-- The antipode of the truncation, as a map into the opposite algebra. -/
def truncAntipode : Truncation a d N →ₐ[TruncScalar k N] (Truncation a d N)ᵐᵒᵖ :=
  let ψ : PowerSeries (Free I k) →ₐ[k] (Truncation a d N)ᵐᵒᵖ :=
    (AlgHom.op (truncMk a d N)).comp (antipodeSeries d)
  truncLift (ψ.comp (constSeries k _)) fun r hr ↦ by
    rw [← eq_truncEval (ψ := ψ)]
    · refine unop_injective ?_
      change truncMk a d N (antipodeSeries d r).unop = 0
      rw [← map_zero (truncMk a d N)]
      refine truncMk_eq_of_mk_eq (mk_eq_mk_iff.2 ?_)
      rw [sub_zero]
      exact antipodeSeries_mem IsSymmetrisedCartan.symm (IsSymmetrisedCartan.nonpos d)
        (HAdic.subset_closedSpan _ hr)
    · refine unop_injective ?_
      have h := antipodeSeries_scalarSeries d (X : PowerSeries k)
      rw [scalarSeries, PowerSeries.map_X] at h
      change truncMk a d N (antipodeSeries d X).unop = _
      rw [h, unop_op, truncMk_X]
      rfl

theorem truncAntipode_truncMk (u : PowerSeries (Free I k)) :
    (truncAntipode a d N (truncMk a d N u)).unop = truncMk a d N (antipodeSeries d u).unop := by
  have hX : ((AlgHom.op (truncMk a d N)).comp (antipodeSeries d)) X =
      algebraMap (TruncScalar k N) (Truncation a d N)ᵐᵒᵖ (truncParam k N) := by
    refine unop_injective ?_
    have h := antipodeSeries_scalarSeries d (X : PowerSeries k)
    rw [scalarSeries, PowerSeries.map_X] at h
    change truncMk a d N (antipodeSeries d X).unop = _
    rw [h, unop_op, truncMk_X]
    rfl
  refine (congrArg unop (DFunLike.congr_fun (eq_truncEval (N := N) hX) u)).symm.trans ?_
  rfl

theorem truncAntipode_H (i : I) :
    (truncAntipode a d N (truncSym a d N (freeH i))).unop = -truncSym a d N (freeH i) := by
  change (truncAntipode a d N (truncMk a d N (PowerSeries.C (freeH i)))).unop = _
  rw [truncAntipode_truncMk, antipodeSeries_H, map_neg]
  rfl

theorem truncAntipode_E (i : I) :
    (truncAntipode a d N (truncSym a d N (freeE i))).unop =
      -(truncK a d N i (-freeH i) * truncSym a d N (freeE i)) := by
  change (truncAntipode a d N (truncMk a d N (PowerSeries.C (freeE i)))).unop = _
  rw [truncAntipode_truncMk, antipodeSeries_E, map_neg, map_mul]
  rfl

theorem truncAntipode_F (i : I) :
    (truncAntipode a d N (truncSym a d N (freeF i))).unop =
      -(truncSym a d N (freeF i) * truncK a d N i (freeH i)) := by
  change (truncAntipode a d N (truncMk a d N (PowerSeries.C (freeF i)))).unop = _
  rw [truncAntipode_truncMk, antipodeSeries_F, map_neg, map_mul]
  rfl

theorem truncAntipode_K (i : I) :
    (truncAntipode a d N (truncK a d N i (freeH i))).unop = truncK a d N i (-freeH i) ∧
      (truncAntipode a d N (truncK a d N i (-freeH i))).unop = truncK a d N i (freeH i) := by
  constructor
  · rw [truncK, truncAntipode_truncMk, (antipodeSeries_kSeries d i).1]; rfl
  · rw [truncK, truncAntipode_truncMk, (antipodeSeries_kSeries d i).2]; rfl

instance instHopfAlgebraTruncation : HopfAlgebra (TruncScalar k N) (Truncation a d N) :=
  { instBialgebraTruncation a d N with
    antipode := antiEnd (truncAntipode a d N)
    mul_antipode_rTensor_comul := mul_antiEnd_rTensor_comul _ (adjoin_truncSym a d N) fun x hx ↦ by
      obtain ⟨z, rfl⟩ := hx
      change LinearMap.mul' (TruncScalar k N) (Truncation a d N)
          ((antiEnd (truncAntipode a d N)).rTensor (Truncation a d N)
            (truncComul a d N (truncSym a d N (FreeAlgebra.ι k z)))) =
        algebraMap _ _ (truncCounit a d N (truncSym a d N (FreeAlgebra.ι k z)))
      rcases z with i | i | i
      · change LinearMap.mul' _ _ ((antiEnd _).rTensor _
          (truncComul a d N (truncSym a d N (freeH i)))) = _
        simp [truncComul_H, truncAntipode_H, counit]
      · change LinearMap.mul' _ _ ((antiEnd _).rTensor _
          (truncComul a d N (truncSym a d N (freeE i)))) = _
        simp [truncComul_E, truncAntipode_E, (truncAntipode_K a d N i).1, counit]
      · change LinearMap.mul' _ _ ((antiEnd _).rTensor _
          (truncComul a d N (truncSym a d N (freeF i)))) = _
        simp [truncComul_F, truncAntipode_F, counit, mul_assoc, truncK_mul_neg]
    mul_antipode_lTensor_comul := mul_antiEnd_lTensor_comul _ (adjoin_truncSym a d N) fun x hx ↦ by
      obtain ⟨z, rfl⟩ := hx
      change LinearMap.mul' (TruncScalar k N) (Truncation a d N)
          ((antiEnd (truncAntipode a d N)).lTensor (Truncation a d N)
            (truncComul a d N (truncSym a d N (FreeAlgebra.ι k z)))) =
        algebraMap _ _ (truncCounit a d N (truncSym a d N (FreeAlgebra.ι k z)))
      rcases z with i | i | i
      · change LinearMap.mul' _ _ ((antiEnd _).lTensor _
          (truncComul a d N (truncSym a d N (freeH i)))) = _
        simp [truncComul_H, truncAntipode_H, counit]
      · change LinearMap.mul' _ _ ((antiEnd _).lTensor _
          (truncComul a d N (truncSym a d N (freeE i)))) = _
        simp [truncComul_E, truncAntipode_E, counit, ← mul_assoc, truncK_mul_neg]
      · change LinearMap.mul' _ _ ((antiEnd _).lTensor _
          (truncComul a d N (truncSym a d N (freeF i)))) = _
        simp [truncComul_F, truncAntipode_F, (truncAntipode_K a d N i).2, counit] }

/-- The antipode on the class of a series is the class of the antipode. -/
theorem antipode_truncMk (u : PowerSeries (Free I k)) :
    HopfAlgebra.antipode (TruncScalar k N) (truncMk a d N u) =
      truncMk a d N (antipodeSeries d u).unop :=
  truncAntipode_truncMk a d N u

end Canon.FormalQuantumGroup

end
