import Canon.Lemmas.CobordismGeneral.Sites.NegativeProjection
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Normed

/-!
# The negative projection is smooth

Where a symmetric matrix is positive off a negative projection, the equations of an idempotent
which commutes with it have, as derivative in the projection, an injective map: its blocks are
those of the direction and, between the two spans, the commutator with the matrix, which is
injective as the matrix is nonpositive on the one and positive on the other.  So near such a matrix
the negative projections of its rank are the values of one smooth map.

## Main results

* `CobordismGeneral.eq_zero_of_mul_comm_of_signs`: the commutator is injective between the spans.
* `CobordismGeneral.contDiffAt_negativeProjection`: **negative projections are smooth.**
-/

open Matrix Filter Set
open scoped ContDiff Topology Matrix.Norms.Operator

noncomputable section

namespace CobordismGeneral

variable {d r : ℕ} {H Q X : Matrix (Fin d) (Fin d) ℝ}

/-- A map between the two spans which commutes with the matrix is zero. -/
theorem eq_zero_of_mul_comm_of_signs (hQ : IsNegativeProjection H r Q) (hoff : IsPositiveOff H Q)
    (hl : Q * X = X) (hr : X * Q = 0) (hc : H * X = X * H) : X = 0 := by
  have h₁ : (Xᵀ * H * X).trace ≤ 0 := by
    rw [trace_transpose_mul_mul]
    exact Finset.sum_nonpos fun j _ ↦ hQ.nonpos_of_eq (by
      rw [← mulVec_single_one, mulVec_mulVec, hl])
  have hcol : ∀ j, Q *ᵥ Xᵀ.col j = 0 := fun j ↦ by
    rw [← mulVec_single_one, mulVec_mulVec, ← hQ.transpose_eq, ← transpose_mul, hr, transpose_zero,
      zero_mulVec]
  have e : (Xᵀ * H * X).trace = (Xᵀᵀ * H * Xᵀ).trace := by
    rw [transpose_transpose, Matrix.mul_assoc, hc, ← Matrix.mul_assoc,
      trace_mul_comm (Xᵀ * X) H, ← Matrix.mul_assoc, trace_mul_comm (H * Xᵀ) X, ← Matrix.mul_assoc]
  rw [e, trace_transpose_mul_mul] at h₁
  have h₀ : ∀ j, Xᵀ.col j = 0 := fun j ↦ by
    by_contra hne
    have hpos : 0 < ∑ j, Xᵀ.col j ⬝ᵥ H *ᵥ Xᵀ.col j :=
      Finset.sum_pos' (fun j _ ↦ hQ.nonneg_of_eq_zero (hcol j))
        ⟨j, Finset.mem_univ _, hoff _ (hcol j) hne⟩
    exact h₁.not_gt hpos
  ext a b
  exact congrFun (h₀ a) b

/-- The equations linearised at a negative projection have no nonzero solution. -/
theorem eq_zero_of_projection_linearised (hQ : IsNegativeProjection H r Q)
    (hoff : IsPositiveOff H Q) (hsymm : Hᵀ = H) {δ : Matrix (Fin d) (Fin d) ℝ}
    (h : Q * (Q * δ + δ * Q - δ) * Q + (1 - Q) * (Q * δ + δ * Q - δ) * (1 - Q) +
      (Q * (H * δ - δ * H) * (1 - Q) + (1 - Q) * (H * δ - δ * H) * Q) = 0) : δ = 0 := by
  set C := 1 - Q
  have hCQ : C * Q = 0 := by simp [C, Matrix.sub_mul, hQ.mul_self]
  have hQC : Q * C = 0 := by simp [C, Matrix.mul_sub, hQ.mul_self]
  have hCC : C * C = C := by simp [C, Matrix.mul_sub, Matrix.sub_mul, hQ.mul_self]
  have hHC : H * C = C * H := by simp [C, Matrix.mul_sub, Matrix.sub_mul, hQ.commute]
  have mQ : ∀ M, Q * (Q * M) = Q * M := fun M ↦ by rw [← Matrix.mul_assoc, hQ.mul_self]
  have mC : ∀ M, C * (C * M) = C * M := fun M ↦ by rw [← Matrix.mul_assoc, hCC]
  have mQC : ∀ M, Q * (C * M) = 0 := fun M ↦ by rw [← Matrix.mul_assoc, hQC, Matrix.zero_mul]
  have mCQ : ∀ M, C * (Q * M) = 0 := fun M ↦ by rw [← Matrix.mul_assoc, hCQ, Matrix.zero_mul]
  have mH : ∀ M, Q * (H * M) = H * (Q * M) := fun M ↦ by
    rw [← Matrix.mul_assoc, ← hQ.commute, Matrix.mul_assoc]
  have mHC : ∀ M, C * (H * M) = H * (C * M) := fun M ↦ by
    rw [← Matrix.mul_assoc, ← hHC, Matrix.mul_assoc]
  have h₁ := congrArg (fun M ↦ Q * M * Q) h
  have h₂ := congrArg (fun M ↦ C * M * C) h
  have h₃ := congrArg (fun M ↦ Q * M * C) h
  have h₄ := congrArg (fun M ↦ C * M * Q) h
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, mQ, mC, mQC, mCQ,
    mH, mHC, hQ.commute, hHC, hQ.mul_self, hQC, hCQ, hCC, add_zero, zero_add, zero_sub, sub_self,
    neg_eq_zero, sub_eq_zero, add_sub_cancel_right] at h₁ h₂ h₃ h₄
  have e₁ : Q * δ * C = 0 := eq_zero_of_mul_comm_of_signs hQ hoff
    (by simp [Matrix.mul_assoc, mQ]) (by simp [Matrix.mul_assoc, hCQ])
    (by simpa [Matrix.mul_assoc, hQ.commute, hHC, mH, mHC] using h₃)
  have hCt : Cᵀ = C := by simp [C, hQ.transpose_eq]
  have e₂ : Q * δᵀ * C = 0 := eq_zero_of_mul_comm_of_signs hQ hoff
    (by simp [Matrix.mul_assoc, mQ]) (by simp [Matrix.mul_assoc, hCQ]) (by
      have h₄' : H * (C * δ * Q) = C * δ * Q * H := by
        simpa [Matrix.mul_assoc, hQ.commute, hHC, mH, mHC] using h₄
      simpa [transpose_mul, hsymm, hQ.transpose_eq, hCt, Matrix.mul_assoc] using
        (congrArg transpose h₄').symm)
  have e₃ : C * δ * Q = 0 := by
    simpa [transpose_mul, hQ.transpose_eq, hCt, Matrix.mul_assoc] using congrArg transpose e₂
  have : δ = Q * δ * Q + Q * δ * C + C * δ * Q + C * δ * C := by
    simp [C, Matrix.mul_sub, Matrix.sub_mul]
  rw [this, e₁, e₃, show Q * δ * Q = 0 by rw [Matrix.mul_assoc, h₁],
    show C * δ * C = 0 by rw [Matrix.mul_assoc, h₂]]
  simp

/-- **Negative projections are smooth**: near a symmetric matrix which is positive off one of
them those of the rank are the values of one smooth map. -/
theorem contDiffAt_negativeProjection {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Hf Qf : P → Matrix (Fin d) (Fin d) ℝ} {x : P}
    (hH : ∀ a b, ContDiffAt ℝ ∞ (fun y ↦ Hf y a b) x) (hsymm : (Hf x)ᵀ = Hf x)
    (hQ : ∀ᶠ y in 𝓝 x, IsNegativeProjection (Hf y) r (Qf y))
    (hoff : IsPositiveOff (Hf x) (Qf x)) (a b : Fin d) :
    ContDiffAt ℝ ∞ (fun y ↦ Qf y a b) x := by
  let M := Matrix (Fin d) (Fin d) ℝ
  have hHf : ContDiffAt ℝ ∞ Hf x :=
    (ContDiffAt.sum (s := Finset.univ) fun a _ ↦
      ContDiffAt.sum (s := Finset.univ) fun b _ ↦ (hH a b).smul
      (contDiffAt_const (c := (Matrix.single a b (1 : ℝ) : M)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        conv_lhs => rw [Matrix.matrix_eq_sum_single (Hf y)]
        simp [Matrix.smul_single])
  set A := Qf x
  have hA := hQ.self_of_nhds
  let B₁ : M →L[ℝ] M := ContinuousLinearMap.mulLeftRight ℝ M A A +
    ContinuousLinearMap.mulLeftRight ℝ M (1 - A) (1 - A)
  let B₂ : M →L[ℝ] M := ContinuousLinearMap.mulLeftRight ℝ M A (1 - A) +
    ContinuousLinearMap.mulLeftRight ℝ M (1 - A) A
  let f : M × M → M := fun z ↦ B₁ (z.2 * z.2 - z.2) + B₂ (z.1 * z.2 - z.2 * z.1)
  have hf : ContDiff ℝ ∞ f :=
    (B₁.contDiff.comp ((contDiff_snd.mul contDiff_snd).sub contDiff_snd)).add
      (B₂.contDiff.comp ((contDiff_fst.mul contDiff_snd).sub (contDiff_snd.mul contDiff_fst)))
  set u : M × M := (Hf x, A)
  have hq := hasFDerivAt_snd (𝕜 := ℝ) (p := u)
  have hh := hasFDerivAt_fst (𝕜 := ℝ) (p := u)
  have hd : HasFDerivAt f _ u :=
    (B₁.hasFDerivAt.comp u ((hq.mul' hq).sub hq)).add
      (B₂.hasFDerivAt.comp u ((hh.mul' hq).sub (hq.mul' hh)))
  set D := fderiv ℝ f u ∘L .inr ℝ M M with hD
  have hDδ : ∀ δ, D δ = B₁ (A * δ + δ * A - δ) + B₂ (Hf x * δ - δ * Hf x) := fun δ ↦ by
    rw [hD, ContinuousLinearMap.comp_apply, hd.fderiv]
    show B₁ (A * δ + δ * A - δ) + B₂ (Hf x * δ + 0 * A - (A * 0 + δ * Hf x)) = _
    simp
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun δ hδ ↦ by
    rw [hDδ] at hδ
    exact eq_zero_of_projection_linearised hA hoff hsymm hδ
  have hinv : D.IsInvertible :=
    ⟨(LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩).toContinuousLinearEquiv,
        rfl⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG := hf.contDiffAt.contDiffAt_implicitFunction (u := u) hn hinv
  have huniq : ∀ Q', IsNegativeProjection (Hf x) r Q' → Q' = A :=
    fun Q' hQ' ↦ hA.eq_of_isPositiveOff hQ' hoff
  have hQc : ContinuousAt Qf x := continuousAt_negativeProjection hHf.continuousAt hQ huniq
  have hzero : ∀ᶠ y in 𝓝 x, f (Hf y, Qf y) = f u := by
    have e : ∀ {H Q : Matrix (Fin d) (Fin d) ℝ}, IsNegativeProjection H r Q → f (H, Q) = 0 :=
      fun h ↦ by simp [f, h.mul_self, h.commute]
    exact hQ.mono fun y hy ↦ (e hy).trans (e hA).symm
  have hev : ∀ᶠ y in 𝓝 x, hf.contDiffAt.implicitFunction (u := u) hn hinv (Hf y) = Qf y := by
    filter_upwards [((hHf.continuousAt.prodMk hQc).eventually
      (hf.contDiffAt.eventually_apply_eq_iff_implicitFunction (u := u) hn hinv)), hzero]
      with y h₁ h₂
    exact h₁.1 h₂
  let entry : M →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun N ↦ N a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine (entry.contDiff.contDiffAt.comp x (hG.comp x hHf)).congr_of_eventuallyEq ?_
  exact hev.mono fun y hy ↦ (congrArg (fun N : M ↦ N a b) hy).symm

end CobordismGeneral
