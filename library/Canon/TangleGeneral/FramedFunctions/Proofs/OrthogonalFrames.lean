import Canon.TangleGeneral.FramedFunctions.Proofs.Reading
import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Framed functions in orthogonally changed frames

The conditions of the filtration by index see the coordinates of a frame only through their inner
product, so data allowed in a frame are allowed in every frame which differs from it by an
orthogonal matrix, the values of the covectors of the label changed by the same matrix.

## Main results

* `TangleGeneral.FramedFunctions.isInFiltration_of_isometry`: isometries keep the conditions.
* `TangleGeneral.FramedFunctions.HasDataAt.changeFrame`: conditions on changed frames.
* `TangleGeneral.FramedFunctions.HasDataAt.orthogonal`: so do orthogonal changes of frame.
-/

open Set Filter Canon.Bordism CobordismGeneral
open CobordismGeneral.Generation (Coord)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.FramedFunctions

variable {n i : ℕ} {J J' : CriticalData n} {e : Coord n ≃ₗ[ℝ] Coord n}

/-- An isometry of the coordinates keeps the conditions of the filtration by index. -/
theorem isInFiltration_of_isometry (he : ∀ u w, e u ⬝ᵥ e w = u ⬝ᵥ w)
    (hH : ∀ u w, J'.hessian u w = J.hessian (e u) (e w)) (hC : ∀ u, J'.cubic u = J.cubic (e u))
    (hl : ∀ a, J.label a = e (J'.label a)) (h : CriticalData.IsInFiltration i J) :
    CriticalData.IsInFiltration i J' := by
  have hS : ∀ {k : ℕ} {P : Coord n →ₗ[ℝ] Coord n}, J.IsSplitting k P →
      J'.IsSplitting k (e.symm.toLinearMap ∘ₗ P ∘ₗ e.toLinearMap) := by
    intro k P hP
    refine ⟨fun u ↦ by simp [hP.idempotent], fun u w ↦ ?_, ?_, fun u w ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← he _ w, ← he u]
      simp [hP.symm]
    · rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top P e.range,
        LinearEquiv.finrank_map_eq, hP.finrank_range]
    · simp [hH, hP.orth]
    · simpa [hH] using hP.neg (e u) fun h0 ↦ hu (by simp [h0])
  have hpos : ∀ {P : Coord n →ₗ[ℝ] Coord n} {u : Coord n}, e.symm (P (e u)) = 0 → P (e u) = 0 :=
    fun h0 ↦ e.symm.map_eq_zero_iff.1 h0
  have hind : ∀ {k : ℕ} {P : Coord n →ₗ[ℝ] Coord n} {h : k ≤ n},
      LinearIndependent ℝ (fun a : Fin k ↦ P (J.label (a.castLE h))) →
      LinearIndependent ℝ fun a : Fin k ↦
        (e.symm.toLinearMap ∘ₗ P ∘ₗ e.toLinearMap) (J'.label (a.castLE h)) := fun hP ↦ by
    simpa [Function.comp_def, hl] using hP.map' e.symm.toLinearMap e.symm.ker
  have hdot : ∀ u z, u ⬝ᵥ e.symm z = e u ⬝ᵥ z := fun u z ↦ by
    rw [← he u, e.apply_symm_apply]
  obtain ⟨j, rfl, h⟩ := h
  refine ⟨j, rfl, ?_⟩
  rcases h with ⟨k, hk, hkn, P, hP, hQ, hL⟩ | ⟨k, hk, hkn, P, v, z, hP, hv, hv0, hker, hQ, hL,
    ⟨c, hc⟩, hz, hz1, hcub⟩
  · refine .inl ⟨k, hk, hkn, _, hS hP, fun u hu hu0 ↦ ?_, hind hL⟩
    rw [hH]
    exact hQ _ (hpos hu) fun h0 ↦ hu0 (e.map_eq_zero_iff.1 h0)
  · refine .inr ⟨k, hk, hkn, _, e.symm v, e.symm z, hS hP, by simp [hv],
      fun h0 ↦ hv0 (e.symm.map_eq_zero_iff.1 h0), fun w ↦ by simp [hH, hker],
      fun u hu huv hu0 ↦ ?_, hind hL, ⟨c, ?_⟩, fun a ↦ ?_, ?_, ?_⟩
    · rw [hH]
      exact hQ _ (hpos hu) (hdot u v ▸ huv) fun h0 ↦ hu0 (e.map_eq_zero_iff.1 h0)
    · simp [← map_sub, hc]
    · rw [hdot, ← hl]
      exact hz a
    · rw [hdot, ← hl]
      exact hz1
    · rwa [hdot, e.apply_symm_apply, hC, e.apply_symm_apply]

variable {S : Set (Ambient (n + 1))} {x : Ambient (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
  {l : Fin (n + 1) → Fin (n + 1) → ℝ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- Combining the combinations of an orthogonal matrix gives back the coefficients. -/
theorem sum_vecMul_transpose_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (hM : Mᵀ * M = 1)
    (w : Coord (n + 1)) (v : Fin (n + 1) → X) :
    ∑ a, (w ᵥ* Mᵀ) a • ∑ b, M a b • v b = ∑ b, w b • v b := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • v b) <| congrFun
    (show (w ᵥ* Mᵀ) ᵥ* M = w by rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]) b

/-- Data allowed in a frame give those in a frame changed by an orthogonal matrix, for conditions
which pass from data with a symmetric Hessian to those read in the changed coordinates. -/
theorem HasDataAt.changeFrame {L L' : Type} {a : L}
    {a' : L'} {Q : CriticalData (n + 1) L → Prop} {Q' : CriticalData (n + 1) L' → Prop}
    (hM : M * Mᵀ = 1)
    (hQ : ∀ (z : SymmetricJet (n + 1) L) (J' : CriticalData (n + 1) L'),
      (ofJet z.1).label = a → J'.label = a' →
      (∀ u w, J'.hessian u w = (ofJet z.1).hessian (u ᵥ* M) (w ᵥ* M)) →
      (∀ u, J'.cubic u = (ofJet z.1).cubic (u ᵥ* M)) → Q (ofJet z.1) → Q' J')
    (h : HasDataAt Q S x (v, a)) :
    HasDataAt Q' S x (fun a ↦ ∑ b, M a b • v b, a') := by
  intro c' hc' hcrit
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  let E : Coord (n + 1) ≃L[ℝ] Coord (n + 1) :=
    (LinearEquiv.ofLinearMap M.vecMulLinear Mᵀ.vecMulLinear
      (LinearMap.ext fun u ↦ show (u ᵥ* Mᵀ) ᵥ* M = u by
        rw [Matrix.vecMul_vecMul, hM', Matrix.vecMul_one])
      (LinearMap.ext fun u ↦ show (u ᵥ* M) ᵥ* Mᵀ = u by
        rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one])).toContinuousLinearEquiv
  let c : Coord (n + 1) → Ambient (n + 1) := fun η ↦ c' (E.symm η)
  have hE : ∀ w, E.symm w = w ᵥ* Mᵀ := fun w ↦ rfl
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Coord (n + 1) → F) ξ w,
      fderiv ℝ (fun η ↦ f (E.symm η)) ξ w = fderiv ℝ f (E.symm ξ) (E.symm w) := fun f ξ w ↦ by
    rw [show (fun η ↦ f (E.symm η)) = f ∘ E.symm from rfl, E.symm.comp_right_fderiv]
    rfl
  have hc : IsFrameChart S x v c := by
    refine ⟨by simp [c, hc'.apply_zero], ?_, fun j ↦ ?_, ?_, fun j w ↦ ?_, fun w ↦ ?_⟩
    · exact (E.symm.continuous.tendsto' 0 0 (map_zero _)).eventually hc'.eventually_mem
    · exact ContDiffAt.comp (g := fun η ↦ (c' η).1 j) (f := E.symm) (0 : Coord (n + 1))
        (by simpa using hc'.contDiffAt_fst j) E.symm.contDiff.contDiffAt
    · exact ContDiffAt.comp (g := fun η ↦ (c' η).2) (f := E.symm) (0 : Coord (n + 1))
        (by simpa using hc'.contDiffAt_snd) E.symm.contDiff.contDiffAt
    · refine (hd (fun η ↦ (c' η).1 j) 0 w).trans ?_
      rw [map_zero, hc'.fderiv_fst]
      simpa [hE, Prod.fst_sum, Finset.sum_apply] using
        sum_vecMul_transpose_smul hM' w fun b ↦ (v b).1 j
    · refine (hd (fun η ↦ (c' η).2) 0 w).trans ?_
      rw [map_zero, hc'.fderiv_snd]
      simpa [hE, Prod.snd_sum] using sum_vecMul_transpose_smul hM' w fun b ↦ (v b).2
  have hcrit' : fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) 0 = 0 := by
    ext w
    refine (hd (fun η ↦ (c' η).2 (Fin.last n)) 0 w).trans ?_
    rw [map_zero, hcrit]
    rfl
  have h := h c hc hcrit'
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at h
  refine hQ ⟨_, chartJet_symm hc.contDiffAt_snd a⟩ _ rfl rfl (fun u w ↦ ?_) (fun u ↦ ?_) h
  · rw [← criticalData_eq_ofJet hc.contDiffAt_snd]
    let g : Coord (n + 1) → ℝ := fun ξ ↦ fderiv ℝ (fun η ↦ (c' η).2 (Fin.last n)) ξ w
    change fderiv ℝ g 0 u =
      fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c' (E.symm η)).2 (Fin.last n)) ξ (E w)) 0 (E u)
    have hg : (fun ξ ↦ fderiv ℝ (fun η ↦ (c' (E.symm η)).2 (Fin.last n)) ξ (E w)) =
        fun ξ ↦ g (E.symm ξ) :=
      funext fun ξ ↦ by rw [hd (fun η ↦ (c' η).2 (Fin.last n)), E.symm_apply_apply]
    rw [hg, hd g, map_zero, E.symm_apply_apply]
  · rw [← criticalData_eq_ofJet hc.contDiffAt_snd]
    change _ = iteratedDeriv 3 (fun r : ℝ ↦ (c' (E.symm (r • E u))).2 (Fin.last n)) 0
    simp only [map_smul, E.symm_apply_apply]
    rfl

/-- Coordinates changed by an orthogonal matrix, the labels changed by the same matrix, keep the
conditions of the filtration by index. -/
theorem isInFiltration_of_orthogonal {J J' : CriticalData (n + 1)} (hM : M * Mᵀ = 1)
    (hJ : J.label = l) (hJ' : J'.label = fun a ↦ M *ᵥ l a)
    (hH : ∀ u w, J'.hessian u w = J.hessian (u ᵥ* M) (w ᵥ* M))
    (hC : ∀ u, J'.cubic u = J.cubic (u ᵥ* M)) (h : J.IsInFiltration i) : J'.IsInFiltration i := by
  have hM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hM
  refine isInFiltration_of_isometry
    (e := LinearEquiv.ofLinearMap M.vecMulLinear Mᵀ.vecMulLinear
      (LinearMap.ext fun u ↦ show (u ᵥ* Mᵀ) ᵥ* M = u by
        rw [Matrix.vecMul_vecMul, hM', Matrix.vecMul_one])
      (LinearMap.ext fun u ↦ show (u ᵥ* M) ᵥ* Mᵀ = u by
        rw [Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]))
    (fun u w ↦ ?_) hH hC (fun a ↦ ?_) h
  · change (u ᵥ* M) ⬝ᵥ (w ᵥ* M) = u ⬝ᵥ w
    rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hM,
      Matrix.vecMul_one]
  · change J.label a = (J'.label a) ᵥ* M
    rw [hJ, hJ']
    change l a = (M *ᵥ l a) ᵥ* M
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hM', Matrix.vecMul_one]

/-- Data allowed in a frame are allowed in a frame changed by an orthogonal matrix. -/
theorem HasDataAt.orthogonal (hM : M * Mᵀ = 1)
    (h : HasDataAt (CriticalData.IsInFiltration i) S x (v, l)) :
    HasDataAt (CriticalData.IsInFiltration i) S x
      (fun a ↦ ∑ b, M a b • v b, fun a ↦ M *ᵥ l a) :=
  h.changeFrame hM fun _ _ hl hl' hH hC ↦ isInFiltration_of_orthogonal hM hl hl' hH hC

end TangleGeneral.FramedFunctions
