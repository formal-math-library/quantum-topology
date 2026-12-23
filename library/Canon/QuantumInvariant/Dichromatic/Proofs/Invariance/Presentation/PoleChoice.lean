/-
A rotation with the pole off given curves and off the holes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.HollowCut
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.RoundCircles
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The choice of the pole

Finitely many smooth curves do not cover an open set of the sphere.  So an orientation preserving
rotation puts the pole off given loops and off the holes of a cut inside a hollow ball.

## Main results

* `HandleCalculus.exists_det_pos_apply_eq_northPole`, `HandleCalculus.exists_pole`.
-/

noncomputable section

open Set Metric Module
open scoped ContDiff Topology RealInnerProductSpace
open Kirby Kirby.Straightening
open Canon (SphereThree)

namespace HandleCalculus

/-- An orientation preserving isometry carries any point of the sphere to the pole. -/
theorem exists_det_pos_apply_eq_northPole (q : SphereThree) :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) ∧
      A q.1 = SphereThree.northPole.1 := by
  set N : EuclideanSpace ℝ (Fin 4) := SphereThree.northPole.1
  rcases eq_or_ne q.1 N with h | h
  · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_, h⟩
    show (0 : ℝ) < LinearMap.det LinearMap.id
    simp
  · have hn : ‖q.1‖ = ‖N‖ := by simp [N, mem_sphere_zero_iff_norm.1 q.2]
    set u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have hu : u ≠ 0 := fun h0 => by
      simpa [u] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h0
    refine ⟨(ℝ ∙ (q.1 - N))ᗮ.reflection.trans (ℝ ∙ u)ᗮ.reflection, ?_, ?_⟩
    · show 0 < LinearMap.det ((ℝ ∙ u)ᗮ.reflection.toLinearMap ∘ₗ
        (ℝ ∙ (q.1 - N))ᗮ.reflection.toLinearMap)
      rw [LinearMap.det_comp, Submodule.det_reflection, Submodule.det_reflection,
        Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hu, finrank_span_singleton (sub_ne_zero.2 h)]
      norm_num
    · rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub hn]
      refine Submodule.reflection_mem_subspace_eq_self ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [u, N, SphereThree.northPole, SphereThree.mk', EuclideanSpace.inner_single_left]

variable {n m : ℕ} {c : Fin n → ℂ} {ε μ ν ρ : ℝ}

/-- An orientation preserving isometry has the pole off the holes and carries none of the given
curves through it. -/
theorem exists_pole (h : HollowCut.IsCutData c ε μ ν ρ)
    (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)) (hγ : ∀ k, ContDiff ℝ 1 (γ k)) :
    ∃ A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) ∧
      (∀ i, ν < ‖ρ • poleCoord A - c i‖ ^ 2) ∧
      ∀ k t, A (γ k t) ≠ SphereThree.northPole.1 := by
  -- one map of three variables whose range holds the cones over all curves
  let χ : Fin m → ℝ → ℝ := fun k u => Real.smoothTransition (1 - 2 * (u - k) ^ 2)
  let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun x => x.2.1 • ∑ k, χ k x.1 • γ k x.2.2
  have hF : ContDiff ℝ 1 F := contDiff_snd.fst.smul (ContDiff.sum fun k _ =>
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      ((contDiff_fst.sub contDiff_const).pow 2)))).smul ((hγ k).comp contDiff_snd.snd))
  have hrange : ∀ (k : Fin m) (s t : ℝ), s • γ k t ∈ range F := fun k s t => by
    refine ⟨((k : ℝ), s, t), ?_⟩
    simp only [F]
    rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
    · simp [χ, Real.smoothTransition.one_of_one_le]
    · have h1 : (1 : ℝ) ≤ ((k : ℝ) - l) ^ 2 := by
        have hz : ((k : ℕ) : ℤ) - ((l : ℕ) : ℤ) ≠ 0 := fun e => hl (Fin.ext (by omega))
        have : (1 : ℤ) ≤ (((k : ℕ) : ℤ) - ((l : ℕ) : ℤ)) ^ 2 :=
          (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hz)
        exact_mod_cast this
      rw [show χ l (k : ℝ) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  -- the open cone over the part of the sphere off the holes
  set W : Set (EuclideanSpace ℝ (Fin 4)) :=
    {x | x ≠ 0 ∧ ∀ i, ν < ‖ρ • secondCoord (‖x‖⁻¹ • x) - c i‖ ^ 2}
  have hW : IsOpen W := by
    have hc : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin 4) => secondCoord (‖x‖⁻¹ • x)) {x | x ≠ 0} :=
      continuous_secondCoord'.comp_continuousOn
        ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul continuousOn_id)
    refine isOpen_iff_mem_nhds.2 fun x hx => Filter.eventually_and.2
      ⟨isOpen_ne.mem_nhds hx.1, Filter.eventually_all.2 fun i => ?_⟩
    exact (((continuous_const_smul ρ).continuousAt.comp
      (hc.continuousAt (isOpen_ne.mem_nhds hx.1))).sub continuousAt_const).norm.pow 2
        |>.eventually_const_lt (hx.2 i)
  have hne : join 0 Complex.I ∈ W := by
    have h1 : ‖join 0 Complex.I‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_join]
      simp
    refine ⟨fun h0 => by simp [h0] at h1, fun i => ?_⟩
    rw [h1, inv_one, one_smul, secondCoord_join]
    refine Real.lt_sq_of_sqrt_lt ?_
    have h2 := norm_sub_norm_le (ρ • Complex.I) (c i)
    rw [norm_smul, Complex.norm_I, mul_one, Real.norm_of_nonneg h.pos.le] at h2
    linarith [h.norm_add_lt i]
  obtain ⟨x, hx, hxF⟩ := (hF.dense_compl_range_of_finrank_lt_finrank
    (by simp [Module.finrank_prod])).exists_mem_open hW ⟨_, hne⟩ |>.imp fun x hx => And.symm hx
  set q : SphereThree := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx.1)])⟩
  obtain ⟨A, hA, hAq⟩ := exists_det_pos_apply_eq_northPole q
  refine ⟨A, hA, fun i => ?_, fun k t e => hxF ?_⟩
  · rw [poleCoord, ← hAq, A.symm_apply_apply]
    exact hx.2 i
  · have e1 : γ k t = ‖x‖⁻¹ • x := A.injective (e.trans hAq.symm)
    have e2 : x = ‖x‖ • γ k t := by rw [e1, smul_inv_smul₀ (norm_ne_zero_iff.2 hx.1)]
    exact e2 ▸ hrange k _ t

end HandleCalculus

end
