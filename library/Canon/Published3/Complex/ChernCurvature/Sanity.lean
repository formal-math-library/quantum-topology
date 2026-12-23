/-
Tests of the curvature of a Hermitian holomorphic line bundle.
-/
import Canon.Lemmas.Links3.Complex.FubiniStudy
import Canon.Published3.Complex.ChernCurvature

/-!
# Tests of the curvature of a Hermitian holomorphic line bundle
-/

namespace Published3.HermitianLineBundle

open Complex Filter Set
open scoped ComplexConjugate Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The squared length of a frame is smooth where the frame is defined. -/
private theorem contMDiffAt_normSq (L : HermitianLineBundle E M) {i : L.Index} {x : M}
    (hx : x ∈ L.core.baseSet i) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (L.normSq i) x :=
  (L.contMDiffOn_normSq i).contMDiffAt ((L.core.isOpen_baseSet i).mem_nhds hx)

variable [IsManifold 𝓘(ℂ, E) ω M]

/-- The curvature is `-d ∂̄ log |e|²` for every local frame `e`. -/
theorem curvature_eq_frame (L : HermitianLineBundle E M) {i : L.Index} {x : M}
    (hx : x ∈ L.core.baseSet i) :
    L.curvature x = -Manifold.extDeriv 𝓘(ℝ, E) (Manifold.dolbeault
      (functionForm fun y => ((Real.log (L.normSq i y) : ℝ) : ℂ))) x := by
  set j := L.core.indexAt x with hj
  have hxj : x ∈ L.core.baseSet j := L.core.mem_baseSet_at x
  have hn := ((L.core.isOpen_baseSet i).inter (L.core.isOpen_baseSet j)).mem_nhds ⟨hx, hxj⟩
  refine congrArg Neg.neg (extDeriv_dolbeault_log_mul
    ((L.contMDiffOn_transition i j).contMDiffAt hn) (L.transition_ne_zero hx hxj)
    (L.contMDiffAt_normSq hxj) (L.normSq_pos j x hxj).ne' ?_).symm
  exact eventually_of_mem hn fun y hy => L.normSq_eq i j y hy

/-- Isometric bundles have the same curvature. -/
theorem curvature_eq_of_isIsometric {L L' : HermitianLineBundle E M} (h : IsIsometric L L') :
    L.curvature = L'.curvature := by
  obtain ⟨u, hu, -, hn⟩ := h
  funext x
  have hi := L.core.mem_baseSet_at x
  have hj := L'.core.mem_baseSet_at x
  have hU := ((L.core.isOpen_baseSet _).inter (L'.core.isOpen_baseSet _)).mem_nhds ⟨hi, hj⟩
  have h0 : u (L.core.indexAt x) (L'.core.indexAt x) x ≠ 0 := fun h0 => by
    have h1 := L.normSq_pos _ x hi
    rw [hn _ _ x ⟨hi, hj⟩, h0] at h1
    simp at h1
  exact congrArg Neg.neg (extDeriv_dolbeault_log_mul ((hu _ _).contMDiffAt hU) h0
    (L'.contMDiffAt_normSq hj) (L'.normSq_pos _ x hj).ne'
    (eventually_of_mem hU fun y hy => hn _ _ y hy))

/-- The curvature of a dual bundle is the negative of that of the bundle. -/
theorem curvature_dual (L : HermitianLineBundle E M) : L.dual.curvature = -L.curvature := by
  funext x
  have hx := L.core.mem_baseSet_at x
  have h := extDeriv_dolbeault_neg ((contMDiffAt_log (L.contMDiffAt_normSq hx)
    (L.normSq_pos _ x hx).ne').of_le ENat.LEInfty.out)
  refine congrArg Neg.neg ((extDeriv_dolbeault_congr (Eventually.of_forall fun y => ?_)).trans h)
  change ((Real.log (L.normSq _ y)⁻¹ : ℝ) : ℂ) = _
  rw [Real.log_inv, ofReal_neg]
  rfl

/-- The curvature of a tensor product is the sum of those of the factors. -/
theorem curvature_tensor {κ : Type*} [Fintype κ] (L : κ → HermitianLineBundle E M) :
    (tensor L).curvature = ∑ k, (L k).curvature := by
  funext x
  have hx := fun k => (L k).core.mem_baseSet_at x
  have h := extDeriv_dolbeault_sum Finset.univ fun k => (contMDiffAt_log
    ((L k).contMDiffAt_normSq (hx k)) ((L k).normSq_pos _ x (hx k)).ne').of_le ENat.LEInfty.out
  refine (congrArg Neg.neg ((extDeriv_dolbeault_congr ?_).trans h)).trans ?_
  · filter_upwards [eventually_all.2 fun k => ((L k).core.isOpen_baseSet _).mem_nhds (hx k)]
      with y hy
    change ((Real.log (∏ k, (L k).normSq ((L k).core.indexAt x) y) : ℝ) : ℂ) = _
    rw [Real.log_prod fun k _ => ((L k).normSq_pos _ y (hy k)).ne', ofReal_sum]
  · rw [Finset.sum_apply, ← Finset.sum_neg_distrib]
    rfl

/-- The curvature of a pullback is the pullback of the curvature. -/
theorem curvature_pullback (L : HermitianLineBundle E M) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ω N]
    (f : N → M) (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω f) :
    (L.pullback f hf).curvature = Manifold.pullback 𝓘(ℝ, F) 𝓘(ℝ, E) f L.curvature := by
  funext y
  have hy := L.core.mem_baseSet_at (f y)
  exact congrArg Neg.neg (extDeriv_dolbeault_comp hf ((contMDiffAt_log (L.contMDiffAt_normSq hy)
    (L.normSq_pos _ _ hy).ne').of_le ENat.LEInfty.out))

/-- The curvature is a closed form. -/
theorem curvature_closed (L : HermitianLineBundle E M) :
    Manifold.extDeriv 𝓘(ℝ, E) L.curvature = 0 := by
  funext x
  have hx := L.core.mem_baseSet_at x
  have hU := L.core.isOpen_baseSet (L.core.indexAt x)
  have hl := fun y (hy : y ∈ L.core.baseSet (L.core.indexAt x)) =>
    contMDiffAt_log (L.contMDiffAt_normSq hy) (L.normSq_pos _ y hy).ne'
  rw [Manifold.extDeriv_congr_of_eqOn hU (fun y hy => (L.curvature_eq_frame hy).trans
    (extDeriv_dolbeault_neg ((hl y hy).of_le ENat.LEInfty.out)).symm) hx]
  refine Manifold.extDeriv_extDeriv_apply hU (fun y hy => ?_) hx
  exact (contDiffAt_formInChartB_dolbeault
    (contDiff_neg.contDiffAt.contMDiffAt.comp y (hl y hy))).contDiffWithinAt

/-- The bundle `𝒪(1)` with the Fubini–Study metric over the affine line, where
`|e|² = 1 / (1 + |z|²)`, has the curvature `dz ∧ dz̄ / (1 + |z|²)²`. -/
theorem curvature_fubiniStudy {h : ℂ → ℝ} (h₀ : ∀ z, 0 < h z) (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h)
    (he : ∀ z, h z = (1 + ‖z‖ ^ 2)⁻¹) (z : ℂ) :
    (trivial h h₀ hh).curvature z ![(1 : ℂ), I] = -2 * I / (1 + ‖z‖ ^ 2) ^ 2 := by
  have e : (fun y => ((Real.log (h y) : ℝ) : ℂ)) = fun y => ((-Real.log (1 + ‖y‖ ^ 2) : ℝ) : ℂ) :=
    funext fun y => by rw [he, Real.log_inv]
  refine (congrArg Neg.neg (congrArg (fun f => Manifold.extDeriv 𝓘(ℝ, ℂ) (Manifold.dolbeault
    (functionForm (E := ℂ) f)) z ![(1 : ℂ), I]) e)).trans ?_
  rw [extDeriv_dolbeault_fubiniStudy]
  ring

end Published3.HermitianLineBundle
