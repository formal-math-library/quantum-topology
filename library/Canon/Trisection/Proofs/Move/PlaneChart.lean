/-
The disc of the surface in a trisection chart.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Sum
import Canon.Lemmas.HandleCalculus.Corner.SectorTube
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.Topology.DiffOfCollar
import Canon.Trisection.Manifold
import Mathlib.Analysis.Complex.Basic

/-!
# Plane charts of surfaces

The first two coordinates of a trisection chart give a chart of the plane on the core of a sector
tube.  The inversion of four-space reads on these coordinates, after scaling, as the inverse of a
complex number.

## Main results

* `HandleCalculus.exists_corePlaneChart`: the chart.
* `HandleCalculus.inv₄_corePlane_scaledPlane`: the inversion.
-/

open Set Function Metric Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point of four-space with given first two coordinates and the others zero. -/
def corePlane : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (splitPlane.symm : (E2 × E2) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (ContinuousLinearMap.inl ℝ E2 E2)

theorem splitPlane_corePlane (v : E2) : splitPlane (corePlane v) = (v, 0) :=
  splitPlane.apply_symm_apply (v, 0)

theorem injective_corePlane : Injective corePlane := fun v w e => by
  have := congrArg Prod.fst ((splitPlane_corePlane v).symm.trans
    ((congrArg splitPlane e).trans (splitPlane_corePlane w)))
  exact this

theorem norm_corePlane (v : E2) : ‖corePlane v‖ = ‖v‖ := by
  show ‖(!₂[v 0, v 1, (0 : E2) 0, (0 : E2) 1] : EuclideanSpace ℝ (Fin 4))‖ = ‖v‖
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]

theorem corePlane_mem_sectorBlock (v : E2) (c : Fin 3) : corePlane v ∈ sectorBlock c := by
  show (splitPlane (corePlane v)).2 ∈ Trisection.sector c
  rw [splitPlane_corePlane]
  obtain ⟨h0, h1, h2⟩ := (Trisection.SphereTrisection.mem_sector_inter_iff (0 : E2)).2 rfl
  fin_cases c
  exacts [h0, h1, h2]

theorem exists_eq_corePlane {x : EuclideanSpace ℝ (Fin 4)} (hx : ∀ c, x ∈ sectorBlock c) :
    ∃ v, x = corePlane v := by
  refine ⟨(splitPlane x).1, splitPlane.injective (Prod.ext ?_ ?_)⟩
  · rw [splitPlane_corePlane]
  · rw [splitPlane_corePlane]
    exact (Trisection.SphereTrisection.mem_sector_inter_iff _).1 ⟨hx 0, hx 1, hx 2⟩

/-- The complex plane scaled onto the plane. -/
def scaledPlane {r : ℝ} (hr : r ≠ 0) : ℂ ≃L[ℝ] E2 :=
  planeEquiv.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr))

theorem scaledPlane_apply {r : ℝ} (hr : r ≠ 0) (z : ℂ) : scaledPlane hr z = r • planeEquiv z :=
  rfl

theorem norm_scaledPlane {r : ℝ} (hr : r ≠ 0) (z : ℂ) : ‖scaledPlane hr z‖ = |r| * ‖z‖ := by
  rw [scaledPlane_apply, norm_smul, planeEquiv.norm_map, Real.norm_eq_abs]

/-- On the plane the inversion of four-space is the inverse, conjugated, with the inverse
scale. -/
theorem inv₄_corePlane_scaledPlane {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    inv₄ (corePlane (scaledPlane hr z)) =
      corePlane ((Complex.conjCLE.trans (scaledPlane (inv_ne_zero hr))) z⁻¹) := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [inv₄_eq_smul, ← map_smul, norm_corePlane, norm_scaledPlane, scaledPlane_apply, smul_smul]
  congr 1
  show _ = scaledPlane (inv_ne_zero hr) (starRingEnd ℂ z⁻¹)
  have hconj : starRingEnd ℂ z⁻¹ = (‖z‖ ^ 2)⁻¹ • z := by
    rw [Complex.inv_def, map_mul, Complex.conj_conj, Complex.conj_ofReal,
      Complex.normSq_eq_norm_sq, Complex.real_smul, mul_comm]
  rw [scaledPlane_apply, hconj, map_smul, smul_smul]
  congr 1
  rw [mul_pow, sq_abs]
  field_simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : Fin 3 → Set M} {Φ : S × E2 → M}
  {φ : EuclideanSpace ℝ (Fin 4) → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- **The plane chart of a trisection chart** on the core of a sector tube. -/
theorem exists_corePlaneChart (h : IsSectorTube P Φ) (hφ : IsTrisectionChart P φ) (L : ℂ ≃L[ℝ] E2) :
    ∃ e : ℂ → S, IsOpenEmbedding e ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Φ (e z, 0) = φ (corePlane (L z))) ∧ ∀ x, Φ (x, 0) ∈ range φ → x ∈ range e := by
  have hcore : ∀ z, ∃ x, Φ (x, 0) = φ (corePlane (L z)) := fun z => by
    have hm : φ (corePlane (L z)) ∈ ⋂ c, P c := mem_iInter.2 fun c => by
      have := (hφ.2.2 c).symm.subset (corePlane_mem_sectorBlock (L z) c)
      exact this
    obtain ⟨⟨x, w⟩, ⟨-, rfl : w = 0⟩, hx⟩ := h.iInter_eq.subset hm
    exact ⟨x, hx⟩
  choose e he using hcore
  set F : S → M := fun x => Φ (x, 0) with hF
  set G : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := corePlane.comp (L : ℂ →L[ℝ] E2) with hG
  have heG : F ∘ e = φ ∘ G := funext he
  have hs : ∀ z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e z := fun z => by
    obtain ⟨Q, hQ, heq⟩ := h.isLocalDiffeomorph (e z, 0)
    have hc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ (φ ∘ G) := hφ.2.1.contMDiff.comp G.contDiff.contMDiff
    have htg : (φ ∘ G) z ∈ Q.target := by
      rw [show (φ ∘ G) z = Φ (e z, 0) from (he z).symm, heq hQ]
      exact Q.map_source hQ
    refine (contMDiff_fst.contMDiffAt.comp z
      ((Q.contMDiffOn_invFun.contMDiffAt (Q.open_target.mem_nhds htg)).comp z
        hc.contMDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds (Q.open_target.mem_nhds htg)]
      with w hw
    have h1 : Φ (Q.symm ((φ ∘ G) w)) = Φ (e w, 0) :=
      ((heq (Q.toPartialEquiv.map_target hw)).trans (Q.toPartialEquiv.right_inv hw)).trans
        (he w).symm
    exact (congrArg Prod.fst (h.isOpenEmbedding.injective h1)).symm
  have hFd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 4) F x := fun x =>
    ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp x
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hinj : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z v w hvw => by
    have h1 := mfderiv_comp z (hFd (e z)) ((hs z).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp z ((hφ.2.1 (G z)).mdifferentiableAt (by simp))
      (G.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) z)
    rw [heG] at h1
    have h3 : mfderiv 𝓘(ℝ, ℂ) (𝓡 4) (φ ∘ G) z v = mfderiv 𝓘(ℝ, ℂ) (𝓡 4) (φ ∘ G) z w := by
      rw [h1]
      exact congrArg (mfderiv (𝓡 2) (𝓡 4) F (e z)) hvw
    rw [h2] at h3
    have h4 := ((hφ.2.1 (G z)).bijective_mfderiv (by simp)).1 h3
    rw [mfderiv_eq_fderiv, G.fderiv] at h4
    exact (injective_corePlane.comp L.injective) h4
  have hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z) := fun z => by
    let A : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z
    exact ⟨hinj z, (A.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 (hinj z)⟩
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := fun z =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hs) (hbij z)
  refine ⟨e, IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun a b e' => L.injective (injective_corePlane (hφ.1.injective ?_))) hl.isOpenMap, hl, he,
    fun x ⟨u, hu⟩ => ?_⟩
  · rw [← he a, ← he b, e']
  · obtain ⟨v, rfl⟩ := exists_eq_corePlane fun c => (hφ.2.2 c).subset
      (show φ u ∈ P c from hu ▸ mem_iInter.1
        (h.iInter_eq.ge ⟨(x, 0), ⟨mem_univ _, rfl⟩, rfl⟩) c)
    refine ⟨L.symm v, congrArg Prod.fst (h.isOpenEmbedding.injective
      (a₁ := (e (L.symm v), 0)) (a₂ := (x, 0)) ?_)⟩
    rw [he, L.apply_symm_apply, hu]

omit [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] in
/-- Removing a closed disc of a chart keeps a set connected. -/
theorem isPreconnected_sdiff_chartDisc [T2Space S] {W : Set S} (hW : IsPreconnected W)
    {e : ℂ → S} (he : IsOpenEmbedding e) (hsub : e '' closedBall 0 2 ⊆ W) :
    IsPreconnected (W \ e '' closedBall 0 (1 / 2)) := by
  have hshell : IsPreconnected ((fun z : ℂ => (2 : ℝ) • z) '' {z : ℂ | 1 / 4 < ‖z‖ ∧ ‖z‖ < 1}) :=
    (Schoenflies.isPreconnected_shell
      (Module.lt_rank_of_lt_finrank (by simp [Complex.finrank_real_complex]))
      (by norm_num)).image _ (by fun_prop)
  refine hW.diff_of_collar (he.isOpenMap _ (isOpen_ball (x := (0 : ℂ)) (ε := 2))) ?_
    (hshell.image e he.continuous.continuousOn) ?_ ?_
  · rw [((isCompact_closedBall _ _).image he.continuous).isClosed.closure_eq]
    exact image_mono (closedBall_subset_ball (by norm_num))
  · rintro _ ⟨_, ⟨z, ⟨h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨hsub (mem_image_of_mem e ?_), ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
      linarith
    · rintro ⟨w, hw, e'⟩
      rw [he.injective e', mem_closedBall_zero_iff, norm_smul, Real.norm_two] at hw
      linarith
  · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    by_cases hh : z ∈ closedBall (0 : ℂ) (1 / 2)
    · exact Or.inl (mem_image_of_mem e hh)
    · rw [mem_closedBall_zero_iff, not_le] at hh
      rw [mem_ball_zero_iff] at hz
      refine Or.inr (mem_image_of_mem e ⟨(2 : ℝ)⁻¹ • z, ?_, by simp⟩)
      simp only [mem_ofPred_eq, norm_smul, norm_inv, Real.norm_two]
      exact ⟨by linarith, by linarith⟩

end HandleCalculus

end
