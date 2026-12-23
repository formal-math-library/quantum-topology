/-
A lift through a smooth positive projection, in the coordinates of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.PullbackIntegral

/-!
# Lifts in coordinates

Let the projection of a structure on a manifold be smooth and positive in the coordinates
`(x, y, log t)`.  A continuous lift of a smooth map that preserves orientation is smooth with
positive Jacobian in the coordinates `(z, t)`, and it separates the fibres of that map.  Deep in a
horoball where a translation of the group acts, the projection misses every compact set.

## Main results

* `VolumeConjecture.Expansion.contDiffOn_mapCoords_det_pos`
* `VolumeConjecture.Expansion.exists_forall_lt_t_proj_notMem`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CoordinateModels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M}
  {D : UpperHalfSpace → UpperHalfSpace}

/-- A continuous lift of a smooth positive map, in the coordinates `(x, y, log t)`. -/
theorem contDiffAt_det_pos_logChart {F : UpperHalfSpace → M} (hS : S.IsPositive oM)
    (hSs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (logChart x))
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => F (logChart x))
    (hFo : (Manifold.Orientation.euclidean 3).Preserves oM fun x => F (logChart x))
    (hD : Continuous D) (hDF : ∀ p, S.proj (D p) = F p) (x : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ ∞ (fun x => logChartHomeomorph.symm (D (logChart x))) x ∧
      0 < (fderiv ℝ (fun x => logChartHomeomorph.symm (D (logChart x))) x).det := by
  set ψ := fun x => logChartHomeomorph.symm (D (logChart x)) with hψ
  set f := fun x => S.proj (logChart x) with hf
  have hfψ : f ∘ ψ = fun x => F (logChart x) := funext fun x => by
    show S.proj (logChartHomeomorph (logChartHomeomorph.symm _)) = _
    rw [Homeomorph.apply_symm_apply, hDF]
  have hψc : Continuous ψ := logChartHomeomorph.symm.continuous.comp
    (hD.comp logChartHomeomorph.continuous)
  have hlh : IsLocalHomeomorph f :=
    S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
      logChartHomeomorph.isLocalHomeomorph
  have hfo : (Manifold.Orientation.euclidean 3).PreservesAt oM f (ψ x) := hS _
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f (ψ x)) := by
    obtain ⟨A, hA, -⟩ := hfo
    rw [show (mfderiv (𝓡 3) (𝓡 3) f (ψ x) : _ → _) = A from funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨g, hg0, hg, hgev⟩ :=
    Manifold.exists_contMDiffAt_rightInverse (by simp) (hSs (ψ x)) hbij
  obtain ⟨e, he, hef⟩ := hlh (ψ x)
  have hfx : f (ψ x) = F (logChart x) := congrFun hfψ x
  have hev : ψ =ᶠ[𝓝 x] fun y => g (F (logChart y)) := by
    have hFc : ContinuousAt (fun y => F (logChart y)) x := (hF x).continuousAt
    have h1 : ∀ᶠ y in 𝓝 x, g (F (logChart y)) ∈ e.source :=
      (ContinuousAt.comp (g := g) (hfx ▸ hg.continuousAt) hFc).preimage_mem_nhds
        (by
          show e.source ∈ 𝓝 (g (F (logChart x)))
          rw [← hfx, hg0]
          exact e.open_source.mem_nhds he)
    have h2 : ∀ᶠ y in 𝓝 x, f (g (F (logChart y))) = F (logChart y) :=
      hFc.eventually (hfx ▸ hgev)
    filter_upwards [h1, h2, hψc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)]
      with y hy1 hy2 hy3
    refine e.injOn hy3 hy1 ?_
    rw [← hef]
    exact (congrFun hfψ y).trans hy2.symm
  have hψm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ x :=
    (ContMDiffAt.comp x (hfx ▸ hg) (hF x)).congr_of_eventuallyEq hev
  refine ⟨contMDiffAt_iff_contDiffAt.1 hψm, ?_⟩
  have h : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) ψ x :=
    hfo.of_comp_left (by rw [hfψ]; exact hFo x) ((hSs _).mdifferentiableAt (by simp))
      (hψm.mdifferentiableAt (by simp))
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h
  exact lt_of_lt_of_eq h (Manifold.Orientation.basisFun_det_apply_single
    (fderiv ℝ ψ x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))

/-- **A lift in the coordinates** `(z, t)` is smooth with positive Jacobian. -/
theorem contDiffOn_mapCoords_det_pos {F : UpperHalfSpace → M} (hS : S.IsPositive oM)
    (hSs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (logChart x))
    (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => F (logChart x))
    (hFo : (Manifold.Orientation.euclidean 3).Preserves oM fun x => F (logChart x))
    (hD : Continuous D) (hDF : ∀ p, S.proj (D p) = F p) :
    ContDiffOn ℝ ∞ (mapCoords D) {y | 0 < y.2} ∧
      ∀ y : ℂ × ℝ, 0 < y.2 → 0 < (fderiv ℝ (mapCoords D) y).det := by
  set ψ := fun x => logChartHomeomorph.symm (D (logChart x)) with hψ
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => WithLp.toLp 2 ![v.1.re, v.1.im, v.2]
        invFun := fun y => ((y 0 : ℂ) + y 1 * Complex.I, y 2)
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp
        left_inv := fun v => by simp [Complex.re_add_im]
        right_inv := fun y => by ext i; fin_cases i <;> simp }
  set E := fun y : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2 ![y 0, y 1, Real.exp (y 2)]
  set Λ := fun y : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2 ![y 0, y 1, Real.log (y 2)]
  have hchart : ∀ y : ℂ × ℝ, ∀ hy : 0 < y.2,
      logChart (Λ (L y)) = UpperHalfSpace.mk y.1 y.2 hy := fun y hy => by
    refine UpperHalfSpace.ext ?_ ?_
    · simp [logChart, Λ, L, Complex.re_add_im]
    · simp [logChart, Λ, L, Real.exp_log hy]
  have hmap : ∀ y : ℂ × ℝ, 0 < y.2 → mapCoords D y = L.symm (E (ψ (Λ (L y)))) := fun y hy => by
    have hco : ∀ z, L.symm (E z) = coords (logChart z) := fun z => by
      simp [E, L, logChart, coords]
    rw [hco, hψ]
    simp only
    rw [show logChart (logChartHomeomorph.symm (D (logChart (Λ (L y))))) = D (logChart (Λ (L y)))
      from logChartHomeomorph.apply_symm_apply _, hchart y hy, mapCoords, dif_pos hy]
  have hc : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ Λ (L y) := fun y hy => by
    refine contDiffAt_euclidean.2 fun i => ?_
    have h : ∀ j, ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x j) (L y) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    fin_cases i
    · simpa [Λ] using h 0
    · simpa [Λ] using h 1
    · simpa [Λ] using (h 2).log (show (L y) 2 ≠ 0 by simpa [L] using hy.ne')
  have hE : ContDiff ℝ ∞ E := by
    refine contDiff_euclidean.2 fun i => ?_
    have h : ∀ j, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    fin_cases i
    · simpa [E] using h 0
    · simpa [E] using h 1
    · simpa [E] using (h 2).exp
  have hψd := contDiffAt_det_pos_logChart hS hSs hF hFo hD hDF
  refine ⟨fun y hy => ContDiffAt.contDiffWithinAt ?_, fun y hy => ?_⟩
  · refine (L.symm.contDiff.contDiffAt.comp y (hE.contDiffAt.comp y ((hψd _).1.comp y
      ((hc y hy).comp y L.contDiff.contDiffAt)))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with z hz
    exact hmap z hz
  · obtain ⟨DE, hDE, hEdet⟩ := exists_hasFDerivAt_det_third
      (x := ψ (Λ (L y))) (Real.hasDerivAt_exp (ψ (Λ (L y)) 2))
    obtain ⟨DΛ, hDΛ, hΛdet⟩ := exists_hasFDerivAt_det_third (x := L y) (f := Real.log)
      (c := y.2⁻¹) (by simpa [L] using Real.hasDerivAt_log (ne_of_gt hy))
    have hd : HasFDerivAt (mapCoords D) (L.symm.toContinuousLinearMap.comp
        (((DE.comp (fderiv ℝ ψ (Λ (L y)))).comp DΛ).comp L.toContinuousLinearMap)) y := by
      refine (L.symm.hasFDerivAt.comp y (((hDE.comp _ ((hψd _).1.differentiableAt
        (by simp)).hasFDerivAt).comp _ hDΛ).comp y L.hasFDerivAt)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with z hz
      exact hmap z hz
    rw [hd.fderiv, ContinuousLinearMap.det]
    have hconj := LinearMap.det_conj
      (((DE.comp (fderiv ℝ ψ (Λ (L y)))).comp DΛ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
      L.symm.toLinearEquiv
    refine lt_of_lt_of_eq ?_ hconj.symm
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      at hEdet hΛdet ⊢
    rw [hEdet, hΛdet]
    exact mul_pos (mul_pos (Real.exp_pos _) (hψd _).2) (inv_pos.2 hy)

/-- A lift separates the fibres of the map below it. -/
theorem exists_smul_eq_of_lift {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {Γ₀ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : UpperHalfSpace → X}
    (hDF : ∀ p, S.proj (D p) = F p) (hFsep : ∀ p q, F p = F q → ∃ x : Γ₀, x • p = q)
    (p q : UpperHalfSpace) (γ : S.Γ) (h : γ • D p = D q) : ∃ x : Γ₀, x • p = q := by
  refine hFsep p q ?_
  rw [← hDF, ← hDF, ← h]
  exact (S.proj_apply_of_mem γ.2 (D p)).symm

/-- A point off the translates of the range of a lift lies over no value of the map. -/
theorem proj_notMem_range_of_lift {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    {F : UpperHalfSpace → X} (hDF : ∀ p, S.proj (D p) = F p) {q : UpperHalfSpace}
    (hq : ∀ (γ : S.Γ) p, γ • D p ≠ q) : S.proj q ∉ range F := by
  rintro ⟨p, hp⟩
  obtain ⟨γ, hγ, he⟩ := S.proj_eq_iff_exists_mem.1 ((hDF p).trans hp)
  exact hq ⟨γ, hγ⟩ p he

/-- **High in a cusp the projection leaves every compact set.** -/
theorem exists_forall_lt_t_proj_notMem {U : Type*} [TopologicalSpace U] (S₀ : CompleteStructure U)
    {a : ℂ} (ha : a ≠ 0) {m : S₀.Γ}
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = UpperHalfSpace.shift a p)
    {K : Set U} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ p : UpperHalfSpace, T < p.t → S₀.proj p ∉ K := by
  obtain ⟨K', hK', hKK'⟩ : ∃ K' : Set UpperHalfSpace, IsCompact K' ∧ K ⊆ S₀.proj '' K' := by
    refine hK.induction_on (p := fun s => ∃ K', IsCompact K' ∧ s ⊆ S₀.proj '' K')
      ⟨∅, isCompact_empty, empty_subset _⟩ ?_ ?_ fun u _ => ?_
    · exact fun s t hst ⟨K', h1, h2⟩ => ⟨K', h1, hst.trans h2⟩
    · rintro s t ⟨K₁, h1, h2⟩ ⟨K₂, h3, h4⟩
      exact ⟨K₁ ∪ K₂, h1.union h3, union_subset (h2.trans (image_mono subset_union_left))
        (h4.trans (image_mono subset_union_right))⟩
    · obtain ⟨p, rfl⟩ := S₀.proj_surj u
      exact ⟨S₀.proj '' Metric.ball p 1, mem_nhdsWithin_of_mem_nhds
        (S₀.proj_isOpenMap.image_mem_nhds (Metric.ball_mem_nhds p one_pos)),
        Metric.closedBall p 1, isCompact_closedBall p 1,
        image_mono Metric.ball_subset_closedBall⟩
  obtain ⟨T, -, hT⟩ := S₀.exists_forall_lt_t_apply_notMem (g := 1) (m := m) ha
    (fun p => by rw [one_smul, one_smul]; exact hm p) hK'
  refine ⟨T, fun p hp hmem => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hKK' hmem
  obtain ⟨γ, hγ, he⟩ := S₀.proj_eq_iff_exists_mem.1 hqp.symm
  have := hT p hp γ hγ
  rw [one_smul, he] at this
  exact this hq

end VolumeConjecture.Expansion

end
