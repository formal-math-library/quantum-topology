import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Atlas
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Orientation

/-!
# A positive chart of the middle level and its collar

In an oriented triangulation the middle level has a chart, positive for its orientation, which
followed by the height of the collar gives a positive parametrisation of the manifold: the chart
at a crossing, read in a quarter of a flag of sign `-1`.

## Main results

* `exists_flag_flagSign`: an oriented triangulation has a flag of sign `-1`;
* `exists_positiveChart`.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon.Kuperberg.TriangulationDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M] {o : ManifoldOrientation (𝓡 3) M}
  {f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M}

/-- An oriented triangulation of a non-empty manifold has a flag of sign `-1`. -/
theorem exists_flag_flagSign (hT : T.IsOrientedTriangulation f o) :
    ∃ F : Flag T, flagSign F = -1 := by
  obtain ⟨t⟩ : Nonempty (T.Simplex 3) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    have hc := IsFundamentalCycle.hasLocalOrientationClass (m := 2) hT x
    rw [Fintype.sum_empty] at hc
    exact hc.not_neg (by simpa using hc.neg)
  rcases Int.units_eq_one_or (T.sign t) with e | e
  · exact ⟨(t, Equiv.swap 0 1), by simp [flagSign, e]⟩
  · exact ⟨(t, 1), by simp [flagSign, e]⟩

/-- A chart at a crossing is the quarter's coordinates up to sign. -/
theorem exists_planeChart_crossing {F : Flag T} (hF : flagSign F = -1) :
    ∃ (i : ChartIndex T) (s : ℝ), s * s = 1 ∧ ∀ r : box, r.1.1 < 1 / 2 → r.1.2 < 1 / 2 →
      surfacePoint F r ∈ (planeChart i).source ∧
        planeChart i (surfacePoint F r) = s • WithLp.toLp 2 ![r.1.1, r.1.2] := by
  let i : ChartIndex T := ⟨.crossing, cornerPointOf F .crossing, F, rfl⟩
  obtain ⟨α, -, hreal, H⟩ := exists_cornerChart_eq (i := i) (F := F) rfl
  obtain ⟨s, hs, hα⟩ : ∃ s : ℝ, s * s = 1 ∧ α = (s : ℂ) := by
    rcases hreal (by simp [i]) with h | h
    · exact ⟨1, one_mul 1, by simp [h]⟩
    · exact ⟨-1, by norm_num, by simp [h]⟩
  refine ⟨i, s, hs, fun r h1 h2 => ?_⟩
  obtain ⟨⟨a, -⟩, b, -⟩ := mem_prod.1 r.2
  have hn : ‖foldPoint .crossing r.1‖ < 1 := by
    refine (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq ?_ zero_le_one)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [foldPoint, Corner.point, sub_zero, abs_of_nonneg a, abs_of_nonneg b]
    nlinarith
  refine ⟨(planeChart_source i).ge (surfacePoint_mem_cornerDomain.2 ⟨hn, rfl⟩), ?_⟩
  rw [planeChart_apply, H r hn, hF, hα]
  have hz : germ .crossing (-1) (zCoord (-1) r.1) = (⟨r.1.1, r.1.2⟩ : ℂ) := by
    simp [germ, cornerCoord, zCoord, Corner.turn, Corner.exponent, Corner.point,
      show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  rw [hz, show (s : ℂ) * ⟨r.1.1, r.1.2⟩ = s • (⟨r.1.1, r.1.2⟩ : ℂ) from Complex.real_smul.symm,
    map_smul]
  congr 1

/-- In an oriented triangulation some positive chart of the middle level with the height of the
collar is a positive parametrisation of the manifold. -/
theorem exists_positiveChart
    (hT : T.IsOrientedTriangulation f o) :
    ∃ (c : OpenPartialHomeomorph (Surface T) E2) (p : Surface T), p ∈ c.source ∧ c p = 0 ∧
      MDifferentiableAt (𝓡 2) (𝓡 2) c p ∧ MDifferentiableAt (𝓡 2) (𝓡 2) c.symm 0 ∧
      PreservesOrientation (differential (𝓡 2) (𝓡 2) c p).toLinearMap
        ((surfaceOrientation T).orient p) (euclideanOrientation 2) ∧
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) o
        (fun v => f (collar T (c.symm (planeLineSplit v).1, (planeLineSplit v).2))) 0 := by
  obtain ⟨F, hF⟩ := exists_flag_flagSign hT
  obtain ⟨i, s, hs, hi⟩ := exists_planeChart_crossing hF
  have hs0 : s ≠ 0 := left_ne_zero_of_mul_eq_one hs
  let q : box := ⟨(1 / 4, 1 / 4), mk_mem_prod (by norm_num) (by norm_num)⟩
  let z₀ : E2 := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let Φ : E2 ≃ₜ E2 := (Homeomorph.smulOfNeZero s hs0).trans (Homeomorph.addRight (-z₀))
  set p := surfacePoint F q
  obtain ⟨hp, hcp⟩ := hi q (by norm_num [q]) (by norm_num [q])
  let c := (planeChart i).trans Φ.toOpenPartialHomeomorph
  have hpc : p ∈ c.source := ⟨hp, mem_univ _⟩
  have hc0 : c p = 0 := by
    show s • planeChart i p + -z₀ = 0
    rw [hcp, smul_smul, hs, one_smul]
    exact add_neg_cancel z₀
  have hatlas : planeChart i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (Surface T) :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  have hd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (planeChart i) p :=
    (contMDiffAt_of_mem_maximalAtlas hatlas hp).mdifferentiableAt (by simp)
  have hΦ : HasFDerivAt Φ (s • ContinuousLinearMap.id ℝ E2) (planeChart i p) :=
    ((hasFDerivAt_id _).const_smul s).add_const (-z₀)
  have hcd : HasMFDerivAt (𝓡 2) (𝓡 2) c p
      ((s • ContinuousLinearMap.id ℝ E2).comp (mfderiv (𝓡 2) (𝓡 2) (planeChart i) p)) :=
    hΦ.hasMFDerivAt.comp p hd1.hasMFDerivAt
  let D : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) (planeChart i) p
  refine ⟨c, p, hpc, hc0, hcd.mdifferentiableAt, ?_, ?_, ?_⟩
  · have hsymm : Differentiable ℝ fun w => Φ.symm w := by
      rw [show (fun w => Φ.symm w) = fun w => s⁻¹ • (w + -(-z₀)) from funext fun w => rfl]
      fun_prop
    have h0 : (Φ.symm (0 : E2)) ∈ (planeChart i).target := by
      have := (c.map_source hpc).2
      rwa [hc0] at this
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hatlas h0).mdifferentiableAt (by simp)).comp 0
      (hsymm 0).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  · rw [differential, hcd.mfderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hdet : 0 < LinearMap.det D.toLinearMap := by
      simp only [D, hd1.mfderiv]
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
        OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
        modelWithCornersSelf_coe, range_id, fderivWithin_univ, chartAt_self_eq,
        OpenPartialHomeomorph.refl_apply, id_comp]
      have hy := mem_chart_source E2 p
      rw [chartAt_eq] at hy ⊢
      refine det_planeTransition_pos ((planeChart _).map_source hy) ?_
      rw [(planeChart _).left_inv hy]
      exact hp
    show 0 < LinearMap.det ((s • ContinuousLinearMap.id ℝ E2).toLinearMap ∘ₗ D.toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos ?_ hdet
    simp [pow_two, hs]
  · refine isTopologicallyOrientationPreservingAt_collar hT hF (q := (1 / 4, 1 / 4))
      (mk_mem_prod (by norm_num) (by norm_num)) ?_
    have h4 : ∀ j : Fin 3, ∀ᶠ v : E3 in 𝓝 0, |v j| < 1 / 4 := fun j =>
      (((PiLp.continuous_apply 2 _ j).abs).tendsto' (0 : E3) 0 (by simp)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [h4 0, h4 1] with v h0 h1 hbox
    obtain ⟨hmem, happ⟩ := hi ⟨_, hbox⟩ (by linarith [(abs_lt.1 h0).2])
      (by linarith [(abs_lt.1 h1).2])
    have hw : c (surfacePoint F ⟨_, hbox⟩) = (planeLineSplit v).1 := by
      show s • planeChart i _ + -z₀ = _
      rw [happ, smul_smul, hs, one_smul]
      ext k
      fin_cases k <;> simp [z₀, planeLineSplit]
    rw [← hw, c.left_inv ⟨hmem, mem_univ _⟩]
    rfl

end Canon.Kuperberg.TriangulationDiagram

end
