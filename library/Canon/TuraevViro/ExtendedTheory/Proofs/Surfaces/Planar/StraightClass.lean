/-
Triangulations of planar surfaces of class C1.
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Straightened triangulations of class `C¹`

A triangulation of a surface in the plane which an expanding map carries from a straight one is of
class `C¹` as soon as this map is of class `C¹` on every straight simplex: the surface lifts maps
of class `C¹` of the plane, and a derivative along a simplex cannot vanish in a direction of the
simplex.

## Main results

* `TuraevViro.Surfaces.contMDiffOn_of_comp`: lifting through a regular map into a vector space.
* `TuraevViro.Surfaces.eq_of_hasFDerivWithinAt_eq_zero`: derivatives of expanding maps.
* `TuraevViro.Surfaces.isOfClass_of_straight`: the triangulation is of class `C¹`.
-/

open Function Set Filter AbstractSimplicialComplex
open scoped Topology Manifold NNReal

noncomputable section

namespace TuraevViro.Surfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of an expanding map after a linear map vanishes along a difference of two
points of a convex set only if the linear map does. -/
theorem eq_of_hasFDerivWithinAt_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : V → W} {K : ℝ≥0} (hF : AntilipschitzWith K F) {Λ : E →L[ℝ] V} {s : Set E}
    (hs : Convex ℝ s) {y z z' : E} (hy : y ∈ s) (hz : z ∈ s) (hz' : z' ∈ s) {D : E →L[ℝ] W}
    (hD : HasFDerivWithinAt (F ∘ Λ) D s y) (h0 : D (z - z') = 0) : Λ z = Λ z' := by
  have hline : ∀ w ∈ s,
      HasDerivWithinAt (fun t : ℝ => F (Λ (y + t • (w - y)))) (D (w - y)) (Icc 0 1) 0 := by
    intro w hw
    have h : HasDerivWithinAt (fun t : ℝ => y + t • (w - y)) (w - y) (Icc 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (w - y)).const_add y).hasDerivWithinAt
    refine hD.comp_hasDerivWithinAt_of_eq 0 h (fun t ht => ?_) (by simp)
    rw [add_comm, ← AffineMap.lineMap_apply_module']
    exact hs.lineMap_mem hy hw ht
  have hdiff := (hline z hz).sub (hline z' hz')
  rw [← map_sub, sub_sub_sub_cancel_right, h0, hasDerivWithinAt_iff_tendsto_slope] at hdiff
  have hev : ∀ᶠ t in 𝓝[Ioc 0 1] (0 : ℝ), ‖Λ z - Λ z'‖ ≤ K *
      ‖slope (fun t : ℝ => F (Λ (y + t • (z - y))) - F (Λ (y + t • (z' - y)))) 0 t‖ := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have h := hF.le_mul_dist (Λ (y + t • (z - y))) (Λ (y + t • (z' - y)))
    rw [dist_eq_norm, dist_eq_norm, ← map_sub Λ, add_sub_add_left_eq_sub, ← smul_sub,
      sub_sub_sub_cancel_right, map_smul, norm_smul, map_sub] at h
    rw [slope_def_module]
    simp only [sub_zero, zero_smul, add_zero, sub_self, norm_smul, norm_inv]
    have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht.1.ne'
    rw [mul_left_comm, le_inv_mul_iff₀ ht']
    exact h
  have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have h := le_of_tendsto_of_tendsto (f := fun _ : ℝ => ‖Λ z - Λ z'‖) tendsto_const_nhds
    ((tendsto_const_nhds (x := (K : ℝ))).mul (hdiff.norm.mono_left (nhdsWithin_mono (0 : ℝ)
      fun t ht => show t ∈ Icc (0 : ℝ) 1 \ {0} from ⟨Ioc_subset_Icc_self ht, ht.1.ne'⟩)))
    (b := 𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)) hev
  rw [norm_zero, mul_zero, norm_le_zero_iff] at h
  exact sub_eq_zero.1 h

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- A continuous map into a manifold, possibly with boundary, is of class `C¹` on a set of a
vector space where it is so after a regular map of the manifold into a vector space. -/
theorem contMDiffOn_of_comp {ι : X → V} (hι : ContMDiff I 𝓘(ℝ, V) 1 ι)
    (hιd : ∀ x, Bijective (mfderiv I 𝓘(ℝ, V) ι x)) {f : E → X} {s : Set E}
    (hf : ContinuousOn f s) (hc : ContDiffOn ℝ 1 (ι ∘ f) s) :
    ContMDiffOn 𝓘(ℝ, E) I 1 f s := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  intro y₀ hy₀
  refine contMDiffWithinAt_iff_target.2 ⟨hf y₀ hy₀, contMDiffWithinAt_iff_contDiffWithinAt.2 ?_⟩
  set φ := extChartAt I (f y₀)
  set ψ := ι ∘ φ.symm
  have hψ : ContDiffOn ℝ 1 ψ φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm (f y₀)))
  have hu := uniqueDiffOn_extChartAt_target (I := I) (f y₀)
  have hz₀ : φ (f y₀) ∈ φ.target := mem_extChartAt_target (f y₀)
  set A := fderivWithin ℝ ψ φ.target
  have hA₀ : A (φ (f y₀)) ∈ range ((↑) : (E' ≃L[ℝ] V) → E' →L[ℝ] V) := by
    have h : HasFDerivWithinAt ψ (mfderiv I 𝓘(ℝ, V) ι (f y₀)) φ.target (φ (f y₀)) :=
      ((hι (f y₀)).mdifferentiableAt one_ne_zero).hasMFDerivAt.2.mono
        (extChartAt_target_subset_range (f y₀))
    obtain ⟨D, hD, hDb⟩ : ∃ D : E' →L[ℝ] V,
        HasFDerivWithinAt ψ D φ.target (φ (f y₀)) ∧ Bijective D :=
      ⟨mfderiv I 𝓘(ℝ, V) ι (f y₀), h, hιd (f y₀)⟩
    refine ⟨(LinearEquiv.ofBijective D.toLinearMap hDb).toContinuousLinearEquiv, ?_⟩
    rw [show A (φ (f y₀)) = D from hD.fderivWithin (hu _ hz₀)]
    rfl
  obtain ⟨u, hu', -, B, hB, hB0⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).1
      (show ContDiffWithinAt ℝ (0 + 1) (ι ∘ f) s y₀ by rw [zero_add]; exact hc y₀ hy₀)
  rw [insert_eq_of_mem hy₀] at hu'
  obtain ⟨u₂, hu₂, hBc⟩ := (contDiffWithinAt_zero (mem_of_mem_nhdsWithin hy₀ hu')).1 hB0
  have hc0 : ContinuousWithinAt (fun y => φ (f y)) s y₀ :=
    (continuousAt_extChartAt (f y₀)).comp_continuousWithinAt (hf y₀ hy₀)
  have hsrc : ∀ᶠ y in 𝓝[s] y₀, f y ∈ φ.source :=
    (hf y₀ hy₀).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (f y₀))
  have hAc : ContinuousWithinAt (fun y => A (φ (f y))) s y₀ := by
    refine ((hψ.continuousOn_fderivWithin hu le_rfl) _ hz₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc0 ?_)
    exact hsrc.mono fun y hy => φ.map_source hy
  have hinv : ∀ᶠ y in 𝓝[s] y₀, A (φ (f y)) ∈ range ((↑) : (E' ≃L[ℝ] V) → E' →L[ℝ] V) :=
    hAc.preimage_mem_nhdsWithin (ContinuousLinearEquiv.isOpen.mem_nhds hA₀)
  obtain ⟨O, hO, hO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (inter_mem (inter_mem (inter_mem hu' (nhdsWithin_le_of_mem hu' hu₂)) self_mem_nhdsWithin)
      (hsrc.and hinv))
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
    contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)]
  refine ⟨O ∩ s, by rw [insert_eq_of_mem hy₀]; exact inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin, fun h => absurd h
    (by simp), fun y => (ContinuousLinearMap.inverse (A (φ (f y)))).comp (B y), fun y hy => ?_, ?_⟩
  · obtain ⟨⟨⟨hyu, -⟩, hys⟩, hysrc, e, he⟩ := hO' hy
    have hmaps : MapsTo (fun y => φ (f y)) (O ∩ s) φ.target := fun w hw =>
      φ.map_source (hO' hw).2.1
    have hcy : ContinuousWithinAt (fun y => φ (f y)) (O ∩ s) y :=
      (continuousAt_extChartAt' hysrc).comp_continuousWithinAt
        ((hf y hys).mono inter_subset_right)
    have h1 : HasFDerivWithinAt ψ (e : E' →L[ℝ] V) φ.target (φ (f y)) :=
      he ▸ (hψ.differentiableOn one_ne_zero _ (φ.map_source hysrc)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (ψ ∘ fun y => φ (f y)) (B y) (O ∩ s) y :=
      ((hB y hyu).mono fun w hw => (hO' hw).1.1.1).congr
        (fun w hw => congrArg ι (φ.left_inv (hO' hw).2.1))
        (congrArg ι (φ.left_inv hysrc))
    show HasFDerivWithinAt (fun y => φ (f y))
      ((ContinuousLinearMap.inverse (A (φ (f y)))).comp (B y)) _ _
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact Manifold.hasFDerivWithinAt_of_comp_left
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcy
        (eventually_mem_nhdsWithin.mono fun w hw => hmaps hw)) h1 h2
  · refine (contDiffWithinAt_zero (s := O ∩ s) ⟨mem_of_mem_nhds hO, hy₀⟩).2
      ⟨univ, univ_mem, fun y hy => ?_⟩
    obtain ⟨-, hysrc, e, he⟩ := hO' hy.1
    have hI : ContinuousAt (ContinuousLinearMap.inverse : (E' →L[ℝ] V) → V →L[ℝ] E')
        (A (φ (f y))) := he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt
    have hA : ContinuousOn (fun y => A (φ (f y))) ((O ∩ s) ∩ univ) :=
      (hψ.continuousOn_fderivWithin hu le_rfl).comp ((continuousOn_extChartAt (f y₀)).comp
        (hf.mono fun w hw => hw.1.2) fun w hw => (hO' hw.1).2.1)
        fun w hw => φ.map_source (hO' hw.1).2.1
    have hB' : ContinuousOn B ((O ∩ s) ∩ univ) := hBc.mono fun w hw => (hO' hw.1).1.1
    exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := V) (G := E')).continuous
      |>.continuousAt.comp_continuousWithinAt
        ((ContinuousAt.comp_continuousWithinAt (f := fun y => A (φ (f y))) hI (hA y hy)).prodMk
          (hB' y hy))

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  [IsManifold (𝓡∂ 2) 1 X']

/-- **Straightened triangulations of class `C¹`.** -/
theorem isOfClass_of_straight {ι : X' → ℂ} (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 1 ι)
    (hιi : Injective ι) (hιd : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x))
    (T : TriangulationB X') (p : Fin T.numVertices → ℂ) {F : ℂ → ℂ} {K : ℝ≥0}
    (hF : AntilipschitzWith K F)
    (hT : ∀ y, ι (T.toHomeomorph y) = F (∑ v, (y : Fin T.numVertices → ℝ) v • p v))
    (hC : ∀ s ∈ T.faces, ContDiffOn ℝ 1 F (convexHull ℝ (p '' (s : Set (Fin T.numVertices))))) :
    T.IsOfClass (𝓡∂ 2) 1 := by
  classical
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨w, hw⟩ := T.nonempty_of_mem s hs
  let g : (Fin T.numVertices → ℝ) → X' := fun y =>
    if h : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, h⟩
    else T.toHomeomorph (T.complex.vertex w)
  have hK : closedFace s ⊆ T.complex.stdRealization := closedFace_subset_realization T.complex hs
  have hg : ∀ y : T.complex.stdRealization, g y = T.toHomeomorph y := fun y => dif_pos y.2
  let Λ : (Fin T.numVertices → ℝ) →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ p)
  have hΛ : ∀ y, Λ y = ∑ v, y v • p v := fun y => by simp [Λ, Fintype.linearCombination_apply]
  have heq : EqOn (ι ∘ g) (F ∘ Λ) (closedFace s) := fun y hy => by
    rw [comp_apply, hg ⟨y, hK hy⟩, hT, comp_apply, hΛ]
  have hmaps : MapsTo Λ (closedFace s) (convexHull ℝ (p '' (s : Set (Fin T.numVertices)))) := by
    intro y hy
    rw [hΛ, ← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [hy.2 v hv, zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => hy.1.1 v) ?_
      fun v hv => subset_convexHull ℝ _ (mem_image_of_mem p (Finset.mem_coe.2 hv))
    rw [← hy.1.2]
    exact Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hy.2 v hv
  have hgc : ContinuousOn g (closedFace s) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (T.toHomeomorph.continuous.comp (continuous_inclusion hK)).congr fun y =>
      (hg ⟨y, hK y.2⟩).symm
  refine ⟨g, fun y _ => hg y, contMDiffOn_of_comp hι hιd hgc
    (((hC s hs).comp Λ.contDiff.contDiffOn hmaps).congr heq), fun y hy L hL v hv hv0 hLv => ?_⟩
  set D := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g y)).comp L
  have hD : HasFDerivWithinAt (F ∘ Λ) D (closedFace s) y :=
    (((hι (g y)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt y hL
      |>.hasFDerivWithinAt).congr (fun z hz => (heq hz).symm) (heq hy).symm
  -- two points of the simplex apart along `v`
  set ε : ℝ := ((s.card : ℝ) * (‖v‖ + 1))⁻¹ with hεdef
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨w, hw⟩)
  have hε : 0 < ε := by positivity
  have hin : ∀ c : ℝ, |c| ≤ ε →
      (fun i => (if i ∈ s then (s.card : ℝ)⁻¹ else 0) + c * v i) ∈ closedFace s := by
    intro c hc
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [hi, hv i hi]⟩
    · by_cases hi : i ∈ s
      · have hvi : |c * v i| ≤ (s.card : ℝ)⁻¹ := by
          rw [abs_mul]
          refine (mul_le_mul hc ((norm_le_pi_norm v i).trans (le_add_of_nonneg_right zero_le_one))
            (abs_nonneg _) hε.le).trans_eq ?_
          rw [hεdef, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        simp only [hi, if_true]
        linarith [(abs_le.1 hvi).1]
      · simp [hi, hv i hi]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv0, hcard.ne']
  have h1 := hin ε (abs_of_pos hε).le
  have h2 := hin (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hD0 : ∀ a b : Fin T.numVertices → ℝ, a - b = (2 * ε) • v → D (a - b) = 0 :=
    fun a b e => by
      rw [e]
      refine (D.map_smul (2 * ε) v).trans ?_
      show _ • mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι (g y) (L v) = 0
      rw [hLv, map_zero, smul_zero]
  have key := eq_of_hasFDerivWithinAt_eq_zero hF (convex_closedFace s) hy h1 h2 hD (hD0 _ _ (by
    ext i
    simp
    ring))
  have e := congrArg Subtype.val (T.toHomeomorph.injective (hιi
    (show ι (T.toHomeomorph ⟨_, hK h1⟩) = ι (T.toHomeomorph ⟨_, hK h2⟩) by
      rw [hT, hT, ← hΛ, ← hΛ, key])))
  ext i
  have h := congrFun e i
  simp at h
  have : (2 * ε) * v i = 0 := by linarith
  simpa [hε.ne'] using this

end TuraevViro.Surfaces
