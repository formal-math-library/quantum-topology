import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Strands
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.VerticalPoint
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The shadow of a tangle near its ends

Near each end the shadow of an arc is immersed and injective. If the ends lie over distinct
points, an open set about them contains in its closure no other double or singular point of the
shadow.

## Main results

* `Canon.Skein.Tangle.eventually_injOn_end`
* `Canon.Skein.Tangle.exists_endZone`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A path on the surface is immersed and injective near a time where its velocity within the unit
interval is not zero. -/
lemma exists_injOn_of_shadowVelocity_ne_zero {x : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1)) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (hv : shadowVelocity x e ≠ 0) :
    ∃ U ∈ 𝓝 e, InjOn x (U ∩ Icc 0 1) ∧ ∀ t ∈ U ∩ Icc 0 1, shadowVelocity x t ≠ 0 := by
  set φ := extChartAt (𝓡∂ 2) (x e) with hφ
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ φ.source → HasDerivWithinAt (φ ∘ x)
      (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (x t)
        (shadowVelocity x t)) (Icc 0 1) t := fun t ht hs => by
    have hd := ((hx t ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h := (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (𝓡∂ 2)])).hasMFDerivAt
      |>.comp_hasMFDerivWithinAt t hd
    have h' : HasFDerivWithinAt (φ ∘ x) (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (x t)).comp
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t)) (Icc 0 1) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h
    exact h'.hasDerivWithinAt
  obtain ⟨r, hr, hsrc⟩ := Metric.mem_nhdsWithin_iff.1 ((hx e he).continuousWithinAt
    ((isOpen_extChartAt_source (I := 𝓡∂ 2) (x e)).mem_nhds (mem_extChartAt_source (x e))))
  set a := max 0 (e - r / 2) with ha
  set b := min 1 (e + r / 2) with hb
  have hab : a < b := max_lt (lt_min one_pos (by linarith [he.1]))
    (lt_min (by linarith [he.2]) (by linarith))
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hmem : ∀ t ∈ Icc a b, x t ∈ φ.source := fun t ht => hsrc ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right 0 (e - r / 2), min_le_right 1 (e + r / 2)],
    hsub ht⟩
  have hG : ContDiffOn ℝ ∞ (φ ∘ x) (Icc a b) := contMDiffOn_iff_contDiffOn.1 fun t ht =>
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡∂ 2)]; exact hmem t ht)
      ).comp_contMDiffWithinAt t ((hx t (hsub ht)).mono hsub)
  have heab : e ∈ Icc a b :=
    ⟨max_le he.1 (by linarith), le_min he.2 (by linarith)⟩
  have hder : ∀ t ∈ Icc a b, derivWithin (φ ∘ x) (Icc a b) t =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) φ (x t) (shadowVelocity x t) := fun t ht =>
    ((hD t (hsub ht) (hmem t ht)).mono hsub).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hne : derivWithin (φ ∘ x) (Icc a b) e ≠ 0 := fun h => hv
    (injective_mfderiv_extChartAt (hmem e heab)
      (((hder e heab).symm.trans h).trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, derivWithin (φ ∘ x) (Icc a b) e k ≠ 0 :=
    not_forall.1 fun h => hne (by ext i; simpa using h i)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (((PiLp.continuous_apply 2 _ k).continuousAt.comp_continuousWithinAt
      ((hG.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)) e heab)).eventually_ne hk)
  set ε := min η (r / 2)
  have hin : ∀ t ∈ Metric.ball e ε ∩ Icc 0 1, t ∈ Icc a b ∧
      derivWithin (φ ∘ x) (Icc a b) t k ≠ 0 := fun t ht => by
    have h1 : |t - e| < ε := by simpa [Real.dist_eq] using ht.1
    have h2 := abs_lt.1 (h1.trans_le (min_le_right _ _))
    have hab' : t ∈ Icc a b := ⟨max_le ht.2.1 (by linarith), le_min ht.2.2 (by linarith)⟩
    exact ⟨hab', hball ⟨by simpa [Real.dist_eq] using h1.trans_le (min_le_left _ _), hab'⟩⟩
  refine ⟨Metric.ball e ε, Metric.ball_mem_nhds e (lt_min hη (by linarith)), ?_, fun t ht h => ?_⟩
  · intro s hs t ht hst
    by_contra hne'
    wlog hlt : s < t generalizing s t
    · exact this ht hs hst.symm (Ne.symm hne') ((not_lt.1 hlt).lt_of_ne (Ne.symm hne'))
    have hconv : Icc s t ⊆ Metric.ball e ε ∩ Icc 0 1 :=
      (((convex_ball e ε).inter (convex_Icc 0 1)).ordConnected).out hs ht
    have hcd : ∀ u ∈ Icc s t, HasDerivWithinAt (fun v => (φ ∘ x) v k)
        (derivWithin (φ ∘ x) (Icc a b) u k) (Icc a b) u := fun u hu =>
      (PiLp.hasFDerivAt_apply 2 ((φ ∘ x) u) k).comp_hasDerivWithinAt u
        ((hG.differentiableOn (by simp) u (hin u (hconv hu)).1).hasDerivWithinAt)
    obtain ⟨u, hu, h0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun v hv => (hcd v hv).continuousWithinAt.mono fun w hw => (hin w (hconv hw)).1)
      (by simp only [comp_apply, hst]) fun v hv => (hcd v (Ioo_subset_Icc_self hv)).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hv.1 hv.2) fun w hw => (hin w (hconv hw)).1)
    exact (hin u (hconv (Ioo_subset_Icc_self hu))).2 h0
  · obtain ⟨hab', hne'⟩ := hin t ht
    refine hne' ?_
    exact ((congrArg (fun v => v k) ((hder t hab').trans ((congrArg _ h).trans (map_zero _)))) :)

namespace Tangle

variable (T : Tangle F)

/-- The shadow of an arc is smooth on the unit interval. -/
lemma contMDiffOn_arcShadow (i : Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun u => (T.arc i u).proj.1) (Icc 0 1) :=
  ((contMDiff_fst (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))).comp
    (Bundle.contMDiff_proj _)).comp_contMDiffOn (T.isTangleBand.smooth i)

/-- At an end the shadow leaves the boundary with non-zero velocity. -/
lemma shadowVelocity_endTime_ne_zero (i : Fin T.numArcs) (b : Bool) :
    shadowVelocity (fun u => (T.arc i u).proj.1) (endTime b) ≠ 0 := fun h => by
  have ht : endTime b ∈ Icc (0 : ℝ) 1 := endTime_mem b
  have hd : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun u => (T.arc i u).proj.2) (Icc 0 1) :=
    ((contMDiff_snd (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ))).comp
      (Bundle.contMDiff_proj _)).comp_contMDiffOn (T.isTangleBand.smooth i)
  refine T.isTangleBand.transverse i b ?_
  rw [show (fun u => (T.arc i u).proj) = fun u => ((T.arc i u).proj.1, (T.arc i u).proj.2) from rfl,
    arcVelocity_prodMk_fst ht ((T.contMDiffOn_arcShadow i _ ht).mdifferentiableWithinAt (by simp))
      ((hd _ ht).mdifferentiableWithinAt (by simp)), h]
  rfl

/-- Near an end the shadow of the arc is immersed and injective. -/
theorem eventually_injOn_end (i : Fin T.numArcs) (b : Bool) :
    ∃ U ∈ 𝓝 (endTime b), InjOn (fun u => (T.arc i u).proj.1) (U ∩ Icc 0 1) ∧
      ∀ t ∈ U ∩ Icc 0 1, shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0 :=
  exists_injOn_of_shadowVelocity_ne_zero (T.contMDiffOn_arcShadow i) (endTime_mem b)
    (T.shadowVelocity_endTime_ne_zero i b)

/-- If the ends lie over distinct points, an open set about them has in its closure only parts of
the arcs next to the ends, and there the shadow is immersed and injective. -/
theorem exists_endZone [T2Space F] [LocallyCompactSpace F]
    (hends : Injective fun p : T.End => (T.endPoint p).proj.1) :
    ∃ W : Set F, IsOpen W ∧ (∀ p, (T.endPoint p).proj.1 ∈ W) ∧
      (∀ i t, (T.loop i t).proj.1 ∉ closure W) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).proj.1 ∈ closure W →
        shadowVelocity (fun u => (T.arc i u).proj.1) t ≠ 0) ∧
      ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i s).proj.1 ∈ closure W →
        (T.arc i s).proj.1 = (T.arc j t).proj.1 → i = j ∧ s = t := by
  classical
  choose U hU hinj himm using fun p : T.End => T.eventually_injOn_end p.1 p.2
  let R : T.End → Set F := fun p =>
    (⋃ i, (fun u => (T.loop i u).proj.1) '' Icc 0 1) ∪
      ⋃ i, (fun u => (T.arc i u).proj.1) '' (Icc 0 1 \ if i = p.1 then interior (U p) else ∅)
  have hloop : ∀ i, Continuous fun u => (T.loop i u).proj.1 := fun i =>
    continuous_fst.comp ((Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous.comp
        (T.isTangleBand.loops.smooth i).continuous)
  have hR : ∀ p, IsClosed (R p) := fun p => by
    refine (IsCompact.union (isCompact_iUnion fun i => isCompact_Icc.image (hloop i))
      (isCompact_iUnion fun i => IsCompact.image_of_continuousOn (isCompact_Icc.diff ?_)
        ((T.contMDiffOn_arcShadow i).continuousOn.mono sdiff_subset))).isClosed
    split_ifs
    exacts [isOpen_interior, isOpen_empty]
  have hloop' : ∀ i t, (T.loop i t).proj.1 ∈ (fun u => (T.loop i u).proj.1) '' Icc 0 1 :=
    fun i t => ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      have h := (T.isTangleBand.loops.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h
      show (T.loop i (t - ⌊t⌋)).proj.1 = _
      rw [h]⟩
  have hmiss : ∀ p, (T.endPoint p).proj.1 ∉ R p := by
    intro p hp
    have hb := T.isTangleBand.end_boundary p.1 p.2
    rcases hp with hp | hp
    · obtain ⟨i, u, -, e⟩ := mem_iUnion.1 hp
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.loop_interior i u)
        (show (𝓡∂ 2).IsBoundaryPoint (T.loop i u).proj.1 from
          (show (T.endPoint p).proj.1 = (T.loop i u).proj.1 from e.symm) ▸ hb)
    · obtain ⟨i, u, ⟨hu, hu'⟩, e⟩ := mem_iUnion.1 hp
      obtain ⟨b, rfl⟩ := (exists_endTime_eq hu).resolve_left fun h =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (T.isTangleBand.arc_interior i u h)
          (show (𝓡∂ 2).IsBoundaryPoint (T.arc i u).proj.1 from
            (show (T.endPoint p).proj.1 = (T.arc i u).proj.1 from e.symm) ▸ hb)
      have hip : (i, b) = p := hends e
      subst hip
      rw [if_pos rfl] at hu'
      exact hu' (mem_interior_iff_mem_nhds.2 (hU (i, b)))
  have hex : ∀ p : T.End, ∃ W : Set F,
      (T.endPoint p).proj.1 ∈ W ∧ IsOpen W ∧ closure W ⊆ (R p)ᶜ := fun p => by
    obtain ⟨C, hC, hCc, hCR⟩ := exists_mem_nhds_isClosed_subset
      ((hR p).isOpen_compl.mem_nhds (hmiss p))
    exact ⟨interior C, mem_interior_iff_mem_nhds.2 hC, isOpen_interior,
      (closure_minimal interior_subset hCc).trans hCR⟩
  choose W hW hWo hcl using hex
  have harc : ∀ p i t, t ∈ Icc (0 : ℝ) 1 → (T.arc i t).proj.1 ∈ closure (W p) →
      i = p.1 ∧ t ∈ U p := fun p i t ht h => by
    have h' := hcl p h
    by_contra hc
    refine h' (.inr (mem_iUnion.2 ⟨i, t, ⟨ht, fun hm => ?_⟩, rfl⟩))
    split_ifs at hm with hi
    exacts [hc ⟨hi, interior_subset hm⟩, hm]
  refine ⟨⋃ p, W p, isOpen_iUnion hWo, fun p => mem_iUnion.2 ⟨p, hW p⟩, fun i t h => ?_,
    fun i t ht h => ?_, fun i j s hs t ht h e => ?_⟩ <;>
    rw [closure_iUnion_of_finite, mem_iUnion] at h <;> obtain ⟨p, hp⟩ := h
  · exact hcl p hp (.inl (mem_iUnion.2 ⟨i, hloop' i t⟩))
  · obtain ⟨rfl, htU⟩ := harc p i t ht hp
    exact himm p t ⟨htU, ht⟩
  · obtain ⟨rfl, hsU⟩ := harc p i s hs hp
    obtain ⟨rfl, htU⟩ := harc p j t ht (e ▸ hp)
    exact ⟨rfl, hinj p ⟨hsU, hs⟩ ⟨htU, ht⟩ e⟩

end Tangle

end Canon.Skein

end
