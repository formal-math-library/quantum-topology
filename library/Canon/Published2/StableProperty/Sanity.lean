import Canon.Published2.StableProperty
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tests for stable properties of smooth maps

* For one map, a real parameter and no fixed points the notion is that of the source: in every
  homotopy that starts at a map with the property, the maps at small times have it.
* On a compact manifold the maps with values in an open set, and the maps whose derivative vanishes
  nowhere, for instance immersed circles, are stable classes.  On the line the maps with values
  below `1` are not.
* To vanish at a point is no stable property, but it is one relative to this point.
-/

namespace Published2.StableProperty.StablePropertyTest

open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- For one map the property is stable if and only if every homotopy that starts with the property
keeps it for a while. -/
theorem isStable_iff_homotopy (P : (M → N) → Prop) :
    IsStable ℝ I J ∅ (fun f : Unit → M → N => P (f ())) ↔
      ∀ F : ℝ → M → N, ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ (fun p : ℝ × M => F p.1 p.2) → P (F 0) →
        ∃ ε > 0, ∀ t, 0 ≤ t → t < ε → P (F t) := by
  constructor
  · intro h F hF h0
    obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1
      (h (fun t _ => F t) (fun _ => hF) (fun _ _ => Set.eqOn_empty _ _) h0)
    exact ⟨ε, hε, fun t ht hte => hP (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht])⟩
  · intro h F hF _ h0
    obtain ⟨ε, hε, hP⟩ := h (fun t => F t ()) (hF ()) h0
    obtain ⟨δ, hδ, hQ⟩ := h (fun t => F (-t) ())
      ((hF ()).comp (f := fun p : ℝ × M => (-p.1, p.2))
        ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (by simpa using h0)
    refine Metric.eventually_nhds_iff.2 ⟨min ε δ, lt_min hε hδ, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rcases le_total 0 t with h1 | h1
    · exact hP t h1 (by rw [abs_of_nonneg h1] at ht; exact ht.trans_le (min_le_left _ _))
    · simpa using hQ (-t) (by linarith)
        (by rw [abs_of_nonpos h1] at ht; exact ht.trans_le (min_le_right _ _))

/-- On a compact manifold the maps into an open set form a stable class. -/
theorem isStable_mem_isOpen [CompactSpace M] {ι : Type*} [Finite ι] {U : Set N} (hU : IsOpen U) :
    IsStable V I J ∅ fun f : ι → M → N => ∀ i x, f i x ∈ U := by
  intro F hF _ h0
  refine Filter.eventually_all.2 fun i => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : V))
    (P := fun v x => F v i x ∈ U) fun x _ =>
      (hF i).continuous.continuousAt.eventually_mem (hU.mem_nhds (h0 i x))
  exact this.mono fun v hv x => hv x (Set.mem_univ x)

/-- On a compact manifold the maps whose derivative vanishes nowhere form a stable class. -/
theorem isStable_mfderiv_ne_zero [IsManifold I 1 M] [IsManifold J 1 N] [CompactSpace M] {ι : Type*}
    [Finite ι] :
    IsStable V I J ∅ fun f : ι → M → N => ∀ i x, mfderiv I J (f i) x ≠ 0 := by
  intro F hF _ h0
  refine Filter.eventually_all.2 fun i => ?_
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : V))
    (P := fun v x => mfderiv I J (F v i) x ≠ 0) fun x _ => ?_
  · exact this.mono fun v hv x => hv x (Set.mem_univ x)
  have hc : ContMDiffAt (𝓘(ℝ, V).prod I) 𝓘(ℝ, E →L[ℝ] E') 0
      (inTangentCoordinates I J Prod.snd (fun p : V × M => F p.1 i p.2)
        (fun p : V × M => mfderiv I J (F p.1 i) p.2) (0, x)) (0, x) :=
    ContMDiffAt.mfderiv (fun p : V × M => F p.1 i) Prod.snd
      (((hF i).comp (f := fun q : (V × M) × M => (q.1.1, q.2))
        ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt.of_le
          (n := ∞) (m := 1) (by exact_mod_cast le_top))
      contMDiffAt_snd (by norm_num)
  have hx : inTangentCoordinates I J Prod.snd (fun p : V × M => F p.1 i p.2)
        (fun p : V × M => mfderiv I J (F p.1 i) p.2) (0, x) (0, x) ≠ 0 := by
    intro h
    refine h0 i x (ContinuousLinearMap.ext fun v => ?_)
    have h1 := DFunLike.congr_fun ((inTangentCoordinates_eq (I := I) (I' := J)
      (f := (Prod.snd : V × M → M)) (g := fun p : V × M => F p.1 i p.2)
      (ϕ := fun p : V × M => mfderiv I J (F p.1 i) p.2) (x₀ := (0, x)) (x := (0, x))
      (mem_chart_source _ _) (mem_chart_source _ _)).symm.trans h) v
    have h2 := (tangentBundleCore I M).coordChange_self (achart H x) x (mem_achart_source H x) v
    have h3 := (tangentBundleCore J N).coordChange_self (achart H' (F 0 i x)) (F 0 i x)
      (mem_achart_source H' (F 0 i x)) (mfderiv I J (F 0 i) x v)
    exact (h3.symm.trans (congrArg (fun w => (tangentBundleCore J N).coordChange _ _ _
      (mfderiv I J (F 0 i) x w)) h2.symm)).trans h1
  refine (hc.continuousAt.eventually_ne hx).mono fun p hp h => hp ?_
  change ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace J) _ _ _ _
    (mfderiv I J (F p.1 i) p.2) = 0
  rw [h]
  ext v
  simp [ContinuousLinearMap.inCoordinates]

/-- To have a value below `1` at a given point is a stable property of functions. -/
theorem isStable_apply_lt :
    IsStable ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∅ fun f : Unit → ℝ → ℝ => f () 0 < 1 := by
  intro F hF _ h0
  have hc : Continuous fun v => F v () 0 := (hF ()).continuous.comp (Continuous.prodMk_left 0)
  exact hc.continuousAt.eventually_lt continuousAt_const h0

/-- On the line the functions below `1` do not form a stable class. -/
theorem not_isStable_lt :
    ¬ IsStable ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∅ fun f : Unit → ℝ → ℝ => ∀ x, f () x < 1 := by
  intro h
  have h1 := h (fun t _ x => t * x) (fun _ =>
    contDiff_mul.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun _ _ => Set.eqOn_empty _ _) (by simp)
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 := hP (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    (2 / ε)
  field_simp at h2
  linarith

/-- To vanish at a point is a stable property relative to the sets that have this point in their
closure, and to no other sets. -/
theorem isStable_eq_zero (A : Set ℝ) :
    IsStable ℝ 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) A (fun f : Unit → ℝ → ℝ => f () 0 = 0) ↔ (0 : ℝ) ∈ closure A := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl 0 hA
    let φ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
    have h1 := h (fun t _ x => t * φ x)
      (fun _ => contDiff_mul.contMDiff.comp
        (contMDiff_fst.prodMk_space (φ.contDiff.contMDiff.comp contMDiff_snd)))
      (fun v _ x hx => by
        have : φ x = 0 := φ.zero_of_le_dist (not_lt.1 fun hl =>
          hb (Metric.mem_ball.2 hl) (subset_closure hx))
        simp [this]) (by simp)
    obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 : δ / 2 * φ 0 = 0 :=
      hP (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), mul_one] at h2
    linarith
  · intro hA F hF hE h0
    refine Filter.Eventually.of_forall fun v => ?_
    have hc : ∀ v, Continuous (F v ()) := fun v =>
      (hF ()).continuous.comp (Continuous.prodMk_right v)
    exact (Set.EqOn.closure (hE v ()) (hc v) (hc 0) hA).trans h0

end Published2.StableProperty.StablePropertyTest
