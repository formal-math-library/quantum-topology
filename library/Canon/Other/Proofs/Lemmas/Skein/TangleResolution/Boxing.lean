import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# Boxing a crossing of a tangle

A transversal crossing of a vertically framed tangle is carried by a change of heights and lengths
alone, supported in a small disc, to the model crossing in a column over that disc: the two
strands are the axes, run at constant speed, and nothing else lies over the disc.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanSpace ℝ (Fin 2) → F}

/-- One on the square of half side one, zero outside that of half side two. -/
def boxBump (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (4 - w 0 ^ 2) * Real.smoothTransition (4 - w 1 ^ 2)

/-- The bump is smooth. -/
lemma contDiff_boxBump : ContDiff ℝ ∞ boxBump := by
  unfold boxBump
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)))

/-- The bump lies between zero and one. -/
lemma boxBump_mem (w : EuclideanSpace ℝ (Fin 2)) : boxBump w ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The bump is one on the square of half side one. -/
lemma boxBump_eq_one {w : EuclideanSpace ℝ (Fin 2)} (h : ∀ i, |w i| ≤ 1) : boxBump w = 1 := by
  rw [boxBump, Real.smoothTransition.one_of_one_le
      (by nlinarith [sq_abs (w 0), h 0, abs_nonneg (w 0)]),
    Real.smoothTransition.one_of_one_le
        (by nlinarith [sq_abs (w 1), h 1, abs_nonneg (w 1)]), one_mul]

/-- The bump vanishes outside the square of half side two. -/
lemma boxBump_eq_zero {w : EuclideanSpace ℝ (Fin 2)} {i : Fin 2} (h : 2 < |w i|) :
    boxBump w = 0 := by
  have hsq : 4 - w i ^ 2 ≤ 0 := by nlinarith [sq_abs (w i)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [boxBump, Real.smoothTransition.zero_of_nonpos hsq, zero_mul]
  · rw [boxBump, Real.smoothTransition.zero_of_nonpos hsq, mul_zero]

/-- A function of the plane with support in a square extends by zero along a plane chart. -/
lemma contMDiff_extend_chart [T2Space F]
    (hψ : IsPositivePlaneChart o ψ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ w, (∃ i, 2 < |w i|) → f w = 0) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (extend ψ f 0) := by
  intro x
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    have hi := contMDiffAt_invFun hψ.2.1 hψ.1
      (StatedClosed.IsPositivePlaneChart.bijective_differential hψ q)
    refine (hf.contMDiff.contMDiffAt.comp _ hi).congr_of_eventuallyEq ?_
    filter_upwards [hψ.1.isOpen_range.mem_nhds (mem_range_self q)] with a ha
    obtain ⟨w, rfl⟩ := ha
    rw [hψ.1.injective.extend_apply, comp_apply, leftInverse_invFun hψ.1.injective w]
  · have hK : IsCompact {w : EuclideanSpace ℝ (Fin 2) | ∀ i, |w i| ≤ 2} := by
      refine Metric.isCompact_of_isClosed_isBounded ?_
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
          fun w hw => ?_)
      · simp only [ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
      · rw [Metric.mem_closedBall, dist_zero_right,
          ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [hw 0, hw 1, abs_nonneg (w 0), abs_nonneg (w 1)]
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hK.image hψ.1.continuous).isClosed.isOpen_compl.mem_nhds
      fun h => hx (image_subset_range _ _ h)] with z hz
    by_cases hz' : z ∈ range ψ
    · obtain ⟨w, rfl⟩ := hz'
      rw [hψ.1.injective.extend_apply]
      refine hsupp w ?_
      by_contra hn
      push Not at hn
      exact hz (mem_image_of_mem ψ hn)
    · exact extend_apply' _ _ _ hz'

namespace Tangle

/-- A crossing of the tangle in model position in the column over a plane chart: two pieces of
components run through the axes at constant speed, and nothing else lies over the middle. -/
structure BoxedCrossing (o : ManifoldOrientation (𝓡∂ 2) F) (T : Tangle F) where
  /-- The chart. -/
  chart : EuclideanSpace ℝ (Fin 2) → F
  /-- The component of the upper strand. -/
  upper : Fin T.numLoops ⊕ Fin T.numArcs
  /-- The component of the lower strand. -/
  lower : Fin T.numLoops ⊕ Fin T.numArcs
  /-- The time at which the upper strand is over the crossing. -/
  upperTime : ℝ
  /-- The time at which the lower strand is over the crossing. -/
  lowerTime : ℝ
  /-- The speed in the chart. -/
  speed : ℝ
  /-- The direction of the lower strand. -/
  sign : ℝ
  isChart : IsPositivePlaneChart o chart
  speed_pos : 0 < speed
  sign_eq : sign = 1 ∨ sign = -1
  upper_inner : ∀ a, |a| ≤ 1 → upperTime + speed * a ∈ T.innerTimes upper
  lower_inner : ∀ a, |a| ≤ 1 → lowerTime + sign * speed * a ∈ T.innerTimes lower
  upper_eq : ∀ a, |a| ≤ 1 →
    T.compPath upper (upperTime + speed * a) = columnPoint chart (1 / 2) (1 / 2) (upperModel a)
  lower_eq : ∀ a, |a| ≤ 1 →
    T.compPath lower (lowerTime + sign * speed * a) = columnPoint chart (1 / 2) (1 / 2)
        (lowerModel a)
  only : ∀ z ∈ T.support, ∀ w, (∀ i, |w i| ≤ 1) → z.proj.1 = chart w →
    z = columnPoint chart (1 / 2) (1 / 2) (upperModel (w 0)) ∨ z = columnPoint chart (1 / 2) (1 / 2)
        (lowerModel (w 1))

variable {T : Tangle F} (H : T.Heights)

/-- The image of the tangle with new heights that are a function on the thickening. -/
lemma image_tangle_heights (hT : T.IsVertical) {g : F × ℝ → ℝ}
    (hg : ∀ p, H.heightAt p = g (T.pointAt p).proj) :
    (H.tangle hT).image = (fun p => (p.1, g p)) '' T.image := by
  rw [image, image, ← range_pointAt, ← range_pointAt, ← range_comp, ← range_comp, ← range_comp]
  refine congrArg range (funext fun p => ?_)
  show ((H.tangle hT).pointAt p).proj = _
  rw [H.pointAt_tangle hT p, proj_vertPoint]
  exact Prod.ext rfl (hg p)

/-- Points of one shadow keep different heights. -/
lemma injOn_heights {g : F × ℝ → ℝ} (hg : ∀ p, H.heightAt p = g (T.pointAt p).proj) :
    InjOn (fun p : F × ℝ => (p.1, g p)) T.image := by
  rw [image, ← range_pointAt, ← range_comp]
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
  by_contra hne
  have h := H.mul_pos p q hne (.inl (congrArg Prod.fst e :))
  rw [show Sum.elim (fun a => H.loopHeight a.1 a.2) (fun a => H.arcHeight a.1 a.2) p = _ from hg p,
    show Sum.elim (fun a => H.loopHeight a.1 a.2) (fun a => H.arcHeight a.1 a.2) q = _ from hg q,
    show g (T.pointAt p).proj = g (T.pointAt q).proj from congrArg Prod.snd e, sub_self,
    mul_zero] at h
  exact lt_irrefl _ h

/-- New heights that are a function on the thickening keep the crossings. -/
lemma shadowCrossings_tangle_heights (hT : T.IsVertical) {g : F × ℝ → ℝ}
    (hg : ∀ p, H.heightAt p = g (T.pointAt p).proj) :
    (H.tangle hT).shadowCrossings = T.shadowCrossings := by
  ext x
  simp only [shadowCrossings, image_tangle_heights H hT hg, mem_ofPred_eq, exists_mem_image]
  refine exists_congr fun y => and_congr_right fun hy => exists_congr fun z =>
    and_congr_right fun hz => and_congr_left fun _ => ?_
  exact ⟨fun h e => h (by rw [e]), fun h e => h (injOn_heights H hg hy hz e)⟩

/-- New heights that are a smooth function on the thickening keep the shadow regular. -/
lemma isRegular_tangle_heights (hT : T.IsRegular) {g : F × ℝ → ℝ}
    (hgs : ContMDiff thickeningModel 𝓘(ℝ) ∞ g)
    (hg : ∀ p, H.heightAt p = g (T.pointAt p).proj) : (H.tangle hT.isVertical).IsRegular := by
  refine ⟨H.isVertical_tangle _, (shadowCrossings_tangle_heights H _ hg).symm ▸ hT.finite,
    fun x hx => ?_⟩
  rw [shadowCrossings_tangle_heights H _ hg] at hx
  obtain ⟨hi, h3, hind⟩ := hT.transverse x hx
  have hcurve : ∀ c y, T.IsCurveThrough c y →
      (H.tangle hT.isVertical).IsCurveThrough (fun u => ((c u).1, g (c u))) (y.1, g y) := by
    intro c y hc
    refine ⟨hc.smooth.mono fun u h => (contMDiffAt_fst_comp h).prodMk (hgs.contMDiffAt.comp u h),
      by rw [hc.zero], hc.eventually_mem.mono fun u h => ?_⟩
    rw [image_tangle_heights H _ hg]
    exact ⟨_, h, rfl⟩
  refine ⟨hi, ?_, ?_⟩
  · simp only [image_tangle_heights H _ hg, forall_mem_image]
    intro a ha b hb c hc ea eb ec
    rcases h3 a ha b hb c hc ea eb ec with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · simp only [image_tangle_heights H _ hg, forall_mem_image]
    intro a ha b hb hne ea eb
    obtain ⟨c, d, hc, hd, hli⟩ := hind a ha b hb (fun e => hne (by rw [e])) ea eb
    exact ⟨_, _, hcurve c a hc, hcurve d b hd, hli⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Points over one boundary edge lie over the boundary. -/
lemma isBoundaryPoint_of_sameBoundaryEdge {x y : F} (h : SameBoundaryEdge x y) :
    (𝓡∂ 2).IsBoundaryPoint x ∧ (𝓡∂ 2).IsBoundaryPoint y := by
  have h' : y ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x := h
  have h1 : x ∈ (𝓡∂ 2).boundary F := connectedComponentIn_nonempty_iff.1 ⟨y, h'⟩
  have h2 : y ∈ (𝓡∂ 2).boundary F := connectedComponentIn_subset _ _ h'
  exact ⟨h1, h2⟩

/-- Distinct points of a tangle over one boundary edge have different heights. -/
lemma height_ne_of_sameBoundaryEdge {p q : T.Param}
    (hne : (T.pointAt p).proj ≠ (T.pointAt q).proj)
    (h : SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1) :
    (T.pointAt p).height ≠ (T.pointAt q).height := by
  obtain ⟨hp, hq⟩ := isBoundaryPoint_of_sameBoundaryEdge h
  obtain ⟨e, he⟩ := T.exists_endPoint_of_mem_support (T.range_pointAt ▸ mem_range_self p) hp
  obtain ⟨e', he'⟩ := T.exists_endPoint_of_mem_support (T.range_pointAt ▸ mem_range_self q) hq
  rw [← he, ← he'] at hne h ⊢
  exact T.isTangleBand.heights_ne e e' (fun ee => hne (by rw [ee])) h

/-- A crossing of a regular tangle is boxed inside a given neighbourhood by new heights and
lengths over the same shadow. -/
theorem exists_boxedCrossing [T2Space F] (hT : T.IsRegular) {x : F}
    (hx : x ∈ T.shadowCrossings) {V : Set F} (hV : V ∈ 𝓝 x) :
    ∃ (H : T.Heights) (B : (H.tangle hT.isVertical).BoxedCrossing o), B.chart 0 = x ∧
      range B.chart ⊆ V ∧
      (H.tangle hT.isVertical).IsRegular ∧
        (H.tangle hT.isVertical).shadowCrossings = T.shadowCrossings ∧
          ∀ e : T.End, ((H.tangle hT.isVertical).endPoint e).proj = (T.endPoint e).proj := by
  obtain ⟨hi, h3, -⟩ := hT.transverse x hx
  obtain ⟨y, hy, z, hz, hne, hyx, hzx⟩ := hx
  wlog hlt : z.2 < y.2 generalizing y z
  · exact this z hz y hy hne.symm hzx hyx ((not_lt.1 hlt).lt_of_ne fun e =>
      hne (Prod.ext (hyx.trans hzx.symm) e))
  set d := (y.2 - z.2) / 3 with hd
  obtain ⟨γ₁, k₁, t₁, hb₁, -, r₁, hr₁, hp₁⟩ :=
    exists_branch hT.isVertical hy (by rw [hyx]; exact hi)
  obtain ⟨γ₂, k₂, t₂, hb₂, -, r₂, hr₂, hp₂⟩ :=
    exists_branch hT.isVertical hz (by rw [hzx]; exact hi)
  have hli := (hT.transverse x ⟨y, hy, z, hz, hne, hyx, hzx⟩).linearIndependent hb₁ hb₂ hne hyx hzx
  obtain ⟨η, hη, hchart⟩ := exists_crossingChart (o := o) (γ₁ := fun u => (γ₁ u).1)
    (γ₂ := fun u => (γ₂ u).1) hi (by rw [hb₁.zero, hyx]) (by rw [hb₂.zero, hzx])
    (.of_forall fun u => contMDiffAt_fst_comp (hb₁.smooth u))
    (.of_forall fun u => contMDiffAt_fst_comp (hb₂.smooth u)) hli
  have hh₁ : ∀ᶠ u in 𝓝 0, z.2 + 2 * d < (γ₁ u).2 :=
    (continuous_snd.comp hb₁.smooth.continuous).continuousAt.eventually_const_lt
      (by show z.2 + 2 * d < (γ₁ 0).2; rw [hb₁.zero]; linarith)
  have hh₂ : ∀ᶠ u in 𝓝 0, (γ₂ u).2 < z.2 + d :=
    (continuous_snd.comp hb₂.smooth.continuous).continuousAt.eventually_lt_const
      (by show (γ₂ 0).2 < z.2 + d; rw [hb₂.zero]; linarith)
  obtain ⟨η₁, hη₁, hheights⟩ := Metric.eventually_nhds_iff.1
    ((hh₁.and hh₂).and (Metric.ball_mem_nhds (0 : ℝ) hη) :
      ∀ᶠ u in 𝓝 0, (z.2 + 2 * d < (γ₁ u).2 ∧ (γ₂ u).2 < z.2 + d) ∧ u ∈ Metric.ball 0 η)
  simp only [Real.dist_eq, sub_zero, Metric.mem_ball] at hheights
  obtain ⟨N, hN, hNi, hNb⟩ : ∃ N ∈ 𝓝 x, (∀ x' ∈ N, (𝓡∂ 2).IsInteriorPoint x') ∧
      ∀ p ∈ T.image, p.1 ∈ N → ∃ u, |u| < η₁ ∧ (γ₁ u = p ∨ γ₂ u = p) := by
    obtain ⟨U₁, hU₁, hy₁, hc₁⟩ : ∃ U, IsOpen U ∧ y ∈ U ∧
        ∀ p ∈ U, p ∈ T.image → ∃ u, |u| < η₁ ∧ γ₁ u = p := by
      obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin.1 (hb₁.covers η₁ hη₁)
      exact ⟨U, hU, hU'.1, fun p hp hp' => hU'.2 ⟨hp, hp'⟩⟩
    obtain ⟨U₂, hU₂, hy₂, hc₂⟩ : ∃ U, IsOpen U ∧ z ∈ U ∧
        ∀ p ∈ U, p ∈ T.image → ∃ u, |u| < η₁ ∧ γ₂ u = p := by
      obtain ⟨U, hU, hU'⟩ := mem_nhdsWithin.1 (hb₂.covers η₁ hη₁)
      exact ⟨U, hU, hU'.1, fun p hp hp' => hU'.2 ⟨hp, hp'⟩⟩
    have hcl : IsClosed (Prod.fst '' (T.image \ (U₁ ∪ U₂))) :=
      ((isCompact_image.diff (hU₁.union hU₂)).image continuous_fst).isClosed
    have hnx : x ∉ Prod.fst '' (T.image \ (U₁ ∪ U₂)) := by
      rintro ⟨p, ⟨hp, hpU⟩, e⟩
      rcases h3 y hy z hz p hp hyx hzx e with h | h | h
      exacts [hne h, hpU (.inl (h ▸ hy₁)), hpU (.inr (h ▸ hy₂))]
    refine ⟨_, inter_mem (hcl.isOpen_compl.mem_nhds hnx)
      ((ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (M := F) (n := ∞) (by simp)).mem_nhds hi),
      fun x' hx' => hx'.2, fun p hp hpN => ?_⟩
    rcases (not_not.1 fun h => hpN.1 ⟨p, ⟨hp, h⟩, rfl⟩ : p ∈ U₁ ∪ U₂) with h | h
    · obtain ⟨u, hu, e⟩ := hc₁ p h hp; exact ⟨u, hu, .inl e⟩
    · obtain ⟨u, hu, e⟩ := hc₂ p h hp; exact ⟨u, hu, .inr e⟩
  obtain ⟨ψ, δ, σ, hψ, hψN', hδ, hδ', hσ, haxes, honly⟩ :=
    hchart (N ∩ V) (inter_mem hN hV) (min η₁ (min r₁ r₂) / 4)
        (by have := lt_min hη₁ (lt_min hr₁ hr₂); positivity)
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hψN : range ψ ⊆ N := hψN'.trans inter_subset_left
  have hsmall : ∀ a, |a| ≤ 3 → |δ * a| < η₁ ∧ |δ * a| ≤ r₁ ∧ |δ * a| ≤ r₂ ∧
      |σ * δ * a| < η₁ ∧ |σ * δ * a| ≤ r₁ ∧ |σ * δ * a| ≤ r₂ := by
    intro a ha
    have h1 : |δ * a| ≤ 3 * δ := by rw [abs_mul, abs_of_pos hδ]; nlinarith [abs_nonneg a]
    have h2 : |σ * δ * a| = |δ * a| := by rw [mul_assoc, abs_mul, hσ', one_mul]
    have := min_le_left η₁ (min r₁ r₂)
    have := min_le_right η₁ (min r₁ r₂)
    have := min_le_left r₁ r₂
    have := min_le_right r₁ r₂
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hline : ∀ p ∈ T.image, ∀ w, (∀ i, |w i| ≤ 3) → p.1 = ψ w →
      (w 1 = 0 ∧ p = γ₁ (δ * w 0)) ∨ (w 0 = 0 ∧ p = γ₂ (σ * δ * w 1)) := by
    intro p hp w hw e
    obtain ⟨u, hu, h | h⟩ := hNb p hp (by rw [e]; exact hψN (mem_range_self w))
    · obtain ⟨h1, h2⟩ := (honly w hw u (hheights hu).2).1 (by rw [← e, ← h])
      exact .inl ⟨h1, by rw [← h2, h]⟩
    · obtain ⟨h1, h2⟩ := (honly w hw u (hheights hu).2).2 (by rw [← e, ← h])
      exact .inr ⟨h1, by rw [← h2, h]⟩
  set θ : ℝ → ℝ := fun h => Real.smoothTransition ((h - (z.2 + d)) / d) with hθ
  have hd0 : 0 < d := by rw [hd]; linarith
  have hθ₁ : ∀ u, |u| < η₁ → θ (γ₁ u).2 = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd0).2 (by linarith [(hheights hu).1.1]))
  have hθ₂ : ∀ u, |u| < η₁ → θ (γ₂ u).2 = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [(hheights hu).1.2]) hd0.le)
  set U : F → ℝ := extend ψ boxBump 0 with hU
  set V : F → ℝ := extend ψ (fun w => boxBump w * bend (w 0 ^ 2)) 0 with hV
  have hzero : ∀ w : EuclideanSpace ℝ (Fin 2), (∃ i, 2 < |w i|) → boxBump w = 0 :=
    fun w ⟨i, hi⟩ => boxBump_eq_zero hi
  have hUs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ U := contMDiff_extend_chart hψ contDiff_boxBump hzero
  have hVs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ V := contMDiff_extend_chart hψ
    (contDiff_boxBump.mul (contDiff_bend.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)))
    fun w hw => by simp [hzero w hw]
  have hUV : ∀ x', U x' ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ V x' ∧ V x' ≤ U x' / 16 ∧
      (U x' = 0 → V x' = 0) := by
    intro x'
    by_cases h : x' ∈ range ψ
    · obtain ⟨w, rfl⟩ := h
      simp only [hU, hV, hψ.1.injective.extend_apply]
      exact ⟨boxBump_mem w, mul_nonneg (boxBump_mem w).1 (bend_nonneg _),
        by nlinarith [(boxBump_mem w).1, bend_le (w 0 ^ 2)], fun h => by simp [h]⟩
    · simp [hU, hV, extend_apply' _ _ _ h]
  set g : F × ℝ → ℝ :=
    fun p => (1 - U p.1) * p.2 + 1 / 2 * U p.1 + 1 / 2 * (θ p.2 * V p.1) with hg
  have hgs : ContMDiff thickeningModel 𝓘(ℝ) ∞ g := by
    have h1 : ContMDiff thickeningModel 𝓘(ℝ) ∞ fun p : F × ℝ => U p.1 := hUs.comp contMDiff_fst
    have h2 : ContMDiff thickeningModel 𝓘(ℝ) ∞ fun p : F × ℝ => V p.1 := hVs.comp contMDiff_fst
    have h3 : ContMDiff thickeningModel 𝓘(ℝ) ∞ fun p : F × ℝ => p.2 := contMDiff_snd
    have h4 : ContMDiff thickeningModel 𝓘(ℝ) ∞ fun p : F × ℝ => θ p.2 :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const d)).contMDiff.comp h3
    exact (((contMDiff_const.sub h1).mul h3).add (contMDiff_const.mul h1)).add
      (contMDiff_const.mul (h4.mul h2))
  have hgmem : ∀ p : F × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 → g p ∈ Ioo (0 : ℝ) 1 := by
    intro p hp
    obtain ⟨⟨hU0, hU1⟩, hV0, hV1, -⟩ := hUV p.1
    have hθm : θ p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [hg]
    constructor
    · nlinarith [convexComb_pos (σ := U p.1) ⟨hU0, hU1⟩ hp.1 (show (0 : ℝ) < 1 / 2 by norm_num),
        mul_nonneg hθm.1 hV0]
    · nlinarith [convexComb_pos (σ := U p.1) ⟨hU0, hU1⟩ (sub_pos.2 hp.2)
        (show (0 : ℝ) < 1 / 2 - 1 / 32 by norm_num), mul_le_of_le_one_left hV0 hθm.2]
  have hlen : ∀ (U' c : ℝ), U' ∈ Icc (0 : ℝ) 1 → 0 < c → 0 < (1 - U') * c + 1 / 2 * U' :=
    fun U' c h hc => by linarith [convexComb_pos h hc (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hLs : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel ∞ fun t => (T.loop i t).proj := fun i =>
    T.closedPart.contMDiff_curve i
  have hord : ∀ p q : T.Param, (T.pointAt p).proj ≠ (T.pointAt q).proj →
      (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∨
        SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1 →
      0 < ((T.pointAt p).height - (T.pointAt q).height) *
        (g (T.pointAt p).proj - g (T.pointAt q).proj) := by
    intro p q hne' hpq
    have mem : ∀ r, (T.pointAt r).proj ∈ T.image := fun r =>
      mem_image_of_mem _ (T.range_pointAt ▸ mem_range_self r)
    by_cases h0 : U (T.pointAt p).proj.1 = 0 ∧ U (T.pointAt q).proj.1 = 0
    · have hh : (T.pointAt p).height ≠ (T.pointAt q).height := by
        rcases hpq with h | h
        · exact fun e => hne' (Prod.ext h e)
        · exact height_ne_of_sameBoundaryEdge hne' h
      have hgp : ∀ r : T.Param, U (T.pointAt r).proj.1 = 0 →
          g (T.pointAt r).proj = (T.pointAt r).height := fun r hr => by
        simp [hg, hr, (hUV _).2.2.2 hr, FramedPoint.height]
      rw [hgp p h0.1, hgp q h0.2]
      exact mul_self_pos.2 (sub_ne_zero.2 hh)
    · have hsupp : ∀ x', U x' ≠ 0 → ∃ w, (∀ i, |w i| ≤ 3) ∧ ψ w = x' := by
        intro x' hx'
        by_cases h : x' ∈ range ψ
        · obtain ⟨w, rfl⟩ := h
          refine ⟨w, fun i => ?_, rfl⟩
          by_contra hn
          exact hx' (by rw [hU, hψ.1.injective.extend_apply]; exact hzero w ⟨i, by linarith⟩)
        · exact absurd (by simp [hU, extend_apply' _ _ _ h]) hx'
      obtain ⟨w, hw, hsame, hwp⟩ : ∃ w, (∀ i, |w i| ≤ 3) ∧
          (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∧ ψ w = (T.pointAt p).proj.1 := by
        rcases not_and_or.1 h0 with h | h <;> obtain ⟨w, hw, e⟩ := hsupp _ h
        · refine ⟨w, hw, hpq.resolve_right fun hb => ?_, e⟩
          exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (hNi _ (hψN ⟨w, e⟩)) (isBoundaryPoint_of_sameBoundaryEdge hb).1
        · have hs : (T.pointAt p).proj.1 = (T.pointAt q).proj.1 := hpq.resolve_right fun hb =>
            ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
              (hNi _ (hψN ⟨w, e⟩)) (isBoundaryPoint_of_sameBoundaryEdge hb).2
          exact ⟨w, hw, hs, e.trans hs.symm⟩
      have hat : ∀ r s : T.Param, (T.pointAt r).proj ≠ (T.pointAt s).proj →
          (T.pointAt r).proj = γ₁ (δ * w 0) → w 1 = 0 →
          (T.pointAt s).proj.1 = ψ w →
          0 < ((T.pointAt r).height - (T.pointAt s).height) *
            (g (T.pointAt r).proj - g (T.pointAt s).proj) := by
        intro r s hrs hr hw1 hs
        obtain ⟨-, h⟩ | ⟨hw0, h⟩ := hline _ (mem s) w hw hs
        · exact absurd (hr.trans h.symm) hrs
        rw [hw0] at hr
        simp only [hw1, mul_zero] at hr h
        have hx0 : x = ψ 0 := by
          have := (haxes 0 (by norm_num)).1
          simp only [mul_zero, hb₁.zero, hyx] at this
          rw [← this]
          congr 1
          ext i; fin_cases i <;> simp
        have hU1 : U x = 1 := by
          rw [hx0, hU, hψ.1.injective.extend_apply, boxBump_eq_one (by simp)]
        have hV1 : V x = bend 0 := by
          rw [hx0, hV, hψ.1.injective.extend_apply, boxBump_eq_one (by simp)]
          simp
        have hgy : g y = 1 / 2 + 1 / 2 * bend 0 := by
          simp only [hg, ← hb₁.zero, hθ₁ 0 (by simpa using hη₁)]
          rw [hb₁.zero, hyx, hU1, hV1]; ring
        have hgz : g z = 1 / 2 := by
          simp only [hg, ← hb₂.zero, hθ₂ 0 (by simpa using hη₁)]
          rw [hb₂.zero, hzx, hU1]; ring
        rw [hb₁.zero] at hr
        rw [hb₂.zero] at h
        simp only [FramedPoint.height, hr, h, hgy, hgz]
        exact mul_pos (sub_pos.2 hlt) (by linarith [bend_pos (show (0 : ℝ) < 1 / 4 by norm_num)])
      rcases hline _ (mem p) w hw hwp.symm with ⟨h1, hp⟩ | ⟨h1, hp⟩
      · exact hat p q hne' hp h1 (hsame.symm.trans hwp.symm)
      · rcases hline _ (mem q) w hw (hsame.symm.trans hwp.symm) with ⟨h2, hq⟩ | ⟨-, hq⟩
        · have := hat q p hne'.symm hq h2 hwp.symm
          linarith [this]
        · exact absurd (hp.trans hq.symm) hne'
  let H : T.Heights :=
    { loopHeight := fun i t => g (T.loop i t).proj
      loopLength := fun i t =>
        (1 - U (T.loop i t).proj.1) * (T.loop i t).vector.2 + 1 / 2 * U (T.loop i t).proj.1
      arcHeight := fun i t => g (T.arc i t).proj
      arcLength := fun i t =>
        (1 - U (T.arc i t).proj.1) * (T.arc i t).vector.2 + 1 / 2 * U (T.arc i t).proj.1
      contDiff_loopHeight := fun i => contMDiff_iff_contDiff.1 (hgs.comp (hLs i))
      contDiff_loopLength := fun i => by
        have h1 : ContDiff ℝ ∞ fun t => U (T.loop i t).proj.1 :=
          contMDiff_iff_contDiff.1
              (hUs.comp (contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)))
        exact ((contDiff_const.sub h1).mul (contMDiff_iff_contDiff.1
          (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i)))).add (contDiff_const.mul h1)
      contDiffOn_arcHeight := fun i =>
        contMDiffOn_iff_contDiffOn.1 (hgs.comp_contMDiffOn (T.contMDiffOn_arcCurve i))
      contDiffOn_arcLength := fun i => by
        have h1 : ContDiffOn ℝ ∞ (fun t => U (T.arc i t).proj.1) (Icc 0 1) :=
          contMDiffOn_iff_contDiffOn.1
            (hUs.comp_contMDiffOn (contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)))
        exact ((contDiffOn_const.sub h1).mul (contMDiffOn_iff_contDiffOn.1
          (contMDiff_vectorSnd.comp_contMDiffOn (T.isTangleBand.smooth i)))).add
          (contDiffOn_const.mul h1)
      periodic_loopHeight := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      periodic_loopLength := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      loopHeight_mem := fun i t => hgmem _ (T.isTangleBand.loop_height i t)
      arcHeight_mem := fun i t ht => hgmem _ (T.isTangleBand.arc_height i t ht)
      loopLength_pos := fun i t => by
        obtain ⟨c, hc, e⟩ := hT.isVertical.loop i t
        exact hlen _ _ (hUV _).1 (by simpa [e] using hc)
      arcLength_pos := fun i t ht => by
        obtain ⟨c, hc, e⟩ := hT.isVertical.arc i t ht
        exact hlen _ _ (hUV _).1 (by simpa [e] using hc)
      mul_pos := fun p q hne' h => by
        rcases p with ⟨i, s⟩ | ⟨i, s⟩ <;> rcases q with ⟨j, t⟩ | ⟨j, t⟩ <;>
          exact hord _ _ hne' h }
  have hH : ∀ p, H.heightAt p = g (T.pointAt p).proj := fun p => by
    rcases p with ⟨i, s⟩ | ⟨i, s⟩ <;> rfl
  have hnew : ∀ (x' : F) (h c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 3)),
      (∀ i, |w i| ≤ 1) → x' = ψ w → planePoint q = w → θ h * bend (w 0 ^ 2) = q 2 →
      vertPoint x' (g (x', h)) ((1 - U x') * c + 1 / 2 * U x') = columnPoint ψ (1 / 2) (1 / 2) q :=
          by
    rintro _ h c w q hw rfl hq hq2
    rw [columnPoint, hq, hg]
    simp only [hU, hV, hψ.1.injective.extend_apply, boxBump_eq_one hw, one_mul]
    congr 1
    · rw [← hq2]; ring
    · ring
  have hup : ∀ a, |a| ≤ 1 → ∀ c : ℝ, vertPoint (γ₁ (δ * a)).1 (g (γ₁ (δ * a)))
      ((1 - U (γ₁ (δ * a)).1) * c + 1 / 2 * U (γ₁ (δ * a)).1) = columnPoint ψ (1 / 2) (1 / 2)
          (upperModel a) := by
    intro a ha c
    have h3' : |a| ≤ 3 := by linarith
    refine hnew _ _ c !₂[a, 0] _ (fun i => by fin_cases i <;> simp [ha]) (haxes a h3').1.symm
      (by ext i; fin_cases i <;> simp [planePoint, upperModel]) ?_
    rw [hθ₁ _ (hsmall a h3').1]
    simp [upperModel]
  have hlow : ∀ a, |a| ≤ 1 → ∀ c : ℝ, vertPoint (γ₂ (σ * δ * a)).1 (g (γ₂ (σ * δ * a)))
      ((1 - U (γ₂ (σ * δ * a)).1) * c + 1 / 2 * U (γ₂ (σ * δ * a)).1) =
        columnPoint ψ (1 / 2) (1 / 2) (lowerModel a) := by
    intro a ha c
    have h3' : |a| ≤ 3 := by linarith
    refine hnew _ _ c !₂[0, a] _ (fun i => by fin_cases i <;> simp [ha]) (haxes a h3').2.symm
      (by ext i; fin_cases i <;> simp [planePoint, lowerModel]) ?_
    rw [hθ₂ _ (hsmall a h3').2.2.2.1]
    simp [lowerModel]
  have hpath : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs) t,
      (H.tangle hT.isVertical).compPath k t =
      vertPoint (T.compPath k t).proj.1 (g (T.compPath k t).proj)
        ((1 - U (T.compPath k t).proj.1) * (T.compPath k t).vector.2 +
          1 / 2 * U (T.compPath k t).proj.1) := by
    rintro (i | i) t
    · show H.loopStage 1 i t = _
      simp [compPath, Heights.loopStage, H]
    · show H.arcStage 1 i t = _
      simp [compPath, Heights.arcStage, H]
  refine ⟨H,
    { chart := ψ
      upper := k₁
      lower := k₂
      upperTime := t₁
      lowerTime := t₂
      speed := δ
      sign := σ
      isChart := hψ
      speed_pos := hδ
      sign_eq := hσ
      upper_inner := fun a ha => (hp₁ _ (hsmall a (by linarith)).2.1).1
      lower_inner := fun a ha => (hp₂ _ (hsmall a (by linarith)).2.2.2.2.2).1
      upper_eq := fun a ha => by
        refine (hpath k₁ _).trans ?_
        rw [← (hp₁ _ (hsmall a (by linarith)).2.1).2]
        exact hup a ha _
      lower_eq := fun a ha => by
        refine (hpath k₂ _).trans ?_
        rw [← (hp₂ _ (hsmall a (by linarith)).2.2.2.2.2).2]
        exact hlow a ha _
      only := ?_ }, ?_, hψN'.trans inter_subset_right, isRegular_tangle_heights H hT hgs hH,
    shadowCrossings_tangle_heights H _ hH, fun e => ?_⟩
  · intro q hq w hw e
    rw [← range_pointAt] at hq
    obtain ⟨(p : T.Param), rfl⟩ := hq
    rw [H.pointAt_tangle hT.isVertical p] at e ⊢
    rw [hH p]
    have hlenp : H.lengthAt p = (1 - U (T.pointAt p).proj.1) * (T.pointAt p).vector.2 +
        1 / 2 * U (T.pointAt p).proj.1 := by
      rcases p with ⟨i, s⟩ | ⟨i, s⟩ <;> rfl
    rw [hlenp]
    rw [proj_vertPoint] at e
    rcases hline _ (mem_image_of_mem _ (T.range_pointAt ▸ mem_range_self p)) w
        (fun i => (hw i).trans (by norm_num)) e with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact .inl (hup _ (hw 0) _)
    · rw [h]; exact .inr (hlow _ (hw 1) _)
  · show ψ 0 = x
    have := (haxes 0 (by norm_num)).1
    simp only [mul_zero, hb₁.zero, hyx] at this
    rw [← this]
    congr 1
    ext i; fin_cases i <;> simp
  · have hb : U (T.endPoint e).proj.1 = 0 := by
      refine extend_apply' _ _ _ fun ⟨w, hw⟩ => ?_
      refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hNi _ (hψN (mem_range_self w))) ?_
      rw [hw]
      exact T.isTangleBand.end_boundary e.1 e.2
    show ((H.tangle hT.isVertical).pointAt (T.endParam e)).proj = (T.endPoint e).proj
    rw [H.pointAt_tangle hT.isVertical (T.endParam e), proj_vertPoint, hH, pointAt_endParam]
    simp [hg, hb, (hUV _).2.2.2 hb]

end Tangle

end Canon.Skein

end
