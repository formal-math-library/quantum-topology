/-
Tests for topologically regular points.
-/
import Canon.Published2.TopologicalMorse
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Tests for `Published2.TopologicalMorse`

* A point at which the derivative of a function does not vanish is topologically regular. The
  function `x ^ 3` is topologically regular at `0`, where its derivative vanishes.
* A topologically regular point is no local extremum. A saddle is not topologically regular either.
* On a half-plane a coordinate along the edge is topologically regular at the points of the edge,
  and the distance from the edge is not.
-/

namespace Published2.TopologicalMorse.Sanity

open Set Filter Topology

variable {M M' N : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N]

/-- The first coordinate is regular at every point of a product. -/
theorem isRegularAt_fst (p : ℝ × N) : IsRegularAt N Prod.fst p :=
  ⟨.refl _, trivial, fun _ _ => rfl⟩

/-- At a point where its derivative does not vanish, a function is topologically regular. -/
theorem isRegularAt_of_hasStrictFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' : E →L[ℝ] ℝ} {p : E} (hf : HasStrictFDerivAt f f' p)
    (hf' : f' ≠ 0) : IsRegularAt f'.ker f p := by
  have hr : f'.range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective (f := (f' : E →ₗ[ℝ] ℝ)) fun h => hf' (ContinuousLinearMap.coe_injective h))
  exact ⟨hf.implicitToOpenPartialHomeomorph f f' hr, hf.mem_implicitToOpenPartialHomeomorph_source hr,
    fun x _ => hf.implicitToOpenPartialHomeomorph_fst hr x⟩

/-- Regular points do not depend on the scale of the values: composing with an increasing bijection
of the line changes nothing. -/
theorem isRegularAt_comp_orderIso {f : M → ℝ} {p : M} (g : ℝ ≃o ℝ) :
    IsRegularAt N (g ∘ f) p ↔ IsRegularAt N f p := by
  have key (g : ℝ ≃o ℝ) {f : M → ℝ} (h : IsRegularAt N f p) : IsRegularAt N (g ∘ f) p := by
    obtain ⟨φ, hp, hφ⟩ := h
    exact ⟨φ.transHomeomorph (g.toHomeomorph.prodCongr (.refl N)), hp,
      fun x hx => congrArg g (hφ x hx)⟩
  refine ⟨fun h => ?_, key g⟩
  have := key g.symm h
  rwa [← Function.comp_assoc, show g.symm ∘ g = id from funext g.symm_apply_apply,
    Function.id_comp] at this

/-- Regular points correspond under homeomorphisms. -/
theorem isRegularAt_comp_homeomorph {f : M → ℝ} (h : M' ≃ₜ M) {p : M'} :
    IsRegularAt N (f ∘ h) p ↔ IsRegularAt N f (h p) := by
  constructor
  · rintro ⟨φ, hp, hφ⟩
    exact ⟨h.symm.transOpenPartialHomeomorph φ, by simpa using hp, fun x hx => by
      simpa using hφ (h.symm x) hx⟩
  · rintro ⟨φ, hp, hφ⟩
    exact ⟨h.transOpenPartialHomeomorph φ, hp, fun x hx => hφ (h x) hx⟩

/-- A regular point is no local minimum. -/
theorem not_isLocalMin_of_isRegularAt {f : M → ℝ} {p : M} (h : IsRegularAt N f p) :
    ¬ IsLocalMin f p := by
  obtain ⟨φ, hp, hφ⟩ := h
  intro hmin
  have h1 : ∀ᶠ q in 𝓝 (φ p), (φ p).1 ≤ q.1 := by
    filter_upwards [φ.tendsto_symm hp |>.eventually hmin, φ.open_target.mem_nhds (φ.map_source hp)]
      with q hq hqt
    rwa [← hφ p hp, ← hφ _ (φ.map_target hqt), φ.right_inv hqt] at hq
  have h2 : Tendsto (fun t : ℝ => ((φ p).1 - t, (φ p).2)) (𝓝 0) (𝓝 (φ p)) := by
    have : ContinuousAt (fun t : ℝ => ((φ p).1 - t, (φ p).2)) 0 := by fun_prop
    simpa [ContinuousAt] using this
  obtain ⟨t, ht, ht0⟩ := ((h2.eventually h1).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact (sub_lt_self _ ht0).not_ge ht

/-- A regular point is no local maximum. -/
theorem not_isLocalMax_of_isRegularAt {f : M → ℝ} {p : M} (h : IsRegularAt N f p) :
    ¬ IsLocalMax f p := by
  obtain ⟨φ, hp, hφ⟩ := h
  refine fun hmax => not_isLocalMin_of_isRegularAt (N := N) (f := fun x => -f x) (p := p)
    ⟨φ.transHomeomorph ((Homeomorph.neg ℝ).prodCongr (.refl N)), hp,
      fun x hx => congrArg Neg.neg (hφ x hx)⟩ hmax.neg

/-- Example. The function `x ^ 3` on the line is topologically regular at `0`, though its derivative
vanishes there. -/
theorem isRegularAt_pow_three : IsRegularAt Unit (fun x : ℝ => x ^ 3) 0 := by
  have h3 : Odd 3 := by decide
  have hs : Function.Surjective fun x : ℝ => x ^ 3 := fun y =>
    mem_range_of_exists_le_of_exists_ge (continuous_pow 3)
      ⟨-(|y| + 1), by nlinarith [neg_abs_le y, abs_nonneg y, sq_nonneg (|y| + 1)]⟩
      ⟨|y| + 1, by nlinarith [le_abs_self y, abs_nonneg y, sq_nonneg (|y| + 1)]⟩
  refine (isRegularAt_comp_orderIso (f := id) (h3.strictMono_pow.orderIsoOfSurjective _ hs)).2 ?_
  exact ⟨(Homeomorph.prodUnique ℝ Unit).symm.toOpenPartialHomeomorph, trivial, fun _ _ => rfl⟩

/-- Non-example. The origin is a saddle of `x * y` and not topologically regular: near a regular
point the positive values are taken on a connected set, and here on two opposite quadrants. -/
theorem not_isRegularAt_saddle [LocallyConnectedSpace N] :
    ¬ IsRegularAt N (fun z : ℝ × ℝ => z.1 * z.2) 0 := by
  rintro ⟨φ, hp, hφ⟩
  have h0 : (φ 0).1 = 0 := by simpa using hφ 0 hp
  -- a box in the coordinates with connected sides
  have ht : φ.target ∈ 𝓝 ((φ 0).1, (φ 0).2) := φ.open_target.mem_nhds (φ.map_source hp)
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.1 ht
  rw [h0] at hI
  obtain ⟨ε, hε, hεI⟩ := Metric.mem_nhds_iff.1 hI
  obtain ⟨W', hW', ho, hmem, hc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› _ W hW
  have hbox : Metric.ball (0 : ℝ) ε ×ˢ W' ⊆ φ.target := fun q hq => hIW ⟨hεI hq.1, hW' hq.2⟩
  have hball : Ioo 0 ε ⊆ Metric.ball (0 : ℝ) ε := fun t ht => by
    simpa [abs_of_pos ht.1] using ht.2
  have hV : IsPreconnected (φ.symm '' (Ioo 0 ε ×ˢ W')) :=
    (isPreconnected_Ioo.prod hc.isPreconnected).image _ (φ.continuousOn_symm.mono fun q hq =>
      hbox ⟨hball hq.1, hq.2⟩)
  -- points of two opposite quadrants lie in the positive half of the box
  have hn : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ φ.source ∧ φ z ∈ Metric.ball (0 : ℝ) ε ×ˢ W' :=
    (φ.open_source.eventually_mem hp).and ((φ.continuousAt hp).eventually
      ((Metric.isOpen_ball.prod ho).eventually_mem ⟨by simpa [h0] using hε, hmem⟩))
  have hδ : ∀ a : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (a * δ, a * δ) ∈ φ.source ∧
      φ (a * δ, a * δ) ∈ Metric.ball (0 : ℝ) ε ×ˢ W' := fun a => by
    have : Tendsto (fun δ : ℝ => (a * δ, a * δ)) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun δ : ℝ => (a * δ, a * δ)) 0 := by fun_prop
      simpa only [ContinuousAt, mul_zero, Prod.mk_zero_zero] using this
    exact (this.eventually hn).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, ⟨h1, h2⟩, hδ0 : 0 < δ⟩ := (((hδ 1).and (hδ (-1))).and self_mem_nhdsWithin).exists
  have hin (a : ℝ) (ha : a * a = 1) (h : (a * δ, a * δ) ∈ φ.source ∧
      φ (a * δ, a * δ) ∈ Metric.ball (0 : ℝ) ε ×ˢ W') :
      a * δ ∈ (fun z : ℝ × ℝ => z.1) '' (φ.symm '' (Ioo 0 ε ×ˢ W')) := by
    refine ⟨_, ⟨φ (a * δ, a * δ), ⟨⟨?_, ?_⟩, h.2.2⟩, φ.left_inv h.1⟩, rfl⟩
    · rw [hφ _ h.1]
      show 0 < a * δ * (a * δ)
      nlinarith [mul_pos hδ0 hδ0]
    · exact (le_abs_self _).trans_lt (by simpa using h.2.1)
  obtain ⟨_, ⟨q, hq, rfl⟩, hq0 : (φ.symm q).1 = 0⟩ :=
    (hV.image _ continuous_fst.continuousOn).ordConnected.out (hin (-1) (by norm_num) h2)
      (hin 1 (by norm_num) h1) (mem_Icc.2 ⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  have hqt : q ∈ φ.target := hbox ⟨hball hq.1, hq.2⟩
  have : (φ (φ.symm q)).1 = (φ.symm q).1 * (φ.symm q).2 := hφ _ (φ.map_target hqt)
  rw [φ.right_inv hqt, hq0, zero_mul] at this
  exact hq.1.1.ne' this

/-- Example. On the closed upper half-plane the coordinate along the edge is regular at every point,
those of the edge included, with a half-line across. -/
theorem isRegularAt_halfPlane (z : {z : ℝ × ℝ // 0 ≤ z.2}) :
    IsRegularAt (Ici (0 : ℝ)) (fun z : {z : ℝ × ℝ // 0 ≤ z.2} => z.1.1) z :=
  ⟨Homeomorph.toOpenPartialHomeomorph
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun q => ⟨(q.1, q.2), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, trivial, fun _ _ => rfl⟩

/-- Non-example. The distance from the edge is not regular at a point of the edge. -/
theorem not_isRegularAt_halfPlane {z : {z : ℝ × ℝ // 0 ≤ z.2}} (hz : z.1.2 = 0) :
    ¬ IsRegularAt N (fun z : {z : ℝ × ℝ // 0 ≤ z.2} => z.1.2) z := fun h =>
  not_isLocalMin_of_isRegularAt h (.of_forall fun w => hz.trans_le w.2)

end Published2.TopologicalMorse.Sanity
