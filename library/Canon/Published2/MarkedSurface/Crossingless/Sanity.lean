import Canon.Published2.MarkedSurface.Crossingless
import Canon.Skein.SimpleMulticurveClass.Sanity

/-!
# Tests for `Published2.MarkedSurface.IsCrossingless`

* `isSimpleMulticurve_iff_isCrossingless`: a multicurve is simple exactly when it is transverse,
  crossingless and without contractible curves.
* `isCrossingless_iff`: the criterion in terms of the curves; a single loop and a single arc are
  crossingless when they do not meet themselves; a curve added to a multicurve.
* Crossingless: the empty multicurve, a part of a crossingless multicurve, two arcs with the same
  ends, an unknot, and two arcs tangent to each other at a marked point.
* Not crossingless: two copies of one curve, two segments which cross, a loop in the shape of the
  digit eight.
-/

namespace Published2.MarkedSurface.CrossinglessSanity

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff Real

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **Simple multicurves** are the transverse crossingless multicurves without contractible
curves. -/
theorem isSimpleMulticurve_iff_isCrossingless (X : Multiset (MarkedCurve I S M)) :
    IsSimpleMulticurve X ↔ IsTransverseMulticurve X ∧ IsCrossingless X ∧
      ∀ c ∈ X, ¬c.IsUnknot ∧ ¬c.IsContractibleArc :=
  Iff.rfl

/-- **Criterion.** A multicurve is crossingless exactly when no curve occurs twice in it and two
of its curves which pass through a common point outside the marked points are one curve, at one
parameter. -/
theorem isCrossingless_iff (X : Multiset (MarkedCurve I S M)) :
    IsCrossingless X ↔ X.Nodup ∧
      ∀ c ∈ X, ∀ d ∈ X, ∀ t ∈ MarkedCurve.params c.loop, ∀ u ∈ MarkedCurve.params d.loop,
        c.toFun t = d.toFun u → c.toFun t ∉ M → c = d ∧ t = u := by
  classical
  constructor
  · intro h
    refine ⟨Multiset.nodup_iff_count_le_one.2 fun a => ?_, ?_⟩
    · by_contra h2
      obtain ⟨x, y, hxy, hx, hy⟩ := PlaneMarkedCurve.exists_ne_coe_eq (m := X) (a := a) (by omega)
      have hmem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hs : ((x, 1 / 2) : X × ℝ) ∈ multicurveStrands X (a.toFun (1 / 2)) :=
        ⟨SimpleMulticurveClassSanity.Ioo_subset_params _ hmem, by rw [hx]⟩
      have hs' : ((y, 1 / 2) : X × ℝ) ∈ multicurveStrands X (a.toFun (1 / 2)) :=
        ⟨SimpleMulticurveClassSanity.Ioo_subset_params _ hmem, by rw [hy]⟩
      exact hxy (congrArg Prod.fst
        (h _ (HomotopicMulticurvesSanity.curve_notMem_marked a _ (Or.inr hmem)) hs hs'))
    · intro c hc d hd t ht u hu heq hp
      obtain ⟨x, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hc
      obtain ⟨y, rfl⟩ := PlaneMarkedCurve.exists_coe_eq hd
      have e : ((x, t) : X × ℝ) = (y, u) := h _ hp ⟨ht, rfl⟩ ⟨hu, heq.symm⟩
      exact ⟨congrArg (fun s : X × ℝ => (s.1 : MarkedCurve I S M)) e, congrArg Prod.snd e⟩
  · rintro ⟨hnd, h⟩ p hp s hs s' hs'
    exact (PlaneMarkedCurve.pair_eq_iff_of_nodup hnd s s').2
      (h _ Multiset.coe_mem _ Multiset.coe_mem _ hs.1 _ hs'.1 (hs.2.trans hs'.2.symm)
        (hs.2.symm ▸ hp))

/-- **The empty multicurve** is crossingless. -/
theorem isCrossingless_zero : IsCrossingless (0 : Multiset (MarkedCurve I S M)) :=
  SimpleMulticurveClassSanity.isSimpleMulticurve_zero.2.1

/-- **Part of a crossingless multicurve.** A collection of some of the curves of a crossingless
multicurve is crossingless. -/
theorem isCrossingless_of_le {X Y : Multiset (MarkedCurve I S M)} (hYX : Y ≤ X)
    (h : IsCrossingless X) : IsCrossingless Y := by
  rw [isCrossingless_iff] at h ⊢
  exact ⟨Multiset.nodup_of_le hYX h.1, fun c hc d hd =>
    h.2 c (Multiset.mem_of_le hYX hc) d (Multiset.mem_of_le hYX hd)⟩

/-- **One loop** is crossingless exactly when it passes through no point twice in one period. -/
theorem isCrossingless_singleton_iff_of_loop {c : MarkedCurve I S M} (hl : c.loop = true) :
    IsCrossingless ({c} : Multiset (MarkedCurve I S M)) ↔ InjOn c.toFun (Ico 0 1) := by
  have hpar : MarkedCurve.params c.loop = Ico 0 1 := by rw [hl]; rfl
  rw [isCrossingless_iff]
  constructor
  · rintro ⟨-, h⟩ t ht u hu e
    exact (h c (Multiset.mem_singleton_self c) c (Multiset.mem_singleton_self c) t (hpar ▸ ht) u
      (hpar ▸ hu) e (HomotopicMulticurvesSanity.curve_notMem_marked c t (Or.inl hl))).2
  · refine fun h => ⟨Multiset.nodup_singleton c, fun a ha b hb t ht u hu e _ => ?_⟩
    rw [Multiset.mem_singleton] at ha hb
    subst ha hb
    exact ⟨rfl, h (hpar ▸ ht) (hpar ▸ hu) e⟩

/-- **One arc** is crossingless exactly when it passes through no point twice between its two
ends, which may be at one marked point. -/
theorem isCrossingless_singleton_iff_of_arc {c : MarkedCurve I S M} (hl : c.loop = false) :
    IsCrossingless ({c} : Multiset (MarkedCurve I S M)) ↔ InjOn c.toFun (Ioo 0 1) := by
  have hpar : MarkedCurve.params c.loop = Icc 0 1 := by rw [hl]; rfl
  rw [isCrossingless_iff]
  constructor
  · rintro ⟨-, h⟩ t ht u hu e
    exact (h c (Multiset.mem_singleton_self c) c (Multiset.mem_singleton_self c) t
      (SimpleMulticurveClassSanity.Ioo_subset_params _ ht) u
      (SimpleMulticurveClassSanity.Ioo_subset_params _ hu) e
      (HomotopicMulticurvesSanity.curve_notMem_marked c t (Or.inr ht))).2
  · refine fun h => ⟨Multiset.nodup_singleton c, fun a ha b hb t ht u hu e hM => ?_⟩
    rw [Multiset.mem_singleton] at ha hb
    subst ha hb
    have hends : ∀ s ∈ Icc (0 : ℝ) 1, b.toFun s ∉ M → s ∈ Ioo (0 : ℝ) 1 := by
      intro s hs hsM
      obtain ⟨h0, h1⟩ := HomotopicMulticurvesSanity.curve_mem_marked b hl
      refine ⟨lt_of_le_of_ne hs.1 fun h => hsM (h ▸ h0), lt_of_le_of_ne hs.2 fun h => hsM ?_⟩
      rw [h]
      exact h1
    exact ⟨rfl, h (hends t (hpar ▸ ht) hM) (hends u (hpar ▸ hu) (e ▸ hM)) e⟩

/-- The points of a curve are its points at its parameters. -/
theorem image_params (c : MarkedCurve I S M) :
    c.toFun '' MarkedCurve.params c.loop = range c.toFun := by
  refine (image_subset_range _ _).antisymm ?_
  rintro _ ⟨t, rfl⟩
  cases hl : c.loop
  · exact ⟨projIcc (0 : ℝ) 1 zero_le_one t, Subtype.coe_prop (projIcc (0 : ℝ) 1 zero_le_one t),
      (HomotopicMulticurvesSanity.curve_eq_projIcc c hl t).symm⟩
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
    have h := (HomotopicMulticurvesSanity.curve_periodic c hl).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h

/-- **Adding a curve.** A multicurve with one more curve is crossingless exactly when the
multicurve and the curve are crossingless and the curve meets the curves of the multicurve at
marked points only. -/
theorem isCrossingless_cons_iff (c : MarkedCurve I S M) (X : Multiset (MarkedCurve I S M)) :
    IsCrossingless (c ::ₘ X) ↔ IsCrossingless {c} ∧ IsCrossingless X ∧
      ∀ d ∈ X, range c.toFun ∩ range d.toFun ⊆ M := by
  constructor
  · intro h
    refine ⟨isCrossingless_of_le (Multiset.singleton_le.2 (Multiset.mem_cons_self c X)) h,
      isCrossingless_of_le (Multiset.le_cons_self X c) h, fun d hd p hp => ?_⟩
    rw [← image_params, ← image_params] at hp
    obtain ⟨⟨t, ht, rfl⟩, u, hu, e⟩ := hp
    rw [isCrossingless_iff] at h
    by_contra hM
    have hcd := (h.2 c (Multiset.mem_cons_self c X) d (Multiset.mem_cons_of_mem hd) t ht u hu
      e.symm hM).1
    exact (Multiset.nodup_cons.1 h.1).1 (hcd ▸ hd)
  · rintro ⟨hc, hX, h⟩
    have hmem : ∀ d ∈ X, ∀ t ∈ MarkedCurve.params c.loop, ∀ u ∈ MarkedCurve.params d.loop,
        c.toFun t = d.toFun u → c.toFun t ∈ M := fun d hd t _ u _ e =>
      h d hd ⟨mem_range_self t, u, e.symm⟩
    rw [isCrossingless_iff] at hc hX ⊢
    refine ⟨Multiset.nodup_cons.2 ⟨fun hcX => ?_, hX.1⟩, ?_⟩
    · have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      exact HomotopicMulticurvesSanity.curve_notMem_marked c _ (Or.inr hhalf)
        (h c hcX ⟨mem_range_self _, mem_range_self _⟩)
    · intro a ha b hb t ht u hu e hM
      rcases Multiset.mem_cons.1 ha with rfl | ha' <;> rcases Multiset.mem_cons.1 hb with rfl | hb'
      · exact hc.2 _ (Multiset.mem_singleton_self _) _ (Multiset.mem_singleton_self _) t ht u hu e hM
      · exact absurd (hmem b hb' t ht u hu e) hM
      · exact absurd (hmem a ha' u hu t ht e.symm) (e ▸ hM)
      · exact hX.2 a ha' b hb' t ht u hu e hM

/-- **Two copies of a curve** cross each other. -/
theorem not_isCrossingless_pair_self (c : MarkedCurve I S M) :
    ¬IsCrossingless ({c, c} : Multiset (MarkedCurve I S M)) := fun h => by
  have h1 := ((isCrossingless_iff _).1 h).1
  rw [Multiset.insert_eq_cons, Multiset.nodup_cons] at h1
  exact h1.1 (Multiset.mem_singleton_self c)

end General

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

open SimpleMulticurveClassSanity

/-- Two complex numbers in the form `x + y i` are equal exactly when their parts are equal. -/
theorem ofReal_add_mul_I_eq_iff {a b c d : ℝ} :
    (a : ℂ) + (b : ℂ) * Complex.I = (c : ℂ) + (d : ℂ) * Complex.I ↔ a = c ∧ b = d := by
  rw [Complex.ext_iff]
  simp

/-- **Two arcs with the same ends.** In the plane with the marked points `0` and `1`, the segment
from `0` to `1` and an arc above it form a crossingless multicurve. -/
theorem exists_isCrossingless_two_arcs :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = (t : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I) ∧
      IsCrossingless {c, d} := by
  obtain ⟨c, d, hc, hd, h1, h2, h⟩ := exists_isSimpleMulticurve_two_arcs
  exact ⟨c, d, hc, hd, h1, h2, h.2.1⟩

/-- **A crossing.** In the plane with the marked points `0` and `1`, the segment from `0` to `1`
and an arc which crosses it at `1/2` form a transverse multicurve which is not crossingless. -/
theorem exists_isTransverseMulticurve_not_isCrossingless :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        d.toFun t = (t : ℂ) + ((t * (1 - t) * (1 - 2 * t) : ℝ) : ℂ) * Complex.I) ∧
      IsTransverseMulticurve {c, d} ∧ ¬IsCrossingless {c, d} := by
  obtain ⟨c, d, hc, hd, h1, h2, h, -⟩ := exists_isTransverseMulticurve_not_isSimpleMulticurve
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨c, d, hc, hd, h1, h2, h, fun hX => ?_⟩
  have hM : c.toFun (1 / 2) ∈ ({0, 1} : Set ℂ) :=
    ((isCrossingless_cons_iff c {d}).1 hX).2.2 d (Multiset.mem_singleton_self d)
      ⟨mem_range_self _, 1 / 2, by rw [h1 _ hhalf, h2 _ hhalf]; norm_num⟩
  rw [h1 _ hhalf] at hM
  rcases hM with hM | hM
  · have := congrArg Complex.re hM
    norm_num at this
  · have := congrArg Complex.re hM
    norm_num at this

/-- **Tangent at a marked point.** In the plane with the marked points `0` and `1`, the segment
from `0` to `1` and the arc `t ↦ t + t²(1 - t) i`, which is tangent to it at `0`, form a
crossingless multicurve, although it is not simple: a crossing is never at a marked point. -/
theorem exists_isCrossingless_tangent_arcs :
    ∃ c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1}, c.loop = false ∧ d.loop = false ∧
      (∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = (t : ℂ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = (t : ℂ) + ((t ^ 2 * (1 - t) : ℝ) : ℂ) * Complex.I) ∧
      IsCrossingless {c, d} ∧ ¬IsSimpleMulticurve {c, d} := by
  obtain ⟨c, d, hc, hd, h1, h2, h⟩ := exists_not_isSimpleMulticurve_tangent_arcs
  refine ⟨c, d, hc, hd, h1, h2, (isCrossingless_cons_iff c {d}).2 ⟨?_, ?_, ?_⟩, h⟩
  · refine (isCrossingless_singleton_iff_of_arc hc).2 fun t ht u hu e => ?_
    rw [h1 t (Ioo_subset_Icc_self ht), h1 u (Ioo_subset_Icc_self hu)] at e
    exact Complex.ofReal_injective e
  · refine (isCrossingless_singleton_iff_of_arc hd).2 fun t ht u hu e => ?_
    rw [h2 t (Ioo_subset_Icc_self ht), h2 u (Ioo_subset_Icc_self hu)] at e
    exact (ofReal_add_mul_I_eq_iff.1 e).1
  · rintro e he p hp
    rw [Multiset.mem_singleton.1 he, ← image_params, ← image_params] at hp
    obtain ⟨⟨t, ht, rfl⟩, u, hu, e⟩ := hp
    rw [hc] at ht
    rw [hd] at hu
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have hu' : u ∈ Icc (0 : ℝ) 1 := hu
    rw [h1 t ht', h2 u hu', show (t : ℂ) = (t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by simp] at e
    obtain ⟨hre, him⟩ := ofReal_add_mul_I_eq_iff.1 e
    rw [h1 t ht', ← hre]
    rcases mul_eq_zero.1 him with h0 | h0
    · rw [pow_eq_zero_iff two_ne_zero] at h0
      simp [h0]
    · rw [show u = 1 by linarith]
      simp

/-- **An unknot** is crossingless, although it is not simple. -/
theorem exists_isUnknot_isCrossingless :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0}, c.IsUnknot ∧ IsCrossingless {c} ∧
      ¬IsSimpleMulticurve {c} := by
  obtain ⟨c, hl, -, hu, h⟩ := exists_isUnknot_not_isSimpleMulticurve
  exact ⟨c, hu, (isCrossingless_singleton_iff_of_loop hl).2 hu.2.1, h⟩

/-- **The digit eight.** In the plane without marked points, the loop
`t ↦ sin (2πt) + sin (4πt) i` passes through `0` twice and is not crossingless. -/
theorem exists_loop_not_isCrossingless :
    ∃ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ ∅, c.loop = true ∧
      (∀ t : ℝ, c.toFun t = Real.sin (2 * π * t) + Real.sin (4 * π * t) * Complex.I) ∧
      ¬IsCrossingless {c} := by
  have hsin : ∀ a : ℝ, ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Real.sin (a * t) : ℝ) : ℂ))
      ((Real.cos (a * t) * (a * 1) : ℝ) : ℂ) t := fun a t =>
    (((hasDerivAt_id t).const_mul a).sin).ofReal_comp
  have hγ : ContDiff ℝ ∞ fun t : ℝ =>
      ((Real.sin (2 * π * t) : ℝ) : ℂ) + ((Real.sin (4 * π * t) : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).add
      ((Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)
  have hper : Function.Periodic (fun t : ℝ =>
      ((Real.sin (2 * π * t) : ℝ) : ℂ) + ((Real.sin (4 * π * t) : ℝ) : ℂ) * Complex.I) 1 := by
    intro t
    have h2 : Real.sin (2 * π * (t + 1)) = Real.sin (2 * π * t) := by
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    have h4 : Real.sin (4 * π * (t + 1)) = Real.sin (4 * π * t) := by
      rw [show 4 * π * (t + 1) = 4 * π * t + 2 * π + 2 * π by ring, Real.sin_add_two_pi,
        Real.sin_add_two_pi]
    simp only [h2, h4]
  refine ⟨PlaneMarkedCurve.loop ∅ _ hγ hper (fun t h => ?_) fun t => notMem_empty _, rfl,
    fun t => rfl, fun h => ?_⟩
  · have hd := (hsin (2 * π) t).add ((hsin (4 * π) t).mul_const Complex.I)
    obtain ⟨hre, him⟩ := ofReal_add_mul_I_eq_iff.1 ((hd.deriv.symm.trans h).trans
      (show (0 : ℂ) = ((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I by simp))
    have hc2 : Real.cos (2 * π * t) = 0 := by
      rcases mul_eq_zero.1 hre with h0 | h0
      · exact h0
      · exact absurd h0 (by positivity)
    have hc4 : Real.cos (4 * π * t) = 0 := by
      rcases mul_eq_zero.1 him with h0 | h0
      · exact h0
      · exact absurd h0 (by positivity)
    rw [show 4 * π * t = 2 * (2 * π * t) by ring, Real.cos_two_mul, hc2] at hc4
    norm_num at hc4
  · have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
    have h1 : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have key := (isCrossingless_singleton_iff_of_loop rfl).1 h h0 h1 (by
      show ((Real.sin (2 * π * 0) : ℝ) : ℂ) + ((Real.sin (4 * π * 0) : ℝ) : ℂ) * Complex.I =
        ((Real.sin (2 * π * (1 / 2)) : ℝ) : ℂ) + ((Real.sin (4 * π * (1 / 2)) : ℝ) : ℂ) * Complex.I
      rw [show 2 * π * (1 / 2) = π by ring, show 4 * π * (1 / 2) = 2 * π by ring, Real.sin_pi,
        Real.sin_two_pi, mul_zero, mul_zero, Real.sin_zero])
    norm_num at key

end Plane

end Published2.MarkedSurface.CrossinglessSanity
