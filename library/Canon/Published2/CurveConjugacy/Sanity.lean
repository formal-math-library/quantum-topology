/-
Tests for the conjugacy class that belongs to a closed curve.
-/
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Homotopy.TraceSimpleLoops
import Canon.Lemmas.Surface.PeripheralLoop
import Canon.Published2.Covering.DeckClass
import Canon.Published2.CurveConjugacy
import Canon.Surface.CurveGraph.Sanity

/-!
# Tests for closed curves and conjugacy classes of deck transformations

For the universal covering each class of curves has a conjugacy class, which is unique up to the
inverse, and whose elements are the deck transformations of a free homotopy class.  On the torus the
integral translations that belong to the meridian are those by `(1, 0)` and by `(-1, 0)`.
-/

namespace Published2.CurveConjugacy.Sanity

open Set Surface Function

section Covering

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
  {p : X → S} {a : EssentialCurveClass S} {κ : ConjClasses G}

omit [TopologicalSpace X] in
/-- A period of a line over a closed curve has the image of the curve. -/
theorem range_line {f : C(Circle, S)} {L : ℝ → X}
    (h : ∀ t, p (L t) = f (Circle.exp (2 * Real.pi * t))) :
    range (fun t : unitInterval => p (L t)) = range f := by
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨_, (h t).symm⟩)
    (range_subset_iff.2 fun z => ?_)
  obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
  exact ⟨t, h t⟩

/-- A conjugacy class corresponds to a class of curves exactly when one of its elements translates a
line over a curve of this class by one period. -/
theorem corresponds_iff_line (hp : IsQuotientCoveringMap p G) :
    Corresponds p κ a ↔ ∃ f : C(Circle, S), Injective f ∧ range f ∈ a ∧ ∃ g ∈ κ.carrier,
      ∃ L : ℝ → X, Continuous L ∧ (∀ t, L (t + 1) = g • L t) ∧
        ∀ t, p (L t) = f (Circle.exp (2 * Real.pi * t)) := by
  constructor
  · rintro ⟨g, hg, x, γ, hi, hr⟩
    obtain ⟨f, hf⟩ := FundamentalGroup.exists_circleMap
      ((γ.map hp.isCoveringMap.continuous).cast rfl (hp.map_smul g).symm)
    obtain ⟨L, k, hL, hk, hLf⟩ := hp.exists_loopLine f
    have hfi : Injective f := fun z w hzw => by
      have h1 (z : Circle) : ∃ t : unitInterval, t ≠ 1 ∧ Circle.exp (2 * Real.pi * t) = z := by
        obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
        by_cases ht : t = 1
        · exact ⟨0, zero_ne_one, by simp [ht]⟩
        · exact ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := h1 z
      obtain ⟨t, ht, rfl⟩ := h1 w
      rw [hi hs ht ((hf s).symm.trans (hzw.trans (hf t)))]
    obtain ⟨c, hc⟩ := hp.exists_smul_eq_of_comp_eq (f₁ := γ) (f₂ := fun t : unitInterval => L t)
      γ.continuous (by fun_prop) fun t => ((hLf t).trans (hf t)).symm
    have := hp.isCancelSMul
    have hgk : g * c = c * k := by
      refine IsCancelSMul.right_cancel _ _ (L 0) ?_
      have h0 := hc 0
      have h1 := hc 1
      rw [γ.source] at h0
      rw [γ.target, h0] at h1
      rw [mul_smul, mul_smul, ← hk, zero_add]
      exact h1
    refine ⟨f, hfi, ?_, k, ?_, L, hL, hk, hLf⟩
    · rw [← range_line hLf]
      convert! hr using 2
      exact funext fun t => (hLf t).trans (hf t)
    · rw [ConjClasses.mem_carrier_iff_mk_eq] at hg ⊢
      rw [← hg, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_iff.2 ⟨c, by rw [← hgk, mul_inv_cancel_right]⟩
  · rintro ⟨f, hf, hr, g, hg, L, hL, hgL, hLf⟩
    refine ⟨g, hg, L 0, ⟨⟨fun t => L t, by fun_prop⟩, by simp, by simp [← hgL]⟩,
      fun s hs t ht hst => ?_, ?_⟩
    · obtain h | ⟨-, h⟩ | ⟨h, -⟩ := FundamentalGroup.eq_or_of_exp_eq
        (hf ((hLf s).symm.trans (hst.trans (hLf t))))
      exacts [h, (ht h).elim, (hs h).elim]
    · change range (fun t : unitInterval => p (L t)) ∈ a
      rwa [range_line hLf]

/-- Each class of curves has a conjugacy class. -/
theorem exists_corresponds (hp : IsQuotientCoveringMap p G) (a : EssentialCurveClass S) :
    ∃ κ : ConjClasses G, Corresponds p κ a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨f, hf, rfl⟩ := id hC.1
  obtain ⟨L, g, hL⟩ := hp.exists_loopLine ⟨f, hf.continuous⟩
  exact ⟨.mk g, (corresponds_iff_line hp).2 ⟨⟨f, hf.continuous⟩, hf.injective, ⟨hC, rfl⟩, g,
    ConjClasses.mem_carrier_mk, L, hL⟩⟩

/-- **Link with the deck transformations of a free homotopy class.** A conjugacy class corresponds
to a class of curves exactly when it meets the set `Covering.deckClass` of a parametrised curve of
this class. -/
theorem corresponds_iff_deckClass (hp : IsQuotientCoveringMap p G) :
    Corresponds p κ a ↔ ∃ f : C(Circle, S), Injective f ∧ range f ∈ a ∧ ∃ g ∈ κ.carrier,
      ∃ D ∈ Covering.deckClass p (Goldman.FreeLoopClass.mk f), ∀ x, (D : X ≃ₜ X) x = g • x := by
  have := hp.toContinuousConstSMul
  refine (corresponds_iff_line hp).trans (exists_congr fun f => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun g => and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨L, hL, hg, hLf⟩
    exact ⟨⟨Homeomorph.smul g, funext fun _ => hp.map_smul g⟩, ⟨f, ⟨L, hL⟩, rfl, hLf, hg⟩,
      fun _ => rfl⟩
  · rintro ⟨D, ⟨f', L, hf', hL, hD⟩, hg⟩
    exact hp.exists_loopLine_of_homotopic (Quotient.exact hf') L.continuous
      (fun t => (hD t).trans (hg _)) hL

/-- If a conjugacy class corresponds to a class of curves, then so does the class of the inverses.
-/
theorem corresponds_inv (hp : IsQuotientCoveringMap p G) {g : G}
    (h : Corresponds p (ConjClasses.mk g) a) : Corresponds p (ConjClasses.mk g⁻¹) a := by
  obtain ⟨f, hf, hr, k, hk, L, hL, hkL, hLf⟩ := (corresponds_iff_line hp).1 h
  refine (corresponds_iff_line hp).2 ⟨f.comp Circle.invMap, hf.comp inv_injective, ?_, k⁻¹, ?_,
    fun t => L (-t), by fun_prop, fun t => ?_, fun t => ?_⟩
  · change range (f ∘ fun z => z⁻¹) ∈ a
    rwa [inv_surjective.range_comp]
  · rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hk ⊢
    obtain ⟨c, rfl⟩ := isConj_iff.1 hk
    exact isConj_iff.2 ⟨c, by group⟩
  · rw [eq_inv_smul_iff, ← hkL]
    ring_nf
  · change _ = f (Circle.exp (2 * Real.pi * t))⁻¹
    rw [hLf, mul_neg, Circle.exp_neg]

/-- Simple closed curves of one class are freely homotopic, up to their directions. -/
theorem homotopic_or_homotopic_inv [T2Space S] {f f' : C(Circle, S)} (hf : Injective f)
    (hf' : Injective f') (h : range f ∈ a) (h' : range f' ∈ a) :
    f.Homotopic f' ∨ f.Homotopic (f'.comp Circle.invMap) := by
  obtain ⟨h1, h⟩ := h
  obtain ⟨h2, h'⟩ := h'
  obtain ⟨F, hF, he, h0, hr⟩ := (CurveGraphSanity.mk_eq_mk_iff _ _).1 (h.trans h'.symm)
  let δ : C(Circle, S) := ⟨fun z => F (1, ⟨f z, mem_range_self z⟩), by fun_prop⟩
  have hδ : f.Homotopic δ := ⟨⟨⟨fun q => F (q.1, ⟨f q.2, mem_range_self q.2⟩), by fun_prop⟩,
    fun z => h0 _, fun z => rfl⟩⟩
  refine Circle.homotopic_or_inv_trans (.inl hδ) (Circle.homotopic_or_homotopic_inv_of_range_eq
    (fun z w hzw => hf (congrArg Subtype.val ((he 1).injective hzw))) hf' ?_)
  rw [← hr]
  exact (rangeFactorization_surjective (f := f)).range_comp fun x => F (1, x)

/-- The conjugacy class of a class of curves is unique up to the inverse. -/
theorem isConj_or_isConj_inv [T2Space S] (hp : IsQuotientCoveringMap p G) {g g' : G}
    (h : Corresponds p (ConjClasses.mk g) a) (h' : Corresponds p (ConjClasses.mk g') a) :
    IsConj g g' ∨ IsConj g⁻¹ g' := by
  obtain ⟨f, hf, hr, k, hk, L, hL, hkL, hLf⟩ := (corresponds_iff_line hp).1 h
  obtain ⟨f', hf', hr', k', hk', L', hL', hkL', hLf'⟩ := (corresponds_iff_line hp).1 h'
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hk hk'
  obtain h | h := homotopic_or_homotopic_inv hf hf' hr hr'
  · obtain ⟨c, hc⟩ := hp.exists_conj_of_homotopic h hL hkL hLf hL' hkL' hLf'
    exact .inl (hk.symm.trans ((isConj_iff.2 ⟨c, hc.symm⟩).trans hk'))
  · obtain ⟨c, hc⟩ := hp.exists_conj_of_homotopic h (L' := fun t => L' (-t)) (γ' := k'⁻¹) hL hkL hLf
      (by fun_prop) (fun t => by rw [eq_inv_smul_iff, ← hkL']; ring_nf) fun t => by
        change _ = f' (Circle.exp (2 * Real.pi * t))⁻¹
        rw [hLf', mul_neg, Circle.exp_neg]
    refine .inr (.trans ?_ (.trans (isConj_iff.2 ⟨c, ?_⟩ : IsConj k⁻¹ k') hk'))
    · obtain ⟨d, rfl⟩ := isConj_iff.1 hk.symm
      exact isConj_iff.2 ⟨d, by group⟩
    · rw [← inv_inv k', hc]
      group

end Covering

section Torus

/-- The plane covers the torus, and its deck transformations are the integral translations. -/
theorem isQuotientCoveringMap_torus : IsQuotientCoveringMap (fun x : ℝ × ℝ =>
    (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)))
    (Subgroup.closure {Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)), .ofAdd (0, 1)}) := by
  have h2 : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hmn (m n : ℤ) : Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)) ^ m * .ofAdd (0, 1) ^ n =
      .ofAdd ((m : ℝ), (n : ℝ)) := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  refine ⟨?_, ⟨fun g => ?_⟩, @fun x y => ?_, fun x => ?_⟩
  · have hc : Continuous fun x : ℝ × ℝ =>
        (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)) := by fun_prop
    have hi : Continuous fun q : unitInterval × unitInterval => ((q.1 : ℝ), (q.2 : ℝ)) := by
      fun_prop
    refine .of_comp hi hc ((hc.comp hi).isClosedMap.isQuotientMap (hc.comp hi) ?_)
    rintro ⟨z, w⟩
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    exact ⟨(s, t), rfl⟩
  · exact continuous_const_add g.1.toAdd
  · constructor
    · intro h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
      refine ⟨⟨_, Subgroup.mem_closure_pair.2 ⟨m, n, hmn m n⟩⟩, Prod.ext ?_ ?_⟩
      · refine mul_left_cancel₀ h2 (.trans ?_ hm.symm)
        change 2 * Real.pi * (m + y.1) = _
        ring
      · refine mul_left_cancel₀ h2 (.trans ?_ hn.symm)
        change 2 * Real.pi * (n + y.2) = _
        ring
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨m, n, rfl⟩ := Subgroup.mem_closure_pair.1 hg
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨m, ?_⟩) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)
      · simp only [hmn]
        change 2 * Real.pi * (m + y.1) = _
        ring
      · simp only [hmn]
        change 2 * Real.pi * (n + y.2) = _
        ring
  · refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x one_half_pos, ?_⟩
    rintro ⟨g, hg⟩ ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    obtain ⟨m, n, h⟩ := Subgroup.mem_closure_pair.1 hg
    obtain rfl := (hmn m n).symm.trans h
    have hz : ((m : ℝ) + y.1, (n : ℝ) + y.2) ∈ Metric.ball x (1 / 2) := hy'
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hy hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hy
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hz
    have hm : m = 0 := by
      have h1 : (-1 : ℝ) < m := by linarith
      have h2 : (m : ℝ) < 1 := by linarith
      norm_cast at h1 h2
      omega
    have hn : n = 0 := by
      have h1 : (-1 : ℝ) < n := by linarith
      have h2 : (n : ℝ) < 1 := by linarith
      norm_cast at h1 h2
      omega
    exact Subtype.ext (by simp [hm, hn])

/-- The integral translations that belong to the meridian of the torus are those by `(1, 0)` and by
`(-1, 0)`. -/
theorem corresponds_meridian_iff : ∃ h : IsEssentialCurve {p : Circle × Circle | p.2 = 1},
    ∀ g : Subgroup.closure {Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)), .ofAdd (0, 1)},
      Corresponds
        (fun x : ℝ × ℝ => (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)))
        (ConjClasses.mk g) (EssentialCurveClass.mk _ h) ↔
        g.1 = .ofAdd (1, 0) ∨ g.1 = .ofAdd (-1, 0) := by
  have hM : IsEssentialCurve {p : Circle × Circle | p.2 = 1} :=
    ⟨isSimpleClosedCurve_torus_meridian, not_boundsDisk_torus_meridian,
      not_isPeripheralLoop_of_compactSpace _⟩
  let e : Subgroup.closure {Multiplicative.ofAdd ((1 : ℝ), (0 : ℝ)), .ofAdd (0, 1)} :=
    ⟨.ofAdd (1, 0), Subgroup.subset_closure (.inl rfl)⟩
  have he' : (e⁻¹ : Multiplicative (ℝ × ℝ)) = .ofAdd (-1, 0) := by
    rw [← ofAdd_neg]
    simp
  have he : Corresponds
      (fun x : ℝ × ℝ => (Circle.exp (2 * Real.pi * x.1), Circle.exp (2 * Real.pi * x.2)))
      (ConjClasses.mk e) (EssentialCurveClass.mk _ hM) := by
    refine (corresponds_iff_line isQuotientCoveringMap_torus).2 ⟨⟨fun z => (z, 1), by fun_prop⟩,
      fun z w h => congrArg Prod.fst h, ?_, e, ConjClasses.mem_carrier_mk, fun t => (t, 0),
      by fun_prop, fun t => ?_, fun t => by simp⟩
    · have hr : range (fun z : Circle => (z, (1 : Circle))) = {p | p.2 = 1} :=
        Set.ext fun p => ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hp => ⟨p.1, Prod.ext rfl hp.symm⟩⟩
      change range (fun z : Circle => (z, (1 : Circle))) ∈ _
      rw [hr]
      exact ⟨hM, rfl⟩
    · exact Prod.ext (add_comm t 1) (zero_add (0 : ℝ)).symm
  refine ⟨hM, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · exact (isConj_or_isConj_inv isQuotientCoveringMap_torus he hg).imp
      (fun h => congrArg Subtype.val (isConj_iff_eq.1 h).symm)
      fun h => (congrArg Subtype.val (isConj_iff_eq.1 h).symm).trans he'
  · rintro (h | h)
    · obtain rfl : e = g := Subtype.ext h.symm
      exact he
    · obtain rfl : e⁻¹ = g := Subtype.ext (he'.trans h.symm)
      exact corresponds_inv isQuotientCoveringMap_torus he

end Torus

end Published2.CurveConjugacy.Sanity
