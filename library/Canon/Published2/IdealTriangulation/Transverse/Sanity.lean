/-
Tests for paths transverse to an ideal triangulation.
-/
import Canon.Lemmas.Links2.IdealTriangulation.EdgeSides
import Canon.Published2.IdealTriangulation.Transverse
import Canon.Published2.NormalCurve.Basic
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Tests for paths transverse to an ideal triangulation

* In the two triangles along an edge, with the height over the edge as a coordinate, a path crosses
  the edge exactly where its height changes its sign.  So it is transverse exactly when its height
  vanishes only finitely often, not at the ends, and changes its sign each time.
* On a disc, glued from one triangle: a path that leaves the triangle and comes back into it through
  the glued side is transverse.  A path that touches the edge and turns back is not, nor is a path
  that starts on the edge, nor one that swings to and fro over the edge infinitely often.
* In every triangulation: a path inside a triangle is transverse, a path that stays on the edges is
  not, and a transverse path is still transverse when it runs backwards.
* Off the marked points the finiteness is automatic, and a smooth curve that is transverse to the
  edges in the sense of `NormalCurve.IsTransverse` is a transverse path.
-/

namespace Published2.IdealTriangulation.TransverseSanity

open Filter Set Surface Topology unitInterval

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S P F E}

/-! ### Paths in the two triangles along an edge -/

variable {p q : F × Fin 3} (hpq : p ≠ q) (hs : T.side p.1 p.2 = T.side q.1 q.2)

/-- A path that runs inside a triangle to a point of the edge has a sign before it arrives, which
tells on which side of the edge it runs. -/
theorem sign_of_tendsto {u : C(I, I)} {h : C(I, ℝ)} {t : I} (hu : u t ∈ Ioo 0 1) (h0 : h t = 0)
    {l : Filter I} [l.NeBot] (hl : l ≤ 𝓝 t) (hc : ∀ s ∈ l, ∃ c ∈ l, c ⊆ s ∧ IsPreconnected c)
    {a : F × stdSimplex ℝ (Fin 3)} (ha : Tendsto (flapsPath T hpq hs u h) l
      (map (T.faceMap a.1) (𝓝[{x | ∀ i, 0 < x i}] a.2))) :
    (∀ᶠ s in l, 0 < h s) ∧ a = (p.1, flap p.2 (u t) 0) ∨
      (∀ᶠ s in l, h s < 0) ∧ a = (q.1, flap q.2 (σ (u t)) 0) := by
  have e1 : ∀ᶠ s in l, u s ∈ Ioo 0 1 :=
    hl (u.continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hu))
  have e2 : ∀ᶠ s in l, |h s| < 1 := hl (h.continuous.abs.continuousAt.eventually_lt
    continuousAt_const (by rw [h0, abs_zero]; exact one_pos))
  have hne : ∀ᶠ s in l, h s ≠ 0 := by
    filter_upwards [e1, e2, ha (image_mem_map self_mem_nhdsWithin)] with s h1 h2 ⟨x, hx, h3⟩ h4
    obtain ⟨e, he⟩ := (flaps_mem_iff (T := T) (p := p) (q := q) h1 h2).2 h4
    exact notMem_openEdge hx e (by rw [h3]; exact he)
  rcases eventually_pos_or_neg hc univ_mem h.continuous.continuousOn hne with h | h
  · refine Or.inl ⟨h, by_contra fun hne => ?_⟩
    exact NeBot.ne ‹_› (map_eq_bot_iff.1 (disjoint_self.1 ((disjoint_map_faceMap hne).mono ha
      (tendsto_flapsPath_pos hpq hs hu h0 hl h))))
  · refine Or.inr ⟨h, by_contra fun hne => ?_⟩
    exact NeBot.ne ‹_› (map_eq_bot_iff.1 (disjoint_self.1 ((disjoint_map_faceMap hne).mono ha
      (tendsto_flapsPath_neg hpq hs hu h0 hl h))))

/-- **Crossing means a change of sign.**  In the two triangles along an edge, a path crosses the
edge at the time `t` exactly when its height over the edge vanishes there and has different signs
just before and just after `t`. -/
theorem crossesAt_flapsPath_iff {u : C(I, I)} {h : C(I, ℝ)} {t : I} (hu : u t ∈ Ioo 0 1)
    (hh : |h t| < 1) : CrossesAt T (flapsPath T hpq hs u h) t ↔ t ∈ Ioo 0 1 ∧ h t = 0 ∧
      ((∀ᶠ s in 𝓝[<] t, h s < 0) ∧ (∀ᶠ s in 𝓝[>] t, 0 < h s) ∨
        (∀ᶠ s in 𝓝[<] t, 0 < h s) ∧ ∀ᶠ s in 𝓝[>] t, h s < 0) := by
  have hne : (p.1, flap p.2 (u t) 0) ≠ (q.1, flap q.2 (σ (u t)) 0) := fun e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have h1 := (flap_zero_eq_zero_iff p.2 hu (p.2 + 2)).2 rfl
    rw [show flap p.2 (u t) 0 = _ from e2] at h1
    exact hpq (Prod.ext e1 (add_right_cancel ((flap_zero_eq_zero_iff _ (symm_mem hu) _).1 h1)))
  unfold CrossesAt
  refine and_congr_right fun ht => ?_
  rw [show (∃ e, flapsPath T hpq hs u h t ∈ openEdge T e) ↔ h t = 0 from flaps_mem_iff hu hh]
  refine and_congr_right fun h0 => ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
    have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht.2⟩
    have c1 : ∀ s ∈ 𝓝[<] t, ∃ c ∈ 𝓝[<] t, c ⊆ s ∧ IsPreconnected c := fun s hs => by
      obtain ⟨a, ha, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht.1).1 hs
      exact ⟨_, Ioo_mem_nhdsLT ha, h, isPreconnected_Ioo⟩
    have c2 : ∀ s ∈ 𝓝[>] t, ∃ c ∈ 𝓝[>] t, c ⊆ s ∧ IsPreconnected c := fun s hs => by
      obtain ⟨a, ha, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht.2).1 hs
      exact ⟨_, Ioo_mem_nhdsGT ha, h, isPreconnected_Ioo⟩
    rcases sign_of_tendsto hpq hs hu h0 nhdsWithin_le_nhds c1 ha with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases sign_of_tendsto hpq hs hu h0 nhdsWithin_le_nhds c2 hb with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
    exacts [absurd rfl hab, Or.inr ⟨h1, h2⟩, Or.inl ⟨h1, h2⟩, absurd rfl hab]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, _, hne.symm, tendsto_flapsPath_neg hpq hs hu h0 nhdsWithin_le_nhds h1,
        tendsto_flapsPath_pos hpq hs hu h0 nhdsWithin_le_nhds h2⟩
    · exact ⟨_, _, hne, tendsto_flapsPath_pos hpq hs hu h0 nhdsWithin_le_nhds h1,
        tendsto_flapsPath_neg hpq hs hu h0 nhdsWithin_le_nhds h2⟩

/-- **Transversality in the two triangles along an edge**: the height vanishes only finitely often,
not at the ends of the path, and changes its sign each time. -/
theorem isTransverse_flapsPath_iff {u : C(I, I)} {h : C(I, ℝ)} (hu : ∀ t, u t ∈ Ioo 0 1)
    (hh : ∀ t, |h t| < 1) : IsTransverse T (flapsPath T hpq hs u h) ↔ {t | h t = 0}.Finite ∧
      ∀ t, h t = 0 → t ∈ Ioo 0 1 ∧ ((∀ᶠ s in 𝓝[<] t, h s < 0) ∧ (∀ᶠ s in 𝓝[>] t, 0 < h s) ∨
        (∀ᶠ s in 𝓝[<] t, 0 < h s) ∧ ∀ᶠ s in 𝓝[>] t, h s < 0) := by
  have key : ∀ t, (∃ e, flapsPath T hpq hs u h t ∈ openEdge T e) ↔ h t = 0 := fun t =>
    flaps_mem_iff (hu t) (hh t)
  unfold IsTransverse
  simp only [key, ← exists_imp, crossesAt_flapsPath_iff hpq hs (hu _) (hh _)]
  exact and_congr_right fun _ => forall₂_congr fun t ht => by simp [ht]

/-! ### A triangle with two sides glued -/

/-- A path from one side of the fold to the other is transverse.  It leaves a triangle and enters
the same triangle. -/
theorem isTransverse_foldPath : IsTransverse fold (foldPath ⟨fun t => t - 1 / 2, by fun_prop⟩) := by
  refine (isTransverse_flapsPath_iff _ _ (fun _ => half_mem) fun t => ?_).2
    ⟨(Set.subsingleton_of_forall_eq half fun t ht => Subtype.ext (sub_eq_zero.1 ht)).finite, ?_⟩
  · change |(t : ℝ) - 1 / 2| < 1
    exact abs_lt.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · intro t ht
    obtain rfl : t = half := Subtype.ext (sub_eq_zero.1 ht)
    refine ⟨half_mem, Or.inl ⟨?_, ?_⟩⟩ <;> filter_upwards [self_mem_nhdsWithin] with s hs
    exacts [sub_neg.2 hs, sub_pos.2 hs]

/-- A path that touches the fold and turns back is not transverse. -/
theorem not_isTransverse_turnBack :
    ¬ IsTransverse fold (foldPath ⟨fun t => |(t : ℝ) - 1 / 2|, by fun_prop⟩) := by
  intro h
  have h1 := ((isTransverse_flapsPath_iff _ _ (fun _ => half_mem) fun t => ?_).1 h).2 half
    (by simp [half])
  · have : (𝓝[<] half).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, half_mem.1⟩
    have : (𝓝[>] half).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, half_mem.2⟩
    rcases h1.2 with ⟨h2, -⟩ | ⟨-, h2⟩ <;> obtain ⟨s, hs⟩ := h2.exists <;>
      exact absurd hs (abs_nonneg _).not_gt
  · exact (abs_abs _).trans_lt (abs_lt.2 ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩)

/-- A path that starts on the fold is not transverse. -/
theorem not_isTransverse_start :
    ¬ IsTransverse fold (foldPath ⟨fun t => (t : ℝ) / 2, by fun_prop⟩) := by
  intro h
  refine lt_irrefl 0 (((isTransverse_flapsPath_iff _ _ (fun _ => half_mem) fun t => ?_).1 h).2 0
    (by simp)).1.1
  exact abs_lt.2 ⟨by simp; linarith [t.2.1, t.2.2], by simp; linarith [t.2.1, t.2.2]⟩

/-- The path `swing` meets the fold at the times `1 - x` for which `sin (1 / x)` vanishes. -/
theorem swing_mem {x : I} (hx : x ∈ Ioo 0 1) (h : Real.sin (x : ℝ)⁻¹ = 0) :
    ∃ e, swing (σ x) ∈ openEdge fold e := by
  have h1 : (0 : ℝ) < x := hx.1
  have h2 : (x : ℝ) < 1 := hx.2
  have h0 : (σ (σ x) : ℝ) * Real.sin (σ (σ x) : ℝ)⁻¹ / 2 = 0 := by
    rw [symm_symm, h, mul_zero, zero_div]
  refine (flaps_mem_iff ⟨?_, ?_⟩ ?_).2 h0
  · change (0 : ℝ) < (1 - (1 - x)) / 2
    linarith
  · change (1 - (1 - x)) / 2 < (1 : ℝ)
    linarith
  · exact (congrArg abs h0).trans_lt (by rw [abs_zero]; exact one_pos)

/-- This path crosses the fold infinitely often, and is not transverse. -/
theorem not_isTransverse_swing : ¬ IsTransverse fold swing := by
  have hx : ∀ n : ℕ, ((n + 1) * Real.pi)⁻¹ ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h3 := Real.two_le_pi
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  refine fun h => Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => σ ⟨_, Ioo_subset_Icc_self (hx n)⟩) (fun m n hmn => ?_)
    (fun n => swing_mem (hx n) ?_) h.1
  · have h1 : ((m + 1 : ℝ) * Real.pi)⁻¹ = ((n + 1) * Real.pi)⁻¹ :=
      congrArg Subtype.val (symm_inj.1 hmn)
    simpa [Real.pi_ne_zero] using h1
  · change Real.sin (((n + 1 : ℝ) * Real.pi)⁻¹)⁻¹ = 0
    rw [inv_inv]
    exact_mod_cast Real.sin_nat_mul_pi (n + 1)

/-! ### All triangulations -/

/-- A path inside a triangle is transverse. -/
theorem isTransverse_of_openFace {f : F} {γ : C(I, S)} (h : ∀ t, γ t ∈ openFace T f) :
    IsTransverse T γ := by
  have key : ∀ t e, γ t ∉ openEdge T e := fun t e => by
    obtain ⟨x, hx, hxt⟩ := h t
    exact hxt ▸ notMem_openEdge hx e
  exact ⟨by simp [key], fun t e he => absurd he (key t e)⟩

/-- A path that stays on the edges is not transverse. -/
theorem not_isTransverse_of_openEdge {γ : C(I, S)} (h : ∀ t, ∃ e, γ t ∈ openEdge T e) :
    ¬ IsTransverse T γ := fun h' => by
  obtain ⟨e, he⟩ := h 0
  exact lt_irrefl _ (h'.2 0 e he).1.1

/-- The path that runs backwards is transverse too. -/
theorem isTransverse_symm {γ : C(I, S)} (h : IsTransverse T γ) :
    IsTransverse T (γ.comp ⟨σ, continuous_symm⟩) := by
  refine ⟨h.1.preimage (f := σ) symm_bijective.injective.injOn, fun t e he => ?_⟩
  obtain ⟨ht, -, p, q, hpq, h1, h2⟩ := h.2 (σ t) e he
  refine ⟨symm_symm t ▸ symm_mem ht, ⟨e, he⟩, q, p, hpq.symm, h2.comp ?_, h1.comp ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨(continuous_symm.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_lt_sub_left (show (s : ℝ) < t from hs) 1
  · refine tendsto_nhdsWithin_iff.2 ⟨(continuous_symm.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_lt_sub_left (show (t : ℝ) < s from hs) 1

/-- Near a crossing a path meets the edges at no other time. -/
theorem eventually_notMem {γ : C(I, S)} {t : I} (h : CrossesAt T γ t) :
    ∀ᶠ s in 𝓝[≠] t, ∀ e, γ s ∉ openEdge T e := by
  obtain ⟨-, -, p, q, -, h1, h2⟩ := h
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · filter_upwards [h1 (image_mem_map self_mem_nhdsWithin)] with s ⟨x, hx, hxs⟩ e he
    exact notMem_openEdge hx e (hxs ▸ he)
  · filter_upwards [h2 (image_mem_map self_mem_nhdsWithin)] with s ⟨x, hx, hxs⟩ e he
    exact notMem_openEdge hx e (hxs ▸ he)

/-- A path that avoids the marked points is transverse as soon as it crosses the edges wherever it
meets them: then it meets them only finitely often. -/
theorem isTransverse_of_crossesAt {γ : C(I, S)} (hP : ∀ t, γ t ∉ P)
    (h : ∀ t e, γ t ∈ openEdge T e → CrossesAt T γ t) : IsTransverse T γ := by
  refine ⟨?_, h⟩
  by_contra hinf
  obtain ⟨t, ht⟩ := Set.Infinite.exists_accPt_principal hinf
  have hnot : ¬ ∀ᶠ s in 𝓝[≠] t, ∀ e, γ s ∉ openEdge T e := fun h' => by
    obtain ⟨s, ⟨e, he⟩, hs⟩ := ((accPt_iff_frequently_nhdsNE.1 ht).and_eventually h').exists
    exact hs e he
  obtain ⟨f, x, hx⟩ := exists_faceMap_eq T (γ t)
  rcases trichotomy x with hp | ⟨k, hk⟩ | h1
  · have hop : ∀ᶠ s in 𝓝 t, γ s ∈ openFace T f :=
      γ.continuous.continuousAt.eventually_mem ((isOpen_openFace T f).mem_nhds ⟨x, hp, hx⟩)
    refine hnot ((hop.filter_mono nhdsWithin_le_nhds).mono fun s ⟨y, hy, hys⟩ e he => ?_)
    exact notMem_openEdge hy e (hys ▸ he)
  · exact hnot (eventually_notMem (h t _ ⟨f, k, rfl, x, hk, hx⟩))
  · exact hP t (hx ▸ (T.faceMap_mem_iff f x).2 h1)

/-- **Smooth curves.**  Let a curve in the surface without its marked points cross the edges
transversally, in the sense of smooth curves, and start and end off the edges.  Then it is a
transverse path. -/
theorem isTransverse_of_smooth [T2Space S] {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] (J : ModelWithCorners ℝ E' H) [ChartedSpace H (Pᶜ : Set S)]
    {γ : ℝ → (Pᶜ : Set S)} (hγ : Continuous γ)
    (h : NormalCurve.IsTransverse J T.toIdealTriangulation γ)
    (h0 : ∀ e, γ 0 ∉ T.toIdealTriangulation.edgeSet e)
    (h1 : ∀ e, γ 1 ∉ T.toIdealTriangulation.edgeSet e) :
    IsTransverse T ⟨fun t : I => (γ t : S), by fun_prop⟩ := by
  refine isTransverse_of_crossesAt (fun t => (γ t).2) fun t e he => ?_
  have he' : γ t ∈ T.toIdealTriangulation.edgeSet e := coe_mem_openEdge_iff.1 he
  have ht : t ∈ Ioo 0 1 := by
    refine ⟨unitInterval.pos_iff_ne_zero.2 ?_, unitInterval.lt_one_iff_ne_one.2 ?_⟩ <;> rintro rfl
    exacts [h0 e he', h1 e he']
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := h e t he'
  have hz : ∀ z ∈ U, φ z = 0 ↔ z ∈ T.toIdealTriangulation.edgeSet e := fun z hz =>
    ⟨fun h => (hc.ge ⟨hz, h⟩).1, fun h => (hc.le ⟨h, hz⟩).2⟩
  obtain ⟨φ, hφ, hz, d, hd, hder⟩ : ∃ φ : (Pᶜ : Set S) → ℝ, ContinuousOn φ U ∧
      (∀ z ∈ U, φ z = 0 ↔ z ∈ T.toIdealTriangulation.edgeSet e) ∧
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (φ ∘ γ) d t := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-φ, hφ.continuousOn.neg, fun z h' => by rw [Pi.neg_apply, neg_eq_zero, hz z h'], -d,
        neg_pos.2 h, hder.neg⟩
    · exact ⟨φ, hφ.continuousOn, hz, d, h, hder⟩
  obtain ⟨V, hVU, hV, hVt⟩ := mem_nhds_iff.1 hU
  have hop : IsOpenEmbedding (Subtype.val : (Pᶜ : Set S) → S) :=
    T.isClosed_punctures.isOpen_compl.isOpenEmbedding_subtypeVal
  have hext : ∀ z : (Pᶜ : Set S), Function.extend Subtype.val φ 0 (z : S) = φ z := fun z =>
    Subtype.val_injective.extend_apply _ _ _
  have hsign : ∀ᶠ s : I in 𝓝 t, SignType.sign (φ (γ s)) = SignType.sign ((s : ℝ) - t) :=
    continuous_subtype_val.continuousAt.eventually (eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := φ ∘ γ) (hder.deriv.symm ▸ hd) ((hz _ (hVU hVt)).2 he'))
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht.2⟩
  have hcont : Tendsto (fun s : I => (γ s : S)) (𝓝 t) (𝓝 (γ t)) :=
    (show Continuous fun s : I => (γ s : S) by fun_prop).tendsto t
  refine ⟨ht, ⟨e, he⟩, exists_sides (φ := Function.extend Subtype.val φ 0) he
    ((hop.isOpenMap V hV).mem_nhds ⟨_, hVt, rfl⟩) ?_ ?_ (hcont.mono_left nhdsWithin_le_nhds)
    (hcont.mono_left nhdsWithin_le_nhds) ?_ ?_⟩
  · rintro _ ⟨z, hzV, rfl⟩
    refine (hop.continuousAt_iff.1 ?_).continuousWithinAt
    rw [show Function.extend Subtype.val φ 0 ∘ Subtype.val = φ from funext hext]
    exact (hφ.mono hVU).continuousAt (hV.mem_nhds hzV)
  · rintro _ ⟨z, hzV, rfl⟩
    rw [hext, hz z (hVU hzV), coe_mem_openEdge_iff]
  · refine eventually_map.2 ?_
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h1 h2
    rw [sign_neg (sub_neg.2 h2), sign_eq_neg_one_iff] at h1
    exact (hext _).trans_lt h1
  · refine eventually_map.2 ?_
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s h1 h2
    rw [sign_pos (sub_pos.2 h2), sign_eq_one_iff] at h1
    exact h1.trans_eq (hext _).symm

end Published2.IdealTriangulation.TransverseSanity
