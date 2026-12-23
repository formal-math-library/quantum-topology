import Canon.Lemmas.Manifold.IccInterior
import Canon.Lemmas.Topology.RestrictEmbedding
import Canon.Manifold.Models.ClosedBallBoundaryArc
import Canon.MarkedSurface.TaggedArc.Arc
import Canon.Published2.MarkedSurface.IdealArc
import Canon.Skein.GeneralizedMarkedSurfaceIdealArc
import Canon.Skein.GeneralizedMarkedSurfacePLink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ExtendFrom

/-!
# Tests for ideal arcs

* Ideal arcs are simple; in a Hausdorff space injectivity between the ends is enough; the reversed
  arc is one; a constant path is none.  On a compact surface with finitely many marked points they
  are the proper embeddings of the open interval in the punctured surface.
* Isotopy is an equivalence relation on ideal arcs.  It keeps the ends in place when there are
  finitely many marked points, and then isotopic arcs are homotopic relative to the marked points.
* In the plane the upper and the lower half circle from `-1` to `1` are isotopic when only their
  ends are marked, and not even homotopic when `0` is marked too.
* The arcs of Fomin, Shapiro and Thurston are the interior ideal arcs that cut out neither an
  unpunctured monogon nor an unpunctured digon; the ideal arcs and `P`-arcs of a surface with
  finitely many marked points are smooth ideal arcs.
* In the closed disc the diameter is an interior ideal arc and a half of the boundary circle is a
  boundary segment; with one marked point the whole circle is one.
-/

namespace Published2.MarkedSurface.IdealArcSanity

open Set Topology Filter
open scoped Manifold ContDiff

section Topological

variable {S : Type*} [TopologicalSpace S] {M : Set S} {γ δ : C(unitInterval, S)}

/-- A point of the unit interval that is neither `0` nor `1` lies strictly between them. -/
theorem eq_or_eq_or_mem_Ioo (t : unitInterval) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : unitInterval) 1 := by
  rcases eq_or_ne t 0 with h | h
  · exact Or.inl h
  rcases eq_or_ne t 1 with h' | h'
  · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr ⟨unitInterval.pos_iff_ne_zero.2 h, unitInterval.lt_one_iff_ne_one.2 h'⟩)

/-- An ideal arc does not meet itself, except that its two ends may be the same marked point. -/
theorem simple (h : IsIdealArc M γ) {s t : unitInterval} (hst : γ s = γ t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rcases eq_or_eq_or_mem_Ioo s with rfl | rfl | hs <;>
    rcases eq_or_eq_or_mem_Ioo t with rfl | rfl | ht
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd (hst ▸ h.zero_mem) (h.notMem t ht)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl rfl
  · exact absurd (hst ▸ h.one_mem) (h.notMem t ht)
  · exact absurd (hst ▸ h.zero_mem) (h.notMem s hs)
  · exact absurd (hst ▸ h.one_mem) (h.notMem s hs)
  · exact Or.inl (congrArg Subtype.val
      (h.isEmbedding.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) hst))

/-- In a Hausdorff space a path is an ideal arc as soon as its ends are marked and it is injective
and free of marked points between them. -/
theorem isIdealArc_iff_injOn [T2Space S] :
    IsIdealArc M γ ↔ γ 0 ∈ M ∧ γ 1 ∈ M ∧ (∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∉ M) ∧
      InjOn γ (Ioo 0 1) := by
  refine ⟨fun h => ⟨h.zero_mem, h.one_mem, h.notMem, fun s hs t ht hst =>
    congrArg Subtype.val (h.isEmbedding.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) hst)⟩,
    fun ⟨h0, h1, hM, hinj⟩ => ⟨h0, h1, hM,
      isEmbedding_restrict_of_injOn γ.continuous hinj fun x hx u hu hxu => hM u hu ?_⟩⟩
  rcases eq_or_eq_or_mem_Ioo x with rfl | rfl | hx'
  exacts [hxu ▸ h0, hxu ▸ h1, absurd hx' hx]

/-- An ideal arc run backwards is an ideal arc. -/
theorem symm (h : IsIdealArc M γ) :
    IsIdealArc M (γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by
  have key : ∀ t ∈ Ioo (0 : unitInterval) 1, unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
    intro t ht
    rcases eq_or_eq_or_mem_Ioo (unitInterval.symm t) with h' | h' | h'
    · rw [unitInterval.symm_eq_zero] at h'
      exact absurd ht.2 (h' ▸ lt_irrefl _)
    · rw [unitInterval.symm_eq_one] at h'
      exact absurd ht.1 (h' ▸ lt_irrefl _)
    · exact h'
  refine ⟨by simpa using h.one_mem, by simpa using h.zero_mem,
    fun t ht => h.notMem _ (key t ht), ?_⟩
  exact h.isEmbedding.comp ((unitInterval.symmHomeomorph.isEmbedding.comp
    IsEmbedding.subtypeVal).codRestrict (Ioo (0 : unitInterval) 1) fun t => key t.1 t.2)

/-- A constant path is not an ideal arc, whatever the marked points are. -/
theorem not_isIdealArc_const (x : S) : ¬ IsIdealArc M (ContinuousMap.const unitInterval x) :=
  fun h => h.notMem ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨by rw [← Subtype.coe_lt_coe]; norm_num, by rw [← Subtype.coe_lt_coe]; norm_num⟩ h.zero_mem

/-- **Example.** The closed interval with its two ends marked is an ideal arc of itself. -/
theorem isIdealArc_id : IsIdealArc {0, 1} (ContinuousMap.id unitInterval) :=
  ⟨Or.inl rfl, Or.inr rfl, fun _ ht h => h.elim ht.1.ne' ht.2.ne, IsEmbedding.subtypeVal⟩

/-- **Non-example.** The closed interval is not an ideal arc when its start is not marked. -/
theorem not_isIdealArc_id_singleton_one :
    ¬ IsIdealArc {(1 : unitInterval)} (ContinuousMap.id unitInterval) := fun h =>
  zero_ne_one h.zero_mem

/-- **Non-example.** The closed interval is not an ideal arc when its end is not marked. -/
theorem not_isIdealArc_id_singleton_zero :
    ¬ IsIdealArc {(0 : unitInterval)} (ContinuousMap.id unitInterval) := fun h =>
  one_ne_zero h.one_mem

/-- A map into a compact Hausdorff space which along a filter of connected sets runs into every
neighbourhood of a finite set converges to a point of that set. -/
theorem exists_tendsto_of_finite [CompactSpace S] [T2Space S] (hM : M.Finite) {X : Type*}
    {l : Filter X} [l.NeBot] {c : X → S}
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected (c '' t))
    (hc : ∀ U, IsOpen U → M ⊆ U → ∀ᶠ x in l, c x ∈ U) : ∃ p ∈ M, Tendsto c l (𝓝 p) := by
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map c l)
  have hfreq : ∀ U, IsOpen U → p ∈ U → ∃ᶠ x in l, c x ∈ U := fun U hU hpU =>
    frequently_map.1 (hp.frequently (hU.mem_nhds hpU))
  obtain ⟨U, V, hU, hV, hpU, hMV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := p)) (hM.subset sdiff_subset : (M \ {p}).Finite).isCompact
    (disjoint_singleton_left.2 fun h => h.2 rfl)
  have hpU' : p ∈ U := hpU rfl
  have hMUV : ∀ W, IsOpen W → p ∈ W → ∀ᶠ x in l, c x ∈ W ∩ U ∪ V := fun W hW hpW =>
    hc _ ((hW.inter hU).union hV) fun x hx => by
      rcases eq_or_ne x p with rfl | hxp
      exacts [Or.inl ⟨hpW, hpU'⟩, Or.inr (hMV ⟨hx, hxp⟩)]
  have hpM : p ∈ M := by
    by_contra hpM
    obtain ⟨x, hxU, hxV⟩ := ((hfreq U hU hpU').and_eventually
      (hc V hV fun y hy => hMV ⟨hy, fun h => hpM (h ▸ hy)⟩)).exists
    exact disjoint_left.1 hUV hxU hxV
  obtain ⟨t, htl, hts, htc⟩ := hl _ (hMUV univ isOpen_univ trivial)
  have hsub : c '' t ⊆ U := by
    refine htc.subset_left_of_subset_union hU hV hUV ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hts hx).imp (fun h => h.2) id
    · obtain ⟨x, hxU, hxt⟩ := ((hfreq U hU hpU').and_eventually htl).exists
      exact ⟨c x, ⟨x, hxt, rfl⟩, hxU⟩
  refine ⟨p, hpM, tendsto_nhds.2 fun W hW hpW => ?_⟩
  filter_upwards [hMUV W hW hpW, htl] with x hx hxt
  exact hx.elim (fun h => h.1) fun h => absurd h (disjoint_left.1 hUV (hsub ⟨x, hxt, rfl⟩))

/-- **Proper embeddings.**  On a compact surface with finitely many marked points, ideal arcs are
the proper embeddings of the open interval in the surface without its marked points. -/
theorem exists_isIdealArc_iff [CompactSpace S] [T2Space S] (hM : M.Finite)
    (c : Ioo (0 : unitInterval) 1 → (Mᶜ : Set S)) :
    (∃ γ, IsIdealArc M γ ∧ ∀ t : Ioo (0 : unitInterval) 1, γ t = c t) ↔ IsClosedEmbedding c := by
  constructor
  · rintro ⟨γ, hγ, hc⟩
    have hval : (fun t : Ioo (0 : unitInterval) 1 => γ t) = Subtype.val ∘ c := funext hc
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 (hval ▸ hγ.isEmbedding), ?_⟩
    · have h : range c = Subtype.val ⁻¹' range γ := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨t, hc t⟩
        · rintro ⟨t, ht⟩
          rcases eq_or_eq_or_mem_Ioo t with rfl | rfl | h
          · exact absurd (ht ▸ hγ.zero_mem) x.2
          · exact absurd (ht ▸ hγ.one_mem) x.2
          · exact ⟨⟨t, h⟩, Subtype.ext ((hc ⟨t, h⟩).symm.trans ht)⟩
      rw [h]
      exact (isCompact_range γ.continuous).isClosed.preimage continuous_subtype_val
  · intro hc
    classical
    have h01 : (0 : unitInterval) < 1 := zero_lt_one
    obtain ⟨m, hm⟩ := exists_between h01
    let f : unitInterval → S := fun t =>
      if h : t ∈ Ioo (0 : unitInterval) 1 then c ⟨t, h⟩ else c ⟨m, hm⟩
    have hf : ∀ t : Ioo (0 : unitInterval) 1, f t = c t := fun t => dif_pos t.2
    have hfc : ContinuousOn f (Ioo 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp hc.continuous).congr fun t => (hf t).symm
    have hout : ∀ e ∉ Ioo (0 : unitInterval) 1, ∀ l ≤ 𝓝 e, Ioo (0 : unitInterval) 1 ∈ l →
        ∀ U, IsOpen U → M ⊆ U → ∀ᶠ t in l, f t ∈ U := by
      intro e he l hle hl U hU hMU
      have hK : IsCompact (Subtype.val ⁻¹' Uᶜ : Set (Mᶜ : Set S)) := by
        rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
          inter_eq_right.2 (compl_subset_compl.2 hMU)]
        exact hU.isClosed_compl.isCompact
      have hC := (hc.isCompact_preimage hK).image continuous_subtype_val
      have heC : e ∈ (Subtype.val '' (c ⁻¹' (Subtype.val ⁻¹' Uᶜ)))ᶜ := by
        rintro ⟨t, -, rfl⟩
        exact he t.2
      filter_upwards [hle (hC.isClosed.isOpen_compl.mem_nhds heC), hl] with t ht ht'
      by_contra htU
      exact ht ⟨⟨t, ht'⟩, fun h => htU ((hf ⟨t, ht'⟩).symm ▸ h), rfl⟩
    have hl0 : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h01⟩
    have hl1 : (𝓝[<] (1 : unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h01⟩
    obtain ⟨p, hp, hfp⟩ := exists_tendsto_of_finite (l := 𝓝[>] (0 : unitInterval)) hM
      (fun s hs => by
        obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h01).1 hs
        exact ⟨Ioo 0 u, Ioo_mem_nhdsGT hu, hus, isPreconnected_Ioo.image f
          (hfc.mono (Ioo_subset_Ioo_right unitInterval.le_one'))⟩)
      (hout 0 (fun h => lt_irrefl _ h.1) _ nhdsWithin_le_nhds (Ioo_mem_nhdsGT h01))
    obtain ⟨q, hq, hfq⟩ := exists_tendsto_of_finite (l := 𝓝[<] (1 : unitInterval)) hM
      (fun s hs => by
        obtain ⟨u, hu, hus⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h01).1 hs
        exact ⟨Ioo u 1, Ioo_mem_nhdsLT hu, hus, isPreconnected_Ioo.image f
          (hfc.mono (Ioo_subset_Ioo_left unitInterval.nonneg'))⟩)
      (hout 1 (fun h => lt_irrefl _ h.2) _ nhdsWithin_le_nhds (Ioo_mem_nhdsLT h01))
    have hcont : Continuous (extendFrom (Ioo (0 : unitInterval) 1) f) := by
      have h := continuousOn_Icc_extendFrom_Ioo hfc hfp hfq
      rwa [show Icc (0 : unitInterval) 1 = univ from
        eq_univ_of_forall fun t => ⟨unitInterval.nonneg', unitInterval.le_one'⟩,
        continuousOn_univ] at h
    have hext : ∀ t : Ioo (0 : unitInterval) 1, extendFrom (Ioo (0 : unitInterval) 1) f t = c t :=
      fun t => (extendFrom_extends hfc t t.2).trans (hf t)
    refine ⟨⟨_, hcont⟩, ⟨?_, ?_, fun t ht => ?_, ?_⟩, hext⟩
    · exact (eq_lim_at_left_extendFrom_Ioo h01 hfp).symm.subst (motive := (· ∈ M)) hp
    · exact (eq_lim_at_right_extendFrom_Ioo h01 hfq).symm.subst (motive := (· ∈ M)) hq
    · exact fun h => (c ⟨t, ht⟩).2 ((hext ⟨t, ht⟩) ▸ h)
    · exact (funext hext).symm.subst (motive := IsEmbedding)
        (IsEmbedding.subtypeVal.comp hc.isEmbedding)

/-- Isotopic arcs are ideal arcs. -/
theorem isIdealArc_of_arcIsotopic (h : ArcIsotopic M γ δ) : IsIdealArc M γ ∧ IsIdealArc M δ := by
  obtain ⟨F⟩ := h
  have h0 := F.prop 0
  have h1 := F.prop 1
  rw [F.toHomotopy.curry_zero] at h0
  rw [F.toHomotopy.curry_one] at h1
  exact ⟨h0, h1⟩

/-- An ideal arc is isotopic to itself. -/
theorem arcIsotopic_refl (h : IsIdealArc M γ) : ArcIsotopic M γ γ :=
  ContinuousMap.HomotopicWith.refl γ h

/-- Isotopy of ideal arcs is symmetric. -/
theorem arcIsotopic_symm (h : ArcIsotopic M γ δ) : ArcIsotopic M δ γ :=
  ContinuousMap.HomotopicWith.symm h

/-- Isotopy of ideal arcs is transitive. -/
theorem arcIsotopic_trans {ε : C(unitInterval, S)} (h : ArcIsotopic M γ δ)
    (h' : ArcIsotopic M δ ε) : ArcIsotopic M γ ε :=
  ContinuousMap.HomotopicWith.trans h h'

/-- When there are finitely many marked points, the ends of an ideal arc stay in place during an
isotopy. -/
theorem apply_eq_of_homotopyWith [T1Space S] (hM : M.Finite)
    (F : γ.HomotopyWith δ (IsIdealArc M)) (s : unitInterval) :
    F (s, 0) = γ 0 ∧ F (s, 1) = γ 1 := by
  have := hM.to_subtype
  have key : ∀ e : unitInterval, (∀ s, F (s, e) ∈ M) → ∀ s, F (s, e) = γ e := by
    intro e he s
    have h : (⟨F (s, e), he s⟩ : M) = ⟨F (0, e), he 0⟩ :=
      PreconnectedSpace.constant (f := fun s => (⟨F (s, e), he s⟩ : M)) inferInstance
        ((F.continuous.comp (by fun_prop)).subtype_mk he)
    exact (congrArg Subtype.val h).trans (F.apply_zero e)
  exact ⟨key 0 (fun s => (F.prop s).zero_mem) s, key 1 (fun s => (F.prop s).one_mem) s⟩

/-- When there are finitely many marked points, isotopic ideal arcs have the same ends. -/
theorem ends_eq_of_arcIsotopic [T1Space S] (hM : M.Finite) (h : ArcIsotopic M γ δ) :
    δ 0 = γ 0 ∧ δ 1 = γ 1 := by
  obtain ⟨F⟩ := h
  have h1 := apply_eq_of_homotopyWith hM F 1
  rwa [F.apply_one, F.apply_one] at h1

/-- When there are finitely many marked points, isotopic ideal arcs are homotopic relative to the
marked points. -/
theorem arcHomotopic_of_arcIsotopic [T1Space S] (hM : M.Finite) (h : ArcIsotopic M γ δ) :
    ArcHomotopic M γ δ := by
  obtain ⟨F⟩ := h
  exact ⟨⟨F.toHomotopy, fun s => ⟨(apply_eq_of_homotopyWith hM F s).1,
    (apply_eq_of_homotopyWith hM F s).2, (F.prop s).notMem⟩⟩⟩

/-- Without marked points, the homotopies are those with fixed ends. -/
theorem arcHomotopic_empty_iff : ArcHomotopic ∅ γ δ ↔ γ.HomotopicRel δ {0, 1} := by
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨F.toHomotopy, fun s x hx => ?_⟩⟩
    rcases hx with rfl | rfl
    exacts [(F.prop s).1, (F.prop s).2.1]
  · rintro ⟨F⟩
    exact ⟨⟨F.toHomotopy, fun s => ⟨F.eq_fst s (Or.inl rfl), F.eq_fst s (Or.inr rfl),
      fun _ _ => id⟩⟩⟩

/-- A path is homotopic to itself relative to the marked points exactly when it meets none of them
between its ends. -/
theorem arcHomotopic_self_iff :
    ArcHomotopic M γ γ ↔ ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∉ M := by
  constructor
  · rintro ⟨F⟩ t ht
    have h := (F.prop 0).2.2 t ht
    rwa [F.toHomotopy.curry_zero] at h
  · exact fun h => ContinuousMap.HomotopicWith.refl γ ⟨rfl, rfl, h⟩

end Topological

section Plane

/-- The half of the ellipse with the half axes `1` and `|a|` that runs from `-1` to `1`, above the
real line for positive `a` and below it for negative `a`; for `a = 0` it is the segment. -/
noncomputable def halfEllipse (a : ℝ) : C(unitInterval, ℂ) where
  toFun t := (-Real.cos (Real.pi * t) : ℝ) + (a * Real.sin (Real.pi * t) : ℝ) * Complex.I

/-- The real part of a point of the half ellipse. -/
theorem re_halfEllipse (a : ℝ) (t : unitInterval) :
    (halfEllipse a t).re = -Real.cos (Real.pi * t) := by
  simp [halfEllipse, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_cos,
    -Complex.ofReal_sin]

/-- The imaginary part of a point of the half ellipse. -/
theorem im_halfEllipse (a : ℝ) (t : unitInterval) :
    (halfEllipse a t).im = a * Real.sin (Real.pi * t) := by
  simp [halfEllipse, -Complex.ofReal_neg, -Complex.ofReal_mul, -Complex.ofReal_cos,
    -Complex.ofReal_sin]

/-- The half ellipse starts at `-1`. -/
theorem halfEllipse_zero (a : ℝ) : halfEllipse a 0 = -1 := by
  refine Complex.ext ?_ ?_
  · rw [re_halfEllipse]; simp
  · rw [im_halfEllipse]; simp

/-- The half ellipse ends at `1`. -/
theorem halfEllipse_one (a : ℝ) : halfEllipse a 1 = 1 := by
  refine Complex.ext ?_ ?_
  · rw [re_halfEllipse]; simp
  · rw [im_halfEllipse]; simp

/-- The half ellipse is injective. -/
theorem injective_halfEllipse (a : ℝ) : Function.Injective (halfEllipse a) := by
  intro s t hst
  have h := congrArg Complex.re hst
  rw [re_halfEllipse, re_halfEllipse, neg_inj] at h
  have hpi := Real.pi_pos
  have h' := Real.injOn_cos ⟨mul_nonneg hpi.le s.2.1, mul_le_of_le_one_right hpi.le s.2.2⟩
    ⟨mul_nonneg hpi.le t.2.1, mul_le_of_le_one_right hpi.le t.2.2⟩ h
  exact Subtype.ext (mul_left_cancel₀ hpi.ne' h')

/-- **Example.** The half ellipses are ideal arcs of the plane with the marked points `-1` and
`1`. -/
theorem isIdealArc_halfEllipse (a : ℝ) : IsIdealArc {-1, 1} (halfEllipse a) := by
  refine isIdealArc_iff_injOn.2 ⟨Or.inl (halfEllipse_zero a), Or.inr (halfEllipse_one a),
    fun t ht h => ?_, (injective_halfEllipse a).injOn⟩
  rcases h with h | h
  · rw [← halfEllipse_zero a] at h
    exact ht.1.ne' (injective_halfEllipse a h)
  · rw [mem_singleton_iff, ← halfEllipse_one a] at h
    exact ht.2.ne (injective_halfEllipse a h)

/-- **Example.** The half ellipses other than the segment are ideal arcs of the plane with the
marked points `-1`, `0` and `1`. -/
theorem isIdealArc_halfEllipse_of_ne {a : ℝ} (ha : a ≠ 0) :
    IsIdealArc {-1, 0, 1} (halfEllipse a) := by
  have h := isIdealArc_halfEllipse a
  refine ⟨?_, ?_, fun t ht hm => ?_, h.isEmbedding⟩
  · exact Or.inl (halfEllipse_zero a)
  · exact Or.inr (Or.inr (halfEllipse_one a))
  · rcases hm with hm | hm | hm
    · exact h.notMem t ht (Or.inl hm)
    · have h1 := congrArg Complex.im hm
      rw [im_halfEllipse] at h1
      refine mul_ne_zero ha (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) ?_).ne' h1
      exact mul_lt_of_lt_one_right Real.pi_pos ht.2
    · exact h.notMem t ht (Or.inr hm)

/-- **Non-example.** The segment from `-1` to `1` is not an ideal arc when `0` is marked too. -/
theorem not_isIdealArc_segment : ¬ IsIdealArc {-1, 0, 1} (halfEllipse 0) := by
  intro h
  refine h.notMem ⟨1 / 2, by norm_num, by norm_num⟩ ⟨?_, ?_⟩ (Or.inr (Or.inl ?_))
  · rw [← Subtype.coe_lt_coe]; norm_num
  · rw [← Subtype.coe_lt_coe]; norm_num
  · refine Complex.ext ?_ ?_
    · rw [re_halfEllipse]
      simp [show Real.pi * 2⁻¹ = Real.pi / 2 by ring]
    · rw [im_halfEllipse]; simp

/-- **Example.** In the plane with the marked points `-1` and `1` the half ellipses are all
isotopic: the half circle above the real line can be moved to the one below. -/
theorem arcIsotopic_halfEllipse (a b : ℝ) :
    ArcIsotopic {-1, 1} (halfEllipse a) (halfEllipse b) := by
  refine ⟨⟨⟨⟨fun p => halfEllipse (a + p.1 * (b - a)) p.2, ?_⟩, fun t => ?_, fun t => ?_⟩,
    fun s => by exact isIdealArc_halfEllipse (a + s * (b - a))⟩⟩
  · simp only [halfEllipse, ContinuousMap.coe_mk]
    fun_prop
  · simp
  · simp

/-- The half circle above the real line in polar form. -/
theorem halfEllipse_one_eq (t : unitInterval) :
    halfEllipse 1 t = -Circle.exp (-(Real.pi * t)) := by
  refine Complex.ext ?_ ?_
  · rw [re_halfEllipse, Circle.coe_exp, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [im_halfEllipse, Circle.coe_exp, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      neg_neg, one_mul]

/-- The half circle below the real line in polar form. -/
theorem halfEllipse_neg_one_eq (t : unitInterval) :
    halfEllipse (-1) t = -Circle.exp (Real.pi * t) := by
  refine Complex.ext ?_ ?_
  · rw [re_halfEllipse, Circle.coe_exp, Complex.neg_re, Complex.exp_ofReal_mul_I_re]
  · rw [im_halfEllipse, Circle.coe_exp, Complex.neg_im, Complex.exp_ofReal_mul_I_im, neg_one_mul]

/-- **Non-example.** When `0` is marked too, the half circle above the real line and the one below
it are not homotopic relative to the marked points. -/
theorem not_arcHomotopic_halfEllipse :
    ¬ ArcHomotopic {-1, 0, 1} (halfEllipse 1) (halfEllipse (-1)) := by
  rintro ⟨F⟩
  have hF : ∀ p, F p ≠ 0 := by
    rintro ⟨s, t⟩ h
    rcases eq_or_eq_or_mem_Ioo t with rfl | rfl | ht
    · have h1 := (F.prop s).1.symm.trans h
      rw [halfEllipse_zero] at h1
      norm_num at h1
    · have h1 := (F.prop s).2.1.symm.trans h
      rw [halfEllipse_one] at h1
      norm_num at h1
    · exact (F.prop s).2.2 t ht (Or.inr (Or.inl h))
  let ρ : unitInterval × unitInterval → Circle := fun p =>
    ⟨-(F p / ‖F p‖), mem_sphere_zero_iff_norm.2 (by
      rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF p))])⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk (Continuous.neg (F.continuous.div (by fun_prop) fun p => ?_)) _
    exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hF p))
  have hval : ∀ p (z : Circle), F p = -z → ρ p = z := fun p z h => Circle.ext (by
    change -(F p / ‖F p‖) = (z : ℂ)
    rw [h, norm_neg, Circle.norm_coe, Complex.ofReal_one, div_one, neg_neg])
  have h0 : ∀ t, ρ (0, t) = Circle.exp (-(Real.pi * t)) := fun t =>
    hval _ _ ((F.apply_zero t).trans (halfEllipse_one_eq t))
  have h1 : ∀ t, ρ (1, t) = Circle.exp (Real.pi * t) := fun t =>
    hval _ _ ((F.apply_one t).trans (halfEllipse_neg_one_eq t))
  let P : C(unitInterval, Circle) := ⟨fun t => ρ (0, t), by fun_prop⟩
  let Q : C(unitInterval, Circle) := ⟨fun t => ρ (1, t), by fun_prop⟩
  have hPQ : P.HomotopicRel Q {0, 1} := by
    refine ⟨⟨⟨⟨ρ, hρ⟩, fun t => rfl, fun t => rfl⟩, fun s x hx => ?_⟩⟩
    have : F (s, x) = F (0, x) := by
      rcases hx with rfl | rfl
      · exact (F.prop s).1.trans (F.prop 0).1.symm
      · exact (F.prop s).2.1.trans (F.prop 0).2.1.symm
    exact Circle.ext (by
      change -(F (s, x) / ‖F (s, x)‖) = -(F (0, x) / ‖F (0, x)‖)
      rw [this])
  have cov := Circle.isCoveringMap_exp
  have hP0 : P 0 = Circle.exp 0 := by
    change ρ (0, 0) = _
    rw [h0]; simp
  have hQ0 : Q 0 = Circle.exp 0 := by
    change ρ (1, 0) = _
    rw [h1]; simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hPQ 0 hP0 hQ0
  have hP : (⟨fun t => -(Real.pi * t), by fun_prop⟩ : C(unitInterval, ℝ)) =
      cov.liftPath P 0 hP0 := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (h0 t).symm, by simp⟩
  have hQ : (⟨fun t => Real.pi * t, by fun_prop⟩ : C(unitInterval, ℝ)) = cov.liftPath Q 0 hQ0 := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (h1 t).symm, by simp⟩
  rw [← hP, ← hQ] at key
  have h2 : -(Real.pi * 1) = Real.pi * 1 := key
  linarith [Real.pi_pos]

/-- **Non-example.** When `0` is marked too, the half circle above the real line is not isotopic to
the one below it. -/
theorem not_arcIsotopic_halfEllipse :
    ¬ ArcIsotopic {-1, 0, 1} (halfEllipse 1) (halfEllipse (-1)) := fun h =>
  not_arcHomotopic_halfEllipse (arcHomotopic_of_arcIsotopic (toFinite _) h)

end Plane

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Set S}
  {γ : C(unitInterval, S)}

/-- An ideal arc is a boundary segment as soon as it lies on the boundary between its ends. -/
theorem isBoundarySegment_iff [IsManifold I ∞ S] :
    IsBoundarySegment I M γ ↔
      IsIdealArc M γ ∧ ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∈ I.boundary S := by
  refine and_congr_right fun _ => ⟨fun h t _ => h t, fun h t => ?_⟩
  have hcl : IsClosed (γ ⁻¹' I.boundary S) :=
    (I.isClosed_boundary (n := ∞) (by simp)).preimage γ.continuous
  have := closure_minimal h hcl
  rw [closure_Ioo (zero_ne_one' unitInterval)] at this
  exact this ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- An interior ideal arc is not a boundary segment. -/
theorem not_isBoundarySegment (h : IsInteriorArc I M γ) : ¬ IsBoundarySegment I M γ := by
  intro h'
  obtain ⟨t, ht⟩ := exists_between (zero_lt_one' unitInterval)
  exact disjoint_left.1 I.disjoint_interior_boundary (h.2 t ht) (h'.2 t)

/-- On a surface without boundary every ideal arc is an interior one. -/
theorem isInteriorArc_iff [BoundarylessManifold I S] : IsInteriorArc I M γ ↔ IsIdealArc M γ :=
  and_iff_left fun _ _ => I.interior_eq_univ (M := S) ▸ trivial

/-- **The arcs of Fomin, Shapiro and Thurston** are the interior ideal arcs that cut out neither
an unpunctured monogon nor an unpunctured digon. -/
theorem isSimpleArcCurve_iff [T2Space S] {P : Finset S} {C : Set S} :
    _root_.MarkedSurface.IsSimpleArcCurve I P C ↔
      (∃ γ, IsInteriorArc I (P : Set S) γ ∧ range γ = C) ∧
        ¬ _root_.MarkedSurface.CutsOutUnpuncturedPolygon I P C := by
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl, h0, h1, hinj, hM⟩
    have hM' : ∀ t ∈ Ioo (0 : unitInterval) 1, γ t ∉ P ∧ γ t ∉ I.boundary S := fun t ht =>
      hM t ht.1.ne' ht.2.ne
    refine ⟨⟨γ, hγ⟩, ⟨isIdealArc_iff_injOn.2 ⟨h0, h1, fun t ht => (hM' t ht).1,
      fun s hs t ht hst => ?_⟩, fun t ht => ?_⟩, rfl⟩
    · rcases hinj s t hst with h | ⟨h, -⟩ | ⟨h, -⟩
      exacts [h, absurd h hs.1.ne', absurd h hs.2.ne]
    · rw [← I.compl_boundary]
      exact (hM' t ht).2
  · rintro ⟨γ, ⟨h, hint⟩, rfl⟩
    refine ⟨γ, γ.continuous, rfl, h.zero_mem, h.one_mem, fun s t => simple h, fun t h0 h1 => ?_⟩
    have ht : t ∈ Ioo (0 : unitInterval) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    exact ⟨h.notMem t ht, disjoint_left.1 I.disjoint_interior_boundary (hint t ht)⟩

end Manifold

section PointedSurface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {S : Skein.PointedSurface F}

/-- The ideal arcs of a punctured surface are the images of smooth ideal arcs. -/
theorem exists_isSmoothIdealArc {A : Set F} (h : S.IsIdealArc A) :
    ∃ γ, IsSmoothIdealArc (𝓡∂ 2) (S.marked : Set F) γ ∧ A = γ '' Ioo 0 1 := by
  obtain ⟨-, -, a, ha, hbd, hint, hemb, rfl⟩ := h
  rw [Manifold.interior_Icc_eq_setOf] at hint hemb ⊢
  exact ⟨⟨a, ha.continuous⟩, ⟨⟨hbd _ ((Manifold.mem_boundary_Icc_iff _).2 (Or.inl rfl)),
    hbd _ ((Manifold.mem_boundary_Icc_iff _).2 (Or.inr rfl)), fun t ht => (hint t ht).1, hemb⟩,
    ha.contMDiffOn, fun t ht => (hint t ht).2⟩, rfl⟩

/-- The `P`-arcs of a surface with marked points are smooth ideal arcs. -/
theorem isSmoothIdealArc_of_isPLink {γ : C(unitInterval, F)} (h : S.IsPLink (𝓡∂ 1) γ) :
    IsSmoothIdealArc (𝓡∂ 2) (S.marked : Set F) γ := by
  obtain ⟨-, hγ, himm, hemb, hint, hbd⟩ := h
  rw [Manifold.interior_Icc_eq_setOf] at hint hemb
  exact ⟨⟨hbd _ ((Manifold.mem_boundary_Icc_iff _).2 (Or.inl rfl)),
    hbd _ ((Manifold.mem_boundary_Icc_iff _).2 (Or.inr rfl)), hint, hemb⟩,
    hγ.contMDiffOn, fun t _ => himm t⟩

end PointedSurface

/-- **Example.** The closed interval, with its two ends marked, is an interior ideal arc of itself. -/
theorem isInteriorArc_id : IsInteriorArc (𝓡∂ 1) {0, 1} (ContinuousMap.id unitInterval) :=
  ⟨isIdealArc_id, fun _ ht => Icc_isInteriorPoint_interior ⟨ht.1, ht.2⟩⟩

section Disc

open Manifold.ClosedBall

/-- **Example.** The diameter of the closed disc with its two ends marked is an interior ideal
arc. -/
theorem isInteriorArc_diameter :
    IsInteriorArc (𝓡∂ 2) {west, east} ⟨diameter, contMDiff_diameter.continuous⟩ := by
  have hlt : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖(diameter t).val‖ < 1 := fun t ht =>
    norm_val_diameter_lt t ht.1 ht.2
  refine ⟨isIdealArc_iff_injOn.2 ⟨Or.inl diameter_bot, Or.inr diameter_top, fun t ht h => ?_,
    fun s _ t _ hst => ?_⟩, fun t ht => (isInteriorPoint_iff _).2 (hlt t ht)⟩
  · rcases h with h | h
    · exact (hlt t ht).ne ((congrArg (fun p => ‖val p‖) h).trans norm_val_west)
    · exact (hlt t ht).ne ((congrArg (fun p => ‖val p‖) h).trans norm_val_east)
  · have h : diameterPath s 0 = diameterPath t 0 := congrArg (fun p => val p 0) hst
    simp only [diameterPath, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
      mul_one] at h
    exact Subtype.ext (by linarith)

/-- **Example.** The diameter of the closed disc with its two ends marked is a smooth ideal arc. -/
theorem isSmoothIdealArc_diameter :
    IsSmoothIdealArc (𝓡∂ 2) {west, east} ⟨diameter, contMDiff_diameter.continuous⟩ :=
  ⟨isInteriorArc_diameter.1, contMDiff_diameter.contMDiffOn,
    fun t _ => injective_mfderiv_diameter t⟩

/-- **Non-example.** The path `t ↦ (2 t - 1)³` in the real line is an ideal arc and a smooth map, but
it stops at its middle point, so it is not a smooth ideal arc. -/
theorem not_isSmoothIdealArc_cube : ¬ IsSmoothIdealArc 𝓘(ℝ, ℝ) {-1, 1}
    ⟨fun t : unitInterval => (2 * (t : ℝ) - 1) ^ 3, by fun_prop⟩ := fun h => by
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨by rw [← Subtype.coe_lt_coe]; norm_num [t], by rw [← Subtype.coe_lt_coe]; norm_num [t]⟩
  have hd : HasDerivAt (fun x : ℝ => (2 * x - 1) ^ 3) 0 (t : ℝ) := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 (t : ℝ) := by
      simpa using ((hasDerivAt_id (t : ℝ)).const_mul 2).sub_const 1
    exact (h1.pow 3).congr_deriv (by norm_num [t])
  have hm := hd.hasFDerivAt.hasMFDerivAt.comp t
    ((contMDiff_subtypeVal_Icc (n := 1) t).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hi : Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    ((fun x : ℝ => (2 * x - 1) ^ 3) ∘ Subtype.val) t) := h.2.2 t ht
  rw [hm.mfderiv] at hi
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  refine hv (hi (a₁ := v) (a₂ := 0) ?_)
  rw [map_zero]
  exact smul_zero (M := ℝ) (A := ℝ) _

/-- **Example.** The upper half of the boundary circle is a boundary segment of the closed disc
with the marked points `west` and `east`. -/
theorem isBoundarySegment_upperArc :
    IsBoundarySegment (𝓡∂ 2) {west, east} ⟨upperArc, contMDiff_upperArc.continuous⟩ := by
  refine ⟨isIdealArc_iff_injOn.2 ⟨Or.inr upperArc_bot, Or.inl upperArc_top,
    fun t ht => upperArc_notMem_pair t ht.1 ht.2, fun s _ t _ hst => ?_⟩,
    fun t => (isBoundaryPoint_iff _).2 (norm_upperPath t)⟩
  have h : upperPath s 0 = upperPath t 0 := congrArg (fun p => val p 0) hst
  rw [upperPath_apply_zero, upperPath_apply_zero] at h
  have hpi := Real.pi_pos
  exact Subtype.ext (mul_left_cancel₀ hpi.ne' (Real.injOn_cos
    ⟨mul_nonneg hpi.le s.2.1, mul_le_of_le_one_right hpi.le s.2.2⟩
    ⟨mul_nonneg hpi.le t.2.1, mul_le_of_le_one_right hpi.le t.2.2⟩ h))

/-- **Example.** When `east` is the only marked point of the closed disc, the whole boundary circle
is a boundary segment. -/
theorem isBoundarySegment_boundaryArc :
    IsBoundarySegment (𝓡∂ 2) {east} ⟨boundaryArc, contMDiff_boundaryArc.continuous⟩ := by
  refine ⟨isIdealArc_iff_injOn.2 ⟨boundaryArc_bot, boundaryArc_top, fun t ht h => ?_, ?_⟩,
    fun t => (isBoundaryPoint_iff _).2 (norm_circlePath t)⟩
  · rcases (boundaryArc_eq_east_iff t).1 h with rfl | rfl
    exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  · exact injOn_boundaryArc

/-- **Non-example.** The upper half of the boundary circle is not an ideal arc when its middle point
`north` is marked too. -/
theorem not_isIdealArc_upperArc :
    ¬ IsIdealArc {west, north, east} ⟨upperArc, contMDiff_upperArc.continuous⟩ := fun h =>
  h.notMem ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨by rw [← Subtype.coe_lt_coe]; norm_num, by rw [← Subtype.coe_lt_coe]; norm_num⟩
    (Or.inr (Or.inl upperArc_half))

end Disc

end Published2.MarkedSurface.IdealArcSanity
