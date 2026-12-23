import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compact connected one-manifolds without boundary are circles

A space in which every point lies in an open arc, that is in the range of an open embedding of
the line, is built up from finitely many arcs when it is compact. Two arcs that meet either lie in
one arc or form an open and closed circle, so a compact connected such space is a circle. No
smoothness is assumed.
-/

noncomputable section

open Set Topology Filter Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Every point lies in the range of an open embedding of the line. -/
def HasArcs (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g

omit [T2Space X] in
/-- An injective continuous map from an open set of the line into a space with arcs is open. -/
theorem HasArcs.isOpen_image (hX : HasArcs X) {F : ℝ → X} {U : Set ℝ} (hU : IsOpen U)
    (hc : ContinuousOn F U) (hi : InjOn F U) : IsOpen (F '' U) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨g, hg, hgt⟩ := hX (F t)
  let e := hg.toOpenPartialHomeomorph g
  have he : e.target = range g := by simp [e]
  obtain ⟨ε, hε, hεU⟩ :=
    Metric.isOpen_iff.mp (hc.isOpen_inter_preimage hU hg.isOpen_range) t ⟨ht, hgt⟩
  rw [Real.ball_eq_Ioo] at hεU
  set h : ℝ → ℝ := e.symm ∘ F
  have hh : ContinuousOn h (Ioo (t - ε) (t + ε)) :=
    e.continuousOn_symm.comp (hc.mono fun s hs => (hεU hs).1) fun s hs => he ▸ (hεU hs).2
  have hgh : ∀ s ∈ Ioo (t - ε) (t + ε), g (h s) = F s := fun s hs =>
    e.right_inv (he ▸ (hεU hs).2 : F s ∈ e.target)
  have hhi : InjOn h (Ioo (t - ε) (t + ε)) := fun a ha b hb hab =>
    hi (hεU ha).1 (hεU hb).1 (by rw [← hgh a ha, ← hgh b hb, hab])
  have ha : t - ε / 2 ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hb : t + ε / 2 ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hm : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hab : t - ε / 2 ≤ t + ε / 2 := by linarith
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ Ioo (t - ε) (t + ε) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  rcases hh.strictMonoOn_of_injOn_Ioo (by linarith) hhi with hmono | hanti
  · refine ⟨g '' Ioo (h (t - ε / 2)) (h (t + ε / 2)), ?_, hg.isOpenMap _ isOpen_Ioo,
      ⟨h t, ⟨hmono ha hm (by linarith), hmono hm hb (by linarith)⟩, hgh t hm⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hab (hh.mono hsub) hy
    have hs' := hsub (Ioo_subset_Icc_self hs)
    exact ⟨s, (hεU hs').1, (hgh s hs').symm⟩
  · refine ⟨g '' Ioo (h (t + ε / 2)) (h (t - ε / 2)), ?_, hg.isOpenMap _ isOpen_Ioo,
      ⟨h t, ⟨hanti hm hb (by linarith), hanti ha hm (by linarith)⟩, hgh t hm⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo' hab (hh.mono hsub) hy
    have hs' := hsub (Ioo_subset_Icc_self hs)
    exact ⟨s, (hεU hs').1, (hgh s hs').symm⟩

omit [T2Space X] in
/-- An injective continuous map of the line into a space with arcs is an arc. -/
theorem HasArcs.isOpenEmbedding (hX : HasArcs X) {G : ℝ → X} (hc : Continuous G)
    (hi : Injective G) : IsOpenEmbedding G :=
  .of_continuous_injective_isOpenMap hc hi fun _ hU => hX.isOpen_image hU hc.continuousOn hi.injOn

/-- In a connected space with arcs, a closed path that is injective but for its ends makes the
space a circle. -/
theorem HasArcs.nonempty_homeomorph_circle_of_loop [ConnectedSpace X] (hX : HasArcs X)
    {T : ℝ} (hT : 0 < T) {p : ℝ → X} (hp : ContinuousOn p (Icc 0 T)) (hclose : p 0 = p T)
    (hi : InjOn p (Ico 0 T)) : Nonempty (X ≃ₜ Circle) := by
  have : Fact (0 < T) := ⟨hT⟩
  let P : AddCircle T → X := AddCircle.liftIco T 0 p
  have hPc : Continuous P :=
    AddCircle.liftIco_continuous (by simpa using hclose) (by simpa using hp)
  have hPi : Injective P := by
    intro a b hab
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Ico (0 : ℝ) (0 + T), (s : AddCircle T) = a :=
      ⟨_, (AddCircle.equivIco T 0 a).2, AddCircle.coe_equivIco⟩
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (0 + T), (t : AddCircle T) = b :=
      ⟨_, (AddCircle.equivIco T 0 b).2, AddCircle.coe_equivIco⟩
    rw [show P s = p s from AddCircle.liftIco_coe_apply hs,
      show P t = p t from AddCircle.liftIco_coe_apply ht] at hab
    rw [hi (by simpa using hs) (by simpa using ht) hab]
  have hF : Continuous fun s : ℝ => P (s : AddCircle T) :=
    hPc.comp (AddCircle.continuous_mk' T)
  have hopen : IsOpen (range P) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨(fun u : ℝ => P u) '' Ioo (s - T / 2) (s + T / 2), fun _ ⟨u, _, hu⟩ => ⟨u, hu⟩,
      hX.isOpen_image isOpen_Ioo hF.continuousOn (fun u hu v hv huv => ?_),
      ⟨s, ⟨by linarith, by linarith⟩, rfl⟩⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := s - T / 2)
      ⟨hu.1.le, by linarith [hu.2]⟩ ⟨hv.1.le, by linarith [hv.2]⟩).mp (hPi huv)
  have hsurj : Surjective P := range_eq_univ.mp
    (IsClopen.eq_univ ⟨(isCompact_range hPc).isClosed, hopen⟩ (range_nonempty P))
  let e : AddCircle T ≃ₜ X :=
    hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hsurj⟩)
  exact ⟨e.symm.trans (AddCircle.homeomorphCircle hT.ne')⟩

/-- The arc of two arcs that overlap once, with the coordinate increasing along the overlap. -/
private theorem arc_or_circle_aux [ConnectedSpace X] (hX : HasArcs X) {f g : ℝ → X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) {α c : ℝ} (hαc : α < c)
    (hα : f α ∉ range g) (hD : ∀ t, α < t → f t ∈ range g) {h : ℝ → ℝ}
    (hgh : ∀ t, f t ∈ range g → g (h t) = f t) (hh : ContinuousOn h (f ⁻¹' range g))
    (hlow : ∀ u ≤ h c, ∃ s, α < s ∧ s ≤ c ∧ h s = u)
    (hmono : StrictMonoOn h (Ioi α))
    (hconn : ∀ s t, f s ∉ range g → f t ∉ range g → Icc s t ⊆ (f ⁻¹' range g)ᶜ) :
    (∃ G : ℝ → X, IsOpenEmbedding G ∧ range f ⊆ range G ∧ range g ⊆ range G) ∨
      Nonempty (X ≃ₜ Circle) := by
  have hfi := hf.injective
  have hgi := hg.injective
  have hhi : InjOn h (f ⁻¹' range g) := fun a ha b hb hab =>
    hfi (by rw [← hgh a ha, ← hgh b hb, hab])
  by_cases hbelow : ∀ t ≤ α, f t ∉ range g
  · refine .inl ⟨fun t => if t ≤ 0 then f (c + t) else g (h c + t),
      hX.isOpenEmbedding ?_ ?_, ?_, ?_⟩
    · refine Continuous.if_le (by have := hf.continuous; fun_prop)
        (by have := hg.continuous; fun_prop) continuous_id continuous_const fun t ht => ?_
      rw [ht, add_zero, add_zero, hgh c (hD c hαc)]
    · have hcross : ∀ s r, s ≤ 0 → 0 < r → f (c + s) ≠ g (h c + r) := by
        intro s r hs hr he
        rcases lt_or_ge α (c + s) with hlt | hge
        · have := hgi ((hgh _ (hD _ hlt)).trans he)
          have := hmono.monotoneOn hlt hαc (by linarith : c + s ≤ c)
          linarith
        · exact hbelow _ hge (he ▸ mem_range_self _)
      intro s r he
      simp only at he
      split_ifs at he with hs hr hr
      · linarith [hfi he]
      · exact absurd he (hcross s r hs (not_le.mp hr))
      · exact absurd he.symm (hcross r s hr (not_le.mp hs))
      · linarith [hgi he]
    · rintro _ ⟨s, rfl⟩
      rcases le_or_gt s c with hs | hs
      · exact ⟨s - c, by simp [sub_nonpos.mpr hs]⟩
      · refine ⟨h s - h c, ?_⟩
        have h1 := hmono hαc (hαc.trans hs) hs
        simp [not_le.mpr (sub_pos.mpr h1), hgh s (hD s (hαc.trans hs))]
    · rintro _ ⟨r, rfl⟩
      rcases le_or_gt r (h c) with hr | hr
      · obtain ⟨s, hαs, hsc, rfl⟩ := hlow r hr
        exact ⟨s - c, by simp [sub_nonpos.mpr hsc, hgh s (hD s hαs)]⟩
      · exact ⟨r - h c, by simp [not_le.mpr (sub_pos.mpr hr)]⟩
  · -- there is a second overlap, further down the first arc
    push Not at hbelow
    obtain ⟨t₀, ht₀α, ht₀⟩ := hbelow
    set A := {t | f t ∉ range g}
    have hAc : IsClosed A := (hg.isOpen_range.preimage hf.continuous).isClosed_compl
    have hAbdd : BddBelow A := ⟨t₀, fun t ht => le_of_not_gt fun hlt =>
      hconn t α ht hα ⟨hlt.le, ht₀α⟩ ht₀⟩
    set β := sInf A
    have hβ : f β ∉ range g := hAc.csInf_mem ⟨α, hα⟩ hAbdd
    have hβα : β ≤ α := csInf_le hAbdd hα
    have hDlow : ∀ t, t < β → f t ∈ range g := fun t ht =>
      by_contra fun h' => absurd (csInf_le hAbdd h') (not_le.mpr ht)
    have hmem : ∀ t, f t ∈ range g → t < β ∨ α < t := fun t ht => by
      by_contra hne
      push Not at hne
      exact hconn β α hβ hα ⟨hne.1, hne.2⟩ ht
    have himg : ∀ s, s < β → h c < h s := by
      intro s hs
      by_contra hle
      push Not at hle
      obtain ⟨s', hαs', -, he⟩ := hlow (h s) hle
      linarith [hhi (hDlow s hs) (hD s' hαs') he.symm]
    have hcont : ContinuousOn h (Iio β) := hh.mono hDlow
    -- near the end of the second overlap the coordinate is large
    have hlarge : ∀ K, ∃ s, β - 1 < s ∧ s < β ∧ K < h s := by
      intro K
      by_contra! hK
      refine hβ ?_
      have hsub : f '' Ioo (β - 1) β ⊆ g '' Icc (h c) K := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨h s, ⟨(himg s hs.2).le, hK s hs.1 hs.2⟩, hgh s (hDlow s hs.2)⟩
      obtain ⟨u, -, hu⟩ := closure_minimal hsub (isCompact_Icc.image hg.continuous).isClosed
        (mem_closure_image hf.continuous.continuousAt
          (by rw [closure_Ioo (by linarith)]; exact right_mem_Icc.mpr (by linarith)))
      exact ⟨u, hu⟩
    have hmono' : StrictMonoOn h (Ioo (β - 2) β) := by
      refine ((hcont.mono Ioo_subset_Iio_self).strictMonoOn_of_injOn_Ioo (by linarith)
        (hhi.mono fun t ht => hDlow t ht.2)).resolve_right fun hanti => ?_
      obtain ⟨s, hs1, hs2, hs3⟩ := hlarge (h (β - 1))
      exact (hanti ⟨by linarith, by linarith⟩ ⟨by linarith, hs2⟩ hs1).not_gt hs3
    set c' := β - 1 with hc'
    have hcc : c' < c := by linarith
    have hupper : ∀ u, h c' ≤ u → ∃ s, c' ≤ s ∧ s < β ∧ h s = u := by
      intro u hu
      obtain ⟨s, hs1, hs2, hs3⟩ := hlarge u
      obtain ⟨s', hs', he⟩ := intermediate_value_Icc hs1.le
        (hcont.mono fun t ht => ht.2.trans_lt hs2) ⟨hu, hs3.le⟩
      exact ⟨s', hs'.1, hs'.2.trans_lt hs2, he⟩
    set m := c - c' with hm
    set T := m + (h c' - h c) with hT
    have hhc : h c < h c' := himg c' (by linarith)
    refine .inr (hX.nonempty_homeomorph_circle_of_loop (T := T) (by linarith)
      (p := fun t => if t ≤ m then f (c' + t) else g (h c + (t - m))) ?_ ?_ ?_)
    · refine (Continuous.if_le (by have := hf.continuous; fun_prop)
        (by have := hg.continuous; fun_prop) continuous_id continuous_const
          fun t ht => ?_).continuousOn
      rw [show t = m from ht, sub_self, add_zero, hgh c (hD c hαc), hm, add_sub_cancel]
    · have : ¬ T ≤ m := by linarith
      simp only [if_pos (by linarith : (0 : ℝ) ≤ m), if_neg this, add_zero]
      rw [show h c + (T - m) = h c' by linarith, hgh c' (hDlow c' (by linarith))]
    · have hcross : ∀ s r, 0 ≤ s → s ≤ m → m < r → r < T →
          f (c' + s) ≠ g (h c + (r - m)) := by
        intro s r hs0 hsm hrm hrT he
        have hmem' : f (c' + s) ∈ range g := he ▸ mem_range_self _
        have hr := hgi ((hgh _ hmem').trans he)
        rcases hmem _ hmem' with hlt | hgt
        · have := hmono'.monotoneOn (show c' ∈ Ioo (β - 2) β from ⟨by linarith, by linarith⟩)
            ⟨by linarith, hlt⟩ (by linarith : c' ≤ c' + s)
          linarith
        · have := hmono.monotoneOn hgt hαc (by linarith : c' + s ≤ c)
          linarith
      intro s hs r hr he
      simp only at he
      split_ifs at he with hsm hrm hrm
      · linarith [hfi he]
      · exact absurd he (hcross s r hs.1 hsm (not_le.mp hrm) hr.2)
      · exact absurd he.symm (hcross r s hr.1 hrm (not_le.mp hsm) hs.2)
      · linarith [hgi he]

/-- Two arcs that meet lie in one arc, unless the space is a circle. -/
theorem HasArcs.arc_or_circle [ConnectedSpace X] (hX : HasArcs X) {f g : ℝ → X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hne : (range f ∩ range g).Nonempty) :
    (∃ G : ℝ → X, IsOpenEmbedding G ∧ range f ⊆ range G ∧ range g ⊆ range G) ∨
      Nonempty (X ≃ₜ Circle) := by
  by_cases hfg : range f ⊆ range g
  · exact .inl ⟨g, hg, hfg, subset_rfl⟩
  by_cases hgf : range g ⊆ range f
  · exact .inl ⟨f, hf, subset_rfl, hgf⟩
  let e := hg.toOpenPartialHomeomorph g
  have he : e.target = range g := by simp [e]
  -- the complement of the overlap is an interval
  have hconn : ∀ f : ℝ → X, IsOpenEmbedding f → ¬ range g ⊆ range f →
      ∀ s t, f s ∉ range g → f t ∉ range g → Icc s t ⊆ (f ⁻¹' range g)ᶜ := by
    intro f hf hgf s t hs ht u hu hug
    refine hgf ?_
    have hfg' : f '' Icc s t ∩ range g ⊆ range f := fun x hx => image_subset_range _ _ hx.1
    have hpre : IsPreconnected (range g) := isPreconnected_range hg.continuous
    -- the part of the second arc inside the segment is open and closed in it
    have hopen : IsOpen (f '' Ioo s t) := hf.isOpenMap _ isOpen_Ioo
    refine (hpre.subset_left_of_subset_union hopen
      (isCompact_Icc.image hf.continuous).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono Ioo_subset_Icc_self)) (fun x hx => ?_)
      ⟨f u, hug, u, ⟨lt_of_le_of_ne hu.1 fun h => hs (h ▸ hug),
        lt_of_le_of_ne hu.2 fun h => ht (h ▸ hug)⟩, rfl⟩).trans (image_subset_range _ _)
    by_cases hxI : x ∈ f '' Icc s t
    · obtain ⟨v, hv, rfl⟩ := hxI
      exact .inl ⟨v, ⟨lt_of_le_of_ne hv.1 fun h => hs (h ▸ hx),
        lt_of_le_of_ne hv.2 fun h => ht (h ▸ hx)⟩, rfl⟩
    · exact .inr hxI
  obtain ⟨a₀, ha₀⟩ : ∃ a, f a ∉ range g := by
    by_contra! h
    exact hfg (by rintro _ ⟨a, rfl⟩; exact h a)
  obtain ⟨b₀, hb₀⟩ : ∃ b, f b ∈ range g := by
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hne
    exact ⟨b, hb⟩
  -- orient the first arc so that the overlap lies above
  obtain ⟨f', hf', hrange, a, b, hab, ha, hb⟩ : ∃ f' : ℝ → X, IsOpenEmbedding f' ∧
      range f' = range f ∧ ∃ a b, a < b ∧ f' a ∉ range g ∧ f' b ∈ range g := by
    rcases lt_or_gt_of_ne (fun h => ha₀ (h ▸ hb₀) : a₀ ≠ b₀) with h | h
    · exact ⟨f, hf, rfl, a₀, b₀, h, ha₀, hb₀⟩
    · exact ⟨f ∘ (Homeomorph.neg ℝ), hf.comp (Homeomorph.neg ℝ).isOpenEmbedding,
        (Homeomorph.neg ℝ).surjective.range_comp f, -a₀, -b₀, neg_lt_neg h,
        by simpa using ha₀, by simpa using hb₀⟩
  rw [← hrange] at hgf ⊢
  clear hne hfg hrange hf ha₀ hb₀ f
  set A := {t | f' t ∉ range g} ∩ Iic b
  have hAc : IsClosed A :=
    ((hg.isOpen_range.preimage hf'.continuous).isClosed_compl).inter isClosed_Iic
  have hAbdd : BddAbove A := ⟨b, fun t ht => ht.2⟩
  set α := sSup A
  obtain ⟨hα, hαb⟩ : f' α ∉ range g ∧ α ≤ b := hAc.csSup_mem ⟨a, ha, hab.le⟩ hAbdd
  have hαb' : α < b := lt_of_le_of_ne hαb fun h => hα (h ▸ hb)
  have hD : ∀ t, α < t → f' t ∈ range g := by
    intro t ht
    by_contra hn
    rcases le_or_gt t b with h | h
    · exact absurd (le_csSup hAbdd ⟨hn, h⟩) (not_le.mpr ht)
    · exact hconn f' hf' hgf α t hα hn ⟨hαb, h.le⟩ hb
  -- the coordinate of the second arc on the overlap, read upwards
  have key : ∀ g' : ℝ → X, IsOpenEmbedding g' → range g' = range g → ∀ h : ℝ → ℝ,
      (∀ t, f' t ∈ range g → g' (h t) = f' t) → ContinuousOn h (f' ⁻¹' range g) →
      StrictMonoOn h (Ioi α) →
      (∃ G : ℝ → X, IsOpenEmbedding G ∧ range f' ⊆ range G ∧ range g ⊆ range G) ∨
        Nonempty (X ≃ₜ Circle) := by
    intro g' hg' hr h hgh hh hmono
    have hlow : ∀ u ≤ h b, ∃ s, α < s ∧ s ≤ b ∧ h s = u := by
      intro u hu
      by_cases hex : ∃ s, α < s ∧ s ≤ b ∧ h s ≤ u
      · obtain ⟨s, hs1, hs2, hs3⟩ := hex
        obtain ⟨s', hs', he⟩ := intermediate_value_Icc hs2
          (hh.mono fun t ht => hD t (hs1.trans_le ht.1)) ⟨hs3, hu⟩
        exact ⟨s', hs1.trans_le hs'.1, hs'.2, he⟩
      · push Not at hex
        refine absurd ?_ hα
        rw [← hr]
        have hsub : f' '' Ioo α b ⊆ g' '' Icc u (h b) := by
          rintro _ ⟨s, hs, rfl⟩
          exact ⟨h s, ⟨(hex s hs.1 hs.2.le).le, (hmono hs.1 hαb' hs.2).le⟩, hgh s (hD s hs.1)⟩
        obtain ⟨v, -, hv⟩ := closure_minimal hsub (isCompact_Icc.image hg'.continuous).isClosed
          (mem_closure_image hf'.continuous.continuousAt
            (by rw [closure_Ioo hαb'.ne]; exact left_mem_Icc.mpr hαb))
        exact ⟨v, hv⟩
    rw [← hr] at hgh hh hα hD ⊢
    exact arc_or_circle_aux hX hf' hg' hαb' hα hD hgh hh hlow hmono
      (by rw [hr]; exact hconn f' hf' hgf)
  have hh : ContinuousOn (e.symm ∘ f') (f' ⁻¹' range g) :=
    e.continuousOn_symm.comp hf'.continuous.continuousOn fun t ht => he ▸ ht
  have hgh : ∀ t, f' t ∈ range g → g ((e.symm ∘ f') t) = f' t := fun t ht => by
    simpa [e] using e.right_inv (he ▸ ht : f' t ∈ e.target)
  have hhi : InjOn (e.symm ∘ f') (Ioi α) := fun s hs t ht hst =>
    hf'.injective (by rw [← hgh s (hD s hs), ← hgh t (hD t ht), hst])
  have hIoo : ∀ M, α < M → StrictMonoOn (e.symm ∘ f') (Ioo α M) ∨
      StrictAntiOn (e.symm ∘ f') (Ioo α M) := fun M hM =>
    (hh.mono fun t ht => hD t ht.1).strictMonoOn_of_injOn_Ioo hM (hhi.mono Ioo_subset_Ioi_self)
  have : StrictMonoOn (e.symm ∘ f') (Ioi α) ∨ StrictAntiOn (e.symm ∘ f') (Ioi α) := by
    by_contra hcon
    simp only [StrictMonoOn, StrictAntiOn, not_or] at hcon
    push Not at hcon
    obtain ⟨⟨x, hx, y, hy, hxy, h1⟩, ⟨x', hx', y', hy', hxy', h2⟩⟩ := hcon
    have hy1 : y < max y y' + 1 := by linarith [le_max_left y y']
    have hy2 : y' < max y y' + 1 := by linarith [le_max_right y y']
    rcases hIoo (max y y' + 1) (lt_trans hy hy1) with hm | hm
    · exact (hm ⟨hx, hxy.trans hy1⟩ ⟨hy, hy1⟩ hxy).not_ge h1
    · exact (hm ⟨hx', hxy'.trans hy2⟩ ⟨hy', hy2⟩ hxy').not_ge h2
  rcases this with hm | hm
  · exact key g hg rfl _ hgh hh hm
  · refine key (g ∘ Homeomorph.neg ℝ) (hg.comp (Homeomorph.neg ℝ).isOpenEmbedding)
      ((Homeomorph.neg ℝ).surjective.range_comp g) (fun t => -((e.symm ∘ f') t))
      (fun t ht => by simpa using hgh t ht) hh.neg hm.neg

/-- A compact connected space with arcs is a circle. -/
theorem HasArcs.nonempty_homeomorph_circle [CompactSpace X] [ConnectedSpace X] (hX : HasArcs X) :
    Nonempty (X ≃ₜ Circle) := by
  classical
  by_contra hcircle
  choose g hg hmem using hX
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => range (g x))
    (fun x => (hg x).isOpen_range) fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩
  have hgrow : ∀ t ⊆ s, ∀ f : ℝ → X, IsOpenEmbedding f →
      ∃ G : ℝ → X, IsOpenEmbedding G ∧ range f ⊆ range G ∧
        (∀ x ∈ t, (range G ∩ range (g x)).Nonempty → range (g x) ⊆ range G) := by
    intro t
    induction t using Finset.strongInduction with
    | _ t ih =>
      intro ht f hf
      by_cases hex : ∃ x ∈ t, (range f ∩ range (g x)).Nonempty
      · obtain ⟨x, hx, hne⟩ := hex
        obtain ⟨G, hG, hfG, hxG⟩ :=
          (HasArcs.arc_or_circle (fun y => ⟨g y, hg y, hmem y⟩) hf (hg x) hne).resolve_right
            hcircle
        obtain ⟨G', hG', hGG', hG't⟩ :=
          ih (t.erase x) (Finset.erase_ssubset hx) ((t.erase_subset x).trans ht) G hG
        refine ⟨G', hG', hfG.trans hGG', fun y hy hne' => ?_⟩
        rcases eq_or_ne y x with rfl | hyx
        · exact hxG.trans hGG'
        · exact hG't y (Finset.mem_erase.mpr ⟨hyx, hy⟩) hne'
      · exact ⟨f, hf, subset_rfl, fun x hx hne => absurd ⟨x, hx, hne⟩ hex⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨G, hG, -, hGs⟩ := hgrow s subset_rfl (g x₀) (hg x₀)
  -- the arc now contains or misses each of the finitely many arcs
  have huniv : range G = univ := by
    refine IsClopen.eq_univ ⟨⟨?_⟩, hG.isOpen_range⟩ (range_nonempty G)
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨range (g y), fun z hz hzG => hx (hGs y hy ⟨z, hzG, hz⟩ hxy), (hg y).isOpen_range, hxy⟩
  have : CompactSpace ℝ :=
    ⟨hG.isEmbedding.isInducing.isCompact_iff.mpr (by rw [image_univ, huniv]; exact isCompact_univ)⟩
  exact noncompact_univ ℝ isCompact_univ

omit [T2Space X] in
/-- Arcs pass through homeomorphisms. -/
theorem HasArcs.of_homeomorph {Y : Type*} [TopologicalSpace Y] (hX : HasArcs X) (φ : X ≃ₜ Y) :
    HasArcs Y := fun y => by
  obtain ⟨g, hg, t, ht⟩ := hX (φ.symm y)
  exact ⟨φ ∘ g, φ.isOpenEmbedding.comp hg, t, by simp [ht]⟩

omit [T2Space X] in
/-- A space with arcs is locally connected. -/
theorem HasArcs.locallyConnectedSpace (hX : HasArcs X) : LocallyConnectedSpace X := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  obtain ⟨g, hg, t, rfl⟩ := hX x
  obtain ⟨ε, hε, hb⟩ :=
    Metric.mem_nhds_iff.1 (hg.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨g '' Metric.ball t ε, hg.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds t hε),
    (Real.ball_eq_Ioo t ε ▸ isPreconnected_Ioo).image _ hg.continuous.continuousOn,
    image_subset_iff.2 hb⟩

/-- In a compact space with arcs each component is an open and closed circle. -/
theorem HasArcs.connectedComponent_circle [CompactSpace X] (hX : HasArcs X) (x : X) :
    IsClopen (connectedComponent x) ∧ Nonempty (connectedComponent x ≃ₜ Circle) := by
  have := hX.locallyConnectedSpace
  refine ⟨isClopen_connectedComponent, ?_⟩
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  refine HasArcs.nonempty_homeomorph_circle fun p => ?_
  obtain ⟨g, hg, t, ht⟩ := hX p.1
  have hsub : ∀ s, g s ∈ connectedComponent x := fun s => by
    rw [connectedComponent_eq p.2]
    exact (isPreconnected_range hg.continuous).subset_connectedComponent ⟨t, ht⟩ ⟨s, rfl⟩
  exact ⟨fun s => ⟨g s, hsub s⟩, IsOpenEmbedding.of_comp
    (f := fun s => (⟨g s, hsub s⟩ : connectedComponent x))
    (g := (Subtype.val : connectedComponent x → X))
    isClopen_connectedComponent.isOpen.isOpenEmbedding_subtypeVal hg, t, Subtype.ext ht⟩

/-- Through each point of a compact set with arcs there is a circle in it. -/
theorem HasArcs.exists_circle_mem {C : Set X} (hC : IsCompact C) (h : HasArcs C) {p : X}
    (hp : p ∈ C) : ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ C := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  obtain ⟨e⟩ := (h.connectedComponent_circle (⟨p, hp⟩ : C)).2
  refine ⟨⟨fun z => ((e.symm z : C) : X), by fun_prop⟩,
    Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective),
    ⟨e ⟨_, mem_connectedComponent⟩, ?_⟩, range_subset_iff.2 fun z => (e.symm z : C).2⟩
  show ((e.symm (e _) : C) : X) = p
  rw [e.symm_apply_apply]

end Canon

end
