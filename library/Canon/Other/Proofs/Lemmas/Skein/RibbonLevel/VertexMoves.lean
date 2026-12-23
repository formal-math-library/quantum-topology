import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Interchange
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Approximation
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Straighten

/-!
# Near layouts have one word

In a tube of admissible fine layouts the word does not depend on the regular layout: the vertices
and coupons are moved one after another along segments, and their heights pass one at a time,
either far apart, when the events interchange, or at the ends of one segment, which straightens.

## Main results

* `Canon.Skein.RibbonLevel.Layout.wordIsotopic_word_of_isNear`: regular layouts near one layout
  have isotopic words.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

namespace Layout

variable {L : Layout S}

/-- A coupon is at no height of a vertex or coupon to which a segment joins it. -/
theorem IsAdmissible.height_coupon_ne (hL : L.IsAdmissible) {c : Fin S.numCoupons}
    {a : S.EventNode} {k : Fin S.numSegments} {i : Bool}
    (hc : S.node k i = Shape.eventNode (.inr c)) (ha : S.node k (!i) = Shape.eventNode a) :
    L.height (.inr c) ≠ L.height a := by
  intro e
  rw [height_eq, height_eq, ← hc, ← ha] at e
  have hd : L.dir k 1 = 0 := by
    rw [dir_apply_one]
    cases i <;> simp only [Bool.not_false, Bool.not_true] at e <;> linarith
  obtain ⟨p, hp, hk, -⟩ := S.exists_stop_of_node (k := k) (b := i)
    fun v hv => by simp [hv, Shape.eventNode] at hc
  have ho : L.outward p 1 = 0 := by
    rw [L.outward_eq, hk]
    split_ifs <;> simp [hd]
  rcases p with ⟨c', j | j⟩ | j | j
  exacts [(hL.outward_bottom c' j).ne ho, (hL.outward_top c' j).ne' ho,
    (hL.outward_start j).ne' ho, (hL.outward_finish j).ne ho]

theorem IsMeeting.symm {a b : S.EventNode} (h : L.IsMeeting a b) : L.IsMeeting b a :=
  ⟨h.ne.symm, h.height_eq.symm, fun c d e => (h.eq_or_mem c d e).imp_right fun h' =>
    ⟨h'.1.symm, h'.2.symm⟩⟩

section Family

variable {G : ℝ → Layout S} (hF : IsFamily G) (hL : ∀ t, (G t).IsAdmissible)
  (hfine : ∀ t, (G t).IsFine)
include hF hL hfine

/-- Two vertices or coupons passing in height keep the word. -/
theorem IsFamily.wordIsotopic_word_of_meeting {a b : S.EventNode} {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hm : (G τ).IsMeeting a b)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → (G t).IsRegular)
    (hab : (G 0).height a < (G 0).height b) (hba : (G 1).height b < (G 1).height a) :
    WordIsotopic (levelEnds S.bottom (G 0).bottom) (levelEnds S.top (G 0).top)
      (G 0).word (G 1).word := by
  refine hF.wordIsotopic_word_of_isPairSlide hL hτ hm hR hab hba ?_
  by_cases hj : ∃ k i, S.node k i = Shape.eventNode a ∧ S.node k (!i) = Shape.eventNode b
  · obtain ⟨k, i, ha, hb⟩ := hj
    rcases a with u | c
    · rcases b with v | c
      · exact (hF.eventually_isPairSlide_straighten hL ha hb (hfine τ) hm).mono fun _ hw =>
          hw.mono fun x hx h₁ h₂ k₁ k₂ => hx (k₁ x.1 ⟨le_rfl, h₁⟩) (k₂ x.2 ⟨h₂, le_rfl⟩)
      · exact absurd hm.height_eq.symm
          ((hL τ).height_coupon_ne (i := !i) hb (by simpa using ha))
    · exact absurd hm.height_eq ((hL τ).height_coupon_ne ha hb)
  · exact hF.eventually_isPairSlide_interchange hL hm fun k i ha hb => hj ⟨k, i, ha, hb⟩

/-- A vertex or coupon moving up or down evenly past others that stand still keeps the word. -/
theorem IsFamily.wordIsotopic_word_of_moving {a : S.EventNode}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1,
      (G t).height a = (G 0).height a + t * ((G 1).height a - (G 0).height a))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, c ≠ a → (G t).height c = (G 0).height c)
    (h₀ : (G 0).IsRegular) (h₁ : (G 1).IsRegular) :
    WordIsotopic (levelEnds S.bottom (G 0).bottom) (levelEnds S.top (G 0).top)
      (G 0).word (G 1).word := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (Finset.univ.filter fun c => c ≠ a ∧
      (G 0).height c ∈ uIcc ((G 0).height a) ((G 1).height a)).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing G with
  | _ n ih => ?_
  set x := (G 0).height a with hx
  set y := (G 1).height a with hy
  set M := Finset.univ.filter fun c => c ≠ a ∧ (G 0).height c ∈ uIcc x y with hM
  have off : ∀ c, c ≠ a → (G 0).height c ≠ x ∧ (G 0).height c ≠ y := fun c hc =>
    ⟨h₀.ne hc, by rw [← hrest 1 (right_mem_Icc.2 zero_le_one) c hc]; exact h₁.ne hc⟩
  have regular : ∀ t ∈ Icc (0 : ℝ) 1, (∀ c ∈ M, (G 0).height c ≠ x + t * (y - x)) →
      (G t).IsRegular := fun t ht havoid c d e => by
    have key : ∀ c, c ≠ a → (G t).height c ≠ (G t).height a := fun c hc e => by
      rw [hrest t ht c hc, ha t ht] at e
      refine havoid c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, ?_⟩) e
      rw [e, mem_uIcc]
      rcases le_total x y with h | h
      · exact .inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · exact .inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    by_cases hc : c = a <;> by_cases hd : d = a
    · rw [hc, hd]
    · exact absurd (hc ▸ e.symm) (key d hd)
    · exact absurd (hd ▸ e) (key c hc)
    · rw [hrest t ht c hc, hrest t ht d hd] at e
      exact h₀ e
  rcases M.eq_empty_or_nonempty with hM₀ | ⟨c, hc⟩
  · have := (hF.between (t₀ := 0) (t₁ := 1)).wordIsotopic_word (fun _ => hL _) fun s => by
      obtain ⟨t, ht, e⟩ := between_eq G zero_le_one s
      rw [e]
      exact regular t ht fun c hc => absurd hc (by simp [hM₀])
    simpa using this
  obtain ⟨hca, hcI⟩ := (Finset.mem_filter.1 hc).2
  have hxy : y - x ≠ 0 := sub_ne_zero.2 fun e => by
    rw [e, uIcc_self, mem_singleton_iff] at hcI
    exact (off c hca).1 hcI
  set time : ℝ → ℝ := fun z => (z - x) / (y - x) with htime
  have time_mem : ∀ {z}, z ∈ uIcc x y → z ≠ x → z ≠ y →
      time z ∈ Ioo (0 : ℝ) 1 ∧ x + time z * (y - x) = z := fun {z} hz hzx hzy => by
    refine ⟨?_, by simp [htime, div_mul_cancel₀ _ hxy]⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [uIcc_of_ge (by linarith), mem_Icc] at hz
      exact ⟨div_pos_of_neg_of_neg (by linarith [lt_of_le_of_ne hz.2 hzx]) h,
        (div_lt_one_of_neg h).2 (by linarith [lt_of_le_of_ne hz.1 hzy.symm])⟩
    · rw [uIcc_of_le (by linarith), mem_Icc] at hz
      exact ⟨div_pos (by linarith [lt_of_le_of_ne hz.1 hzx.symm]) h,
        (div_lt_one h).2 (by linarith [lt_of_le_of_ne hz.2 hzy])⟩
  by_cases hsingle : ∀ d ∈ M, d = c
  · obtain ⟨hτ, hτh⟩ := time_mem hcI (off c hca).1 (off c hca).2
    set τ := time ((G 0).height c) with hτdef
    have hτI := Ioo_subset_Icc_self hτ
    have hc1 := hrest 1 (right_mem_Icc.2 zero_le_one) c hca
    have hR : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → (G t).IsRegular := fun t ht hne =>
      regular t ht fun d hd e => by
        rw [hsingle d hd, ← hτh] at e
        exact hne (mul_right_cancel₀ hxy (add_left_cancel e)).symm
    have hm : (G τ).IsMeeting a c := ⟨hca.symm, by rw [ha τ hτI, hrest τ hτI c hca]; exact hτh,
      fun d f e => by
        have key : ∀ d, d ≠ a → (G τ).height d = (G τ).height a → d = c := fun d hd e => by
          rw [hrest τ hτI d hd, ha τ hτI, hτh] at e
          exact h₀ e
        by_cases hd : d = a <;> by_cases hf : f = a
        · exact .inl (hd.trans hf.symm)
        · exact .inr ⟨.inl hd, .inr (key f hf (hd ▸ e.symm))⟩
        · exact .inr ⟨.inr (key d hd (hf ▸ e)), .inl hf⟩
        · rw [hrest τ hτI d hd, hrest τ hτI f hf] at e
          exact .inl (h₀ e)⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [uIcc_of_ge (by linarith), mem_Icc] at hcI
      exact hF.wordIsotopic_word_of_meeting hL hfine hτ hm.symm hR
        (lt_of_le_of_ne hcI.2 (off c hca).1) (hc1 ▸ lt_of_le_of_ne hcI.1 (off c hca).2.symm)
    · rw [uIcc_of_le (by linarith), mem_Icc] at hcI
      exact hF.wordIsotopic_word_of_meeting hL hfine hτ hm hR
        (lt_of_le_of_ne hcI.1 (off c hca).1.symm) (hc1 ▸ lt_of_le_of_ne hcI.2 (off c hca).2)
  · push Not at hsingle
    obtain ⟨d, hd, hdc⟩ := hsingle
    obtain ⟨hda, hdI⟩ := (Finset.mem_filter.1 hd).2
    have hlt : min ((G 0).height c) ((G 0).height d) < max ((G 0).height c) ((G 0).height d) :=
      min_lt_max.2 (h₀.ne hdc.symm)
    obtain ⟨z, hz, hzM⟩ :=
      ((Ioo_infinite hlt).sdiff (finite_range fun e => (G 0).height e)).nonempty
    have hzI : z ∈ uIcc x y := uIcc_subset_uIcc hcI hdI (Ioo_subset_Icc_self hz)
    have hzx : z ≠ x := fun e => hzM ⟨a, e.symm⟩
    have hzy : z ≠ y := by
      intro e
      rcases le_total x y with h | h
      · rw [uIcc_of_le h, mem_Icc] at hcI hdI
        exact hz.2.not_ge (max_le (e ▸ hcI.2) (e ▸ hdI.2))
      · rw [uIcc_of_ge h, mem_Icc] at hcI hdI
        exact hz.1.not_ge (le_min (e ▸ hcI.1) (e ▸ hdI.1))
    obtain ⟨hm, hmz⟩ := time_mem hzI hzx hzy
    have hmI := Ioo_subset_Icc_self hm
    have hmid : (G (time z)).IsRegular := regular _ hmI fun e _ he => hzM ⟨e, he.trans hmz⟩
    have part : ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → 0 ≤ t₀ → t₁ ≤ 1 → (G t₀).IsRegular → (G t₁).IsRegular →
        (∀ e, (G 0).height e ∈ uIcc ((G t₀).height a) ((G t₁).height a) →
          (G 0).height e ∈ uIcc x y) →
        (∃ e ∈ M, (G 0).height e ∉ uIcc ((G t₀).height a) ((G t₁).height a)) →
        WordIsotopic (levelEnds S.bottom (G 0).bottom) (levelEnds S.top (G 0).top)
          (G t₀).word (G t₁).word := fun t₀ t₁ h01 h0 h1 r₀ r₁ hsub ⟨e, he, hout⟩ => by
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t₀ + t * (t₁ - t₀) ∈ Icc (0 : ℝ) 1 := fun t ht =>
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have val : ∀ t ∈ Icc (0 : ℝ) 1, Layout.between G t₀ t₁ t = G (t₀ + t * (t₁ - t₀)) :=
        fun t ht => by simp [Layout.between, ht.1, ht.2]
      have hk := ih _ ?_ (G := Layout.between G t₀ t₁) hF.between (fun _ => hL _) (fun _ => hfine _)
        (fun t ht => by
          rw [val t ht, between_zero, between_one, ha _ (hmem t ht), ha _ ⟨h0, by linarith⟩,
            ha _ ⟨by linarith, h1⟩]
          ring)
        (fun t ht e he => by
          rw [val t ht, between_zero, hrest _ (hmem t ht) e he, hrest _ ⟨h0, by linarith⟩ e he])
        (by simpa using r₀) (by simpa using r₁) rfl
      · simpa [hF.bottom_eq t₀, hF.top_eq t₀] using hk
      rw [← hn]
      refine Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset fun f hf => ?_).2 ⟨e, he, fun h' => ?_⟩)
      · simp only [hM, Finset.mem_filter, between_zero, between_one, Finset.mem_univ, true_and]
          at hf ⊢
        rw [hrest t₀ ⟨h0, by linarith⟩ f hf.1] at hf
        exact ⟨hf.1, hsub f hf.2⟩
      · simp only [Finset.mem_filter, between_zero, between_one, Finset.mem_univ, true_and] at h'
        rw [hrest t₀ ⟨h0, by linarith⟩ e h'.1] at h'
        exact hout h'.2
    have ez : (G (time z)).height a = z := (ha _ hmI).trans hmz
    have hne : ∀ e, (G 0).height e ≠ z := fun e he => hzM ⟨e, he⟩
    have side : ∀ u, (u = x ∨ u = y) → ∃ e ∈ M, (G 0).height e ∉ uIcc z u := by
      intro u _
      by_contra! hall
      have h₁ := hall c hc
      have h₂ := hall d hd
      rcases le_total z u with h | h
      · rw [uIcc_of_le h, mem_Icc] at h₁ h₂
        exact hz.1.not_ge (le_min h₁.1 h₂.1)
      · rw [uIcc_of_ge h, mem_Icc] at h₁ h₂
        exact hz.2.not_ge (max_le h₁.2 h₂.2)
    refine (part 0 (time z) hm.1.le le_rfl hmI.2 h₀ hmid (fun e he => ?_) ?_).trans
      (part (time z) 1 hm.2.le hmI.1 le_rfl hmid h₁ (fun e he => ?_) ?_)
    · exact uIcc_subset_uIcc left_mem_uIcc hzI (ez ▸ he)
    · rw [ez, uIcc_comm]; exact side x (.inl rfl)
    · exact uIcc_subset_uIcc hzI right_mem_uIcc (ez ▸ he)
    · rw [ez]; exact side y (.inr rfl)

end Family

/-- Two layouts mixed with a weight at each vertex and coupon. -/
def mix (L₁ L₂ : Layout S) (c : S.EventNode → ℝ) : Layout S where
  vertex v := AffineMap.lineMap (L₁.vertex v) (L₂.vertex v) (c (.inl v))
  coupon b := AffineMap.lineMap (L₁.coupon b) (L₂.coupon b) (c (.inr b))
  bottom := L₁.bottom
  top := L₁.top

variable {L₁ L₂ : Layout S} {η : ℝ}

theorem height_mix (c : S.EventNode → ℝ) (a : S.EventNode) :
    (mix L₁ L₂ c).height a = L₁.height a + c a * (L₂.height a - L₁.height a) := by
  rcases a with v | b <;> simp [mix, height, AffineMap.lineMap_apply_module] <;> ring

/-- Mixing two near layouts gives a near one. -/
theorem IsNear.mix (h₁ : L.IsNear L₁ η) (h₂ : L.IsNear L₂ η) {c : S.EventNode → ℝ}
    (hc : ∀ a, c a ∈ Icc (0 : ℝ) 1) : L.IsNear (mix L₁ L₂ c) η :=
  ⟨h₁.1, h₁.2.1,
    fun v => (convex_ball (L.vertex v) η).lineMap_mem (h₁.2.2.1 v) (h₂.2.2.1 v) (hc _),
    fun b => (convex_ball (L.coupon b) η).lineMap_mem (h₁.2.2.2 b) (h₂.2.2.2 b) (hc _)⟩

theorem mix_zero : mix L₁ L₂ (fun _ => 0) = L₁ := by
  cases L₁
  simp [mix]

theorem mix_one (hb : L₂.bottom = L₁.bottom) (ht : L₂.top = L₁.top) :
    mix L₁ L₂ (fun _ => 1) = L₂ := by
  cases L₂
  simp [mix, ← hb, ← ht]

/-- Regular layouts near a layout round which all are admissible and fine have one word. -/
theorem wordIsotopic_word_of_isNear
    (hgood : ∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine)
    (h₁ : L.IsNear L₁ η) (h₂ : L.IsNear L₂ η) (r₁ : L₁.IsRegular) (r₂ : L₂.IsRegular) :
    WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L₁.word L₂.word := by
  classical
  -- raise the second layout so that no height of it is one of the first
  let up : Point := EuclideanSpace.single 1 1
  have hup : up 1 = 1 := by simp [up]
  let raised : ℝ → Layout S := fun ε =>
    { L₂ with
      vertex := fun v => (L₂.vertex v).1 + ε • up |> (·, (L₂.vertex v).2)
      coupon := fun b => L₂.coupon b + ε • up }
  have hh : ∀ ε a, (raised ε).height a = L₂.height a + ε := fun ε a => by
    rcases a with v | b <;> simp [raised, height, hup]
  have cont : ∀ᶠ ε in 𝓝 (0 : ℝ), L.IsNear (raised ε) η := by
    have hv : ∀ v, ∀ᶠ ε in 𝓝 (0 : ℝ), dist ((raised ε).vertex v) (L.vertex v) < η := fun v =>
      (isOpen_lt (by simp only [raised]; fun_prop) continuous_const).mem_nhds
        (by simpa [raised] using h₂.2.2.1 v)
    have hc : ∀ b, ∀ᶠ ε in 𝓝 (0 : ℝ), dist ((raised ε).coupon b) (L.coupon b) < η := fun b =>
      (isOpen_lt (by simp only [raised]; fun_prop) continuous_const).mem_nhds
        (by simpa [raised] using h₂.2.2.2 b)
    filter_upwards [eventually_all.2 hv, eventually_all.2 hc] with ε kv kc
    exact ⟨h₂.1, h₂.2.1, kv, kc⟩
  obtain ⟨r, hr, near⟩ := Metric.eventually_nhds_iff.1 cont
  obtain ⟨ε, hε, havoid⟩ := ((Ioo_infinite hr).sdiff
    (finite_range fun x : S.EventNode × S.EventNode => L₁.height x.1 - L₂.height x.2)).nonempty
  have near' : ∀ s ∈ Icc (0 : ℝ) 1, L.IsNear (raised (s * ε)) η := fun s hs =>
    near (by
      rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hs.1 hε.1.le)]
      nlinarith [hs.2, hε.1, hε.2])
  set L₃ := raised ε with hL₃
  have h₃ : L.IsNear L₃ η := by simpa [hL₃] using near' 1 (right_mem_Icc.2 zero_le_one)
  have apart : ∀ a b, L₁.height a ≠ L₃.height b := fun a b e => havoid ⟨(a, b), by
    rw [hL₃, hh] at e
    simp only
    linarith⟩
  -- raising keeps the word
  have clamp : ∀ t : ℝ, max 0 (min t 1) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have k₂ : WordIsotopic (levelEnds S.bottom L.bottom) (levelEnds S.top L.top) L₂.word L₃.word := by
    have hF : IsFamily fun t => raised (max 0 (min t 1) * ε) :=
      ⟨fun v => by simp only [raised]; fun_prop, fun b => by simp only [raised]; fun_prop,
        fun _ => rfl, fun _ => rfl⟩
    have := hF.wordIsotopic_word (fun t => (hgood _ (near' _ (clamp t))).1) fun t a b e =>
      r₂ (by simpa [hh] using e)
    have e₀ : raised 0 = L₂ := by simp [raised]
    simpa [e₀, hL₃, h₂.1, h₂.2.1] using this
  refine WordIsotopic.trans ?_ k₂.symm
  -- one node after another
  let w : Finset S.EventNode → S.EventNode → ℝ := fun s a => if a ∈ s then 1 else 0
  have hw : ∀ s a, w s a ∈ Icc (0 : ℝ) 1 := fun s a => by simp only [w]; split <;> simp
  have reg : ∀ s, (mix L₁ L₃ (w s)).IsRegular := fun s a b e => by
    simp only [height_mix, w] at e
    split_ifs at e <;> simp at e
    · rw [hL₃, hh, hh] at e
      exact r₂ (add_right_cancel e)
    · exact absurd e.symm (apart b a)
    · exact absurd e (apart a b)
    · exact r₁ e
  have step : ∀ s : Finset S.EventNode, WordIsotopic (levelEnds S.bottom L.bottom)
      (levelEnds S.top L.top) L₁.word (mix L₁ L₃ (w s)).word := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [show w ∅ = fun _ => 0 by simp [w], mix_zero]
      refine .refl ?_
      have := (hgood L₁ h₁).1.isPath_word r₁
      rwa [h₁.1, h₁.2.1] at this
    | insert a s has ih =>
      refine ih.trans ?_
      let c : ℝ → S.EventNode → ℝ := fun t b => if b = a then max 0 (min t 1) else w s b
      have hc : ∀ t b, c t b ∈ Icc (0 : ℝ) 1 := fun t b => by
        simp only [c]
        split
        exacts [clamp t, hw s b]
      have hG : ∀ t, (mix L₁ L₃ (c t)).IsAdmissible ∧ (mix L₁ L₃ (c t)).IsFine :=
        fun t => hgood _ (h₁.mix h₃ (hc t))
      have hcc : ∀ b, Continuous fun t => c t b := fun b => by
        simp only [c]
        split <;> fun_prop
      have hF : IsFamily fun t => mix L₁ L₃ (c t) := by
        refine ⟨fun v => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl⟩ <;>
          simp only [mix, AffineMap.lineMap_apply_module]
        · exact ((continuous_const.sub (hcc _)).smul continuous_const).add
            ((hcc _).smul continuous_const)
        · exact ((continuous_const.sub (hcc _)).smul continuous_const).add
            ((hcc _).smul continuous_const)
      have e₀ : c 0 = w s := funext fun b => by
        by_cases hb : b = a <;> simp [c, hb, w, has]
      have e₁ : c 1 = w (insert a s) := funext fun b => by
        by_cases hb : b = a <;> simp [c, hb, w]
      have k := hF.wordIsotopic_word_of_moving (fun t => (hG t).1) (fun t => (hG t).2) (a := a)
        (fun t ht => by simp [height_mix, c, ht.1, ht.2])
        (fun t _ b hb => by simp [height_mix, c, hb])
        (by simpa [e₀] using reg s) (by simpa [e₁] using reg (insert a s))
      simpa [e₀, e₁, mix, h₁.1, h₁.2.1] using k
  have := step Finset.univ
  rwa [show w Finset.univ = fun _ => 1 by simp [w], mix_one (h₃.1.trans h₁.1.symm)
    (h₃.2.1.trans h₁.2.1.symm)] at this

end Layout

end Canon.Skein.RibbonLevel

end
