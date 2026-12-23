import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.WordFamily

/-!
# Two events passing in height

When in a family of layouts two vertices or coupons pass each other in height and no others do,
the word is kept if on every short window round their common height the two events in the one
order slide into the two in the other.

## Main definitions

* `Canon.Skein.RibbonLevel.Layout.IsMeeting`: exactly two vertices or coupons at one height.
* `Canon.Skein.RibbonLevel.Layout.IsPairSlide`: the slide of the two events in a window.

## Main results

* `Canon.Skein.RibbonLevel.Layout.IsFamily.wordIsotopic_word_of_isPairSlide`: invariance of the
  word when two events pass.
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

/-- The stretch of a family from one time to another, standing still outside. -/
def between (L : ℝ → Layout S) (t₀ t₁ : ℝ) : ℝ → Layout S :=
  fun s => L (t₀ + max 0 (min s 1) * (t₁ - t₀))

/-- Two events between two levels, the first below the second, cut half way between them. -/
def pairWord (L : Layout S) (a b : S.EventNode) (p q : ℝ) : List (Slice κ Coupon) :=
  L.slabWord p ((L.height a + L.height b) / 2) a ++ L.slabWord ((L.height a + L.height b) / 2) q b

/-- In the window from `p` to `q` the event `a` below `b` at the first time slides into `b` below
`a` at the second. -/
def IsPairSlide (L : ℝ → Layout S) (a b : S.EventNode) (t₀ t₁ p q : ℝ) : Prop :=
  WordIsotopic ((L t₀).endsAt p) ((L t₁).endsAt q)
    ((L t₀).pairWord a b p q ++ edgeWord (between L t₀ t₁) fun _ => q)
    (edgeWord (between L t₀ t₁) (fun _ => p) ++ (L t₁).pairWord b a p q)

/-- The vertices or coupons `a` and `b` have one height, all others different ones. -/
structure IsMeeting (L : Layout S) (a b : S.EventNode) : Prop where
  ne : a ≠ b
  height_eq : L.height a = L.height b
  eq_or_mem : ∀ c d, L.height c = L.height d → c = d ∨ ((c = a ∨ c = b) ∧ (d = a ∨ d = b))

theorem IsMeeting.height_ne {L : Layout S} {a b : S.EventNode} (h : L.IsMeeting a b)
    {c : S.EventNode} (ha : c ≠ a) (hb : c ≠ b) : L.height c ≠ L.height a := fun e => by
  rcases h.eq_or_mem c a e with rfl | ⟨h' | h', -⟩
  exacts [ha rfl, ha h', hb h']

section Between

variable {L : ℝ → Layout S} {t₀ t₁ : ℝ}

@[simp]
theorem between_zero (L : ℝ → Layout S) (t₀ t₁ : ℝ) : between L t₀ t₁ 0 = L t₀ := by
  simp [between]

@[simp]
theorem between_one (L : ℝ → Layout S) (t₀ t₁ : ℝ) : between L t₀ t₁ 1 = L t₁ := by
  simp [between]

theorem between_eq (L : ℝ → Layout S) (h : t₀ ≤ t₁) (s : ℝ) :
    ∃ t ∈ Icc t₀ t₁, between L t₀ t₁ s = L t := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;>
    nlinarith [le_max_left 0 (min s 1), max_le zero_le_one (min_le_right s 1)]

theorem IsFamily.between (hF : IsFamily L) : IsFamily (between L t₀ t₁) :=
  hF.comp (by fun_prop)

end Between

section Band

variable {L : ℝ → Layout S} (hF : IsFamily L) (hL : ∀ t, (L t).IsAdmissible)
include hF hL

/-- A slide of the word from a level slides on to a lower level with nothing in between. -/
theorem IsFamily.wordIsotopic_wordFrom_lower {q p : ℝ} {l l' : List S.EventNode}
    (hqp : q ≤ p) (hfree : ∀ t c, (L t).height c ∉ Icc q p)
    (h₀ : (L 0).IsStart q l) (h₀' : (L 0).IsStart p l)
    (h₁ : (L 1).IsStart q l') (h₁' : (L 1).IsStart p l')
    (hslide : WordIsotopic ((L 0).endsAt p) (levelEnds S.top (L 0).top) ((L 0).wordFrom p l)
      (edgeWord L (fun _ => p) ++ (L 1).wordFrom p l')) :
    WordIsotopic ((L 0).endsAt q) (levelEnds S.top (L 0).top) ((L 0).wordFrom q l)
      (edgeWord L (fun _ => q) ++ (L 1).wordFrom q l') := by
  have hset := fun {s} (hs : s ∈ Icc q p) k t =>
    hF.across_iff_of_free h₀.neg_one_le h₀'.lt_one hfree hs k t
  have hne : ∀ {s}, s ∈ Icc q p → ∀ t c, (L t).height c ≠ s := fun hs t c e =>
    hfree t c (e ▸ hs)
  have iq : q ∈ Icc q p := left_mem_Icc.2 hqp
  have ip : p ∈ Icc q p := right_mem_Icc.2 hqp
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hk : ∀ (k : (L 0).Across q) t, (L t).dir k.1 1 ≠ 0 := fun k t =>
    dir_ne_zero_across (L := L t) ⟨k.1, (hset iq k.1 t).1 k.2⟩
  let e := (L 0).acrossEnd (Coupon := Coupon) q
  let H : ℝ × ℝ → Level ((L 0).Across q) := fun x k => (L x.1).levelPoint k.1 x.2 x.2
  have hH : Continuous H :=
    continuous_pi fun k => hF.continuous_levelPoint (hk k) continuous_fst continuous_snd
      continuous_snd
  let τ : ∀ t {s}, s ∈ Icc q p → (L 0).Across q ≃ (L t).Across s := fun t _ hs =>
    Equiv.subtypeEquivRight fun k => hset hs k t
  have hHl : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc q p, IsLevel (H x) := fun x hx =>
    have h := (hL x.1).isLevel_acrossLevel (hne hx.2 x.1)
    ⟨fun k k' e => (τ x.1 hx.2).injective (h.1 e), fun k => h.2 (τ x.1 hx.2 k)⟩
  have hends : ∀ t {s} (hs : s ∈ Icc q p), t ∈ Icc (0 : ℝ) 1 →
      levelEnds e (H (t, s)) = (L t).endsAt s := fun t s hs ht => by
    rw [endsAt, ← levelEnds_comp ((L t).acrossEnd s) (τ t hs)
      ((hL t).isLevel_acrossLevel (hne hs t))]
    congr 1
    funext k
    exact (hF.segmentEnd_eq (hk k) t).symm
  -- the four sides
  have side : ∀ t ∈ Icc (0 : ℝ) 1, IsLevelWord e (fun s => H (t, s)) q p
      (levelWord (Coupon := Coupon) e (fun s => H (t, s)) q p) := fun t ht =>
    isLevelWord_levelWord hqp (hH.comp (Continuous.prodMk_right t)).continuousOn
      fun s hs => hHl _ ⟨ht, hs⟩
  have flat : ∀ {s}, s ∈ Icc q p → IsLevelWord e (fun t => H (t, s)) 0 1
      (levelWord (Coupon := Coupon) e (fun t => H (t, s)) 0 1) := fun hs =>
    isLevelWord_levelWord zero_le_one
      (hH.comp (Continuous.prodMk_left _)).continuousOn fun t ht => hHl _ ⟨ht, hs⟩
  have sq := wordIsotopic_square zero_le_one hqp hH.continuousOn hHl (flat iq) (side 1 i)
    (side 0 o) (flat ip)
  have hq' := (hF.wordIsotopic_edge hL (p := fun _ => q) continuous_const (Equiv.refl _)
    (e := e) rfl (γ := fun t => H (t, q)) (fun t _ k => rfl) (hset iq) (hne iq)).2
  have hp' := (hF.wordIsotopic_edge hL (p := fun _ => p) continuous_const (τ 0 ip) (e := e) rfl
    (γ := fun t => H (t, p)) (fun t _ k => rfl)
    (fun k t => (hset ip k 0).symm.trans (hset ip k t)) (hne ip)).2
  have m₀ := h₀.wordIsotopic_wordFrom_move (hL 0) h₀' hqp
  have hl₁ : ∀ s ∈ Icc q p, IsLevel fun k : (L 1).Across q => (L 1).levelPoint k.1 s s :=
      fun s hs =>
    ⟨fun k k' e' => (τ 1 iq).symm.injective ((hHl (1, s) ⟨i, hs⟩).1
      (a₁ := (τ 1 iq).symm k) (a₂ := (τ 1 iq).symm k') e'),
      fun k => (hHl (1, s) ⟨i, hs⟩).2 ((τ 1 iq).symm k)⟩
  have he₁ : (fun k => (L 1).acrossEnd q (τ 1 iq k)) = e :=
    funext fun k => hF.segmentEnd_eq (hk k) 1
  have r₁ := wordIsotopic_levelWord_relabel (Coupon := Coupon) ((L 1).acrossEnd q) (τ 1 iq) hqp
    (γ := fun s (k : (L 1).Across q) => (L 1).levelPoint k.1 s s)
    (continuous_pi fun k => (isFamily_const (L 1)).continuous_levelPoint
      (fun _ => dir_ne_zero_across k) (continuous_const (y := (0 : ℝ))) continuous_id
      continuous_id).continuousOn hl₁
  rw [he₁] at r₁
  have right : WordIsotopic ((L 1).endsAt q) ((L 1).endsAt p)
      (levelWord (Coupon := Coupon) e (fun s => H (1, s)) q p)
      (levelWord ((L 1).acrossEnd q) (fun s k => (L 1).levelPoint k.1 s s) q p) := by
    refine r₁.cast rfl ?_
    rw [← hends 1 ip i, ← levelEnds_comp ((L 1).acrossEnd q) (τ 1 iq) (hl₁ p ip), he₁]
    rfl
  rw [hends 0 iq o, hends 1 ip i] at sq
  rw [hends 0 iq o, hends 1 iq i] at hq'
  rw [hends 0 ip o, hends 1 ip i] at hp'
  have p₁ := h₁'.isPath_wordFrom (hL 1)
  have m₁ := h₁.wordIsotopic_wordFrom_move (hL 1) h₁' hqp
  rw [hF.top_eq 1] at p₁ m₁
  have pl := (side 0 o).isPath
  rw [hends 0 iq o, hends 0 ip o] at pl
  have k₁ := hslide.appendLeft pl
  have k₂ := ((hp'.symm.appendLeft pl).trans sq.symm).appendRight p₁
  have k₃ := (hq'.append right).appendRight p₁
  have k₄ := m₁.symm.appendLeft hq'.isPath_right
  simp only [List.append_assoc] at k₂ k₃
  exact m₀.trans (k₁.trans (k₂.trans (k₃.trans k₄)))

/-- A slide of the word from a level slides on below the events under it. -/
theorem IsFamily.wordIsotopic_wordFrom_append {p : ℝ} {l l' : List S.EventNode}
    (h₀ : (L 0).IsStart p l) (h₁ : (L 1).IsStart p l')
    (hslide : WordIsotopic ((L 0).endsAt p) (levelEnds S.top (L 0).top) ((L 0).wordFrom p l)
      (edgeWord L (fun _ => p) ++ (L 1).wordFrom p l')) :
    ∀ {A : List S.EventNode} {q : ℝ → ℝ}, Continuous q → (∀ t, -1 ≤ q t) →
      (∀ t, (L t).height '' {a | a ∈ A} ⊆ Ioo (q t) p ∧ q t ≤ p) →
      (∀ t, A.Pairwise fun a b => (L t).height a < (L t).height b) →
      (∀ t c, c ∉ A → (L t).height c ∉ Icc (q t) p) →
      (L 0).IsStart (q 0) (A ++ l) → (L 1).IsStart (q 1) (A ++ l') →
      (A = [] → q = fun _ => q 0) →
      WordIsotopic ((L 0).endsAt (q 0)) (levelEnds S.top (L 0).top)
        ((L 0).wordFrom (q 0) (A ++ l)) (edgeWord L q ++ (L 1).wordFrom (q 1) (A ++ l'))
  | [], q, _, _, hin, _, hfree, s₀, s₁, hc => by
    rw [hc rfl] at hin hfree s₁ ⊢
    exact hF.wordIsotopic_wordFrom_lower hL (hin 0).2 (fun t c => hfree t c List.not_mem_nil)
      s₀ h₀ s₁ h₁ hslide
  | a :: A, q, hq, hlo, hin, hA, hfree, s₀, s₁, _ => by
    have ha : ∀ t, q t < (L t).height a ∧ (L t).height a < p := fun t =>
      (hin t).1 ⟨a, List.mem_cons_self, rfl⟩
    have hAt : ∀ t, ∀ b ∈ A, (L t).height a < (L t).height b ∧ (L t).height b < p := fun t b hb =>
      ⟨(List.pairwise_cons.1 (hA t)).1 b hb, ((hin t).1 ⟨b, List.mem_cons_of_mem _ hb, rfl⟩).2⟩
    -- the cut after the first event
    obtain ⟨c, hcont, hcut, hc⟩ : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ t, (L t).height a < c t ∧
        c t ≤ p ∧ ∀ b ∈ A, c t < (L t).height b) ∧ (A = [] → c = fun _ => c 0) := by
      cases A with
      | nil => exact ⟨fun _ => p, continuous_const, fun t => ⟨(ha t).2, le_rfl, by simp⟩, by simp⟩
      | cons d A =>
        refine ⟨fun t => ((L t).height a + (L t).height d) / 2,
          ((hF.continuous_height a).add (hF.continuous_height d)).div_const _, fun t => ?_, by simp⟩
        obtain ⟨h₁, h₂⟩ := hAt t d List.mem_cons_self
        refine ⟨by linarith, by linarith, fun b hb => ?_⟩
        have : (L t).height d ≤ (L t).height b := by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact le_rfl
          · exact ((List.pairwise_cons.1 (List.pairwise_cons.1 (hA t)).2).1 b hb).le
        linarith
    have s₀₀ := h₀.lt_one
    have hS : ∀ t, (L t).IsSlab a (q t) (c t) ∧ c t < 1 := fun t => by
      refine ⟨⟨?_, (hcut t).2.1.trans s₀₀.le, (ha t).1, (hcut t).1, fun b hb => ?_⟩,
        (hcut t).2.1.trans_lt s₀₀⟩
      · exact hlo t
      · by_contra hne
        by_cases hbA : b ∈ A
        · exact ((hcut t).2.2 b hbA).not_ge hb.2
        · exact hfree t b (by simp [hne, hbA]) ⟨hb.1, hb.2.trans (hcut t).2.1⟩
    have start : ∀ t l, (L t).IsStart (q t) (a :: (A ++ l)) → (L t).IsStart p l →
        (L t).IsStart (c t) (A ++ l) := fun t l s s' =>
      ⟨s.neg_one_le.trans ((ha t).1.trans (hcut t).1).le, (hS t).2,
        (List.pairwise_cons.1 s.sorted).2, fun b hb => (List.mem_append.1 hb).elim ((hcut t).2.2 b)
          fun hb => (hcut t).2.1.trans_lt (s'.lt_height b hb),
        fun b hb => by
          by_cases hba : b = a
          · exact hba ▸ (hcut t).1
          · exact (s.height_lt b (by simp [hba, List.mem_append.not.1 hb])).trans
              ((ha t).1.trans (hcut t).1)⟩
    have c₀ := start 0 l s₀ h₀
    have c₁ := start 1 l' s₁ h₁
    have ih := IsFamily.wordIsotopic_wordFrom_append h₀ h₁ hslide hcont
      (fun t => (hlo t).trans ((ha t).1.trans (hcut t).1).le)
      (fun t => ⟨fun _ ⟨b, hb, e⟩ => e ▸ ⟨(hcut t).2.2 b hb, (hAt t b hb).2⟩, (hcut t).2.1⟩)
      (fun t => (List.pairwise_cons.1 (hA t)).2)
      (fun t b hb h => by
        by_cases hba : b = a
        · exact (hcut t).1.not_ge (hba ▸ h.1)
        · exact hfree t b (by simp [hba, hb]) ⟨((ha t).1.trans (hcut t).1).le.trans h.1, h.2⟩)
      c₀ c₁ hc
    have sl := hF.wordIsotopic_slabWord hL (fun t => (hS t).1) hq hcont fun t => (hS t).2
    have e₀ := (s₀.wordIsotopic_wordFrom_cons (hL 0) c₀ (hcut 0).1)
    have e₁ := (s₁.wordIsotopic_wordFrom_cons (hL 1) c₁ (hcut 1).1)
    have p₁ := c₁.isPath_wordFrom (hL 1)
    rw [hF.top_eq 1] at p₁ e₁
    have k₁ := ih.appendLeft ((hL 0).isPath_slabWord (hS 0).1 (hS 0).2)
    have k₂ := sl.appendRight p₁
    have hpath := hF.isPath_edgeWord hL hq (fun k t => hF.across_below_eq hL (fun t =>
        (hS t).1) k t)
      fun t => (hS t).1.height_ne (left_mem_Icc.2 ((ha t).1.trans (hcut t).1).le) (ha t).1.ne
    have k₃ := e₁.symm.appendLeft hpath
    simp only [List.append_assoc] at k₂
    exact e₀.trans (k₁.trans (k₂.trans k₃))

end Band

/-- When two events pass in height the word is kept if they slide in short windows. -/
theorem IsFamily.wordIsotopic_word_of_isPairSlide {L : ℝ → Layout S} (hF : IsFamily L)
    (hL : ∀ t, (L t).IsAdmissible) {a b : S.EventNode} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hm : (L τ).IsMeeting a b) (hR : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → (L t).IsRegular)
    (hab : (L 0).height a < (L 0).height b) (hba : (L 1).height b < (L 1).height a)
    (hwin : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 (τ, τ), x.1 < τ → τ < x.2 →
      (∀ t ∈ Ico x.1 τ, (L t).height a < (L t).height b) →
      (∀ t ∈ Ioc τ x.2, (L t).height b < (L t).height a) →
        IsPairSlide L a b x.1 x.2 ((L τ).height a - w) ((L τ).height a + w)) :
    WordIsotopic (levelEnds S.bottom (L 0).bottom) (levelEnds S.top (L 0).top)
      (L 0).word (L 1).word := by
  set h := (L τ).height a with hh
  have hh' := (hL τ).height_mem a
  -- the window
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ w in 𝓝[>] (0 : ℝ), w < x := fun hx =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)
  obtain ⟨w, hwin, hw, hwfar, hwlo, hwhi⟩ := (hwin.and <| (eventually_mem_nhdsWithin (s := Ioi
      (0 : ℝ))).and <|
    (eventually_all.2 fun c : {c // c ≠ a ∧ c ≠ b} => small (x := |(L τ).height c.1 - h|)
      (abs_pos.2 (sub_ne_zero.2 (hm.height_ne c.2.1 c.2.2)))).and <|
    (small (x := h + 1) (by linarith [hh'.1])).and (small (x := 1 - h)
        (by linarith [hh'.2]))).exists
  rw [mem_Ioi] at hw
  set p := h - w with hp
  set q := h + w with hq
  -- the times round the meeting
  have cont := hF.continuous_height
  have lt_near : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f τ < g τ →
      ∀ᶠ t in 𝓝 τ, f t < g t := fun hf hg hlt => (isOpen_lt hf hg).mem_nhds hlt
  have n₁ : ∀ᶠ t in 𝓝 τ, (p < (L t).height a ∧ (L t).height a < q) ∧
      (p < (L t).height b ∧ (L t).height b < q) := by
    have e := hm.height_eq
    exact ((lt_near continuous_const (cont a) (by linarith)).and
      (lt_near (cont a) continuous_const (by linarith))).and
      ((lt_near continuous_const (cont b) (by linarith)).and
      (lt_near (cont b) continuous_const (by linarith)))
  have n₂ : ∀ᶠ t in 𝓝 τ, ∀ c : {c // c ≠ a ∧ c ≠ b},
      ((L τ).height c.1 < h → (L t).height c.1 < p) ∧
        (h < (L τ).height c.1 → q < (L t).height c.1) := eventually_all.2 fun c => by
    have := hwfar c
    rcases (hm.height_ne c.2.1 c.2.2).lt_or_gt with hlt | hlt
    · rw [abs_of_neg (sub_neg.2 hlt)] at this
      filter_upwards [lt_near (cont c.1) continuous_const (show (L τ).height c.1 < p by linarith)]
        with t ht
      exact ⟨fun _ => ht, fun h' => absurd hlt h'.not_gt⟩
    · rw [abs_of_pos (sub_pos.2 hlt)] at this
      filter_upwards [lt_near continuous_const (cont c.1) (show q < (L τ).height c.1 by linarith)]
        with t ht
      exact ⟨fun h' => absurd hlt h'.not_gt, fun _ => ht⟩
  have n₃ : ∀ᶠ t in 𝓝 τ, ∀ c d, (L τ).height c < (L τ).height d →
      (L t).height c < (L t).height d := eventually_all.2 fun c => eventually_all.2 fun d => by
    by_cases hcd : (L τ).height c < (L τ).height d
    · filter_upwards [lt_near (cont c) (cont d) hcd] with t ht _ using ht
    · exact .of_forall fun t h' => absurd h' hcd
  obtain ⟨r₁, hr₁, near₁⟩ := Metric.eventually_nhds_iff.1 (n₁.and (n₂.and n₃))
  obtain ⟨r₂, hr₂, near₂⟩ := Metric.eventually_nhds_iff.1 hwin
  obtain ⟨r, hr, hlim⟩ : ∃ r, 0 < r ∧ r < r₁ ∧ r < r₂ ∧ r < τ ∧ r < 1 - τ := by
    refine ⟨min (min r₁ r₂) (min τ (1 - τ)) / 2, ?_, ?_⟩
    · have := hτ.1; have := sub_pos.2 hτ.2; positivity
    · have := hτ.1; have := sub_pos.2 hτ.2
      have h₁ := min_le_left (min r₁ r₂) (min τ (1 - τ))
      have h₂ := min_le_right (min r₁ r₂) (min τ (1 - τ))
      have h₃ := min_le_left r₁ r₂
      have h₄ := min_le_right r₁ r₂
      have h₅ := min_le_left τ (1 - τ)
      have h₆ := min_le_right τ (1 - τ)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨l₁, l₂, l₃, l₄⟩ := hlim
  set t₀ := τ - r with ht₀
  set t₁ := τ + r with ht₁
  -- outside them the word does not change
  have regular : ∀ {s s'}, s ≤ s' → 0 ≤ s → s' ≤ 1 → (s' < τ ∨ τ < s) →
      ∀ u, (Layout.between L s s' u).IsRegular := fun hss h0 h1 hne u => by
    obtain ⟨t, ht, e⟩ := between_eq L hss u
    rw [e]
    refine hR t ⟨h0.trans ht.1, ht.2.trans h1⟩ fun e => ?_
    subst e
    rcases hne with h' | h' <;> linarith [ht.1, ht.2]
  have R₀ := regular (s := 0) (s' := t₀) (by linarith) le_rfl (by linarith) (.inl (by linarith))
  have R₁ := regular (s := t₁) (s' := 1) (by linarith) (by linarith) le_rfl (.inr (by linarith))
  have w₀ := (hF.between (t₀ := 0) (t₁ := t₀)).wordIsotopic_word (fun _ => hL _) R₀
  have w₁ := (hF.between (t₀ := t₁) (t₁ := 1)).wordIsotopic_word (fun _ => hL _) R₁
  have before : ∀ t ∈ Ico 0 τ, (L t).height a < (L t).height b := fun t ht => by
    have R := regular (s := 0) (s' := t) ht.1 le_rfl (ht.2.le.trans hτ.2.le) (.inl ht.2)
    simpa using ((hF.between (t₀ := 0) (t₁ := t)).height_lt_iff R a b 1).2 (by simpa using hab)
  have after : ∀ t ∈ Ioc τ 1, (L t).height b < (L t).height a := fun t ht => by
    have R := regular (s := t) (s' := 1) ht.2 (hτ.1.le.trans ht.1.le) le_rfl (.inr ht.1)
    simpa using ((hF.between (t₀ := t) (t₁ := 1)).height_lt_iff R b a 1).1 (by simpa using hba)
  have a₀ := before t₀ ⟨by linarith, by linarith⟩
  have a₁ := after t₁ ⟨by linarith, by linarith⟩
  simp only [between_zero, between_one, hF.bottom_eq t₁, hF.top_eq t₁] at w₀ w₁
  refine w₀.trans (WordIsotopic.trans ?_ w₁)
  -- inside
  set G := Layout.between L t₀ t₁ with hG
  have hGF : IsFamily G := hF.between
  have hGL : ∀ s, (G s).IsAdmissible := fun _ => hL _
  have hGt : ∀ s, ∃ t, dist t τ < r₁ ∧ G s = L t := fun s => by
    obtain ⟨t, ht, e⟩ := between_eq L (show t₀ ≤ t₁ by linarith) s
    exact ⟨t, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2], e⟩
  have slide : IsPairSlide L a b t₀ t₁ p q := near₂ (y := (t₀, t₁))
    (by simp [Prod.dist_eq, ht₀, ht₁, abs_of_pos hr, l₂]) (by linarith) (by linarith)
    (fun t ht => before t ⟨by linarith [ht.1], ht.2⟩) fun t ht => after t ⟨ht.1, by linarith [ht.2]⟩
  have listed : ∀ P : S.EventNode → Prop, (∀ c, P c → c ≠ a ∧ c ≠ b) →
      ∃ A : List S.EventNode, (∀ c, c ∈ A ↔ P c) ∧
        ∀ s, A.Pairwise fun c d => (G s).height c < (G s).height d := by
    intro P hP
    classical
    refine ⟨(L τ).eventOrder.filter fun c => decide (P c), fun c => by
      simp [eventOrder], fun s => ?_⟩
    obtain ⟨t, ht, e⟩ := hGt s
    refine ((List.pairwise_mergeSort (le := fun c d => decide ((L τ).height c ≤ (L τ).height d))
      (fun a b c => by simpa using le_trans) (fun a b => by simpa using le_total _ _) _).and
      ((List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _))).filter _ |>.imp_of_mem
        fun {c d} hc _ hcd => ?_
    rw [e]
    refine (near₁ ht).2.2 c d (lt_of_le_of_ne (by simpa using hcd.1) fun e' => ?_)
    have hc' := hP c (by simpa using (List.mem_filter.1 hc).2)
    rcases hm.eq_or_mem c d e' with h' | ⟨h' | h', -⟩
    exacts [hcd.2 h', hc'.1 h', hc'.2 h']
  obtain ⟨A, hA, hAs⟩ := listed (fun c => (L τ).height c < h) fun c hc =>
    ⟨fun e => by simp [e, hh] at hc, fun e => by simp [e, hh, hm.height_eq] at hc⟩
  obtain ⟨B, hB, hBs⟩ := listed (fun c => h < (L τ).height c) fun c hc =>
    ⟨fun e => by simp [e, hh] at hc, fun e => by simp [e, hh, hm.height_eq] at hc⟩
  -- the positions in the window
  have pos : ∀ s, (p < (G s).height a ∧ (G s).height a < q) ∧
      (p < (G s).height b ∧ (G s).height b < q) ∧ (∀ c ∈ A, (G s).height c < p) ∧
      (∀ c ∈ B, q < (G s).height c) ∧ ∀ c, c ≠ a → c ≠ b → c ∈ A ∨ c ∈ B := fun s => by
    obtain ⟨t, ht, e⟩ := hGt s
    obtain ⟨⟨ka, kb⟩, k₂, -⟩ := near₁ ht
    rw [e]
    refine ⟨ka, kb, fun c hc => ?_, fun c hc => ?_, fun c ca cb => ?_⟩
    · rw [hA] at hc
      exact (k₂ ⟨c, fun e' => by simp [e', hh] at hc,
        fun e' => by simp [e', hh, hm.height_eq] at hc⟩).1 hc
    · rw [hB] at hc
      exact (k₂ ⟨c, fun e' => by simp [e', hh] at hc,
        fun e' => by simp [e', hh, hm.height_eq] at hc⟩).2 hc
    · rw [hA, hB]
      exact (hm.height_ne ca cb).lt_or_gt
  have sB : ∀ s, (G s).IsStart q B := fun s => ⟨by linarith, by linarith, hBs s, (pos s).2.2.2.1,
    fun c hc => by
      by_cases ca : c = a
      · exact ca ▸ (pos s).1.2
      by_cases cb : c = b
      · exact cb ▸ (pos s).2.1.2
      exact ((pos s).2.2.1 c (((pos s).2.2.2.2 c ca cb).resolve_right hc)).trans (by linarith)⟩
  -- one time
  have one : ∀ s {x y}, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) → (G s).height x < (G s).height y →
      (G s).IsStart (-1) (A ++ x :: y :: B) ∧ (G s).IsStart p (x :: y :: B) ∧
      WordIsotopic ((G s).endsAt p) (levelEnds S.top (G s).top) ((G s).wordFrom p (x :: y :: B))
        ((G s).pairWord x y p q ++ (G s).wordFrom q B) := fun s x y hxy hlt => by
    obtain ⟨ka, kb, kA, kB, kc⟩ := pos s
    have kx : p < (G s).height x ∧ (G s).height x < q := by rcases hxy with ⟨rfl, -⟩ | ⟨rfl,
        -⟩ <;> assumption
    have ky : p < (G s).height y ∧ (G s).height y < q := by rcases hxy with ⟨-, rfl⟩ | ⟨-,
        rfl⟩ <;> assumption
    have other : ∀ c, c ≠ x → c ≠ y → c ∈ A ∨ c ∈ B := fun c cx cy => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [kc c cx cy, kc c cy cx]
    have sy : (G s).IsStart (((G s).height x + (G s).height y) / 2) (y :: B) :=
      ⟨by linarith, by linarith, List.pairwise_cons.2 ⟨fun c hc => ky.2.trans (kB c hc), hBs s⟩,
        List.forall_mem_cons.2 ⟨by linarith, fun c hc => by linarith [kB c hc]⟩, fun c hc => by
          by_cases cx : c = x
          · subst cx; linarith
          · have := kA c ((other c cx fun e => hc (by simp [e])).resolve_right fun h' =>
              hc (List.mem_cons_of_mem _ h'))
            linarith⟩
    have sx : (G s).IsStart p (x :: y :: B) :=
      ⟨by linarith, by linarith, List.pairwise_cons.2 ⟨List.forall_mem_cons.2
        ⟨hlt, fun c hc => kx.2.trans (kB c hc)⟩, sy.sorted⟩,
        List.forall_mem_cons.2 ⟨kx.1, List.forall_mem_cons.2 ⟨ky.1, fun c hc =>
            by linarith [kB c hc]⟩⟩,
        fun c hc => kA c ((other c (fun e => hc (by simp [e])) fun e => hc
            (by simp [e])).resolve_right
          fun h' => hc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')))⟩
    refine ⟨⟨le_rfl, by norm_num, List.pairwise_append.2 ⟨hAs s, sx.sorted, fun c hc d hd =>
      (kA c hc).trans (sx.lt_height d hd)⟩, fun c _ => ((hGL s).height_mem c).1,
      fun c hc => absurd ?_ hc⟩, sx, ?_⟩
    · by_cases cx : c = x
      · simp [cx]
      by_cases cy : c = y
      · simp [cy]
      rcases other c cx cy with h' | h' <;> simp [h']
    · have e₁ := sx.wordIsotopic_wordFrom_cons (hGL s) sy (by linarith)
      have e₂ := (sy.wordIsotopic_wordFrom_cons (hGL s) (sB s) ky.2).appendLeft
        ((hGL s).isPath_slabWord (sx.isSlab sy (by linarith)) sy.lt_one)
      simpa [pairWord, List.append_assoc] using e₁.trans e₂
  obtain ⟨top₀, sp₀, d₀⟩ := one 0 (.inl ⟨rfl, rfl⟩) (by simpa [hG] using a₀)
  obtain ⟨top₁, sp₁, d₁⟩ := one 1 (.inr ⟨rfl, rfl⟩) (by simpa [hG] using a₁)
  have tb := hGF.wordIsotopic_wordFrom hGL continuous_const sB
  have pb := (sB 1).isPath_wordFrom (hGL 1)
  rw [hGF.top_eq 1] at d₁ pb
  have hfree : ∀ s c, (G s).height c ≠ p := fun s c e => by
    obtain ⟨ka, kb, kA, kB, kc⟩ := pos s
    by_cases ca : c = a
    · exact ka.1.ne (ca ▸ e).symm
    by_cases cb : c = b
    · exact kb.1.ne (cb ▸ e).symm
    rcases kc c ca cb with h' | h'
    · exact (kA c h').ne e
    · linarith [kB c h']
  have slide' : WordIsotopic ((G 0).endsAt p) ((G 1).endsAt q)
      ((G 0).pairWord a b p q ++ edgeWord G fun _ => q)
      (edgeWord G (fun _ => p) ++ (G 1).pairWord b a p q) := by
    simpa [IsPairSlide, hG] using slide
  have pp : IsPath ((G 0).endsAt p) ((G 0).pairWord a b p q) ((G 0).endsAt q) := by
    have m : ((G 0).height a + (G 0).height b) / 2 < 1 := by
      linarith [((hGL 0).height_mem a).2, ((hGL 0).height_mem b).2]
    have a₀' : (G 0).height a < (G 0).height b := by simpa [hG] using a₀
    have sy : (G 0).IsStart (((G 0).height a + (G 0).height b) / 2) (b :: B) :=
      ⟨by linarith [(pos 0).1.1], m, (List.pairwise_cons.1 sp₀.sorted).2,
        List.forall_mem_cons.2 ⟨by linarith, fun c hc => by linarith [(pos 0).2.2.2.1 c hc,
            (pos 0).1.2, (pos 0).2.1.2]⟩,
        fun c hc => by
          by_cases ca : c = a
          · subst ca; linarith
          · linarith [sp₀.height_lt c (by simp_all), (pos 0).1.1]⟩
    exact ((hGL 0).isPath_slabWord (sp₀.isSlab sy (by linarith)) m).append
      ((hGL 0).isPath_slabWord (sy.isSlab (sB 0) (pos 0).2.1.2) (by linarith))
  have mid : WordIsotopic ((G 0).endsAt p) (levelEnds S.top (G 0).top)
      ((G 0).wordFrom p (a :: b :: B))
      (edgeWord G (fun _ => p) ++ (G 1).wordFrom p (b :: a :: B)) := by
    have k₁ := tb.appendLeft pp
    have k₂ := slide'.appendRight pb
    have k₃ := d₁.symm.appendLeft (hGF.isPath_edgeWord hGL (p := fun _ => p) continuous_const
      (fun k t => hGF.across_iff_of_free sp₀.neg_one_le sp₀.lt_one
        (fun s c h => hfree s c (le_antisymm h.2 h.1)) (left_mem_Icc.2 le_rfl) k t) hfree)
    simp only [List.append_assoc] at k₂ k₃
    exact d₀.trans (k₁.trans (k₂.trans k₃))
  have all := hGF.wordIsotopic_wordFrom_append hGL sp₀ sp₁ mid (A := A) (q := fun _ => -1)
    continuous_const (fun _ => le_rfl)
    (fun s => ⟨fun _ ⟨c, hc, e⟩ => e ▸ ⟨((hGL s).height_mem c).1, (pos s).2.2.1 c hc⟩, by linarith⟩)
    hAs (fun s c hc hmem => by
      obtain ⟨ka, kb, kA, kB, kc⟩ := pos s
      by_cases ca : c = a
      · exact ka.1.not_ge (ca ▸ hmem.2)
      by_cases cb : c = b
      · exact kb.1.not_ge (cb ▸ hmem.2)
      linarith [kB c ((kc c ca cb).resolve_left hc), hmem.2])
    top₀ top₁ fun _ => rfl
  have hb₁ : (G 1).endsAt (-1) = (G 0).endsAt (-1) := by
    rw [(hGL 0).endsAt_neg_one, (hGL 1).endsAt_neg_one, hGF.bottom_eq 1]
  have pA := top₁.isPath_wordFrom (hGL 1)
  rw [hb₁, hGF.top_eq 1] at pA
  have := all.trans ((hGF.wordIsotopic_edgeWord_bottom hGL).appendRight pA)
  rw [(hGL 0).endsAt_neg_one, ← top₀.eventOrder_eq (hGL 0), ← top₁.eventOrder_eq (hGL 1)] at this
  simpa [word, hG, hF.bottom_eq t₀, hF.top_eq t₀] using this

end Layout

end Canon.Skein.RibbonLevel

end
