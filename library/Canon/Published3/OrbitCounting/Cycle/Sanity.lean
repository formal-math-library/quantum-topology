/-
Tests for the end of a cycle of the orbit counting algorithm.
-/
import Canon.Published3.OrbitCounting.Cycle
import Canon.Published3.OrbitCounting.IntervalPairing.Sanity
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring

/-!
# Tests for the end of a cycle of the orbit counting algorithm
-/

namespace Published3.OrbitCounting.CycleSanity

open IntervalPairing IntervalPairingSanity

/-- The orbits of some pairings. -/
def Joined (P : Multiset IntervalPairing) : ℤ → ℤ → Prop :=
  Relation.EqvGen fun x y => ∃ g ∈ P, x ∈ g.domain ∧ y = g.map x

theorem joined_equivalence (P : Multiset IntervalPairing) : Equivalence (Joined P) :=
  Relation.EqvGen.is_equivalence _

theorem joined_of_partner {P : Multiset IntervalPairing} {g : IntervalPairing} (hg : g ∈ P)
    {x y : ℤ} (h : Partner g x y) : Joined P x y := by
  rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact .rel _ _ ⟨g, hg, hx, rfl⟩
  · exact .symm _ _ (.rel _ _ ⟨g, hg, hy, rfl⟩)

theorem joined_le {P : Multiset IntervalPairing} {R : ℤ → ℤ → Prop} (hR : Equivalence R)
    (h : ∀ g ∈ P, ∀ x ∈ g.domain, R x (g.map x)) {x y : ℤ} (hxy : Joined P x y) : R x y := by
  induction hxy with
  | rel x y hxy =>
    obtain ⟨g, hg, hx, rfl⟩ := hxy
    exact h g hg x hx
  | refl x => exact hR.refl x
  | symm x y _ ih => exact hR.symm ih
  | trans x y z _ _ ih ih' => exact hR.trans ih ih'

/-- If a relation contains the partners under `g`, then it contains those under `h` exactly when it
contains those under the results of its transmission. -/
theorem partners_iff_of_isTransmitted {g h k : IntervalPairing} (hk : IsTransmitted g h k)
    {R : ℤ → ℤ → Prop} (hR : Equivalence R) (hg : ∀ x ∈ g.domain, R x (g.map x)) :
    (∀ x ∈ h.domain, R x (h.map x)) ↔ ∀ x ∈ k.domain, R x (k.map x) := by
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    (∀ x ∈ a.domain, R x (a.map x)) ↔ ∀ x ∈ k.domain, R x (k.map x)) hk.1 Iff.rfl ?_
  rintro a b ⟨hr, rfl⟩ - ih
  refine Iff.trans ⟨fun h x hx => ?_, fun h x hx => ?_⟩ ih
  · rcases (partner_transmit hr).1 (Or.inl ⟨hx, rfl⟩) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hR.trans (h _ h1) (h3 ▸ hR.symm (hg _ h2))
    · exact hR.symm (hR.trans (h _ h1) (h3 ▸ hR.symm (hg _ h2)))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq (hr (map_mem_range hx))
    rcases (partner_transmit hr).2 (Or.inl ⟨hx, hz, hzx.symm⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hR.trans (h2 ▸ h _ h1) (hzx ▸ hg _ hz)
    · exact hR.trans (hR.symm (h2 ▸ h _ h1)) (hzx ▸ hg _ hz)

/-- The transmissions keep the orbits. -/
theorem joined_transmitted {g : IntervalPairing} {P R : Multiset IntervalPairing}
    (h : Multiset.Rel (IsTransmitted g) P R) : Joined (g ::ₘ P) = Joined (g ::ₘ R) := by
  have hP := joined_equivalence (g ::ₘ P)
  have hR := joined_equivalence (g ::ₘ R)
  have hgP : ∀ x ∈ g.domain, Joined (g ::ₘ P) x (g.map x) := fun x hx =>
    .rel _ _ ⟨g, Multiset.mem_cons_self _ _, hx, rfl⟩
  have hgR : ∀ x ∈ g.domain, Joined (g ::ₘ R) x (g.map x) := fun x hx =>
    .rel _ _ ⟨g, Multiset.mem_cons_self _ _, hx, rfl⟩
  funext x y
  refine propext ⟨joined_le hR fun k hk => ?_, joined_le hP fun k hk => ?_⟩
  · rcases Multiset.mem_cons.1 hk with rfl | hk
    · exact hgR
    · obtain ⟨l, hl, hkl⟩ := Multiset.exists_mem_of_rel_of_mem h hk
      exact (partners_iff_of_isTransmitted hkl hR hgR).2 fun x hx =>
        .rel _ _ ⟨l, Multiset.mem_cons_of_mem hl, hx, rfl⟩
  · rcases Multiset.mem_cons.1 hk with rfl | hk
    · exact hgP
    · obtain ⟨l, hl, hkl⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 h) hk
      exact (partners_iff_of_isTransmitted hkl hP hgP).1 fun x hx =>
        .rel _ _ ⟨l, Multiset.mem_cons_of_mem hl, hx, rfl⟩

/-- The truncation keeps the orbits of the numbers that are left. -/
theorem joined_truncate {g : IntervalPairing} {R : Multiset IntervalPairing} {n : ℤ}
    (hg : g.low < g.high) (hr : g.reversing = true → Disjoint g.domain g.range)
    (hn : g.high ≤ n + 1) (hR : ∀ h ∈ R, ∀ x ∈ h.range, x ≤ n) {x y : ℤ} (hx : x ≤ n) (hy : y ≤ n) :
    Joined (g ::ₘ R) x y ↔ Joined (g.truncate n ::ₘ R) x y := by
  have hT := joined_equivalence (g.truncate n ::ₘ R)
  constructor
  · let f (x : ℤ) : ℤ := if x ≤ n then x else if g.reversing then g.low + g.high + g.width - 1 - x
      else n - (n - x) % (g.high - g.low)
    have hf (x : ℤ) (hx : x ≤ n) : f x = x := if_pos hx
    intro h
    rw [← hf x hx, ← hf y hy]
    refine joined_le (R := fun x y => Joined (g.truncate n ::ₘ R) (f x) (f y)) (hT.comap f)
      (fun k hk u hu => ?_) h
    rcases Multiset.mem_cons.1 hk with rfl | hk
    · have hu' := Finset.mem_Ico.1 hu
      have h1 : k.reversing = true → u < k.high := fun hk' => by
        by_contra h1
        exact Finset.disjoint_left.1 (hr hk') hu (Finset.mem_Ico.2 ⟨not_lt.1 h1, by omega⟩)
      by_cases h2 : k.map u ≤ n
      · have h3 : u ≤ n := by
          simp only [map] at h2
          split_ifs at h2 with h4
          · have := h1 h4
            omega
          · omega
        rw [hf u h3, hf _ h2]
        exact joined_of_partner (Multiset.mem_cons_self _ _)
          (partner_truncate.2 (Or.inl ⟨hu, rfl, h2⟩))
      · have h3 : f (k.map u) = f u := by
          cases h4 : k.reversing with
          | true =>
            have h5 : u ≤ n := by
              have := h1 h4
              omega
            simp only [f, h4, if_true, if_neg h2, if_pos h5]
            simp [map, h4]
          | false =>
            have h5 : k.map u = u + (k.high - k.low) := by simp [map, h4]
            have h6 : (n - (u + (k.high - k.low))) % (k.high - k.low) =
                (n - u) % (k.high - k.low) := by
              rw [← sub_sub, Int.sub_emod_right]
            simp only [f, h4, Bool.false_eq_true, if_false, if_neg h2]
            rw [h5, h6]
            split_ifs with h7
            · rw [Int.emod_eq_of_lt (by omega) (by omega), sub_sub_cancel]
            · rfl
        rw [h3]
        exact hT.refl _
    · obtain ⟨v, hv, huv⟩ := exists_le_range hu
      rw [hf _ (huv.trans (hR k hk v hv)), hf _ (hR k hk _ (map_mem_range hu))]
      exact .rel _ _ ⟨k, Multiset.mem_cons_of_mem hk, hu, rfl⟩
  · refine joined_le (joined_equivalence _) fun k hk u hu => ?_
    rcases Multiset.mem_cons.1 hk with rfl | hk
    · refine joined_of_partner (Multiset.mem_cons_self _ _) ?_
      exact (partner_truncate.1 (Or.inl ⟨hu, rfl⟩)).imp (fun h => ⟨h.1, h.2.1⟩)
        fun h => ⟨h.1, h.2.1⟩
    · exact .rel _ _ ⟨k, Multiset.mem_cons_of_mem hk, hu, rfl⟩

theorem width_of_isTransmitted {g h k : IntervalPairing} (hk : IsTransmitted g h k) :
    k.width = h.width :=
  Relation.ReflTransGen.head_induction_on (motive := fun a _ => k.width = a.width) hk.1 rfl
    fun hab _ ih => ih.trans (hab.2 ▸ rfl)

theorem width_pos_of_isTransmitted {g h k : IntervalPairing} (hk : IsTransmitted g h k) :
    0 < k.width := by
  by_contra hw
  refine hk.2 fun x hx => ?_
  rw [range, Finset.mem_Ico] at hx
  omega

/-- The transmission does not move numbers beyond the range of `g`. -/
theorem top_of_isTransmitted {g h k : IntervalPairing} (hk : IsTransmitted g h k)
    (hh : h.high + h.width ≤ g.high + g.width) : k.high + k.width ≤ g.high + g.width := by
  revert hh
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    a.high + a.width ≤ g.high + g.width → k.high + k.width ≤ g.high + g.width) hk.1 id ?_
  rintro a b ⟨hr, rfl⟩ hb ih ha
  refine ih ?_
  have h1 := g.low_le_high
  have h2 := a.low_le_high
  have hw : k.width = (g.transmit a).width := width_of_isTransmitted ⟨hb, hk.2⟩
  change k.width = a.width at hw
  have hw' := width_pos_of_isTransmitted hk
  have h3 := Finset.mem_Ico.1 (hr (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  simp only [transmit, between]
  split_ifs <;> omega

/-- A pairing that is transmitted no longer reaches the greatest number. -/
theorem top_lt_of_isTransmitted {g h k : IntervalPairing} (hk : IsTransmitted g h k)
    (hh : h.high + h.width < g.high + g.width ∨
      h.high + h.width = g.high + g.width ∧ h.width ≤ g.width) :
    k.high + k.width < g.high + g.width := by
  refine (top_of_isTransmitted hk (by omega)).lt_of_ne fun h1 => hk.2 fun x hx => ?_
  have hw := width_of_isTransmitted hk
  have hw' := width_pos_of_isTransmitted hk
  have h2 : h.width ≤ g.width := by
    rcases Relation.ReflTransGen.cases_head hk.1 with rfl | ⟨c, ⟨hr, -⟩, -⟩
    · omega
    · have h3 := Finset.mem_Ico.1 (hr (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
      have h4 := Finset.mem_Ico.1 (hr (x := h.high + h.width - 1)
        (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
      omega
  rw [range, Finset.mem_Ico] at hx ⊢
  omega

variable {P Q : Multiset IntervalPairing}

/-- The maximal pairing `g` is truncated at some number `n`, the others do not reach beyond `n`, and
what is empty then is left out. -/
theorem exists_eq_filter (h : IsCycleEnd P Q) : ∃ g ∈ P, ∃ R n,
    (∀ h ∈ P, h.high + h.width ≤ g.high + g.width) ∧ g.low < g.high ∧
      (g.reversing = true → Disjoint g.domain g.range) ∧
        Multiset.Rel (IsTransmitted g) (P.erase g) R ∧ (∀ h ∈ R, ∀ x ∈ h.range, x ≤ n) ∧
          g.high ≤ n + 1 ∧ n + 1 < g.high + g.width ∧
            Q = (g.truncate n ::ₘ R).filter fun k => 0 < k.width := by
  obtain ⟨g, hg, hmax, hw, hlow, hrev, R, hR, hQ⟩ := h
  have hR' : R.filter (fun k => 0 < k.width) = R := Multiset.filter_eq_self.2 fun k hk => by
    obtain ⟨l, -, hlk⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 hR) hk
    exact width_pos_of_isTransmitted hlk
  have ht (n : ℤ) : (g.truncate n).width = min g.width (n + 1 - g.high).toNat := rfl
  have hmax' : ∀ h ∈ P, h.high + h.width ≤ g.high + g.width := fun h hh => by
    have := hmax h hh
    omega
  rcases hQ with ⟨n, ⟨k, hk, hkn⟩, hn, hgn, rfl⟩ | ⟨hn, rfl⟩
  · obtain ⟨l, hl, hlk⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 hR) hk
    have h1 := top_lt_of_isTransmitted hlk (hmax l (Multiset.mem_of_mem_erase hl))
    have h2 := Finset.mem_Ico.1 hkn
    refine ⟨g, hg, R, n, hmax', hlow, hrev, hR, hn, by omega, by omega, ?_⟩
    rw [Multiset.filter_cons_of_pos _ (by rw [ht]; omega), hR']
  · refine ⟨g, hg, Q, g.high - 1, hmax', hlow, hrev, hR, fun h hh x hx =>
      Int.le_sub_one_of_lt (hn h hh x hx), by omega, by omega, ?_⟩
    rw [Multiset.filter_cons_of_neg _ (by rw [ht]; omega), hR']

/-- At most one pairing is lost. -/
theorem card_eq_or (h : IsCycleEnd P Q) :
    Multiset.card Q = Multiset.card P ∨ Multiset.card Q + 1 = Multiset.card P := by
  obtain ⟨g, hg, -, -, -, -, R, hR, hQ⟩ := h
  rw [← Multiset.cons_erase hg, Multiset.card_cons, Multiset.card_eq_card_of_rel hR]
  rcases hQ with ⟨n, -, -, -, rfl⟩ | ⟨-, rfl⟩
  · exact .inl (Multiset.card_cons _ _)
  · exact .inr rfl

/-- The pairings that are left are not empty, and altogether they are shorter. -/
theorem width_lt (h : IsCycleEnd P Q) :
    (∀ k ∈ Q, 0 < k.width) ∧ (Q.map width).sum < (P.map width).sum := by
  obtain ⟨g, hg, R, n, -, -, -, hR, -, hgn, hn, rfl⟩ := exists_eq_filter h
  refine ⟨fun k hk => (Multiset.mem_filter.1 hk).2, ?_⟩
  have h1 : R.map width = (P.erase g).map width := by
    refine (Multiset.rel_eq.1 (Multiset.rel_map.2 (hR.mono fun a _ b _ hab => ?_))).symm
    exact (width_of_isTransmitted hab).symm
  have h2 : (g.truncate n).width = min g.width (n + 1 - g.high).toNat := rfl
  refine lt_of_le_of_lt (b := ((g.truncate n ::ₘ R).map width).sum) ?_ ?_
  · conv_rhs => rw [← Multiset.filter_add_not (fun k => 0 < k.width) (g.truncate n ::ₘ R),
      Multiset.map_add, Multiset.sum_add]
    exact Nat.le_add_right _ _
  rw [← Multiset.cons_erase hg, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.sum_cons, h1]
  omega

theorem lt_of_map_eq {g : IntervalPairing} (hg : g.low < g.high)
    (hr : g.reversing = true → Disjoint g.domain g.range) {u : ℤ} (hu : u ∈ g.domain) :
    u < g.map u := by
  have h1 := Finset.mem_Ico.1 hu
  have h2 := Finset.mem_Ico.1 (map_mem_range hu)
  cases h3 : g.reversing with
  | true =>
    by_contra h4
    exact Finset.disjoint_left.1 (hr h3) hu (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  | false =>
    simp only [map, h3, Bool.false_eq_true, if_false]
    omega

/-- Empty pairings do not count for the orbits. -/
theorem joined_filter (P : Multiset IntervalPairing) :
    Joined (P.filter fun k => 0 < k.width) = Joined P := by
  refine congrArg Relation.EqvGen (funext₂ fun x y => propext ⟨?_, ?_⟩)
  · rintro ⟨g, hg, h⟩
    exact ⟨g, Multiset.mem_of_mem_filter hg, h⟩
  · rintro ⟨g, hg, hx, h⟩
    have hx' := Finset.mem_Ico.1 hx
    exact ⟨g, Multiset.mem_filter.2 ⟨hg, by omega⟩, hx, h⟩

/-- The orbits stay the same.  The numbers that are left are those up to some number `n`, which are
not all, and every other number in the range of a pairing lies in the orbit of one of them. -/
theorem joined_iff (h : IsCycleEnd P Q) : ∃ n : ℤ, (∀ k ∈ Q, ∀ x ∈ k.range, x ≤ n) ∧
    (∃ k ∈ P, ∃ x ∈ k.range, n < x) ∧ (∀ x ≤ n, ∀ y ≤ n, Joined P x y ↔ Joined Q x y) ∧
    ∀ k ∈ P, ∀ x ∈ k.range, ∃ y ≤ n, Joined P x y := by
  obtain ⟨g, hg, R, n, hmax, hlow, hrev, hR, hn, hgn, hng, rfl⟩ := exists_eq_filter h
  have hP : Joined P = Joined (g ::ₘ R) := by
    rw [← joined_transmitted hR, Multiset.cons_erase hg]
  refine ⟨n, fun k hk x hx => ?_, ⟨g, hg, g.high + g.width - 1,
    Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩, fun x hx y hy => ?_, fun k hk x hx => ?_⟩
  · rcases Multiset.mem_cons.1 (Multiset.mem_of_mem_filter hk) with rfl | hk
    · obtain ⟨u, hu, rfl⟩ := exists_map_eq hx
      rcases partner_truncate.1 (Or.inl ⟨hu, rfl⟩) with h | h
      · exact h.2.2
      · exact (h.2.1 ▸ lt_of_map_eq hlow hrev h.1).le.trans h.2.2
    · exact hn k hk x hx
  · rw [hP, joined_filter]
    exact joined_truncate hlow hrev hgn hn hx hy
  · have key (m : ℕ) : ∀ x < g.high + g.width, x ≤ n + m → ∃ y ≤ n, Joined P x y := by
      induction m with
      | zero => exact fun x _ hx => ⟨x, by simpa using hx, .refl x⟩
      | succ m ih =>
        intro x hx hxm
        by_cases hxn : x ≤ n
        · exact ⟨x, hxn, .refl x⟩
        · obtain ⟨u, hu, rfl⟩ := exists_map_eq (g := g) (Finset.mem_Ico.2 ⟨by omega, hx⟩)
          have h1 := lt_of_map_eq hlow hrev hu
          obtain ⟨y, hy, huy⟩ := ih u (by omega) (by omega)
          exact ⟨y, hy, .trans _ _ _ (.symm _ _ (.rel _ _ ⟨g, hg, hu, rfl⟩)) huy⟩
    have h1 := Finset.mem_Ico.1 hx
    have h2 := hmax k hk
    exact key (x - n).toNat x (by omega) (by omega)

/-! ### Examples -/

/-- The pairing `1 ↦ 7` slides three times along the translation by two. -/
theorem isTransmitted_periodic :
    IsTransmitted (between 1 3 6 false) (between 1 7 1 false) (between 1 1 1 false) :=
  ⟨.head (b := between 1 5 1 false) ⟨by decide, by decide⟩ <|
    .head (b := between 1 3 1 false) ⟨by decide, by decide⟩ <|
    .single ⟨by decide, by decide⟩, by decide⟩

/-- It does not stop before. -/
theorem not_isTransmitted_periodic :
    ¬IsTransmitted (between 1 3 6 false) (between 1 7 1 false) (between 1 5 1 false) :=
  fun h => h.2 (by decide)

/-- A pairing whose range is not contained in the range of the other one does not slide. -/
theorem isTransmitted_self :
    IsTransmitted (between 1 5 4 false) (between 2 4 2 false) (between 2 4 2 false) :=
  ⟨.refl, by decide⟩

/-- An empty pairing slides without end. -/
theorem not_isTransmitted_of_width_eq_zero {g h k : IntervalPairing} (hh : h.width = 0) :
    ¬IsTransmitted g h k :=
  fun hk => (width_pos_of_isTransmitted hk).ne' ((width_of_isTransmitted hk).trans hh)

/-- Along a restriction of the identity every pairing slides without end. -/
theorem not_isTransmitted_identity {h k : IntervalPairing} {x : ℤ} {w : ℕ}
    (hh : h.range ⊆ (between x x w false).range) : ¬IsTransmitted (between x x w false) h k := by
  rintro ⟨hk, hk'⟩
  refine hk' (Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    a.range ⊆ (between x x w false).range → k.range ⊆ (between x x w false).range) hk id ?_ hh)
  rintro a b ⟨-, rfl⟩ - ih ha
  refine ih (subset_of_eq_of_subset ?_ ha)
  have h1 := a.low_le_high
  simp [range, transmit, between, h1]

/-- The pairing `3 ↦ 7` slides along the translation by four from `{1, …, 4}` to `{5, …, 8}`, which
is then truncated to `1 ↦ 5`, since the third pairing reaches the number `5`. -/
theorem isCycleEnd_example :
    IsCycleEnd {between 1 5 4 false, between 3 7 1 false, between 2 4 2 false}
      {between 1 5 1 false, between 3 3 1 false, between 2 4 2 false} :=
  ⟨between 1 5 4 false, by decide, by decide, by decide, by decide, by decide,
    {between 3 3 1 false, between 2 4 2 false},
    .cons ⟨.single ⟨by decide, by decide⟩, by decide⟩ (.cons isTransmitted_self .zero),
    .inl ⟨5, ⟨between 2 4 2 false, by decide, by decide⟩, by decide, by decide, by decide⟩⟩

/-- The translation by four from `{1, …, 4}` to `{5, …, 8}` is eliminated if the other pairing only
reaches the number `4`. -/
theorem isCycleEnd_eliminated :
    IsCycleEnd {between 1 5 4 false, between 2 3 2 false} {between 2 3 2 false} :=
  ⟨between 1 5 4 false, by decide, by decide, by decide, by decide, by decide,
    {between 2 3 2 false}, .cons ⟨.refl, by decide⟩ .zero, .inr ⟨by decide, rfl⟩⟩

/-- A single pairing is eliminated. -/
theorem isCycleEnd_singleton : IsCycleEnd {between 1 5 4 false} Q ↔ Q = 0 := by
  constructor
  · rintro ⟨k, hk, -, -, -, -, R, hR, hQ⟩
    rw [Multiset.mem_singleton.1 hk, ← Multiset.cons_zero, Multiset.erase_cons_head,
      Multiset.rel_zero_left] at hR
    subst hR
    rcases hQ with ⟨n, ⟨h, hh, -⟩, -⟩ | ⟨-, rfl⟩
    · exact absurd hh (Multiset.notMem_zero h)
    · rfl
  · rintro rfl
    exact ⟨between 1 5 4 false, by decide, by decide, by decide, by decide, by decide, 0, .zero,
      .inr ⟨by decide, rfl⟩⟩

end Published3.OrbitCounting.CycleSanity
