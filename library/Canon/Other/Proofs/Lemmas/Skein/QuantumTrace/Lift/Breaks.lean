import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.SlabExists

/-!
# Strands broken at finitely many points

Break points of strands divide them into segments. Every point of the strands lies on a segment,
and two segments share only the break point at which one ends and the other starts.
-/

noncomputable section

open Set

namespace Canon.Skein

variable {n m : ℕ}

/-- Break times of strands: locally finite, periodic on the loops, and holding the two end times
of every arc. -/
structure IsBreaks (K : Fin n ⊕ Fin m → Set ℝ) : Prop where
  finite : ∀ c a b, (K c ∩ Icc a b).Finite
  subset_times : ∀ c, K c ⊆ times c
  mem_ends : ∀ i, (0 : ℝ) ∈ K (.inr i) ∧ (1 : ℝ) ∈ K (.inr i)
  mem_of_sameTime : ∀ {c s c' s'}, SameTime c s c' s' → s' ∈ times c' → s ∈ K c → s' ∈ K c'

/-- The segments between break times, named by their starts in the unit interval. -/
abbrev Segment (K : Fin n ⊕ Fin m → Set ℝ) : Type :=
  {p : (Fin n ⊕ Fin m) × ℝ // p.2 ∈ K p.1 ∩ Ico 0 1}

namespace Segment

variable {K : Fin n ⊕ Fin m → Set ℝ} (j : Segment K)

/-- The strand of a segment. -/
def strand : Fin n ⊕ Fin m := j.1.1

/-- The time at which a segment starts. -/
def start : ℝ := j.1.2

/-- The time at which a segment stops: the next break. -/
def stop : ℝ := sInf (K j.strand ∩ Ioi j.start)

/-- The segment parametrised by the unit interval. -/
def time (u : ℝ) : ℝ := j.start + (j.stop - j.start) * u

lemma time_zero : j.time 0 = j.start := by simp [time]

lemma time_one : j.time 1 = j.stop := by simp [time]

lemma start_mem : j.start ∈ K j.strand := j.2.1

variable (hK : IsBreaks K)
include hK

/-- The stop is the first break after the start, at most one later. -/
lemma stop_spec : j.stop ∈ K j.strand ∧ j.start < j.stop ∧ j.stop ≤ j.start + 1 ∧
    ∀ u ∈ K j.strand, j.start < u → j.stop ≤ u := by
  obtain ⟨⟨c, s⟩, hs, h₀, h₁⟩ := j
  show sInf (K c ∩ Ioi s) ∈ K c ∧ s < sInf (K c ∩ Ioi s) ∧ sInf (K c ∩ Ioi s) ≤ s + 1 ∧
    ∀ u ∈ K c, s < u → sInf (K c ∩ Ioi s) ≤ u
  replace hs : s ∈ K c := hs
  replace h₀ : (0 : ℝ) ≤ s := h₀
  replace h₁ : s < 1 := h₁
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ K c, s < b ∧ b ≤ s + 1 := by
    rcases c with i | i
    · exact ⟨s + 1, hK.mem_of_sameTime ⟨rfl, 1, by norm_num, fun h => by simp at h⟩ trivial hs,
        by linarith, le_rfl⟩
    · exact ⟨1, (hK.mem_ends i).2, h₁, by linarith⟩
  have hfin : (K c ∩ Ioc s (s + 1)).Finite :=
    (hK.finite c s (s + 1)).subset (inter_subset_inter_right _ Ioc_subset_Icc_self)
  obtain ⟨e, ⟨heK, hes, he1⟩, hmin⟩ := hfin.exists_minimalFor (fun u => u) _ ⟨b, hb, hb'⟩
  have hle : ∀ u ∈ K c, s < u → e ≤ u := fun u hu hsu => by
    by_contra hlt
    push Not at hlt
    exact absurd (hmin ⟨hu, hsu, hlt.le.trans he1⟩ hlt.le) (not_le.2 hlt)
  have hinf : sInf (K c ∩ Ioi s) = e :=
    IsLeast.csInf_eq ⟨⟨heK, hes⟩, fun u hu => hle u hu.1 hu.2⟩
  rw [hinf]
  exact ⟨heK, hes, he1, hle⟩

/-- A segment is a set of times of its strand. -/
lemma Icc_subset_times : Icc j.start j.stop ⊆ times j.strand := by
  have hstop := hK.subset_times _ (j.stop_spec hK).1
  have hstart := hK.subset_times _ j.start_mem
  rcases h : j.strand with i | i
  · exact subset_univ _
  · rw [h] at hstop hstart
    exact fun u hu => ⟨hstart.1.trans hu.1, hu.2.trans hstop.2⟩

/-- The parameter runs over the segment. -/
lemma time_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : j.time u ∈ Icc j.start j.stop := by
  have := (j.stop_spec hK).2.1
  constructor <;> simp only [time] <;> nlinarith [hu.1, hu.2]

/-- Inside the parameter interval the segment has no breaks. -/
lemma time_notMem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : j.time u ∉ K j.strand := fun h => by
  obtain ⟨-, hlt, -, hle⟩ := j.stop_spec hK
  have := hle _ h (by simp only [time]; nlinarith [hu.1])
  simp only [time] at this
  nlinarith [hu.2]

/-- Inner parameters give inner times of the strand. -/
lemma time_mem_innerTimes {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    j.time u ∈ innerTimes j.strand := by
  have h := j.Icc_subset_times hK (j.time_mem_Icc hK (Ioo_subset_Icc_self hu))
  have hn := j.time_notMem hK hu
  rcases hc : j.strand with i | i
  · trivial
  · rw [hc] at h hn
    exact ⟨h.1.lt_of_ne fun e => hn (e ▸ (hK.mem_ends i).1),
      h.2.lt_of_ne fun e => hn (e.symm ▸ (hK.mem_ends i).2)⟩

end Segment

variable {K : Fin n ⊕ Fin m → Set ℝ} (hK : IsBreaks K)
include hK

/-- There are finitely many segments. -/
lemma IsBreaks.finite_segment : Finite (Segment K) := by
  have h : {p : (Fin n ⊕ Fin m) × ℝ | p.2 ∈ K p.1 ∩ Ico 0 1}.Finite := by
    refine ((finite_univ (α := Fin n ⊕ Fin m)).biUnion fun c _ =>
      (hK.finite c 0 1).image (Prod.mk c)).subset ?_
    rintro ⟨c, s⟩ ⟨hs, hs'⟩
    exact mem_biUnion (mem_univ c) ⟨s, ⟨hs, Ico_subset_Icc_self hs'⟩, rfl⟩
  exact h.to_subtype

/-- Two segments share only the point at which one stops and the other starts. -/
theorem Segment.eq_of_sameTime {j j' : Segment K} {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) (h : SameTime j.strand (j.time u) j'.strand (j'.time u')) :
    j = j' ∧ u = u' ∨ u = 1 ∧ u' = 0 ∨ u = 0 ∧ u' = 1 := by
  obtain ⟨hcc, k, hk, hk0⟩ := h
  obtain ⟨⟨c, s⟩, hs, hs₀, hs₁⟩ := j
  obtain ⟨⟨c', s'⟩, hs', hs₀', hs₁'⟩ := j'
  obtain rfl : c = c' := hcc
  set j : Segment K := ⟨(c, s), hs, hs₀, hs₁⟩
  set j' : Segment K := ⟨(c, s'), hs', hs₀', hs₁'⟩
  obtain ⟨he, hse, -, hle⟩ := j.stop_spec hK
  obtain ⟨he', hse', -, hle'⟩ := j'.stop_spec hK
  have ht := j.time_mem_Icc hK hu
  have ht' := j'.time_mem_Icc hK hu'
  have hmem : ∀ (l : ℤ), (c.isRight → l = 0) → ∀ v ∈ K c, v + l ∈ K c := fun l hl v hv => by
    refine hK.mem_of_sameTime ⟨rfl, l, rfl, hl⟩ ?_ hv
    rcases c with i | i
    · trivial
    · rw [hl rfl, Int.cast_zero, add_zero]
      exact hK.subset_times _ hv
  have hshift : s' - (k : ℝ) ∈ K c := by
    have := hmem (-k) (fun h => by rw [hk0 h, neg_zero]) s' hs'
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  rcases lt_trichotomy (s + k) s' with hlt | heq | hgt
  · refine .inr (.inl ?_)
    have h1 : j.stop + k ≤ s' := by
      have := hle _ hshift (by show s < s' - k; linarith)
      linarith
    have e1 : j.time u = j.stop :=
      le_antisymm ht.2 (by linarith [ht'.1, show j'.start = s' from rfl])
    have e2 : j'.time u' = s' := le_antisymm (by linarith [ht.2]) ht'.1
    simp only [Segment.time] at e1 e2
    exact ⟨mul_left_cancel₀ (sub_ne_zero.2 hse.ne') (by linarith),
      mul_left_cancel₀ (sub_ne_zero.2 hse'.ne') (by linarith [show j'.start = s' from rfl])⟩
  · have hk' : k = 0 := by
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    subst hk'
    simp only [Int.cast_zero, add_zero] at heq hk
    subst heq
    exact .inl ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 hse.ne')
      (by simp only [Segment.time] at hk; linarith)⟩
  · refine .inr (.inr ?_)
    have h1 : j'.stop ≤ s + k := hle' _ (hmem k hk0 s hs) hgt
    have e1 : j.time u = s := le_antisymm (by linarith [ht'.2]) ht.1
    have e2 : j'.time u' = j'.stop :=
      le_antisymm ht'.2 (by linarith [ht.1, show j.start = s from rfl])
    simp only [Segment.time] at e1 e2
    exact ⟨mul_left_cancel₀ (sub_ne_zero.2 hse.ne') (by linarith [show j.start = s from rfl]),
      mul_left_cancel₀ (sub_ne_zero.2 hse'.ne') (by linarith)⟩

/-- Every time of a strand with a break is on a segment, which stops there at an inner break. -/
theorem IsBreaks.exists_segment {c : Fin n ⊕ Fin m} (hne : (K c).Nonempty) {t : ℝ}
    (ht : t ∈ times c) :
    ∃ (j : Segment K) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧ SameTime j.strand (j.time u) c t ∧
      (t ∈ K c → t ∈ innerTimes c → u = 1) := by
  -- the last break before the time, moved into the unit interval
  obtain ⟨a, haK, hat, hmax⟩ : ∃ a ∈ K c, (a < t ∨ a = t ∧ c.isRight ∧ t = 0) ∧
      ∀ v ∈ K c, v < t → v ≤ a := by
    rcases c with i | i
    · obtain ⟨v₀, hv₀⟩ := hne
      have hw : v₀ + ((⌈t - v₀⌉ - 1 : ℤ) : ℝ) ∈ K (.inl i) ∩ Ico (t - 1) t := by
        refine ⟨hK.mem_of_sameTime ⟨rfl, _, rfl, fun h => by simp at h⟩ trivial hv₀, ?_, ?_⟩ <;>
          push_cast <;> linarith [Int.le_ceil (t - v₀), Int.ceil_lt_add_one (t - v₀)]
      obtain ⟨a, ⟨haK, hat⟩, hm⟩ := ((hK.finite (.inl i) (t - 1) t).subset
        (inter_subset_inter_right _ Ico_subset_Icc_self)).exists_maximalFor (fun u => u) _ ⟨_, hw⟩
      refine ⟨a, haK, .inl hat.2, fun v hv hvt => ?_⟩
      by_contra hlt
      push Not at hlt
      exact absurd (hm ⟨hv, hat.1.trans hlt.le, hvt⟩ hlt.le) (not_le.2 hlt)
    · obtain ⟨h0, -⟩ := hK.mem_ends i
      rcases (ht.1 : (0 : ℝ) ≤ t).eq_or_lt with h | h
      · refine ⟨0, h0, .inr ⟨h, rfl, h.symm⟩, fun v hv hvt => ?_⟩
        exact absurd (hK.subset_times _ hv).1 (by rw [h]; exact not_le.2 hvt)
      obtain ⟨a, ⟨haK, hat⟩, hm⟩ := ((hK.finite (.inr i) 0 t).subset
        (inter_subset_inter_right _ Ico_subset_Icc_self)).exists_maximalFor (fun u => u) _
        ⟨0, h0, le_rfl, h⟩
      refine ⟨a, haK, .inl hat.2, fun v hv hvt => ?_⟩
      by_contra hlt
      push Not at hlt
      exact absurd (hm ⟨hv, (hK.subset_times _ hv).1, hvt⟩ hlt.le) (not_le.2 hlt)
  obtain ⟨l, hl, ha⟩ : ∃ l : ℤ, (c.isRight → l = 0) ∧ a + l ∈ K c ∩ Ico 0 1 := by
    rcases c with i | i
    · refine ⟨-⌊a⌋, fun h => by simp at h,
        hK.mem_of_sameTime ⟨rfl, _, rfl, fun h => by simp at h⟩ trivial haK, ?_, ?_⟩ <;>
        push_cast <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]
    · refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Int.cast_zero, add_zero]
      refine ⟨haK, (hK.subset_times _ haK).1, ?_⟩
      rcases hat with h | ⟨rfl, -, h⟩
      · exact h.trans_le ht.2
      · linarith
  let j : Segment K := ⟨(c, a + l), ha⟩
  obtain ⟨he, hse, -, hle⟩ := j.stop_spec hK
  have hback : j.stop - (l : ℝ) ∈ K c := by
    refine hK.mem_of_sameTime (c := c) ⟨rfl, -l, by push_cast; ring,
      fun h => by rw [hl h, neg_zero]⟩ ?_ he
    rcases c with i | i
    · trivial
    · rw [hl rfl, Int.cast_zero, sub_zero]
      exact hK.subset_times _ he
  have hat' : a ≤ t := hat.elim le_of_lt fun h => h.1.le
  have hte : t + l ≤ j.stop := by
    by_contra hlt
    push Not at hlt
    have := hmax _ hback (by linarith)
    linarith [show j.start = a + l from rfl]
  have hd : 0 < j.stop - j.start := sub_pos.2 hse
  refine ⟨j, (t + l - j.start) / (j.stop - j.start),
    ⟨div_nonneg (by linarith [show j.start = a + l from rfl]) hd.le,
      (div_le_one hd).2 (by linarith)⟩, ⟨rfl, -l, ?_, fun h => by rw [hl h, neg_zero]⟩,
    fun htK hin => ?_⟩
  · simp only [Segment.time]
    rw [mul_div_cancel₀ _ hd.ne']
    push_cast
    ring
  · rcases hat with h | ⟨rfl, hc, h⟩
    · rw [div_eq_one_iff_eq hd.ne']
      have hmem : t + l ∈ K c := hK.mem_of_sameTime ⟨rfl, l, rfl, hl⟩ (by
        rcases c with i | i
        · trivial
        · rw [hl rfl, Int.cast_zero, add_zero]
          exact ht) htK
      have := hle _ hmem (by linarith [show j.start = a + l from rfl])
      linarith
    · rcases c with i | i
      · simp at hc
      · exact absurd h hin.1.ne'

/-- A break before the last time of its strand is the start of a segment. -/
theorem IsBreaks.exists_segment_start {c : Fin n ⊕ Fin m} {t : ℝ} (ht : t ∈ K c)
    (hlast : c.isRight → t < 1) : ∃ j : Segment K, SameTime j.strand (j.time 0) c t := by
  obtain ⟨l, hl, ha⟩ : ∃ l : ℤ, (c.isRight → l = 0) ∧ t + l ∈ K c ∩ Ico 0 1 := by
    rcases c with i | i
    · refine ⟨-⌊t⌋, fun h => by simp at h,
        hK.mem_of_sameTime ⟨rfl, _, rfl, fun h => by simp at h⟩ trivial ht, ?_, ?_⟩ <;>
        push_cast <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
    · refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Int.cast_zero, add_zero]
      exact ⟨ht, (hK.subset_times _ ht).1, hlast rfl⟩
  refine ⟨⟨(c, t + l), ha⟩, rfl, -l, ?_, fun h => by rw [hl h, neg_zero]⟩
  rw [Segment.time_zero]
  show t = t + l + _
  push_cast
  ring

end Canon.Skein

end
