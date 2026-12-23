import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.CircleArcs
import Mathlib.Data.Finset.Sort

/-!
# The gaps between arcs of a circle

A circle, run round by a periodic map of the line, less finitely many disjoint open arcs. Each of
their ends is joined outside them to exactly one other end, and to the other end of its own arc
only if there is no other arc. In their cyclic order two neighbouring ends bound an arc or a part
outside the arcs.

## Main definitions

* `Canon.CircleArcsData`, `Canon.CircleArcsData.rest`, `Canon.CircleArcsData.ends`

## Main results

* `Canon.exists_angle_interval`, `Canon.IsDiscMap.exists_circleArcsData`
* `Canon.CircleArcsData.exists_partner`
* `Canon.CircleArcsData.exists_cyclic_order`
* `Canon.CircleArcsData.gap_cases`, `Canon.CircleArcsData.gap_alternate`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Real

namespace Canon

/-- An embedded path on the circle runs over an interval of angles shorter than a turn. -/
theorem exists_angle_interval {e : ℝ → ℂ} (he : ContinuousOn e (Icc 0 1))
    (hi : InjOn e (Icc 0 1)) (hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖e t‖ = 1) :
    ∃ a b, a < b ∧ b < a + 2 * π ∧ e '' Icc 0 1 = anglePoint '' Icc a b ∧
      ({e 0, e 1} : Set ℂ) = {anglePoint a, anglePoint b} := by
  obtain ⟨c, hc⟩ := exists_angle_notMem_image he hi
  obtain ⟨φ, hφ, hφe⟩ := exists_angle_lift he hn fun t ht h => hc ⟨t, ht, h⟩
  have h0 := hφe 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hφe 1 (right_mem_Icc.2 zero_le_one)
  have himg : e '' Icc 0 1 = anglePoint '' (φ '' Icc 0 1) := by
    rw [image_image]
    exact image_congr fun t ht => (hφe t ht).2.symm
  rcases strictMonoOn_or_strictAntiOn_lift zero_le_one hi hφ fun t ht => (hφe t ht).2 with h | h
  · refine ⟨φ 0, φ 1, h (by simp) (by simp) one_pos, by linarith [h0.1.1, h1.1.2], ?_, ?_⟩
    · rw [himg, hφ.image_Icc_of_monotoneOn zero_le_one h.monotoneOn]
    · rw [h0.2, h1.2]
  · refine ⟨φ 1, φ 0, h (by simp) (by simp) one_pos, by linarith [h1.1.1, h0.1.2], ?_, ?_⟩
    · rw [himg, hφ.image_Icc_of_antitoneOn zero_le_one h.antitoneOn]
    · rw [h0.2, h1.2, pair_comm]

/-- Finitely many disjoint closed arcs on a circle run round by `c`. -/
structure CircleArcsData {X : Type*} [TopologicalSpace X] {κ : Type*} (c : ℝ → X)
    (a b : κ → ℝ) : Prop where
  continuous : Continuous c
  periodic : Periodic c (2 * π)
  eq_iff : ∀ s t, c s = c t → ∃ n : ℤ, s = t + n * (2 * π)
  lt : ∀ k, a k < b k ∧ b k < a k + 2 * π
  disjoint : Pairwise fun j k => Disjoint (c '' Icc (a j) (b j)) (c '' Icc (a k) (b k))

namespace CircleArcsData

variable {X : Type*} [TopologicalSpace X] [T2Space X] {κ : Type*} {c : ℝ → X} {a b : κ → ℝ}

/-- The circle less the open arcs. -/
def rest (_ : CircleArcsData c a b) : Set X := range c \ ⋃ k, c '' Ioo (a k) (b k)

/-- The ends of the arcs. -/
def ends (_ : CircleArcsData c a b) : Set X := ⋃ k, {c (a k), c (b k)}

variable (h : CircleArcsData c a b)
include h

omit [T2Space X] in
theorem shift (s : ℝ) (n : ℤ) : c (s + n * (2 * π)) = c s := h.periodic.int_mul n s

omit [T2Space X] in
theorem injective_window {w s t : ℝ} (hs : s ∈ Ico w (w + 2 * π)) (ht : t ∈ Ico w (w + 2 * π))
    (hst : c s = c t) : s = t := by
  obtain ⟨n, hn⟩ := h.eq_iff s t hst
  have hπ := Real.two_pi_pos
  obtain rfl : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hs.1, ht.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith [hs.2, ht.1]
  simpa using hn

omit [T2Space X] in
theorem notMem_open_of_end {j : κ} {e : ℝ} (he : e = a j ∨ e = b j) (k : κ) :
    c e ∉ c '' Ioo (a k) (b k) := by
  rintro ⟨t, ht, hte⟩
  by_cases hkj : k = j
  · subst hkj
    have hlt := h.lt k
    have hte' := h.injective_window (w := a k)
      (s := t) (t := e) ⟨ht.1.le, by linarith [ht.2]⟩
      (by rcases he with rfl | rfl <;> constructor <;> linarith) hte
    rcases he with rfl | rfl
    · linarith [ht.1]
    · linarith [ht.2]
  · refine disjoint_left.1 (h.disjoint hkj) (mem_image_of_mem c (Ioo_subset_Icc_self ht)) ?_
    rw [hte]
    refine mem_image_of_mem c ?_
    rcases he with rfl | rfl
    exacts [left_mem_Icc.2 (h.lt j).1.le, right_mem_Icc.2 (h.lt j).1.le]

omit [T2Space X] in
theorem mem_rest_of_mem_ends {x : X} (hx : x ∈ h.ends) : x ∈ h.rest := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨e, he, rfl⟩ : ∃ e, (e = a j ∨ e = b j) ∧ c e = x := by
    rcases hj with rfl | rfl
    exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  exact ⟨mem_range_self e, fun hm => (mem_iUnion.1 hm).elim (h.notMem_open_of_end he)⟩

omit [T2Space X] in
/-- An interval without ends runs in one open arc or outside them all. -/
theorem gap_cases {u v : ℝ} (huv : u < v) (hu : c u ∈ h.ends) (hv : c v ∈ h.ends)
    (hfree : ∀ t ∈ Ioo u v, c t ∉ h.ends) :
    c '' Icc u v ⊆ h.rest ∨
      ∃ k, c '' Icc u v = c '' Icc (a k) (b k) ∧ c '' Ioo u v = c '' Ioo (a k) (b k) ∧
        ({c u, c v} : Set X) = {c (a k), c (b k)} := by
  by_cases hall : ∀ t ∈ Ioo u v, c t ∈ h.rest
  · refine .inl ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h1
    · exact h.mem_rest_of_mem_ends hu
    rcases ht.2.eq_or_lt with rfl | h2
    · exact h.mem_rest_of_mem_ends hv
    exact hall t ⟨h1, h2⟩
  push Not at hall
  obtain ⟨t, ht, htr⟩ := hall
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun hn => htr ⟨mem_range_self t, hn⟩)
  obtain ⟨r, hr, hrt⟩ := hk
  obtain ⟨n, hn⟩ := h.eq_iff t r hrt.symm
  set d : ℝ := n * (2 * π)
  have hsh : ∀ s, c (s + d) = c s := fun s => h.shift s n
  have hea : c (a k + d) ∈ h.ends := by rw [hsh]; exact mem_iUnion_of_mem k (.inl rfl)
  have heb : c (b k + d) ∈ h.ends := by rw [hsh]; exact mem_iUnion_of_mem k (.inr rfl)
  have hno : ∀ e ∈ h.ends, e ∉ c '' Ioo (a k + d) (b k + d) := by
    rintro e he ⟨w, hw, rfl⟩
    refine (h.mem_rest_of_mem_ends he).2 (mem_iUnion_of_mem k ⟨w - d, ?_, ?_⟩)
    · constructor <;> linarith [hw.1, hw.2]
    · rw [← hsh (w - d), sub_add_cancel]
  have ht' : t ∈ Ioo (a k + d) (b k + d) := by constructor <;> linarith [hr.1, hr.2]
  have e1 : a k + d = u := by
    refine le_antisymm (not_lt.1 fun hlt => hfree _ ⟨hlt, ht'.1.trans ht.2⟩ hea) (not_lt.1 ?_)
    exact fun hlt => hno _ hu ⟨u, ⟨hlt, ht.1.trans ht'.2⟩, rfl⟩
  have e2 : b k + d = v := by
    refine le_antisymm (not_lt.1 ?_) (not_lt.1 fun hlt => hfree _ ⟨ht.1.trans ht'.2, hlt⟩ heb)
    exact fun hlt => hno _ hv ⟨v, ⟨ht'.1.trans ht.2, hlt⟩, rfl⟩
  refine .inr ⟨k, ?_, ?_, ?_⟩
  · rw [← e1, ← e2, ← image_add_const_Icc, image_image]
    exact image_congr fun s _ => hsh s
  · rw [← e1, ← e2, ← image_add_const_Ioo, image_image]
    exact image_congr fun s _ => hsh s
  · rw [← e1, ← e2, hsh, hsh]

variable [Finite κ]

omit [T2Space X] in
theorem finite_ends : h.ends.Finite :=
  finite_iUnion fun k => (finite_singleton (c (b k))).insert (c (a k))

omit [T2Space X] in
/-- The ends have a cyclic order. -/
theorem exists_cyclic_order [Nonempty κ] : ∃ (m : ℕ) (t : ℕ → ℝ), 2 ≤ m ∧ StrictMono t ∧
    (∀ i, t (i + m) = t i + 2 * π) ∧ (∀ i, c (t i) ∈ h.ends) ∧
    (∀ x ∈ h.ends, ∃ i < m, c (t i) = x) ∧
    (∀ i, ∀ s ∈ Ioo (t i) (t (i + 1)), c s ∉ h.ends) ∧
    (∀ i j, i < m → j < m → c (t i) = c (t j) → i = j) := by
  classical
  have hfin : ({s | s ∈ Ico (0 : ℝ) (2 * π) ∧ c s ∈ h.ends}).Finite := by
    refine h.finite_ends.of_injOn (f := c) (fun s hs => hs.2) fun s hs t ht he => ?_
    exact h.injective_window (w := 0) (by simpa using hs.1) (by simpa using ht.1) he
  set F := hfin.toFinset
  have hF : ∀ {s}, s ∈ F ↔ s ∈ Ico (0 : ℝ) (2 * π) ∧ c s ∈ h.ends := fun {s} => hfin.mem_toFinset
  have hrep : ∀ x ∈ range c, ∃ s ∈ Ico (0 : ℝ) (2 * π), c s = x := by
    rintro _ ⟨s, rfl⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 s, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s, ?_⟩
    exact h.periodic.sub_zsmul_eq _
  obtain ⟨k⟩ := ‹Nonempty κ›
  have hm : 2 ≤ F.card := by
    obtain ⟨s, hs, hsa⟩ := hrep _ (mem_range_self (a k))
    obtain ⟨s', hs', hsb⟩ := hrep _ (mem_range_self (b k))
    refine Finset.one_lt_card.2 ⟨s, hF.2 ⟨hs, hsa.symm ▸ mem_iUnion_of_mem k (.inl rfl)⟩,
      s', hF.2 ⟨hs', hsb.symm ▸ mem_iUnion_of_mem k (.inr rfl)⟩, fun he => ?_⟩
    have := h.lt k
    exact this.1.ne (h.injective_window (w := a k) ⟨le_rfl, by linarith⟩ ⟨this.1.le, this.2⟩
      (hsa.symm.trans ((congrArg c he).trans hsb)))
  obtain ⟨m, hmF⟩ : ∃ m, F.card = m := ⟨_, rfl⟩
  rw [hmF] at hm
  set f := F.orderEmbOfFin hmF
  have hm0 : 0 < m := by omega
  set t : ℕ → ℝ := fun i => f ⟨i % m, Nat.mod_lt _ hm0⟩ + (i / m : ℕ) * (2 * π)
  have hfF : ∀ i, f i ∈ F := fun i => F.orderEmbOfFin_mem hmF i
  have hadd : ∀ i, t (i + m) = t i + 2 * π := fun i => by
    simp only [t, Nat.add_mod_right, Nat.add_div_right _ hm0]
    push_cast
    ring
  have hc : ∀ i, c (t i) = c (f ⟨i % m, Nat.mod_lt _ hm0⟩) := fun i =>
    h.periodic.nat_mul _ _
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun i => by
    have hlo : ∀ i, 0 ≤ f i ∧ f i < 2 * π := fun i => (hF.1 (hfF i)).1
    rcases Nat.lt_or_ge (i % m + 1) m with hlt | hge
    · have h1 : (i + 1) % m = i % m + 1 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), Nat.mod_eq_of_lt hlt]
      have h2 : (i + 1) / m = i / m := by
        rw [Nat.succ_div_of_not_dvd (by rw [Nat.dvd_iff_mod_eq_zero, h1]; omega)]
      simp only [t, h1, h2]
      have := f.strictMono (show (⟨i % m, Nat.mod_lt _ hm0⟩ : Fin m) < ⟨i % m + 1, hlt⟩ from
        Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
      linarith
    · have hi := Nat.mod_lt i hm0
      have h1 : (i + 1) % m = 0 := by
        rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega), show i % m + 1 = m by omega,
          Nat.mod_self]
      have h2 : (i + 1) / m = i / m + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero h1)
      simp only [t, h1, h2]
      push_cast
      linarith [(hlo ⟨0, hm0⟩).1, (hlo ⟨i % m, Nat.mod_lt _ hm0⟩).2]
  have hinv : ∀ i j, i < m → j < m → c (t i) = c (t j) → i = j := fun i j hi hj he => by
    rw [hc, hc] at he
    have := f.injective (h.injective_window (w := 0)
      (by simpa using (hF.1 (hfF _)).1) (by simpa using (hF.1 (hfF _)).1) he)
    rwa [Fin.mk.injEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have hsurj : ∀ x ∈ h.ends, ∃ i < m, c (t i) = x := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := hrep x (h.mem_rest_of_mem_ends hx).1
    have hmem : s ∈ range f := by rw [F.range_orderEmbOfFin]; exact hF.2 ⟨hs, hx⟩
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, i.2, ?_⟩
    rw [hc]
    exact congrArg c ((congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2))).trans hi)
  refine ⟨m, t, hm, hmono, hadd, fun i => ?_, hsurj, fun i s hs hse => ?_, hinv⟩
  · rw [hc]; exact (hF.1 (hfF _)).2
  obtain ⟨j, -, hje⟩ := hsurj _ hse
  obtain ⟨n, hn⟩ := h.eq_iff s (t j) hje.symm
  have hall : ∀ n : ℤ, ∀ j, s ≠ t j + n * (2 * π) := by
    intro n
    have hk : ∀ k l : ℕ, t (l + k * m) = t l + k * (2 * π) := fun k l => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← add_assoc, hadd, ih]; push_cast; ring
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩ <;> intro j he
    · push_cast at he
      rw [← hk] at he
      have h1 := hmono.lt_iff_lt.1 (he ▸ hs.1)
      have h2 := hmono.lt_iff_lt.1 (he ▸ hs.2)
      omega
    · push_cast at he
      have h1 : t (i + k * m) < t j := by rw [hk]; linarith [hs.1]
      have h2 : t j < t (i + 1 + k * m) := by rw [hk]; linarith [hs.2]
      have h1' := hmono.lt_iff_lt.1 h1
      have h2' := hmono.lt_iff_lt.1 h2
      omega
  exact hall n j hn

/-- The partner of the right end of an arc. -/
private theorem exists_partner_right (j : κ) :
    ∃ y ∈ h.ends, y ≠ c (b j) ∧ connectedComponentIn h.rest (c (b j)) ∩ h.ends = {c (b j), y} ∧
      (∃ e : ℝ → X, Continuous e ∧ InjOn e (Icc 0 1) ∧ e 0 = c (b j) ∧ e 1 = y ∧
        e '' Icc 0 1 = connectedComponentIn h.rest (c (b j))) ∧
      (y = c (a j) → ∀ k, k = j) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have hπ := Real.two_pi_pos
  -- the first left end after the arc
  set L : κ → ℝ := fun k => toIocMod hπ (b j) (a k)
  have hL : ∀ k, L k ∈ Ioc (b j) (b j + 2 * π) ∧ c (L k) = c (a k) := fun k =>
    ⟨toIocMod_mem_Ioc _ _ _, h.periodic.sub_zsmul_eq _⟩
  obtain ⟨k₀, -, hmin⟩ := Finset.univ.exists_min_image L ⟨j, Finset.mem_univ j⟩
  set t₀ := L k₀
  have hj := h.lt j
  have htop : t₀ ≤ a j + 2 * π := by
    refine (hmin j (Finset.mem_univ j)).trans (le_of_eq ?_)
    rw [toIocMod_eq_iff]
    exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  -- the first left end cuts every translate of an arc
  have hkey : ∀ k (n : ℤ), a k + n * (2 * π) < t₀ → b k + n * (2 * π) ≤ b j := by
    intro k n hlt
    have hk := h.lt k
    by_contra! hgt
    rcases le_or_gt (a k + n * (2 * π)) (b j) with hle | hgt'
    · have hm : c (b j) ∈ c '' Icc (a k) (b k) := by
        refine ⟨b j - n * (2 * π), ⟨by linarith, by linarith⟩, ?_⟩
        rw [← h.shift (b j - n * (2 * π)) n, sub_add_cancel]
      have hkj : k = j := by
        by_contra hne
        exact disjoint_left.1 (h.disjoint hne) hm
          (mem_image_of_mem c (right_mem_Icc.2 hj.1.le))
      subst hkj
      have hn0 : n = 0 := by
        obtain ⟨r, hr, hre⟩ := hm
        have := h.injective_window (w := a k) ⟨hr.1, by linarith [hr.2]⟩ ⟨hj.1.le, hj.2⟩ hre
        rcases lt_trichotomy n 0 with hn | hn | hn
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
          nlinarith
        · exact hn
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
      subst hn0
      simp at hgt
    · have hmin' := hmin k (Finset.mem_univ k)
      have : L k = a k + n * (2 * π) := by
        rw [toIocMod_eq_iff]
        exact ⟨⟨hgt', by linarith⟩, -n, by simp⟩
      linarith
  have hrest : c '' Icc (b j) t₀ ⊆ h.rest := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨mem_range_self s, fun hm => ?_⟩
    obtain ⟨k, r, hr, hrs⟩ := mem_iUnion.1 hm
    obtain ⟨n, hn⟩ := h.eq_iff s r hrs.symm
    have := hkey k n (by linarith [hr.1, hs.2])
    linarith [hr.2, hs.1]
  have hbt : b j < t₀ := (hL k₀).1.1
  have hend : ∀ s ∈ Icc (b j) t₀, c s ∈ h.ends → s = b j ∨ s = t₀ := by
    intro s hs hse
    obtain ⟨k, hk⟩ := mem_iUnion.1 hse
    have hk' := h.lt k
    rcases hk with hk | hk <;> obtain ⟨n, hn⟩ := h.eq_iff s _ hk
    · by_contra! hne
      have := hkey k n (by linarith [lt_of_le_of_ne hs.2 hne.2])
      linarith [hs.1]
    · rcases lt_or_ge (a k + n * (2 * π)) t₀ with hlt | hge
      · exact .inl (le_antisymm (by linarith [hkey k n hlt]) hs.1)
      · linarith [hs.2]
  obtain ⟨ε, hε, hεj, hεk⟩ : ∃ ε > (0 : ℝ), ε < b j - a j ∧ ε < b k₀ - a k₀ :=
    ⟨min (b j - a j) (b k₀ - a k₀) / 2, by
      have := sub_pos.2 hj.1; have := sub_pos.2 (h.lt k₀).1; positivity, by
      have := sub_pos.2 hj.1; linarith [min_le_left (b j - a j) (b k₀ - a k₀)], by
      have := sub_pos.2 (h.lt k₀).1; linarith [min_le_right (b j - a j) (b k₀ - a k₀)]⟩
  have hlow : ∀ s ∈ Ico (b j - ε) (b j), c s ∉ h.rest := fun s hs hm =>
    hm.2 (mem_iUnion_of_mem j ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩)
  have hhigh : ∀ s ∈ Ioc t₀ (t₀ + ε), c s ∉ h.rest := fun s hs hm => by
    obtain ⟨n, hn⟩ := h.eq_iff t₀ (a k₀) (hL k₀).2
    refine hm.2 (mem_iUnion_of_mem k₀ ⟨s - n * (2 * π), ?_, ?_⟩)
    · constructor <;> linarith [hs.1, hs.2]
    · rw [← h.shift (s - n * (2 * π)) n, sub_add_cancel]
  have hcomp : connectedComponentIn h.rest (c (b j)) = c '' Icc (b j) t₀ := by
    refine Subset.antisymm (fun x hx => ?_)
      ((isPreconnected_Icc.image c h.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem c (left_mem_Icc.2 hbt.le)) hrest)
    have hsub : connectedComponentIn h.rest (c (b j)) ⊆ h.rest :=
      connectedComponentIn_subset _ _
    set A := c '' Icc (b j - ε) (t₀ + ε)
    set B := c '' Icc (t₀ + ε) (b j - ε + 2 * π)
    have hε2 : t₀ + ε ≤ b j - ε + 2 * π ∨ b j - ε + 2 * π < t₀ + ε := le_or_gt _ _
    have hin : ∀ s ∈ Icc (b j - ε) (t₀ + ε), c s ∈ h.rest → s ∈ Icc (b j) t₀ := fun s hs hr =>
      ⟨not_lt.1 fun hlt => hlow s ⟨hs.1, hlt⟩ hr, not_lt.1 fun hlt => hhigh s ⟨hlt, hs.2⟩ hr⟩
    have hcov : h.rest ⊆ A ∪ B := by
      rintro _ ⟨⟨s, rfl⟩, -⟩
      have hs := toIcoMod_mem_Ico hπ (b j - ε) s
      have he : c (toIcoMod hπ (b j - ε) s) = c s := h.periodic.sub_zsmul_eq _
      rcases le_or_gt (toIcoMod hπ (b j - ε) s) (t₀ + ε) with h1 | h1
      · exact .inl ⟨_, ⟨hs.1, h1⟩, he⟩
      · exact .inr ⟨_, ⟨h1.le, hs.2.le⟩, he⟩
    have hAB : Disjoint (h.rest ∩ A) B := by
      refine disjoint_left.2 ?_
      rintro _ ⟨hr, s, hs, rfl⟩ ⟨s', hs', he⟩
      have hs0 := hin s hs hr
      obtain ⟨n, hn⟩ := h.eq_iff s' s he
      rcases lt_trichotomy n 0 with hn' | hn' | hn'
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn'
        nlinarith [hs'.1, hs0.2]
      · subst hn'
        simp at hn
        linarith [hs'.1, hs0.2]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
        nlinarith [hs'.2, hs0.1]
    have hA : x ∈ A := by
      by_contra hxA
      obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1
        (isPreconnected_connectedComponentIn (F := h.rest) (x := c (b j))) A B
        (isCompact_Icc.image h.continuous).isClosed (isCompact_Icc.image h.continuous).isClosed
        (hsub.trans hcov)
        ⟨_, mem_connectedComponentIn (h.mem_rest_of_mem_ends (mem_iUnion_of_mem j (.inr rfl))),
          b j, ⟨by linarith, by linarith⟩, rfl⟩
        ⟨x, hx, (hcov (hsub hx)).resolve_left hxA⟩
      exact disjoint_left.1 hAB ⟨hsub hy, hyA⟩ hyB
    obtain ⟨s, hs, rfl⟩ := hA
    exact mem_image_of_mem c (hin s hs (hsub hx))
  refine ⟨c t₀, mem_iUnion_of_mem k₀ (.inl (hL k₀).2), fun he => ?_, ?_,
    ⟨fun s => c (b j + s * (t₀ - b j)), h.continuous.comp (by fun_prop), fun s hs r hr he => ?_,
      by simp, by simp, ?_⟩, fun he k => ?_⟩
  · exact hbt.ne' (h.injective_window (w := b j) ⟨hbt.le, by linarith⟩ ⟨le_rfl, by linarith⟩ he)
  · rw [hcomp]
    ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hse⟩
      rcases hend s hs hse with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem c (left_mem_Icc.2 hbt.le), mem_iUnion_of_mem j (.inr rfl)⟩
      · exact ⟨mem_image_of_mem c (right_mem_Icc.2 hbt.le), mem_iUnion_of_mem k₀ (.inl (hL k₀).2)⟩
  · have hd : 0 < t₀ - b j := sub_pos.2 hbt
    have := h.injective_window (w := b j) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩ he
    exact mul_right_cancel₀ hd.ne' (by linarith)
  · rw [hcomp, ← image_image c (fun s => b j + s * (t₀ - b j))]
    refine congrArg (c '' ·) ?_
    rw [← image_image (b j + ·) (· * (t₀ - b j)),
      image_mul_right_Icc zero_le_one (sub_pos.2 hbt).le,
      image_const_add_Icc]
    simp
  · have ht0 : t₀ = a j + 2 * π := by
      have he' : c t₀ = c (a j + 2 * π) := he.trans (h.periodic _).symm
      exact h.injective_window (w := b j) ⟨hbt.le, by linarith⟩ ⟨by linarith, by linarith⟩ he'
    by_contra hne
    have hmem := hL k
    rcases le_or_gt (L k) t₀ with hle | hgt
    · have hlk : L k = t₀ := le_antisymm hle (hmin k (Finset.mem_univ k))
      exact disjoint_left.1 (h.disjoint hne) (mem_image_of_mem c (left_mem_Icc.2 (h.lt k).1.le))
        (by rw [← hmem.2, hlk, he]; exact mem_image_of_mem c (left_mem_Icc.2 hj.1.le))
    · refine disjoint_left.1 (h.disjoint hne) (mem_image_of_mem c (left_mem_Icc.2 (h.lt k).1.le))
        ⟨L k - 2 * π, ⟨by linarith, by linarith [hmem.1.2]⟩, ?_⟩
      rw [h.periodic.sub_eq, hmem.2]

omit [T2Space X] [Finite κ] in
theorem image_Ioo (k : κ) :
    c '' Ioo (a k) (b k) = c '' Icc (a k) (b k) \ {c (a k), c (b k)} := by
  refine Subset.antisymm (fun x hx => ⟨image_mono Ioo_subset_Icc_self hx, fun he => ?_⟩) ?_
  · rcases he with rfl | rfl
    · exact h.notMem_open_of_end (.inl rfl) k hx
    · exact h.notMem_open_of_end (.inr rfl) k hx
  · rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact mem_image_of_mem c ⟨lt_of_le_of_ne ht.1 fun e => hne.1 (e ▸ rfl),
      lt_of_le_of_ne ht.2 fun e => hne.2 (e ▸ rfl)⟩

omit [T2Space X] [Finite κ] in
/-- Of two neighbouring intervals between ends one is an arc and one runs outside the arcs. -/
theorem gap_alternate {u v w : ℝ} (huv : u < v) (hvw : v < w) (hwu : w ≤ u + 2 * π)
    (hu : c u ∈ h.ends) (hv : c v ∈ h.ends) (hw : c w ∈ h.ends)
    (h₁ : ∀ t ∈ Ioo u v, c t ∉ h.ends) (h₂ : ∀ t ∈ Ioo v w, c t ∉ h.ends) :
    c '' Icc u v ⊆ h.rest ↔ ¬ c '' Icc v w ⊆ h.rest := by
  have hπ := Real.two_pi_pos
  have hnot : ∀ {p q : ℝ}, p < q → ∀ k, c '' Ioo p q = c '' Ioo (a k) (b k) →
      ¬ c '' Icc p q ⊆ h.rest := fun {p q} hpq k he hr => by
    obtain ⟨t, ht⟩ := exists_between hpq
    exact (hr (mem_image_of_mem c (Ioo_subset_Icc_self ht))).2
      (mem_iUnion_of_mem k (he.subset (mem_image_of_mem c ht)))
  rcases h.gap_cases huv hu hv h₁ with g₁ | ⟨k, hk, hk', hk''⟩
  · refine iff_of_true g₁ fun g₂ => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hv
    have hlt := h.lt j
    -- a point of the arc at the shared end lies in one of the intervals
    obtain ⟨e, he, hev⟩ : ∃ e, (e = a j ∨ e = b j) ∧ c e = c v := by
      rcases hj with hj | hj
      exacts [⟨_, .inl rfl, hj.symm⟩, ⟨_, .inr rfl, hj.symm⟩]
    obtain ⟨n, hn⟩ := h.eq_iff v e hev.symm
    obtain ⟨ε, hε, hε₁, hε₂, hε₃⟩ : ∃ ε > (0 : ℝ), ε ≤ v - u ∧ ε ≤ w - v ∧ ε < b j - a j := by
      refine ⟨min (min (v - u) (w - v)) (b j - a j) / 2, half_pos (lt_min (lt_min ?_ ?_) ?_),
        ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min (v - u) (w - v)) (b j - a j),
        min_le_right (min (v - u) (w - v)) (b j - a j), min_le_left (v - u) (w - v),
        min_le_right (v - u) (w - v), lt_min (lt_min (sub_pos.2 huv) (sub_pos.2 hvw))
          (sub_pos.2 hlt.1)]
    obtain ⟨d, hd, hdu, hdw⟩ : ∃ d, e + d ∈ Ioo (a j) (b j) ∧ -ε ≤ d ∧ d ≤ ε := by
      rcases he with rfl | rfl
      exacts [⟨ε, ⟨by linarith, by linarith⟩, by linarith, le_rfl⟩,
        ⟨-ε, ⟨by linarith, by linarith⟩, le_rfl, by linarith⟩]
    have hr : c (v + d) ∈ h.rest := by
      rcases le_total d 0 with hd0 | hd0
      · exact g₁ (mem_image_of_mem c ⟨by linarith, by linarith⟩)
      · exact g₂ (mem_image_of_mem c ⟨by linarith, by linarith⟩)
    refine hr.2 (mem_iUnion_of_mem j ⟨e + d, hd, ?_⟩)
    rw [show v + d = e + d + n * (2 * π) by linarith, h.shift]
  · refine iff_of_false (hnot huv k hk') (not_not.2 ?_)
    rcases h.gap_cases hvw hv hw h₂ with g₂ | ⟨l, hl, hl', -⟩
    · exact g₂
    have hkl : k = l := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint hne)
        (hk.subset (mem_image_of_mem c (right_mem_Icc.2 huv.le)))
        (hl.subset (mem_image_of_mem c (left_mem_Icc.2 hvw.le)))
    subst hkl
    obtain ⟨t, ht⟩ := exists_between huv
    obtain ⟨t', ht', he⟩ := hl'.symm.subset (hk'.subset (mem_image_of_mem c ht))
    have := h.injective_window (w := u) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      ⟨ht.1.le, by linarith [ht.2]⟩ he
    linarith [ht'.1, ht.2]

omit [T2Space X] [Finite κ] in
/-- A turn split at increasing angles covers the circle. -/
theorem exists_gap {m : ℕ} {t : ℕ → ℝ} (ht : t m = t 0 + 2 * π) {x : X}
    (hx : x ∈ range c) : ∃ i < m, x ∈ c '' Ico (t i) (t (i + 1)) := by
  classical
  obtain ⟨s, rfl⟩ := hx
  have hs := toIcoMod_mem_Ico Real.two_pi_pos (t 0) s
  have he : c (toIcoMod Real.two_pi_pos (t 0) s) = c s := h.periodic.sub_zsmul_eq _
  set s' := toIcoMod Real.two_pi_pos (t 0) s
  rw [← ht] at hs
  have hex : ∃ i, s' < t i := ⟨m, hs.2⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_add_one_of_ne_zero fun h0 =>
    hs.1.not_gt (h0 ▸ Nat.find_spec hex)
  have hle : Nat.find hex ≤ m := Nat.find_min' hex hs.2
  exact ⟨i, by omega, s', ⟨not_lt.1 (Nat.find_min hex (by omega)), hi ▸ Nat.find_spec hex⟩, he⟩

omit [T2Space X] in
/-- Outside the arcs each point is joined to an end. -/
theorem exists_end_mem_component [Nonempty κ] {x : X} (hx : x ∈ h.rest) :
    ∃ y ∈ h.ends, y ∈ connectedComponentIn h.rest x := by
  obtain ⟨m, t, hm, hmono, hadd, hte, -, hfree, -⟩ := h.exists_cyclic_order
  obtain ⟨i, -, s, hs, rfl⟩ :=
    h.exists_gap (t := t) (by simpa using hadd 0) hx.1
  rcases h.gap_cases (hmono (Nat.lt_succ_self i)) (hte i) (hte _) (hfree i) with g | ⟨k, -, hk, -⟩
  · exact ⟨c (t i), hte i, (isPreconnected_Icc.image c h.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem c (Ico_subset_Icc_self hs)) g
        (mem_image_of_mem c (left_mem_Icc.2 (hmono (Nat.lt_succ_self i)).le))⟩
  · rcases hs.1.eq_or_lt with e | hlt
    · exact ⟨_, e ▸ hte i, mem_connectedComponentIn hx⟩
    · exact absurd (mem_iUnion_of_mem k (hk.subset (mem_image_of_mem c ⟨hlt, hs.2⟩))) hx.2

omit [T2Space X] [Finite κ] in
/-- The circle run the other way. -/
theorem reverse : CircleArcsData (fun t => c (-t)) (fun k => -b k) (fun k => -a k) where
  continuous := h.continuous.comp continuous_neg
  periodic t := by
    show c (-(t + 2 * π)) = c (-t)
    rw [neg_add, ← sub_eq_add_neg, h.periodic.sub_eq]
  eq_iff s t he := by
    obtain ⟨n, hn⟩ := h.eq_iff _ _ he
    exact ⟨-n, by push_cast; linarith⟩
  lt k := ⟨neg_lt_neg (h.lt k).1, by linarith [(h.lt k).2]⟩
  disjoint i k hik := by
    have e : ∀ i, (fun t => c (-t)) '' Icc (-b i) (-a i) = c '' Icc (a i) (b i) := fun i => by
      rw [← image_image c Neg.neg, image_neg_eq_neg, neg_Icc, neg_neg, neg_neg]
    simp only [e]
    exact h.disjoint hik

/-- Each end is joined outside the arcs to one other end, and to the other end of its arc only if
there is no other arc. -/
theorem exists_partner {j : κ} {x : X} (hx : x = c (a j) ∨ x = c (b j)) :
    ∃ y ∈ h.ends, y ≠ x ∧ connectedComponentIn h.rest x ∩ h.ends = {x, y} ∧
      (∃ e : ℝ → X, Continuous e ∧ InjOn e (Icc 0 1) ∧ e 0 = x ∧ e 1 = y ∧
        e '' Icc 0 1 = connectedComponentIn h.rest x) ∧
      ((y = c (a j) ∨ y = c (b j)) → ∀ k, k = j) := by
  rcases hx with rfl | rfl
  · obtain ⟨y, hy, hne, hcomp, hpath, hself⟩ := h.reverse.exists_partner_right j
    have he : h.reverse.ends = h.ends := by
      simp [ends, pair_comm]
    have hr : h.reverse.rest = h.rest := by
      have e : ∀ i, (fun t => c (-t)) '' Ioo (-b i) (-a i) = c '' Ioo (a i) (b i) := fun i => by
        rw [← image_image c Neg.neg, image_neg_eq_neg, neg_Ioo, neg_neg, neg_neg]
      simp only [rest, e]
      rw [show range (fun t => c (-t)) = range c from neg_surjective.range_comp c]
    simp only [neg_neg] at hne hcomp hpath hself
    rw [he] at hy hcomp
    rw [hr] at hcomp hpath
    exact ⟨y, hy, hne, hcomp, hpath, fun hyj => hyj.elim (fun e => absurd e hne) hself⟩
  · obtain ⟨y, hy, hne, hcomp, hpath, hself⟩ := h.exists_partner_right j
    exact ⟨y, hy, hne, hcomp, hpath, fun hyj => hyj.elim hself (fun e => absurd e hne)⟩

/-- The ends adhere to the rest of what is outside the arcs. -/
theorem mem_closure_rest_diff_ends {x : X} (hx : x ∈ h.ends) :
    x ∈ closure (h.rest \ h.ends) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy, -, hcomp, ⟨e, he, hei, he0, he1, heI⟩, -⟩ := h.exists_partner hj
  refine mem_closure_of_tendsto (f := e) (b := 𝓝[>] (0 : ℝ))
    ((he.tendsto' 0 x he0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hmem := heI.subset (mem_image_of_mem e (Ioo_subset_Icc_self ht))
  refine ⟨connectedComponentIn_subset _ _ hmem, fun hte => ?_⟩
  rcases hcomp.subset ⟨hmem, hte⟩ with e' | e'
  · exact ht.1.ne' (hei (Ioo_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one) (e'.trans he0.symm))
  · exact ht.2.ne (hei (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) (e'.trans he1.symm))

end CircleArcsData

/-- Disjoint embedded paths on the rim of a disc, with their two ends in `E` and with `E` covering
the rest of the rim, cut the rim run round by the angle. -/
theorem IsDiscMap.exists_circleArcsData {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℂ → X}
    (hg : IsDiscMap g) {E : Set X} {κ : Type*} {A : κ → Set X}
    (hA : ∀ k, ∃ e : ℝ → X, ContinuousOn e (Icc 0 1) ∧ InjOn e (Icc 0 1) ∧
      e '' Icc 0 1 = A k ∧ A k ∩ E = {e 0, e 1})
    (hsub : ∀ k, A k ⊆ g '' sphere 0 1) (hd : Pairwise fun j k => Disjoint (A j) (A k))
    (hcov : g '' sphere 0 1 ⊆ E ∪ ⋃ k, A k) :
    ∃ (a b : κ → ℝ) (h : CircleArcsData (fun t => g (anglePoint t)) a b),
      range (fun t => g (anglePoint t)) = g '' sphere 0 1 ∧
      h.rest = g '' sphere 0 1 ∩ E ∧ h.ends = (⋃ k, A k) ∩ E ∧
      ∀ k, (fun t => g (anglePoint t)) '' Icc (a k) (b k) = A k ∧
        ({g (anglePoint (a k)), g (anglePoint (b k))} : Set X) = A k ∩ E := by
  set c := fun t => g (anglePoint t)
  have hrange : range c = g '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem g (mem_sphere_zero_iff_norm.2 (norm_anglePoint t))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, -, rfl⟩ := exists_anglePoint_eq 0 (mem_sphere_zero_iff_norm.1 hw)
      exact mem_range_self t
  set K := invFunOn g (closedBall (0 : ℂ) 1)
  have hK : ∀ x ∈ g '' sphere 0 1, ‖K x‖ = 1 ∧ g (K x) = x := by
    rintro _ ⟨w, hw, rfl⟩
    rw [show K (g w) = w from hg.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hw)]
    exact ⟨mem_sphere_zero_iff_norm.1 hw, rfl⟩
  choose e he hinj himg hend using hA
  have hes : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, e k t ∈ g '' sphere 0 1 := fun k t ht =>
    hsub k (himg k ▸ mem_image_of_mem (e k) ht)
  have hint : ∀ k, ∃ a b, a < b ∧ b < a + 2 * π ∧ c '' Icc a b = A k ∧
      ({c a, c b} : Set X) = A k ∩ E := fun k => by
    obtain ⟨a, b, hab, hba, hI, hp⟩ := exists_angle_interval (e := fun t => K (e k t))
      ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp (he k)
        fun t ht => image_mono sphere_subset_closedBall (hes k t ht))
      (fun s hs t ht hst => hinj k hs ht (by
        rw [← (hK _ (hes k s hs)).2, ← (hK _ (hes k t ht)).2]
        exact congrArg g hst))
      fun t ht => (hK _ (hes k t ht)).1
    refine ⟨a, b, hab, hba, ?_, ?_⟩
    · rw [← image_image g anglePoint, ← hI, image_image, ← himg k]
      exact image_congr fun t ht => (hK _ (hes k t ht)).2
    · have := congrArg (g '' ·) hp
      simp only [image_pair, (hK _ (hes k 0 (left_mem_Icc.2 zero_le_one))).2,
        (hK _ (hes k 1 (right_mem_Icc.2 zero_le_one))).2] at this
      rw [hend k]
      exact this.symm
  choose a b hab hba hI hp using hint
  have h : CircleArcsData c a b :=
    { continuous := hg.continuousOn.comp_continuous continuous_anglePoint
        fun t => mem_closedBall_zero_iff.2 (norm_anglePoint t).le
      periodic := fun t => congrArg g (anglePoint_add_two_pi t)
      eq_iff := fun s t he' => anglePoint_eq_iff.1 (hg.injOn
        (mem_closedBall_zero_iff.2 (norm_anglePoint s).le)
        (mem_closedBall_zero_iff.2 (norm_anglePoint t).le) he')
      lt := fun k => ⟨hab k, hba k⟩
      disjoint := fun j k hjk => by simpa only [hI] using hd hjk }
  refine ⟨a, b, h, hrange, ?_, ?_, fun k => ⟨hI k, hp k⟩⟩
  · unfold CircleArcsData.rest
    simp only [h.image_Ioo, hI, hrange]
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, hp, mem_inter_iff, not_exists]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, (hcov hx).elim id fun hA => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hA
      exact by_contra fun hE => hn k ⟨hk, fun h' => hE h'.2⟩
    · exact fun ⟨hx, hE⟩ => ⟨hx, fun k hk => hk.2 ⟨hk.1, hE⟩⟩
  · unfold CircleArcsData.ends
    simp only [hp, ← iUnion_inter]

end Canon

end
