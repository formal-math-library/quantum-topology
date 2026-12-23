import Canon.Topology.Knot.Polynomial.Existence.BotHead

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)

namespace O1

section FirstReturn
variable {α β : Type*} (f : Equiv.Perm α) (g : Equiv.Perm β)
  (ι : β → α) (p : α → Prop) [DecidablePred p]

/-- Number of times below `t` at which the orbit of `x` satisfies `p`. -/
def cnt (x : α) (t : ℕ) : ℕ := ((Finset.range t).filter fun k => p ((f ^ k) x)).card

theorem cnt_succ (x : α) (t : ℕ) :
    cnt f p x (t + 1) = cnt f p x t + if p ((f ^ t) x) then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_mono (x : α) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : cnt f p x t₁ ≤ cnt f p x t₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

theorem cnt_lt (x : α) {t₁ t₂ : ℕ} (h : t₁ < t₂) (hp : p ((f ^ t₁) x)) :
    cnt f p x t₁ < cnt f p x t₂ := by
  have := cnt_succ f p x t₁
  rw [if_pos hp] at this
  have := cnt_mono f p x (show t₁ + 1 ≤ t₂ by omega)
  omega

theorem cnt_skip (x : α) (t m : ℕ) (h : ∀ k < m, ¬ p ((f ^ (t + 1 + k)) x)) :
    cnt f p x (t + 1 + m) = cnt f p x (t + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, cnt_succ, if_neg (h m (by omega)), ih fun k hk => h k (by omega)]
    simp

variable {f g ι p}

/-- Iterates of the first-return map are iterates of `f` at times counted by `cnt`. -/
theorem fr_iter (hfr : ∀ y, ∃ m, ι (g y) = (f ^ (m + 1)) (ι y) ∧
      ∀ k < m, ¬ p ((f ^ (k + 1)) (ι y))) (hp : ∀ y, p (ι y))
    (x : α) (y₀ : β) (τ : ℕ) (hτ : (f ^ τ) x = ι y₀) (hτ' : ∀ k < τ, ¬ p ((f ^ k) x)) :
    ∀ n, ∃ t, ι ((g ^ n) y₀) = (f ^ t) x ∧ cnt f p x t = n := by
  intro n
  induction n with
  | zero =>
    refine ⟨τ, hτ.symm, ?_⟩
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk; exact hτ' k (Finset.mem_range.1 hk)
  | succ n ih =>
    obtain ⟨t, ht, hc⟩ := ih
    obtain ⟨m, hm, hk⟩ := hfr ((g ^ n) y₀)
    refine ⟨t + 1 + m, ?_, ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, hm, ht, ← Equiv.Perm.mul_apply, ← pow_add]
      congr 2; omega
    · rw [cnt_skip f p x t m fun k hk' => ?_, cnt_succ, hc, if_pos (ht ▸ hp _)]
      have := hk k hk'
      rwa [ht, ← Equiv.Perm.mul_apply, ← pow_add,
        show k + 1 + t = t + 1 + k by omega] at this

/-- The first-return offset of a point is the count of `p`-times before its `f`-offset. -/
theorem offE_eq [DecidableEq α] [DecidableEq β] (hfr : ∀ y, ∃ m, ι (g y) = (f ^ (m + 1)) (ι y) ∧
      ∀ k < m, ¬ p ((f ^ (k + 1)) (ι y))) (hp : ∀ y, p (ι y)) (hι : Function.Injective ι)
    (K KE : ℕ) (x : α) (y₀ : β) (τ : ℕ) (hτ : (f ^ τ) x = ι y₀)
    (hτ' : ∀ k < τ, ¬ p ((f ^ k) x)) (d : β) (hN : ∃ k < K, (f ^ k) x = ι d)
    (hE : ∃ k < KE, (g ^ k) y₀ = d) :
    (List.range KE).findIdx (fun k => decide ((g ^ k) y₀ = d)) =
      cnt f p x ((List.range K).findIdx fun k => decide ((f ^ k) x = ι d)) := by
  classical
  set o := (List.range K).findIdx fun k => decide ((f ^ k) x = ι d) with ho
  set e := (List.range KE).findIdx fun k => decide ((g ^ k) y₀ = d) with he
  obtain ⟨k0, hk0, hk0'⟩ := hN
  obtain ⟨j0, hj0, hj0'⟩ := hE
  have hoK : o < K := lt_of_le_of_lt (P4B.findIdx_range_le hk0 (by simpa using hk0')) hk0
  have hoE : (f ^ o) x = ι d := by simpa using P4B.findIdx_range_spec hoK
  have hoMin : ∀ t, (f ^ t) x = ι d → o ≤ t := by
    intro t ht
    by_cases htK : t < K
    · exact P4B.findIdx_range_le htK (by simpa using ht)
    · omega
  have heK : e < KE := lt_of_le_of_lt (P4B.findIdx_range_le hj0 (by simpa using hj0')) hj0
  have heE : (g ^ e) y₀ = d := by simpa using P4B.findIdx_range_spec heK
  have heMin : ∀ n, (g ^ n) y₀ = d → e ≤ n := by
    intro n hn
    by_cases hnK : n < KE
    · exact P4B.findIdx_range_le hnK (by simpa using hn)
    · omega
  obtain ⟨t, ht, hct⟩ := fr_iter hfr hp x y₀ τ hτ hτ' (cnt f p x o)
  have hto : t = o := by
    rcases lt_trichotomy t o with h | h | h
    · have := cnt_lt f p x h (by rw [← ht]; exact hp _); omega
    · exact h
    · have := cnt_lt f p x h (by rw [hoE]; exact hp _); omega
  have h1 : (g ^ cnt f p x o) y₀ = d := hι (by rw [ht, hto, hoE])
  obtain ⟨t', ht', hct'⟩ := fr_iter hfr hp x y₀ τ hτ hτ' e
  have h2 : o ≤ t' := hoMin t' (by rw [← ht', heE])
  have := cnt_mono f p x h2
  have := heMin _ h1
  omega

/-- First-return offsets compare as the offsets of the original map. -/
theorem off_lt_iff [DecidableEq α] [DecidableEq β] (hfr : ∀ y, ∃ m, ι (g y) = (f ^ (m + 1)) (ι y) ∧
      ∀ k < m, ¬ p ((f ^ (k + 1)) (ι y))) (hp : ∀ y, p (ι y)) (hι : Function.Injective ι)
    (K KE : ℕ) (x : α) (y₀ : β) (τ : ℕ) (hτ : (f ^ τ) x = ι y₀)
    (hτ' : ∀ k < τ, ¬ p ((f ^ k) x)) (d₁ d₂ : β) (hN₁ : ∃ k < K, (f ^ k) x = ι d₁)
    (hE₁ : ∃ k < KE, (g ^ k) y₀ = d₁) (hN₂ : ∃ k < K, (f ^ k) x = ι d₂)
    (hE₂ : ∃ k < KE, (g ^ k) y₀ = d₂) :
    (List.range KE).findIdx (fun k => decide ((g ^ k) y₀ = d₁)) <
        (List.range KE).findIdx (fun k => decide ((g ^ k) y₀ = d₂)) ↔
      (List.range K).findIdx (fun k => decide ((f ^ k) x = ι d₁)) <
        (List.range K).findIdx (fun k => decide ((f ^ k) x = ι d₂)) := by
  rw [offE_eq hfr hp hι K KE x y₀ τ hτ hτ' d₁ hN₁ hE₁,
    offE_eq hfr hp hι K KE x y₀ τ hτ hτ' d₂ hN₂ hE₂]
  obtain ⟨k0, hk0, hk0'⟩ := hN₁
  have hoK : (List.range K).findIdx (fun k => decide ((f ^ k) x = ι d₁)) < K :=
    lt_of_le_of_lt (P4B.findIdx_range_le hk0 (by simpa using hk0')) hk0
  have hoE := P4B.findIdx_range_spec hoK
  simp only [decide_eq_true_eq] at hoE
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.2 (cnt_mono f p x (not_lt.1 h')))
  · intro h
    exact cnt_lt f p x h (by rw [hoE]; exact hp _)

end FirstReturn

section Lists
variable {α β : Type*}

/-- Search positions compare the same way before and after a `filterMap`. -/
theorem findIdx_filterMap_lt (fr : α → Option β) (q₁ q₂ : α → Bool) (r₁ r₂ : β → Bool)
    (h₁ : ∀ a, q₁ a = (fr a).any r₁) (h₂ : ∀ a, q₂ a = (fr a).any r₂) (l : List α) :
    (l.filterMap fr).findIdx r₁ < (l.filterMap fr).findIdx r₂ ↔
      l.findIdx q₁ < l.findIdx q₂ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases hf : fr a with _ | x
    · rw [List.filterMap_cons_none hf, ih, List.findIdx_cons, List.findIdx_cons, h₁, h₂, hf]
      simp
    · rw [List.filterMap_cons_some hf, List.findIdx_cons, List.findIdx_cons, List.findIdx_cons,
        List.findIdx_cons, h₁, h₂, hf]
      simp only [Option.any_some]
      cases r₁ x <;> cases r₂ x <;> simp [ih]

theorem findIdx_filterMap_eq (fr : α → Option β) (q₁ q₂ : α → Bool) (r₁ r₂ : β → Bool)
    (h₁ : ∀ a, q₁ a = (fr a).any r₁) (h₂ : ∀ a, q₂ a = (fr a).any r₂) (l : List α) :
    (l.filterMap fr).findIdx r₁ = (l.filterMap fr).findIdx r₂ ↔
      l.findIdx q₁ = l.findIdx q₂ := by
  have a1 := findIdx_filterMap_lt fr q₁ q₂ r₁ r₂ h₁ h₂ l
  have a2 := findIdx_filterMap_lt fr q₂ q₁ r₂ r₁ h₂ h₁ l
  omega

theorem findIdx_filterMap_get (fr : α → Option β) (q : α → Bool) (r : β → Bool)
    (h : ∀ a, q a = (fr a).any r) (l : List α) (hl : l.findIdx q < l.length) (a₀ : α)
    (b₀ : β) : fr (l.getD (l.findIdx q) a₀) =
      some ((l.filterMap fr).getD ((l.filterMap fr).findIdx r) b₀) := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    rcases hf : fr a with _ | x
    · have hq : q a = false := by rw [h, hf]; rfl
      rw [List.filterMap_cons_none hf]
      rw [List.findIdx_cons, hq] at hl ⊢
      simp only [cond_false, List.length_cons, Nat.add_lt_add_iff_right] at hl ⊢
      simpa using ih hl
    · rw [List.filterMap_cons_some hf, List.findIdx_cons, List.findIdx_cons]
      by_cases hr : r x = true
      · have hq : q a = true := by rw [h, hf]; simpa using hr
        simp [hq, hr, hf]
      · have hq : q a = false := by rw [h, hf]; simpa using hr
        rw [List.findIdx_cons, hq] at hl
        simp only [cond_false, List.length_cons, Nat.add_lt_add_iff_right] at hl
        simp only [hq, Bool.not_eq_true] at hr ⊢
        simpa [hr] using ih hl

/-- Lexicographic comparison of `i * K + o` with `o < K`. -/
theorem lex_lt {K i₁ i₂ o₁ o₂ : ℕ} (h₁ : o₁ < K) (h₂ : o₂ < K) :
    i₁ * K + o₁ < i₂ * K + o₂ ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ o₁ < o₂) := by
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · have : (i₁ + 1) * K ≤ i₂ * K := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · intro; exact Or.inl h
    · intro; omega
  · simp
  · have : (i₂ + 1) * K ≤ i₁ * K := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · intro; omega
    · rintro (h' | ⟨h', -⟩) <;> omega

end Lists

end O1

namespace O1
open OCode

/-- The first leg at or after `e` on its strand at a crossing outside `S`, as a leg of the
erasure (`none`: the strand stays inside `S`). -/
def fr (N : OCode) (S : Finset N.M.C) (e : N.Leg) : Option (N.erase S).Leg :=
  match (List.range (4 * N.card + 1)).find? fun k => ((N.next ^ k) e).1 ∉ S with
  | none => none
  | some k => if h : ((N.next ^ k) e).1 ∈ S then none else
      some (⟨((N.next ^ k) e).1, h⟩, ((N.next ^ k) e).2)

variable (N : OCode) (S : Finset N.M.C)

theorem fr_some {e : N.Leg} {x : (N.erase S).Leg} (h : fr N S e = some x) :
    ∃ k, (N.next ^ k) e = P4A.ι x ∧ ∀ k' < k, ((N.next ^ k') e).1 ∈ S := by
  unfold fr at h
  split at h
  · simp at h
  · rename_i k hk
    split at h
    · simp at h
    · rename_i hS
      obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.1 hk
      refine ⟨k, ?_, fun k' hk' => ?_⟩
      · cases h; rfl
      · simpa using hmin k' hk'

theorem fr_none {e : N.Leg} (h : fr N S e = none) : ∀ k, ((N.next ^ k) e).1 ∈ S := by
  intro k
  by_contra hk
  obtain ⟨k', hk', hkk⟩ := P4B.exists_pow_lt N (x := e) (y := (N.next ^ k) e)
    ⟨(k : ℤ), by simp⟩
  unfold fr at h
  split at h
  · rename_i hn
    have := List.find?_range_eq_none.1 hn k' hk'
    simp only [hkk, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at this
    exact hk this
  · rename_i k'' hk''
    split at h
    · rename_i hS
      have := (List.find?_range_eq_some.1 hk'').1
      simp only [decide_eq_true_eq] at this
      exact this hS
    · simp at h

theorem fr_eq_some {e : N.Leg} {x : (N.erase S).Leg} (k : ℕ) (hk : (N.next ^ k) e = P4A.ι x)
    (hmin : ∀ k' < k, ((N.next ^ k') e).1 ∈ S) : fr N S e = some x := by
  rcases hf : fr N S e with _ | y
  · have := fr_none N S hf k
    rw [hk] at this
    exact absurd this x.1.2
  · obtain ⟨j, hj, hjmin⟩ := fr_some N S hf
    have hjk : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have := hmin j h; rw [hj] at this; exact absurd this y.1.2
      · exact h
      · have := hjmin k h; rw [hk] at this; exact absurd this x.1.2
    subst hjk
    rw [hj] at hk
    exact congrArg some (P4A.ι_inj hk)

theorem fr_eq_none {e : N.Leg} (h : ∀ k, ((N.next ^ k) e).1 ∈ S) : fr N S e = none := by
  rcases hf : fr N S e with _ | y
  · rfl
  · obtain ⟨j, hj, -⟩ := fr_some N S hf
    have := h j
    rw [hj] at this
    exact absurd this y.1.2

theorem fr_ι (x : (N.erase S).Leg) : fr N S (P4A.ι x) = some x :=
  fr_eq_some N S 0 rfl fun _ h => absurd h (Nat.not_lt_zero _)

theorem fr_pow (e : N.Leg) (j : ℕ) (h : ∀ k < j, ((N.next ^ k) e).1 ∈ S) :
    fr N S ((N.next ^ j) e) = fr N S e := by
  rcases hf : fr N S e with _ | y
  · exact fr_eq_none N S fun k => by
      rw [← Equiv.Perm.mul_apply, ← pow_add]; exact fr_none N S hf _
  · obtain ⟨k, hk, hkmin⟩ := fr_some N S hf
    have hjk : j ≤ k := by
      by_contra hlt
      have := h k (by omega)
      rw [hk] at this; exact absurd this y.1.2
    refine fr_eq_some N S (k - j) ?_ fun k' hk' => ?_
    · rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjk, hk]
    · rw [← Equiv.Perm.mul_apply, ← pow_add]; exact hkmin _ (by omega)

theorem sameCycle_fr {e : N.Leg} {x : (N.erase S).Leg} (h : fr N S e = some x) :
    N.next.SameCycle e (P4A.ι x) := by
  obtain ⟨k, hk, -⟩ := fr_some N S h
  exact ⟨(k : ℤ), by rw [zpow_natCast, hk]⟩

theorem not_sameCycle_none {e : N.Leg} (h : fr N S e = none) (x : (N.erase S).Leg) :
    ¬ N.next.SameCycle e (P4A.ι x) := by
  intro hs
  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
  have := fr_none N S h k
  rw [hk] at this
  exact x.1.2 this

/-- Membership of a strand cycle through a kept leg, seen through `fr`. -/
theorem sameCycle_any (x : (N.erase S).Leg) (e : N.Leg) :
    decide (N.next.SameCycle e (P4A.ι x)) =
      (fr N S e).any fun y => decide ((N.erase S).next.SameCycle y x) := by
  rcases hf : fr N S e with _ | y
  · simpa using not_sameCycle_none N S hf x
  · have he := sameCycle_fr N S hf
    simp only [Option.any_some, decide_eq_decide]
    constructor
    · intro h; exact P4A.sameCycle_to_erase N S _ _ (he.symm.trans h)
    · intro h; exact he.trans (P4A.sameCycle_of_erase N S _ _ h)

theorem inc_underIn (s : OCode) (c : s.M.C) : s.Inc (s.underIn c) := by
  unfold Inc underIn
  have := s.o.opp c 0
  split_ifs with h
  · rw [show ((2 : ZMod 4)) = 0 + 2 by decide, this, h]; rfl
  · simpa using h

theorem idx_lt (s : OCode) (b : s.Starts) (d : s.Leg) (h : ∃ e ∈ b, s.next.SameCycle e d) :
    b.findIdx (fun e => decide (s.next.SameCycle e d)) < b.length :=
  List.findIdx_lt_length_of_exists (by simpa using h)

theorem start_same (s : OCode) (b : s.Starts) (d d' : s.Leg)
    (h : ∃ e ∈ b, s.next.SameCycle e d) :
    s.next.SameCycle (b.getD (b.findIdx (fun e => decide (s.next.SameCycle e d))) d') d := by
  have hl := idx_lt s b d h
  rw [List.getD_eq_getElem _ _ hl]
  simpa using List.findIdx_getElem (w := hl)

theorem off_lt (s : OCode) (x d : s.Leg) (h : s.next.SameCycle x d) :
    (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k) x = d)) <
      4 * s.card + 1 := by
  obtain ⟨k, hk, hk'⟩ := P4B.exists_pow_lt s h
  exact lt_of_le_of_lt (P4B.findIdx_range_le hk (by simpa using hk')) hk

/-- Ranks compare lexicographically: component position, then offset from the start. -/
theorem rank_lt_iff (s : OCode) (b : s.Starts) (d₁ d₂ : s.Leg)
    (h₁ : ∃ e ∈ b, s.next.SameCycle e d₁) (h₂ : ∃ e ∈ b, s.next.SameCycle e d₂) :
    s.rank b d₁ < s.rank b d₂ ↔
      b.findIdx (fun e => decide (s.next.SameCycle e d₁)) <
        b.findIdx (fun e => decide (s.next.SameCycle e d₂)) ∨
      (b.findIdx (fun e => decide (s.next.SameCycle e d₁)) =
        b.findIdx (fun e => decide (s.next.SameCycle e d₂)) ∧
      (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k)
        (b.getD (b.findIdx (fun e => decide (s.next.SameCycle e d₁))) d₁) = d₁)) <
      (List.range (4 * s.card + 1)).findIdx (fun k => decide ((s.next ^ k)
        (b.getD (b.findIdx (fun e => decide (s.next.SameCycle e d₁))) d₁) = d₂))) := by
  unfold OCode.rank
  simp only
  rw [lex_lt (off_lt s _ _ (start_same s b d₁ d₁ h₁)) (off_lt s _ _ (start_same s b d₂ d₂ h₂))]
  refine or_congr Iff.rfl (and_congr_right fun heq => ?_)
  have hl := idx_lt s b d₁ h₁
  rw [← heq, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]

/-- Ranks of kept legs compare the same way in the erasure, for the first-return base. -/
theorem rank_erase_lt (b : N.Starts) (x₁ x₂ : (N.erase S).Leg)
    (h₁ : ∃ e ∈ b, N.next.SameCycle e (P4A.ι x₁))
    (h₂ : ∃ e ∈ b, N.next.SameCycle e (P4A.ι x₂)) :
    (N.erase S).rank (b.filterMap (fr N S)) x₁ < (N.erase S).rank (b.filterMap (fr N S)) x₂ ↔
      N.rank b (P4A.ι x₁) < N.rank b (P4A.ι x₂) := by
  have cov : ∀ x : (N.erase S).Leg, (∃ e ∈ b, N.next.SameCycle e (P4A.ι x)) →
      ∃ y ∈ b.filterMap (fr N S), (N.erase S).next.SameCycle y x := by
    rintro x ⟨e, he, hex⟩
    rcases hf : fr N S e with _ | y
    · exact absurd hex (not_sameCycle_none N S hf x)
    · exact ⟨y, List.mem_filterMap.2 ⟨e, he, hf⟩,
        P4A.sameCycle_to_erase N S _ _ ((sameCycle_fr N S hf).symm.trans hex)⟩
  rw [rank_lt_iff (N.erase S) _ x₁ x₂ (cov x₁ h₁) (cov x₂ h₂), rank_lt_iff N b _ _ h₁ h₂,
    findIdx_filterMap_lt (fr N S) _ _ _ _ (sameCycle_any N S x₁) (sameCycle_any N S x₂),
    findIdx_filterMap_eq (fr N S) _ _ _ _ (sameCycle_any N S x₁) (sameCycle_any N S x₂)]
  refine or_congr Iff.rfl (and_congr_right fun heq => ?_)
  set s₀ := b.getD (b.findIdx fun e => decide (N.next.SameCycle e (P4A.ι x₁))) (P4A.ι x₁)
  set y₀ := (b.filterMap (fr N S)).getD ((b.filterMap (fr N S)).findIdx
    fun e => decide ((N.erase S).next.SameCycle e x₁)) x₁
  have hfy : fr N S s₀ = some y₀ :=
    findIdx_filterMap_get (fr N S) _ _ (sameCycle_any N S x₁) b (idx_lt N b _ h₁) _ _
  obtain ⟨τ, hτ, hτ'⟩ := fr_some N S hfy
  have hs₁ : N.next.SameCycle s₀ (P4A.ι x₁) := start_same N b _ _ h₁
  have hs₂ : N.next.SameCycle s₀ (P4A.ι x₂) := by
    have := start_same N b (P4A.ι x₂) (P4A.ι x₁) h₂
    rw [← heq] at this
    exact this
  have hy : N.next.SameCycle (P4A.ι y₀) s₀ := (sameCycle_fr N S hfy).symm
  have hE : ∀ x, N.next.SameCycle s₀ (P4A.ι x) →
      ∃ k < 4 * (N.erase S).card + 1, ((N.erase S).next ^ k) y₀ = x := fun x hx =>
    P4B.exists_pow_lt (N.erase S) (P4A.sameCycle_to_erase N S _ _ (hy.trans hx))
  have hNk : ∀ x : (N.erase S).Leg, N.next.SameCycle s₀ (P4A.ι x) →
      ∃ k < 4 * N.card + 1, (N.next ^ k) s₀ = P4A.ι x := fun x hx => P4B.exists_pow_lt N hx
  exact off_lt_iff (f := N.next) (g := (N.erase S).next) (ι := P4A.ι) (p := fun a => a.1 ∉ S)
    (fun y => by
      obtain ⟨m, hm, hk⟩ := P4A.erase_next N S y
      exact ⟨m, hm, fun k hk' => not_not.2 (hk k hk')⟩)
    (fun y => y.1.2) (fun _ _ h => P4A.ι_inj h) _ _ s₀ y₀ τ hτ
    (fun k hk => not_not.2 (hτ' k hk)) x₁ x₂ (hNk x₁ hs₁) (hE x₁ hs₁) (hNk x₂ hs₂) (hE x₂ hs₂)

/-- The common core: a crossing off `S` is bad for a base exactly when it is bad in the erasure
for the first-return base. -/
theorem bad_erase (b : N.Starts) (hcov : ∀ d, N.Inc d → ∃ e ∈ b, N.next.SameCycle e d)
    (c : N.M.C) (hc : c ∉ S) :
    (N.erase S).Bad (b.filterMap (fr N S)) ⟨c, hc⟩ ↔ N.Bad b c := by
  unfold OCode.Bad
  have hu := P4A.ι_underIn N S c hc
  have ho := P4A.ι_overIn N S c hc
  rw [rank_erase_lt N S b _ _ (hu ▸ hcov _ (inc_underIn N c)) (ho ▸ hcov _ (P4B.inc_overIn N c)),
    hu, ho]

end O1

namespace O1
open OCode

theorem rk_conj2 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : Equiv.Perm α) (g : Equiv.Perm β) (σ : α ≃ β) (h : ∀ d, g d = σ (f (σ.symm d)))
    (K : ℕ) (b : List α) (d : α) : P4A.rk g K (b.map σ) (σ d) = P4A.rk f K b d := by
  unfold P4A.rk
  simp only
  rw [List.findIdx_map]
  have h1 : ((fun e => decide (g.SameCycle e (σ d))) ∘ σ) =
      fun e => decide (f.SameCycle e d) :=
    funext fun e => by simp only [Function.comp, P4A.conj_sameCycle2 f g σ h]
  rw [h1, List.getD_map]
  have h2 : ∀ e : α,
      (fun k => decide ((g ^ k) (σ e) = σ d)) = fun k => decide ((f ^ k) e = d) :=
    fun e => funext fun k => by
      have := P4A.conj_zpow_apply2 f g σ h k e
      rw [zpow_natCast, zpow_natCast] at this
      rw [this]
      exact decide_eq_decide.2 ⟨fun h => σ.injective h, fun h => h ▸ rfl⟩
  rw [h2]

theorem card_oiso {s t : OCode} (i : OIso s.o t.o) : t.card = s.card :=
  (Fintype.card_congr i.e).symm

theorem rank_oiso {s t : OCode} (i : OIso s.o t.o) (b : s.Starts) (d : s.Leg) :
    t.rank (b.map i.leg) (i.leg d) = s.rank b d := by
  rw [P4A.rank_eq_rk, P4A.rank_eq_rk, card_oiso i]
  exact rk_conj2 s.next t.next i.legEquiv (fun d => by
    obtain ⟨d', rfl⟩ := i.legEquiv.surjective d
    rw [Equiv.symm_apply_apply]
    exact P4A.next_oiso s t i d') _ b d

/-- Oriented isomorphisms keep bad crossings. -/
theorem bad_oiso {s t : OCode} (i : OIso s.o t.o) (b : s.Starts) (c : s.M.C) :
    t.Bad (b.map i.leg) (i.e c) ↔ s.Bad b c := by
  unfold OCode.Bad
  rw [P4A.underIn_oiso, P4A.overIn_oiso, rank_oiso, rank_oiso]

theorem valid_oiso {s t : OCode} (i : OIso s.o t.o) (b : s.Starts) (hb : s.Valid b) :
    t.Valid (b.map i.leg) := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact (P4B.inc_leg i d').2 (h1 d' hd')
  · refine List.pairwise_map.2 (h2.imp fun h h' => h ((P4B.sameCycle_leg i _ _).1 h'))
  · obtain ⟨d', rfl⟩ := i.legEquiv.surjective d
    obtain ⟨e, he, hed⟩ := h3 d' ((P4B.inc_leg i d').1 hd)
    exact ⟨i.leg e, List.mem_map_of_mem he, (P4B.sameCycle_leg i _ _).2 hed⟩

theorem valid_perm {s : OCode} {l₁ l₂ : s.Starts} (hp : l₁.Perm l₂) (h : s.Valid l₁) :
    s.Valid l₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun d hd => h1 d (hp.mem_iff.2 hd), (hp.pairwise_iff fun h h' => h h'.symm).1 h2,
    fun d hd => ?_⟩
  obtain ⟨e, he, hed⟩ := h3 d hd
  exact ⟨e, hp.mem_iff.1 he, hed⟩

variable (N : OCode) (S : Finset N.M.C)

theorem inc_ι (x : (N.erase S).Leg) : (N.erase S).Inc x ↔ N.Inc (P4A.ι x) := Iff.rfl

/-- The first-return image of a valid base is a valid base of the erasure. -/
theorem valid_erase (b : N.Starts) (hb : N.Valid b) :
    (N.erase S).Valid (b.filterMap (fr N S)) := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, hex⟩ := List.mem_filterMap.1 hx
    obtain ⟨k, hk, -⟩ := fr_some N S hex
    rw [inc_ι, ← hk]
    exact (P4B.inc_pow N e k).2 (h1 e he)
  · refine h2.filterMap _ fun e e' hee' x hx x' hx' hxx' => hee' ?_
    exact (sameCycle_fr N S hx).trans ((P4A.sameCycle_of_erase N S _ _ hxx').trans
      (sameCycle_fr N S hx').symm)
  · obtain ⟨e, he, hex⟩ := h3 _ hx
    rcases hf : fr N S e with _ | y
    · exact absurd hex (not_sameCycle_none N S hf x)
    · exact ⟨y, List.mem_filterMap.2 ⟨e, he, hf⟩,
        P4A.sameCycle_to_erase N S _ _ ((sameCycle_fr N S hf).symm.trans hex)⟩

/-- A valid base of the erasure through the first return of `m` lifts to a valid base of `N`
starting at `m`; the extra starts lie on strands inside `S`. -/
theorem lift (m : N.Leg) (hm : N.Inc m) (r : List (N.erase S).Leg)
    (hv : (N.erase S).Valid ((fr N S m).toList ++ r)) :
    ∃ Z : N.Starts, (∀ z ∈ Z, fr N S z = none) ∧ N.Valid (m :: (r.map P4A.ι ++ Z)) := by
  obtain ⟨b₁, hb1, hb2, hb3⟩ := valid_exists N
  refine ⟨b₁.filter fun z => (fr N S z).isNone && !decide (N.next.SameCycle z m),
    fun z hz => ?_, ?_, ?_, ?_⟩
  · have := (List.mem_filter.1 hz).2
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hm
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      exact hv.1 x (List.mem_append_right _ hx)
    · exact hb1 d (List.mem_filter.1 hd).1
  · have hr : r.Pairwise fun d e => ¬ (N.erase S).next.SameCycle d e :=
      (List.pairwise_append.1 hv.2.1).2.1
    refine List.pairwise_cons.2 ⟨fun a ha hma => ?_, List.pairwise_append.2
      ⟨List.pairwise_map.2 (hr.imp fun h h' => h (P4A.sameCycle_to_erase N S _ _ h')),
        hb2.filter _, fun a ha z hz haz => ?_⟩⟩
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        rcases hfm : fr N S m with _ | y
        · exact not_sameCycle_none N S hfm x hma
        · have := (List.pairwise_append.1 hv.2.1).2.2 y (by simp [hfm]) x hx
          exact this (P4A.sameCycle_to_erase N S _ _ ((sameCycle_fr N S hfm).symm.trans hma))
      · have := (List.mem_filter.1 ha).2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this.2 hma.symm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have := (List.mem_filter.1 hz).2
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact not_sameCycle_none N S this.1 x haz.symm
  · intro d hd
    by_cases hdm : N.next.SameCycle m d
    · exact ⟨m, List.mem_cons_self, hdm⟩
    rcases hfd : fr N S d with _ | y
    · obtain ⟨e, he, hed⟩ := hb3 d hd
      refine ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filter.2 ⟨he, ?_⟩)),
        hed⟩
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine ⟨?_, fun hem => hdm (hem.symm.trans hed)⟩
      rcases hfe : fr N S e with _ | y
      · rfl
      · exact absurd (hed.symm.trans (sameCycle_fr N S hfe)) (not_sameCycle_none N S hfd y)
    · have hdy := sameCycle_fr N S hfd
      have hyinc : (N.erase S).Inc y := by
        obtain ⟨k, hk, -⟩ := fr_some N S hfd
        rw [inc_ι, ← hk]; exact (P4B.inc_pow N d k).2 hd
      obtain ⟨e, he, hey⟩ := hv.2.2 y hyinc
      rcases List.mem_append.1 he with he | he
      · have hfm : fr N S m = some e := by simpa using he
        exact absurd ((sameCycle_fr N S hfm).trans ((P4A.sameCycle_of_erase N S _ _ hey).trans
          hdy.symm)) hdm
      · exact ⟨P4A.ι e, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he)),
          (P4A.sameCycle_of_erase N S _ _ hey).trans hdy.symm⟩

theorem filterMap_lift (r : List (N.erase S).Leg) (Z : N.Starts)
    (hZ : ∀ z ∈ Z, fr N S z = none) : (r.map P4A.ι ++ Z).filterMap (fr N S) = r := by
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_eq_nil_iff.2 hZ, List.append_nil]
  have : (fr N S ∘ P4A.ι) = some := funext fun x => fr_ι N S x
  rw [this, List.filterMap_some]

theorem filterMap_single {α β : Type*} (f : α → Option β) (a : α) :
    [a].filterMap f = (f a).toList := by
  cases h : f a <;> simp [h]

/-- Number of bad crossings off `S`, counted in the erasure. -/
theorem card_bad_erase (b : N.Starts) (hcov : ∀ d, N.Inc d → ∃ e ∈ b, N.next.SameCycle e d) :
    (Finset.univ.filter fun c => c ∉ S ∧ N.Bad b c).card =
      (Finset.univ.filter fun x : (N.erase S).M.C =>
        (N.erase S).Bad (b.filterMap (fr N S)) x).card := by
  symm
  refine Finset.card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    (fun c hc => ?_)
  · have := (Finset.mem_filter.1 hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2, (bad_erase N S b hcov x.1 x.2).1 this⟩
  · obtain ⟨-, hcS, hcb⟩ := Finset.mem_filter.1 hc
    exact ⟨⟨c, hcS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (bad_erase N S b hcov c hcS).2 hcb⟩, rfl⟩

theorem card_bad_oiso {s t : OCode} (i : OIso s.o t.o) (b : s.Starts) :
    (Finset.univ.filter fun x => t.Bad (b.map i.leg) x).card =
      (Finset.univ.filter fun x => s.Bad b x).card := by
  symm
  refine Finset.card_bij (fun x _ => i.e x) (fun x hx => ?_)
    (fun x _ y _ h => i.e.injective h) (fun c hc => ?_)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (bad_oiso i b x).2 (Finset.mem_filter.1 hx).2⟩
  · obtain ⟨x, rfl⟩ := i.e.surjective c
    exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (bad_oiso i b x).1 (Finset.mem_filter.1 hc).2⟩, rfl⟩

variable {N}

theorem pass_mem_cross (A : N.Arc) (j : ℕ) (hj : j < A.len) : (A.pass j).1 ∈ A.cross :=
  Finset.mem_image.2 ⟨A.pass j, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩, rfl⟩

/-- The mark of an arc is the first return of its start outside the arc. -/
theorem mark_eq (A : N.Arc) : A.mark = fr N A.cross A.start := by
  have hfind : (List.range (4 * N.card + 1)).find?
      (fun j => decide (A.len ≤ j ∧ (A.pass j).1 ∉ A.cross)) =
      (List.range (4 * N.card + 1)).find?
        (fun k => decide (((N.next ^ k) A.start).1 ∉ A.cross)) := by
    refine List.find?_congr fun j _ => ?_
    by_cases hj : j < A.len
    · have h2 := pass_mem_cross A j hj
      have h3 : ((N.next ^ j) A.start).1 ∈ A.cross := h2
      simp [h2, h3]
    · simp only [OCode.Arc.pass]
      simp [show A.len ≤ j by omega]
  unfold OCode.Arc.mark fr
  rw [hfind]
  rfl

theorem fr_pass_len (A : N.Arc) : fr N A.cross (A.pass A.len) = fr N A.cross A.start :=
  fr_pow N A.cross A.start A.len fun k hk => pass_mem_cross A k hk

end O1

namespace O1
open OCode

/-- A base of `N` whose first-return image, carried by an oriented isomorphism, is the
first-return image of a base of `N'`: a crossing off the erased sets is bad on one side exactly
when it is bad on the other. -/
theorem bad_transfer (N N' : OCode) (S : Finset N.M.C) (S' : Finset N'.M.C)
    (i : OIso (N.erase S).o (N'.erase S').o) (b : N.Starts) (b' : N'.Starts) (hb : N.Valid b)
    (hb' : N'.Valid b') (he : b'.filterMap (fr N' S') = (b.filterMap (fr N S)).map i.leg)
    (x : (N.erase S).M.C) : N'.Bad b' (i.e x).1 ↔ N.Bad b x.1 := by
  have h1 := bad_erase N' S' b' hb'.2.2 (i.e x).1 (i.e x).2
  rw [he] at h1
  exact h1.symm.trans ((bad_oiso i _ x).trans (bad_erase N S b hb.2.2 x.1 x.2))

/-- Bad crossings off `S` of a base of `N`, read in a code isomorphic to the erasure. -/
theorem bad_transfer_iso (N T : OCode) (S : Finset N.M.C) (j : OIso (N.erase S).o T.o)
    (b : N.Starts) (hb : N.Valid b) (x : (N.erase S).M.C) :
    T.Bad ((b.filterMap (fr N S)).map j.leg) (j.e x) ↔ N.Bad b x.1 := by
  exact (bad_oiso j _ x).trans (bad_erase N S b hb.2.2 x.1 x.2)

/-- A valid base of `N` gives a valid base of any code isomorphic to an erasure of `N`, with
the same bad crossings off the erased set. -/
theorem base_iso (N T : OCode) (S : Finset N.M.C) (j : OIso (N.erase S).o T.o)
    (b : N.Starts) (hb : N.Valid b) (hd : ∀ c, c ∉ S → ¬ N.Bad b c) :
    ∃ b', T.Valid b' ∧ T.Desc b' := by
  refine ⟨(b.filterMap (fr N S)).map j.leg, valid_oiso j _ (valid_erase N S b hb), fun c h => ?_⟩
  obtain ⟨x, rfl⟩ := j.e.surjective c
  exact hd x.1 x.2 ((bad_transfer_iso N T S j b hb x).1 h)

/-- Arc replacement data carry a valid base through the mark: the image base of the erasure,
lifted to `N'` at a leg `m'` whose first return is the image of the first return of a start
`m` of `b`. -/
theorem lift_rel (N N' : OCode) (S : Finset N.M.C) (S' : Finset N'.M.C)
    (i : OIso (N.erase S).o (N'.erase S').o) (b₁ b₂ : N.Starts) (m : N.Leg) (m' : N'.Leg)
    (hb : N.Valid (b₁ ++ m :: b₂)) (hm' : N'.Inc m')
    (hfm : (fr N S m).map i.leg = fr N' S' m') :
    ∃ Z : N'.Starts, (∀ z ∈ Z, fr N' S' z = none) ∧
      N'.Valid (m' :: ((((b₁ ++ b₂).filterMap (fr N S)).map i.leg).map P4A.ι ++ Z)) := by
  refine lift N' S' m' hm' _ ?_
  have hv := valid_oiso i _ (valid_erase N S _ hb)
  refine valid_perm ?_ hv
  rw [← hfm, List.filterMap_append, List.filterMap_cons, List.filterMap_append]
  rcases fr N S m with _ | y
  · simp
  · simp only [List.map_append, List.map_cons, Option.map_some, Option.toList_some,
      List.singleton_append]
    exact List.perm_middle

end O1

namespace O1
open OCode

theorem card_image_congr {α γ δ : Type*} [DecidableEq γ] [DecidableEq δ] (s : Finset α)
    (f : α → γ) (g : α → δ) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  refine Finset.card_bij (fun C hC => g (Classical.choose (Finset.mem_image.1 hC)))
    (fun C hC => Finset.mem_image_of_mem _ (Classical.choose_spec (Finset.mem_image.1 hC)).1)
    (fun C₁ h₁ C₂ h₂ heq => ?_) (fun D hD => ?_)
  · have s1 := Classical.choose_spec (Finset.mem_image.1 h₁)
    have s2 := Classical.choose_spec (Finset.mem_image.1 h₂)
    rw [← s1.2, ← s2.2]
    exact (h _ s1.1 _ s2.1).2 heq
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hD
    have hC : f x ∈ s.image f := Finset.mem_image_of_mem _ hx
    refine ⟨f x, hC, ?_⟩
    have s1 := Classical.choose_spec (Finset.mem_image.1 hC)
    exact (h _ s1.1 _ hx).1 s1.2

variable (N : OCode)

/-- The strand cycle of a leg, as a finset. -/
def cyc (d : N.Leg) : Finset N.Leg := Finset.univ.filter fun e => N.next.SameCycle d e

theorem cyc_eq_iff (d d' : N.Leg) : cyc N d = cyc N d' ↔ N.next.SameCycle d d' := by
  constructor
  · intro h
    have : d' ∈ cyc N d := by rw [h]; simp [cyc, Equiv.Perm.SameCycle.refl]
    simpa [cyc] using this
  · intro h
    ext e
    simp only [cyc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem mem_cyc (d e : N.Leg) : e ∈ cyc N d ↔ N.next.SameCycle d e := by simp [cyc]

theorem inc_of_sameCycle {d e : N.Leg} (h : N.next.SameCycle d e) : N.Inc e ↔ N.Inc d := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact P4B.inc_pow N d k

theorem shift2_shift2 (d : N.Leg) : N.shift2 (N.shift2 d) = d := by
  obtain ⟨c, i⟩ := d
  change ((c, i + 2 + 2) : N.Leg) = (c, i)
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

theorem next_inv_apply (d : N.Leg) : N.next⁻¹ d = N.shift2 (N.M.α d) := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  change d = N.M.α (N.shift2 (N.shift2 (N.M.α d)))
  rw [shift2_shift2, N.M.α_α]

theorem sameCycle_shift2 (x y : N.Leg) :
    N.next.SameCycle (N.shift2 x) (N.shift2 y) ↔ N.next.SameCycle x y := by
  have h : N.next⁻¹ = N.shift2 * N.next * N.shift2⁻¹ := by
    ext1 d
    have : N.shift2⁻¹ d = N.shift2 d := by
      rw [Equiv.Perm.inv_eq_iff_eq, shift2_shift2]
    rw [next_inv_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]
    change _ = N.shift2 (N.M.α (N.shift2 (N.shift2 d)))
    rw [shift2_shift2]
  rw [← Equiv.Perm.sameCycle_inv, h, Equiv.Perm.sameCycle_conj]
  simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

theorem inc_shift2 (d : N.Leg) : N.Inc (N.shift2 d) ↔ ¬ N.Inc d := by
  unfold Inc
  change N.o.out (d.1, d.2 + 2) = false ↔ _
  rw [N.o.opp]
  cases N.o.out (d.1, d.2) <;> simp

variable (S : Finset N.M.C)

theorem walk_eq_next (d : N.Leg) (hd : d.1 ∈ S) :
    N.M.walk S (fun d => (d.1, d.2 + 2)) d = N.next d := by
  rw [walk_apply, effConn_of_mem _ _ _ (connOK_erase N.M S) _ hd]
  rfl

theorem walk_pow_next (d : N.Leg)
    (h : ∀ k, ((N.M.walk S (fun d => (d.1, d.2 + 2)) ^ k) d).1 ∈ S ∨ ((N.next ^ k) d).1 ∈ S) :
    ∀ k, (N.M.walk S (fun d => (d.1, d.2 + 2)) ^ k) d = (N.next ^ k) d := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    rcases h k with h' | h'
    · rw [← ih]; exact walk_eq_next N S _ h'
    · exact walk_eq_next N S _ h'

/-- Orbits of the walk inside `S` are strand cycles inside `S`. -/
theorem inside_iff (d : N.Leg) :
    (∀ e, (N.M.walk S (fun d => (d.1, d.2 + 2))).SameCycle d e → e.1 ∈ S) ↔
      ∀ e ∈ cyc N d, e.1 ∈ S := by
  constructor
  · intro h
    have hw := walk_pow_next N S d fun k => Or.inl (h _ ⟨(k : ℤ), by rw [zpow_natCast]⟩)
    intro e he
    obtain ⟨k, rfl⟩ := ((mem_cyc N d e).1 he).exists_nat_pow_eq
    rw [← hw]
    exact h _ ⟨(k : ℤ), by rw [zpow_natCast]⟩
  · intro h
    have hw := walk_pow_next N S d fun k =>
      Or.inr (h _ ((mem_cyc N d _).2 ⟨(k : ℤ), by rw [zpow_natCast]⟩))
    intro e he
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    rw [hw]
    exact h _ ((mem_cyc N d _).2 ⟨(k : ℤ), by rw [zpow_natCast]⟩)

theorem walkCyc_eq (d : N.Leg)
    (h : ∀ e, (N.M.walk S (fun d => (d.1, d.2 + 2))).SameCycle d e → e.1 ∈ S) :
    (Finset.univ.filter fun e => (N.M.walk S (fun d => (d.1, d.2 + 2))).SameCycle d e) =
      cyc N d := by
  have hw := walk_pow_next N S d fun k => Or.inl (h _ ⟨(k : ℤ), by rw [zpow_natCast]⟩)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cyc]
  constructor
  · intro he
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    rw [hw]; exact ⟨(k : ℤ), by rw [zpow_natCast]⟩
  · intro he
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    rw [← hw]; exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

/-- Predicate on cycle finsets: every leg lies in `S`. -/
def Inside (C : Finset N.Leg) : Prop := ∀ e ∈ C, e.1 ∈ S

instance (C : Finset N.Leg) : Decidable (Inside N S C) := by unfold Inside; infer_instance

theorem loopOrbits_eq : N.M.loopOrbits S (fun d => (d.1, d.2 + 2)) =
    ((Finset.univ.filter fun d => Inside N S (cyc N d)).image (cyc N)).card := by
  unfold loopOrbits
  congr 1
  have hf : (Finset.univ.filter fun d : N.Leg =>
      ∀ e, (N.M.walk S (fun d => (d.1, d.2 + 2))).SameCycle d e → e.1 ∈ S) =
      Finset.univ.filter fun d => Inside N S (cyc N d) := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact inside_iff N S d
  rw [hf]
  refine Finset.image_congr fun d hd => walkCyc_eq N S d ?_
  exact (inside_iff N S d).2 (Finset.mem_filter.1 hd).2

theorem inside_shift2 (d : N.Leg) :
    Inside N S (cyc N (N.shift2 d)) ↔ Inside N S (cyc N d) := by
  unfold Inside
  simp only [mem_cyc]
  constructor
  · intro h e he
    have := h (N.shift2 e) ((sameCycle_shift2 N d e).2 he)
    exact this
  · intro h e he
    have := h (N.shift2 e) (by rw [← sameCycle_shift2 N, shift2_shift2]; exact he)
    exact this

/-- Erased strand cycles come in pairs: each strand is two cycles of `next`. -/
theorem loop_half : ((Finset.univ.filter fun d => Inside N S (cyc N d)).image (cyc N)).card =
    2 * (((Finset.univ.filter N.Inc).filter fun d => Inside N S (cyc N d)).image
      (cyc N)).card := by
  set F := Finset.univ.filter fun d => Inside N S (cyc N d)
  have split := Finset.card_filter_add_card_filter_not (s := F.image (cyc N))
    (fun C => ∀ e ∈ C, N.Inc e)
  rw [Finset.filter_image, Finset.filter_image] at split
  have hI : ∀ d, (∀ e ∈ cyc N d, N.Inc e) ↔ N.Inc d := fun d =>
    ⟨fun h => h d ((mem_cyc N d d).2 (Equiv.Perm.SameCycle.refl _ _)),
      fun h e he => (inc_of_sameCycle N ((mem_cyc N d e).1 he)).2 h⟩
  set G := (Finset.univ.filter N.Inc).filter fun d => Inside N S (cyc N d)
  have e1 : F.filter (fun d => ∀ e ∈ cyc N d, N.Inc e) = G := by
    ext d
    simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and, hI]
    exact and_comm
  have e2 : F.filter (fun d => ¬ ∀ e ∈ cyc N d, N.Inc e) = G.image N.shift2 := by
    ext d
    simp only [F, G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hI]
    constructor
    · intro h
      exact ⟨N.shift2 d, ⟨(inc_shift2 N d).2 h.2, (inside_shift2 N S d).2 h.1⟩,
        shift2_shift2 N d⟩
    · rintro ⟨e, ⟨he, hin⟩, rfl⟩
      exact ⟨(inside_shift2 N S e).2 hin, by rw [inc_shift2]; exact not_not.2 he⟩
  have e3 : ((G.image N.shift2).image (cyc N)).card = (G.image (cyc N)).card := by
    rw [Finset.image_image]
    refine (card_image_congr _ _ _ fun x _ y _ => ?_)
    simp only [Function.comp, cyc_eq_iff, sameCycle_shift2]
  rw [e1, e2, e3] at split
  omega

/-- Strand cycles of the erasure are the strand cycles of `N` leaving `S`. -/
theorem ncycles_erase : (N.erase S).ncycles =
    (((Finset.univ.filter N.Inc).filter fun d => ¬ Inside N S (cyc N d)).image (cyc N)).card := by
  unfold OCode.ncycles
  rw [card_image_congr (g := fun x => cyc N (P4A.ι x)) _ _ fun x _ y _ => ?_]
  · rw [show (fun x => cyc N (P4A.ι x)) = cyc N ∘ P4A.ι from rfl, ← Finset.image_image]
    congr 1
    ext C
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨P4A.ι x, ⟨hx, fun h => ?_⟩, rfl⟩
      exact x.1.2 (h _ ((mem_cyc N _ _).2 (Equiv.Perm.SameCycle.refl _ _)))
    · rintro ⟨d, ⟨hd, hout⟩, rfl⟩
      unfold Inside at hout
      push Not at hout
      obtain ⟨e, he, heS⟩ := hout
      have hde := (mem_cyc N d e).1 he
      refine ⟨P4A.ι (⟨⟨e.1, heS⟩, e.2⟩ : (N.erase S).Leg),
        ⟨⟨⟨e.1, heS⟩, e.2⟩, (inc_of_sameCycle N hde).2 hd, rfl⟩, ?_⟩
      exact (cyc_eq_iff N _ _).2 hde.symm
  · show cyc (N.erase S) x = cyc (N.erase S) y ↔ _
    rw [cyc_eq_iff, cyc_eq_iff]
    exact ⟨P4A.sameCycle_of_erase N S _ _, P4A.sameCycle_to_erase N S _ _⟩

/-- Erasure keeps the number of components (strands inside the erased set become free
circles). -/
theorem ncomp_erase_core : (N.erase S).ncomp = N.ncomp := by
  unfold OCode.ncomp
  have hfree : (N.erase S).M.free =
      N.M.free + N.M.loopOrbits S (fun d => (d.1, d.2 + 2)) / 2 := rfl
  have hN : N.ncycles = ((Finset.univ.filter N.Inc).image (cyc N)).card := rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.filter N.Inc).image (cyc N)) (Inside N S)
  rw [Finset.filter_image, Finset.filter_image] at hsplit
  rw [hfree, loopOrbits_eq, loop_half, ncycles_erase, hN, ← hsplit, Nat.mul_div_cancel_left _
    (by norm_num)]
  omega

end O1

namespace O1

set_option linter.unusedVariables false in
/-- Descending transfers along arc replacement data. -/
theorem desc_transfer (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsTop)
    (hA' : A'.IsTop) (hr : N.ArcRel N' A A') (b : N.Starts) (hb : N.Valid b)
    (hh : b.head? = some A.start) (hd : N.Desc b) : ∃ b', N'.Valid b' ∧ N'.Desc b' := by
  obtain ⟨i, hi⟩ := hr
  cases b with
  | nil => simp at hh
  | cons a rest =>
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hfm : (fr N A.cross A.start).map i.leg = fr N' A'.cross A'.start := by
    rw [← mark_eq, ← mark_eq, ← hi]; rfl
  obtain ⟨Z, hZ, hv⟩ := lift_rel N N' A.cross A'.cross i [] rest A.start A'.start hb hA'.1.1 hfm
  refine ⟨_, hv, fun c h => ?_⟩
  by_cases hc : c ∈ A'.cross
  · exact P4A.not_bad_of_top N' A' hA' _ hv rfl c hc h
  have he : (A'.start :: (((([] ++ rest).filterMap (fr N A.cross)).map i.leg).map P4A.ι ++
      Z)).filterMap (fr N' A'.cross) = ((A.start :: rest).filterMap (fr N A.cross)).map i.leg := by
    rw [← List.singleton_append, List.filterMap_append, filterMap_lift _ _ _ _ hZ,
      filterMap_single, ← hfm, List.nil_append, List.filterMap_cons]
    rcases fr N A.cross A.start <;> rfl
  obtain ⟨x, hx⟩ := i.e.surjective ⟨c, hc⟩
  have := (bad_transfer N N' A.cross A'.cross i _ _ hb hv he x).1
  rw [hx] at this
  exact hd x.1 (this h)

set_option linter.unusedVariables false in
/-- Descending transfers to the erasure of a closed top component. -/
theorem desc_transfer_closed (N T : OCode) (U : N.Arc) (hU : U.IsTop) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (b : N.Starts) (hb : N.Valid b)
    (hh : b.head? = some U.start) (hd : N.Desc b) : ∃ b', T.Valid b' ∧ T.Desc b' :=
  base_iso N T U.cross j b hb fun c _ => hd c

/-- Erasure keeps the number of components. -/
theorem ncomp_erase (N : OCode) (S : Finset N.M.C) : (N.erase S).ncomp = N.ncomp :=
  ncomp_erase_core N S

/-- Erasure keeps self-crossings. -/
theorem self_erase (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) :
    (N.erase S).Self ⟨c, hc⟩ ↔ N.Self c :=
  P4A.self_erase N S c hc

end O1

namespace O1
open P4B (ArcLast nbad)

set_option linter.unusedVariables false in
/-- Bases ending after the arc transfer along arc replacement data, keeping the number of bad
crossings off the arc. -/
theorem arcRel_base (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsBottom)
    (hA' : A'.IsBottom) (hr : N.ArcRel N' A A') (b : N.Starts) (hb : N.Valid b)
    (hl : ArcLast A b) : ∃ b', N'.Valid b' ∧ ArcLast A' b' ∧ nbad A' b' = nbad A b := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨b₀, rfl⟩ := hl
  have hfm : (fr N A.cross (A.pass A.len)).map i.leg = fr N' A'.cross (A'.pass A'.len) := by
    rw [fr_pass_len, fr_pass_len, ← mark_eq, ← mark_eq, ← hi]; rfl
  obtain ⟨Z, hZ, hv⟩ := lift_rel N N' A.cross A'.cross i b₀ [] _ _ hb
    (P4B.inc_pass A' hA'.1 _) hfm
  set R := (((b₀ ++ []).filterMap (fr N A.cross)).map i.leg).map P4A.ι
  have hp : (A'.pass A'.len :: (R ++ Z)).Perm ((Z ++ R) ++ [A'.pass A'.len]) :=
    ((List.perm_append_singleton _ _).trans (List.Perm.cons _ List.perm_append_comm)).symm
  have hv' := valid_perm hp hv
  have he : ((Z ++ R) ++ [A'.pass A'.len]).filterMap (fr N' A'.cross) =
      ((b₀ ++ [A.pass A.len]).filterMap (fr N A.cross)).map i.leg := by
    have hR : R.filterMap (fr N' A'.cross) = ((b₀ ++ []).filterMap (fr N A.cross)).map i.leg := by
      have := filterMap_lift N' A'.cross (((b₀ ++ []).filterMap (fr N A.cross)).map i.leg) []
        (fun _ h => absurd h List.not_mem_nil)
      rwa [List.append_nil] at this
    rw [List.filterMap_append, List.filterMap_append, List.filterMap_eq_nil_iff.2 hZ,
      List.nil_append, hR, filterMap_single, ← hfm, List.append_nil, List.filterMap_append,
      filterMap_single, List.map_append]
    rcases fr N A.cross (A.pass A.len) <;> rfl
  refine ⟨(Z ++ R) ++ [A'.pass A'.len], hv', ⟨Z ++ R, rfl⟩, ?_⟩
  unfold P4B.nbad
  rw [card_bad_erase N' A'.cross _ hv'.2.2, card_bad_erase N A.cross _ hb.2.2, he, card_bad_oiso]

set_option linter.unusedVariables false in
/-- A base ending with a closed bottom component transfers to any code oriented-isomorphic to
the erasure of that component; if it is descending off the component, so is the transfer. -/
theorem closed_base (N N'' : OCode) (U : N.Arc) (hU : U.IsBottom) (hc : U.Closed)
    (j : OIso (N.erase U.cross).o N''.o) (b : N.Starts) (hb : N.Valid b) (hl : ArcLast U b)
    (h0 : nbad U b = 0) : ∃ b'', N''.Valid b'' ∧ N''.Desc b'' := by
  refine base_iso N N'' U.cross j b hb fun c hcU hbad => ?_
  unfold P4B.nbad at h0
  exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0) (Finset.mem_univ c) ⟨hcU, hbad⟩

end O1

end Params

end Khovanov.Code
