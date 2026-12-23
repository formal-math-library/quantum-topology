import Canon.Topology.Knot.Polynomial.Existence.SwapErase

namespace Khovanov.Code.Params
open LinkCode OCode

namespace U4X

/-- The leg of `N` under a leg of an erasure. -/
def ι {N : OCode} {S : Finset N.M.C} (d : (N.erase S).Leg) : N.Leg := (d.1.1, d.2)

theorem ι_inj {N : OCode} {S : Finset N.M.C} {d e : (N.erase S).Leg} (h : ι d = ι e) :
    d = e := by
  obtain ⟨⟨c, hc⟩, i⟩ := d
  obtain ⟨⟨c', hc'⟩, i'⟩ := e
  simp only [ι, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The strand successor of an erasure is the first return of the strand successor. -/
theorem erase_next (N : OCode) (S : Finset N.M.C) (d : (N.erase S).Leg) :
    ∃ m, ι ((N.erase S).next d) = (N.next ^ (m + 1)) (ι d) ∧
      ∀ k < m, ((N.next ^ (k + 1)) (ι d)).1 ∈ S := by
  obtain ⟨n, hn, hk⟩ := (N.M.splice_α_eq_iff S (fun d => (d.1, d.2 + 2)) (d.1, d.2 + 2)
    ((N.erase S).next d)).1 rfl
  have key : ∀ k ≤ n, (N.M.walk S (fun d => (d.1, d.2 + 2)) ^ (k + 1)) (d.1.1, d.2 + 2) =
      (N.next ^ (k + 1)) (ι d) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, walk_apply, effConn_of_not_mem _ _ _ _ d.1.2, pow_one]
      rfl
    | succ k ih =>
      intro hkn
      have hmem := hk k (by omega)
      rw [ih (by omega)] at hmem
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), walk_apply,
        effConn_of_mem _ _ _ (connOK_erase N.M S) _ hmem, pow_succ' N.next (k + 1),
        Equiv.Perm.mul_apply]
      rfl
  refine ⟨n, ?_, fun k hk' => ?_⟩
  · rw [← key n le_rfl, hn]; rfl
  · rw [← key k (by omega)]; exact hk k hk'

theorem sameCycle_of_erase (N : OCode) (S : Finset N.M.C) (d e : (N.erase S).Leg)
    (h : (N.erase S).next.SameCycle d e) : N.next.SameCycle (ι d) (ι e) := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    refine ih.trans ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨m, hm, -⟩ := erase_next N S (((N.erase S).next ^ i) d)
    rw [hm]
    exact ⟨(m + 1 : ℕ), by rw [zpow_natCast]⟩

theorem sameCycle_to_erase (N : OCode) (S : Finset N.M.C) (d e : (N.erase S).Leg)
    (h : N.next.SameCycle (ι d) (ι e)) : (N.erase S).next.SameCycle d e := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  clear h
  induction i using Nat.strong_induction_on generalizing d with
  | _ i IH =>
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [pow_zero, Equiv.Perm.one_apply] at hi
    rw [ι_inj hi]
  · obtain ⟨m, hm, hk⟩ := erase_next N S d
    have hmi : m + 1 ≤ i := by
      by_contra hlt
      have := hk (i - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, hi] at this
      exact e.1.2 this
    have hrest : (N.next ^ (i - (m + 1))) (ι ((N.erase S).next d)) = ι e := by
      rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmi, hi]
    exact (Equiv.Perm.SameCycle.refl _ _ |>.trans ⟨1, by simp⟩).trans
      (IH _ (by omega) _ hrest)

theorem ι_underIn (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) :
    ι ((N.erase S).underIn ⟨c, hc⟩) = N.underIn c := by
  simp only [OCode.underIn, ι]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem ι_overIn (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) :
    ι ((N.erase S).overIn ⟨c, hc⟩) = N.overIn c := by
  simp only [OCode.overIn, ι]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1

theorem exists_pow_lt (s : OCode) {x y : s.Leg} (h : s.next.SameCycle x y) :
    ∃ k < 4 * s.card + 1, (s.next ^ k) x = y := by
  by_cases hx : x ∈ s.next.support
  · obtain ⟨i, hi, hxy⟩ := h.exists_pow_eq_of_mem_support hx
    refine ⟨i, lt_of_lt_of_le hi ?_, hxy⟩
    have := Finset.card_le_univ (s.next.cycleOf x).support
    rw [Fintype.card_prod, ZMod.card] at this
    unfold card; omega
  · rw [Equiv.Perm.notMem_support] at hx
    exact ⟨0, by omega, (h.eq_of_left hx).symm ▸ rfl⟩

theorem findIdx_range_le {K k : ℕ} {p : ℕ → Bool} (_hk : k < K) (h : p k = true) :
    (List.range K).findIdx p ≤ k := by
  by_contra hlt
  have := List.not_of_lt_findIdx (Nat.lt_of_not_le hlt)
  simp [h] at this

theorem findIdx_range_spec {K : ℕ} {p : ℕ → Bool} (h : (List.range K).findIdx p < K) :
    p ((List.range K).findIdx p) = true := by
  have h' : (List.range K).findIdx p < (List.range K).length := by simpa using h
  have := List.findIdx_getElem (w := h')
  simpa using this

theorem inc_overIn (s : OCode) (c : s.M.C) : s.Inc (s.overIn c) := by
  unfold Inc overIn
  have := s.o.opp c 1
  split_ifs with h
  · rw [show ((3 : ZMod 4)) = 1 + 2 by decide, this, h]; rfl
  · simpa using h

theorem inc_next (s : OCode) (d : s.Leg) : s.Inc (s.next d) ↔ s.Inc d := by
  unfold Inc
  change s.o.out (s.M.α (d.1, d.2 + 2)) = false ↔ _
  rw [s.o.edge, s.o.opp, Bool.not_not]

theorem inc_pow (s : OCode) (d : s.Leg) (k : ℕ) : s.Inc ((s.next ^ k) d) ↔ s.Inc d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, inc_next, ih]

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
  have hoK : o < K := lt_of_le_of_lt (findIdx_range_le hk0 (by simpa using hk0')) hk0
  have hoE : (f ^ o) x = ι d := by simpa using findIdx_range_spec hoK
  have hoMin : ∀ t, (f ^ t) x = ι d → o ≤ t := by
    intro t ht
    by_cases htK : t < K
    · exact findIdx_range_le htK (by simpa using ht)
    · omega
  have heK : e < KE := lt_of_le_of_lt (findIdx_range_le hj0 (by simpa using hj0')) hj0
  have heE : (g ^ e) y₀ = d := by simpa using findIdx_range_spec heK
  have heMin : ∀ n, (g ^ n) y₀ = d → e ≤ n := by
    intro n hn
    by_cases hnK : n < KE
    · exact findIdx_range_le hnK (by simpa using hn)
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
    lt_of_le_of_lt (findIdx_range_le hk0 (by simpa using hk0')) hk0
  have hoE := findIdx_range_spec hoK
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
    ∃ k, (N.next ^ k) e = ι x ∧ ∀ k' < k, ((N.next ^ k') e).1 ∈ S := by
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
  obtain ⟨k', hk', hkk⟩ := exists_pow_lt N (x := e) (y := (N.next ^ k) e)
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

theorem fr_eq_some {e : N.Leg} {x : (N.erase S).Leg} (k : ℕ) (hk : (N.next ^ k) e = ι x)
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
    exact congrArg some (ι_inj hk)

theorem fr_eq_none {e : N.Leg} (h : ∀ k, ((N.next ^ k) e).1 ∈ S) : fr N S e = none := by
  rcases hf : fr N S e with _ | y
  · rfl
  · obtain ⟨j, hj, -⟩ := fr_some N S hf
    have := h j
    rw [hj] at this
    exact absurd this y.1.2

theorem fr_ι (x : (N.erase S).Leg) : fr N S (ι x) = some x :=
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
    N.next.SameCycle e (ι x) := by
  obtain ⟨k, hk, -⟩ := fr_some N S h
  exact ⟨(k : ℤ), by rw [zpow_natCast, hk]⟩

theorem not_sameCycle_none {e : N.Leg} (h : fr N S e = none) (x : (N.erase S).Leg) :
    ¬ N.next.SameCycle e (ι x) := by
  intro hs
  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
  have := fr_none N S h k
  rw [hk] at this
  exact x.1.2 this

/-- Membership of a strand cycle through a kept leg, seen through `fr`. -/
theorem sameCycle_any (x : (N.erase S).Leg) (e : N.Leg) :
    decide (N.next.SameCycle e (ι x)) =
      (fr N S e).any fun y => decide ((N.erase S).next.SameCycle y x) := by
  rcases hf : fr N S e with _ | y
  · simpa using not_sameCycle_none N S hf x
  · have he := sameCycle_fr N S hf
    simp only [Option.any_some, decide_eq_decide]
    constructor
    · intro h; exact sameCycle_to_erase N S _ _ (he.symm.trans h)
    · intro h; exact he.trans (sameCycle_of_erase N S _ _ h)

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
  obtain ⟨k, hk, hk'⟩ := exists_pow_lt s h
  exact lt_of_le_of_lt (findIdx_range_le hk (by simpa using hk')) hk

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
    (h₁ : ∃ e ∈ b, N.next.SameCycle e (ι x₁))
    (h₂ : ∃ e ∈ b, N.next.SameCycle e (ι x₂)) :
    (N.erase S).rank (b.filterMap (fr N S)) x₁ < (N.erase S).rank (b.filterMap (fr N S)) x₂ ↔
      N.rank b (ι x₁) < N.rank b (ι x₂) := by
  have cov : ∀ x : (N.erase S).Leg, (∃ e ∈ b, N.next.SameCycle e (ι x)) →
      ∃ y ∈ b.filterMap (fr N S), (N.erase S).next.SameCycle y x := by
    rintro x ⟨e, he, hex⟩
    rcases hf : fr N S e with _ | y
    · exact absurd hex (not_sameCycle_none N S hf x)
    · exact ⟨y, List.mem_filterMap.2 ⟨e, he, hf⟩,
        sameCycle_to_erase N S _ _ ((sameCycle_fr N S hf).symm.trans hex)⟩
  rw [rank_lt_iff (N.erase S) _ x₁ x₂ (cov x₁ h₁) (cov x₂ h₂), rank_lt_iff N b _ _ h₁ h₂,
    findIdx_filterMap_lt (fr N S) _ _ _ _ (sameCycle_any N S x₁) (sameCycle_any N S x₂),
    findIdx_filterMap_eq (fr N S) _ _ _ _ (sameCycle_any N S x₁) (sameCycle_any N S x₂)]
  refine or_congr Iff.rfl (and_congr_right fun heq => ?_)
  set s₀ := b.getD (b.findIdx fun e => decide (N.next.SameCycle e (ι x₁))) (ι x₁)
  set y₀ := (b.filterMap (fr N S)).getD ((b.filterMap (fr N S)).findIdx
    fun e => decide ((N.erase S).next.SameCycle e x₁)) x₁
  have hfy : fr N S s₀ = some y₀ :=
    findIdx_filterMap_get (fr N S) _ _ (sameCycle_any N S x₁) b (idx_lt N b _ h₁) _ _
  obtain ⟨τ, hτ, hτ'⟩ := fr_some N S hfy
  have hs₁ : N.next.SameCycle s₀ (ι x₁) := start_same N b _ _ h₁
  have hs₂ : N.next.SameCycle s₀ (ι x₂) := by
    have := start_same N b (ι x₂) (ι x₁) h₂
    rw [← heq] at this
    exact this
  have hy : N.next.SameCycle (ι y₀) s₀ := (sameCycle_fr N S hfy).symm
  have hE : ∀ x, N.next.SameCycle s₀ (ι x) →
      ∃ k < 4 * (N.erase S).card + 1, ((N.erase S).next ^ k) y₀ = x := fun x hx =>
    exists_pow_lt (N.erase S) (sameCycle_to_erase N S _ _ (hy.trans hx))
  have hNk : ∀ x : (N.erase S).Leg, N.next.SameCycle s₀ (ι x) →
      ∃ k < 4 * N.card + 1, (N.next ^ k) s₀ = ι x := fun x hx => exists_pow_lt N hx
  exact off_lt_iff (f := N.next) (g := (N.erase S).next) (ι := ι) (p := fun a => a.1 ∉ S)
    (fun y => by
      obtain ⟨m, hm, hk⟩ := erase_next N S y
      exact ⟨m, hm, fun k hk' => not_not.2 (hk k hk')⟩)
    (fun y => y.1.2) (fun _ _ h => ι_inj h) _ _ s₀ y₀ τ hτ
    (fun k hk => not_not.2 (hτ' k hk)) x₁ x₂ (hNk x₁ hs₁) (hE x₁ hs₁) (hNk x₂ hs₂) (hE x₂ hs₂)

/-- The common core: a crossing off `S` is bad for a base exactly when it is bad in the erasure
for the first-return base. -/
theorem bad_erase (b : N.Starts) (hcov : ∀ d, N.Inc d → ∃ e ∈ b, N.next.SameCycle e d)
    (c : N.M.C) (hc : c ∉ S) :
    (N.erase S).Bad (b.filterMap (fr N S)) ⟨c, hc⟩ ↔ N.Bad b c := by
  unfold OCode.Bad
  have hu := ι_underIn N S c hc
  have ho := ι_overIn N S c hc
  rw [rank_erase_lt N S b _ _ (hu ▸ hcov _ (inc_underIn N c)) (ho ▸ hcov _ (inc_overIn N c)),
    hu, ho]

theorem inc_ι (x : (N.erase S).Leg) : (N.erase S).Inc x ↔ N.Inc (ι x) := Iff.rfl

/-- The first-return image of a valid base is a valid base of the erasure. -/
theorem valid_erase (b : N.Starts) (hb : N.Valid b) :
    (N.erase S).Valid (b.filterMap (fr N S)) := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun x hx => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, hex⟩ := List.mem_filterMap.1 hx
    obtain ⟨k, hk, -⟩ := fr_some N S hex
    rw [inc_ι, ← hk]
    exact (inc_pow N e k).2 (h1 e he)
  · refine h2.filterMap _ fun e e' hee' x hx x' hx' hxx' => hee' ?_
    exact (sameCycle_fr N S hx).trans ((sameCycle_of_erase N S _ _ hxx').trans
      (sameCycle_fr N S hx').symm)
  · obtain ⟨e, he, hex⟩ := h3 _ hx
    rcases hf : fr N S e with _ | y
    · exact absurd hex (not_sameCycle_none N S hf x)
    · exact ⟨y, List.mem_filterMap.2 ⟨e, he, hf⟩,
        sameCycle_to_erase N S _ _ ((sameCycle_fr N S hf).symm.trans hex)⟩

end U4X

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace U4X

theorem linkCode_eq {C : Type} {fin : Fintype C} {dec : DecidableEq C}
    {a a' : C × ZMod 4 → C × ZMod 4}
    {h1 : ∀ d, a (a d) = d} {h2 : ∀ d, a d ≠ d} {h1' : ∀ d, a' (a' d) = d}
    {h2' : ∀ d, a' d ≠ d} {f f' : ℕ} (ha : a = a') (hf : f = f') :
    (@LinkCode.mk C fin dec a h1 h2 f) = @LinkCode.mk C fin dec a' h1' h2' f' := by
  subst ha hf; rfl

theorem ocode_eq {M M' : LinkCode} (o : M.Orientation) (o' : M'.Orientation) (h : M = M')
    (ho : ∀ d, o.out d = o'.out (cast (congrArg (fun M : LinkCode => M.C × ZMod 4) h) d)) :
    (⟨M, o⟩ : OCode) = ⟨M', o'⟩ := by
  subst h
  obtain ⟨out, _, _⟩ := o
  obtain ⟨out', _, _⟩ := o'
  have : out = out' := funext ho
  subst this
  rfl

variable {s : OCode} {x : s.M.C}

theorem turn_off (k : ZMod 4) (d : s.Leg) (h : d.1 ≠ x) : s.M.turn x k d = d := by
  simp [LinkCode.turn_eq, h]

/-- Switching a crossing off `S` commutes with erasing `S`. -/
theorem switch_erase (S : Finset s.M.C) (hx : x ∉ S) :
    (s.switch x).erase S = (s.erase S).switch ⟨x, hx⟩ := by
  have hconn : ∀ d, (s.M.switch x).effConn S (fun d => (d.1, d.2 + 2)) (s.M.turnEquiv x 1 d) =
      s.M.turnEquiv x 1 (s.M.effConn S (fun d => (d.1, d.2 + 2)) d) := by
    intro d
    show (s.M.switch x).effConn S _ (s.M.turn x 1 d) = s.M.turn x 1 _
    by_cases hd : d.1 ∈ S
    · have hdx : d.1 ≠ x := fun h => hx (h ▸ hd)
      have e1 : (s.M.switch x).effConn S (fun d => (d.1, d.2 + 2)) d = (d.1, d.2 + 2) :=
        LinkCode.effConn_of_mem (s.M.switch x) S _ (connOK_erase _ _) d hd
      rw [turn_off 1 d hdx, effConn_of_mem s.M _ _ (connOK_erase _ _) _ hd,
        turn_off 1 (d.1, d.2 + 2) hdx]
      exact e1
    · have e1 : (s.M.switch x).effConn S (fun d => (d.1, d.2 + 2)) (s.M.turn x 1 d) =
          s.M.turn x 1 d :=
        LinkCode.effConn_of_not_mem (s.M.switch x) S _ _ (by rw [turn_fst]; exact hd)
      rw [effConn_of_not_mem s.M _ _ _ hd]
      exact e1
  have hL : ∀ d, (s.M.turnEquiv x 1 d).1 = (Equiv.refl s.M.C) d.1 := fun d => turn_fst _ _ _ _
  have hS : ∀ c, (Equiv.refl s.M.C) c ∈ S ↔ c ∈ S := fun _ => Iff.rfl
  have hleg : ∀ (k : ZMod 4) (y : (s.M.erase S).C × ZMod 4),
      spliceLeg (M := s.M) (M' := s.M.switch x) (Equiv.refl _) (s.M.turnEquiv x k)
        (fun d => turn_fst _ _ _ _) hS (fun d => (d.1, d.2 + 2)) (fun d => (d.1, d.2 + 2)) y =
      (s.M.erase S).turn ⟨x, hx⟩ k y := by
    intro k y
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (s.M.turn x k (y.1.1, y.2)).1 = ((s.M.erase S).turn ⟨x, hx⟩ k y).1.1
      unfold LinkCode.turn; split_ifs <;> rfl
    · change (s.M.turn x k (y.1.1, y.2)).2 = ((s.M.erase S).turn ⟨x, hx⟩ k y).2
      unfold LinkCode.turn
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Subtype.ext h1) h2
      · exact absurd (congrArg Subtype.val h2) h1
      · rfl
  have hM : (s.M.switch x).erase S = (s.M.erase S).switch ⟨x, hx⟩ := by
    refine linkCode_eq (funext fun d => ?_) ?_
    · have := splice_α_conj (M := s.M) (M' := s.M.switch x) (Equiv.refl _)
        (s.M.turnEquiv x 1) hL (s.M.switch_α_turn x) hS hconn
        ((s.M.erase S).turn ⟨x, hx⟩ (-1) d)
      have e1 : (s.M.erase S).turn ⟨x, hx⟩ 1 ((s.M.erase S).turn ⟨x, hx⟩ (-1) d) = d :=
        turn_turn_neg _ _ _ _
      rw [hleg, e1] at this
      exact this.trans (hleg 1 _)
    · show s.M.free + (s.M.switch x).loopOrbits S _ / 2 = s.M.free + s.M.loopOrbits S _ / 2
      rw [loopOrbits_conj (M := s.M) (M' := s.M.switch x) (Equiv.refl _)
        (s.M.turnEquiv x 1) hL (s.M.switch_α_turn x) hS hconn]
  refine ocode_eq _ _ hM fun d => ?_
  show s.o.out (s.M.turn x (-1) (d.1.1, d.2)) =
    s.o.out (((s.M.erase S).turn ⟨x, hx⟩ (-1) d).1.1, ((s.M.erase S).turn ⟨x, hx⟩ (-1) d).2)
  exact congrArg (fun y : (s.M.erase S).C × ZMod 4 => s.o.out (y.1.1, y.2)) (hleg (-1) d)

open P5B in
/-- Erasure commutes with switches and keeps bad crossings (general form). -/
theorem swList_bad : ∀ (s : OCode) (S : Finset s.M.C) (X : List {c // c ∉ S})
    (b : s.Starts), s.Valid b →
    ∃ β, (swList X.length (s.erase S) X).Valid β ∧ ∀ x : {c // c ∉ S},
      ((swList X.length (s.erase S) X).Bad β (crEquiv X.length (s.erase S) X x) ↔
        (swList X.length s (X.map Subtype.val)).Bad
          (bswList X.length s (X.map Subtype.val) b)
          (crEquiv X.length s (X.map Subtype.val) x.1))
  | s, S, [], b, hb => ⟨b.filterMap (fr s S), valid_erase s S b hb,
      fun x => bad_erase s S b hb.2.2 x.1 x.2⟩
  | s, S, x :: X, b, hb => by
    obtain ⟨β, hβ, hbad⟩ := swList_bad (s.switch x.1) S X (s.bswitch b x.1)
      (valid_bswitch s b x.1 hb)
    have key : ∀ (T : OCode) (e : (s.switch x.1).erase S = T),
        ∃ β, (swList X.length T (cast (congrArg (fun T : OCode => List T.M.C) e) X)).Valid β ∧
          ∀ x' : {c // c ∉ S},
          ((swList X.length T (cast (congrArg (fun T : OCode => List T.M.C) e) X)).Bad β
            (crEquiv X.length T (cast (congrArg (fun T : OCode => List T.M.C) e) X)
              (cast (congrArg (fun T : OCode => T.M.C) e) x')) ↔
            (swList X.length (s.switch x.1) (X.map Subtype.val)).Bad
              (bswList X.length (s.switch x.1) (X.map Subtype.val) (s.bswitch b x.1))
              (crEquiv X.length (s.switch x.1) (X.map Subtype.val) x'.1)) := by
      rintro T rfl
      exact ⟨β, hβ, hbad⟩
    exact key _ (switch_erase (s := s) (x := x.1) S x.2)
termination_by s S X => X.length
decreasing_by all_goals (simp_wf; exact le_rfl)

end U4X

namespace P5B

/-- Erasure commutes with switches and keeps bad crossings: a valid base of `s` gives a valid
base of the switched erasure with the same bad crossings as the switched code. -/
theorem erase_swList_bad (s : OCode) (S : Finset s.M.C) (X : List {c // c ∉ S})
    (b : s.Starts) (hb : s.Valid b) :
    ∃ β, (swList X.length (s.erase S) X).Valid β ∧ ∀ x : {c // c ∉ S},
      ((swList X.length (s.erase S) X).Bad β (crEquiv X.length (s.erase S) X x) ↔
        (swList X.length s (X.map Subtype.val)).Bad
          (bswList X.length s (X.map Subtype.val) b)
          (crEquiv X.length s (X.map Subtype.val) x.1)) :=
  U4X.swList_bad s S X b hb

end P5B

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace U4X

theorem z_ne : ∀ a j i : ZMod 4, j ≠ a → j ≠ a + 2 → a + j + 2 - i ≠ i := by decide

theorem z_mem : ∀ a j i : ZMod 4,
    (a + j + 2 - i = j ∨ a + j + 2 - i = a + 2) ↔ (i = j ∨ i = a + 2) := by decide

theorem z_nb : ∀ a j i : ZMod 4, j ≠ a → j ≠ a + 2 →
    a + j + 2 - i = i - 1 ∨ a + j + 2 - i = i + 1 := by decide

theorem z_nb2 : ∀ x p : ZMod 4, x ≠ p → x ≠ p + 2 → x + 1 = p ∨ x + 1 = p + 2 := by decide

theorem z_out : ∀ a j i : ZMod 4, j ≠ a → j ≠ a + 2 → ¬ (i = j ∨ i = a + 2) →
    i = a ∨ i = j + 2 := by decide

theorem z_22 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide

theorem z_inv : ∀ a j i : ZMod 4, a + j + 2 - (a + j + 2 - i) = i := by decide

theorem z_two : ∀ a j k : ZMod 4, a ≠ j → j ≠ a + 2 → k ≠ a + 2 → k ≠ j + 2 →
    k = a ∨ k = j := by decide

theorem not_inc_two (s : OCode) (c : s.M.C) (a : ZMod 4) (ha : s.Inc (c, a)) :
    ¬ s.Inc (c, a + 2) := by
  unfold Inc at ha ⊢
  rw [s.o.opp, ha]
  decide

theorem inc_opp (s : OCode) (c : s.M.C) (a j : ZMod 4) (ha : s.Inc (c, a)) (hj : s.Inc (c, j)) :
    j ≠ a + 2 := by
  rintro rfl
  exact not_inc_two s c a ha hj

/-- Two incoming legs at a crossing are the only ones. -/
theorem inc_two (s : OCode) (c : s.M.C) (a j k : ZMod 4) (ha : s.Inc (c, a)) (hj : s.Inc (c, j))
    (hk : s.Inc (c, k)) (hne : a ≠ j) : k = a ∨ k = j :=
  z_two a j k hne (inc_opp s c a j ha hj) (inc_opp s c a k ha hk) (inc_opp s c j k hj hk)

section lobe
variable {s : OCode} (B : s.Arc)

theorem pass_succ (i : ℕ) : B.pass (i + 1) = s.next (B.pass i) := by
  unfold OCode.Arc.pass; rw [pow_succ', Equiv.Perm.mul_apply]

theorem pass_zero : B.pass 0 = B.start := rfl

theorem pass_add (i k : ℕ) : B.pass (i + k) = (s.next ^ i) (B.pass k) := by
  unfold OCode.Arc.pass; rw [pow_add, Equiv.Perm.mul_apply]

theorem mem_cross_iff (c : s.M.C) : c ∈ B.cross ↔ ∃ i < B.len, (B.pass i).1 = c := by
  unfold OCode.Arc.cross OCode.Arc.passes
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

theorem pass_mem (i : ℕ) (hi : i < B.len) : (B.pass i).1 ∈ B.cross :=
  (mem_cross_iff B _).2 ⟨i, hi, rfl⟩

/-- The connection at the lobe crossing `w`: legs `a` and `j + 2`, and `j` and `a + 2`, are
joined (`a` the start, `j` the end of the lobe); straight through elsewhere. -/
def lconn (w : s.M.C) (a j : ZMod 4) (d : s.Leg) : s.Leg :=
  if d.1 = w then (d.1, a + j + 2 - d.2) else (d.1, d.2 + 2)

/-- The legs of the loop made by the lobe after smoothing at its crossing. -/
def LL (u : s.Leg) : Prop :=
  (∃ i, 0 < i ∧ i ≤ B.len ∧ B.pass i = u) ∨
    ∃ i < B.len, ((B.pass i).1, (B.pass i).2 + 2) = u

theorem lconn_w {w : s.M.C} {a j : ZMod 4} {d : s.Leg} (h : d.1 = w) :
    lconn w a j d = (d.1, a + j + 2 - d.2) := if_pos h

theorem lconn_nw {w : s.M.C} {a j : ZMod 4} {d : s.Leg} (h : d.1 ≠ w) :
    lconn w a j d = (d.1, d.2 + 2) := if_neg h

theorem lconn_invol (w : s.M.C) (a j : ZMod 4) (d : s.Leg) : lconn w a j (lconn w a j d) = d := by
  by_cases h : d.1 = w
  · calc lconn w a j (lconn w a j d) = lconn w a j (d.1, a + j + 2 - d.2) := by rw [lconn_w h]
      _ = (d.1, a + j + 2 - (a + j + 2 - d.2)) := lconn_w h
      _ = d := by rw [z_inv]
  · calc lconn w a j (lconn w a j d) = lconn w a j (d.1, d.2 + 2) := by rw [lconn_nw h]
      _ = (d.1, d.2 + 2 + 2) := lconn_nw h
      _ = d := by rw [z_22]

variable {B} (hB : B.OK) (hw : (B.pass B.len).1 = B.start.1) (hne : B.pass B.len ≠ B.start)
include hB hw hne

omit hB hw in
theorem len_pos : 0 < B.len := by
  rcases Nat.eq_zero_or_pos B.len with h | h
  · exact absurd (by rw [h]; rfl) hne
  · exact h

omit hw hne in
theorem inc_pass (i : ℕ) : s.Inc (B.pass i) := (inc_pow s B.start i).2 hB.1

omit hB in
theorem a_ne_j : (B.pass B.len).2 ≠ B.start.2 := fun h => hne (Prod.ext hw h)

omit hne in
theorem j_ne_a2 : (B.pass B.len).2 ≠ B.start.2 + 2 := by
  have h1 := inc_pass hB B.len
  have h0 := inc_pass hB 0
  rw [pass_zero] at h0
  refine inc_opp s B.start.1 _ _ h0 ?_
  rw [← hw]; exact h1

omit hw in
theorem pass_ne_len (i : ℕ) (hi : i < B.len) : B.pass i ≠ B.pass B.len := by
  intro h
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hne h.symm
  · have e : B.pass (B.len - i) = B.pass 0 := by
      apply (s.next ^ i).injective
      rw [← pass_add, ← pass_add, Nat.add_sub_cancel' hi.le, add_zero, h]
    have := hB.2 (B.len - i) (by omega) 0 (len_pos hne) e
    omega

theorem at_w (i : ℕ) (hi : i ≤ B.len) (h : (B.pass i).1 = B.start.1) : i = 0 ∨ i = B.len := by
  have hk : s.Inc (B.start.1, (B.pass i).2) := by rw [← h]; exact inc_pass hB i
  have hj : s.Inc (B.start.1, (B.pass B.len).2) := by rw [← hw]; exact inc_pass hB _
  have ha : s.Inc (B.start.1, B.start.2) := hB.1
  rcases inc_two s _ _ _ _ ha hj hk (a_ne_j hw hne).symm with e | e
  · have hp : B.pass i = B.pass 0 := Prod.ext h e
    rcases Nat.lt_or_ge i B.len with hl | hl
    · exact Or.inl (hB.2 i hl 0 (len_pos hne) hp)
    · exact Or.inr (by omega)
  · have hp : B.pass i = B.pass B.len := Prod.ext (h.trans hw.symm) e
    rcases Nat.lt_or_ge i B.len with hl | hl
    · exact absurd hp (pass_ne_len hB hne i hl)
    · exact Or.inr (by omega)

theorem LL_w (u : s.Leg) (hu : u.1 = B.start.1) :
    LL B u ↔ u.2 = (B.pass B.len).2 ∨ u.2 = B.start.2 + 2 := by
  constructor
  · rintro (⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · rcases at_w hB hw hne i hi hu with rfl | rfl
      · omega
      · exact Or.inl rfl
    · rcases at_w hB hw hne i hi.le hu with rfl | rfl
      · exact Or.inr rfl
      · omega
  · rintro (e | e)
    · exact Or.inl ⟨B.len, len_pos hne, le_rfl, Prod.ext (hw.trans hu.symm) e.symm⟩
    · exact Or.inr ⟨0, len_pos hne, Prod.ext hu.symm e.symm⟩

omit hB in
theorem LL_mem (u : s.Leg) (h : LL B u) : u.1 ∈ B.cross := by
  rcases h with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rcases Nat.lt_or_ge i B.len with hl | hl
    · exact pass_mem B i hl
    · obtain rfl : i = B.len := by omega
      rw [hw]; exact pass_mem B 0 (len_pos hne)
  · exact pass_mem B i hi

omit hB hw hne in
theorem LL_α1 (u : s.Leg) (h : LL B u) : LL B (s.M.α u) := by
  rcases h with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine Or.inr ⟨i, by omega, ?_⟩
    rw [pass_succ]
    exact (s.M.α_α _).symm
  · exact Or.inl ⟨i + 1, by omega, by omega, pass_succ B i⟩

omit hB hw hne in
theorem LL_α (u : s.Leg) : LL B (s.M.α u) ↔ LL B u :=
  ⟨fun h => s.M.α_α u ▸ LL_α1 _ h, LL_α1 u⟩

omit hB hne in
theorem LL_ne1 (u : s.Leg) (hu : u.1 ≠ B.start.1) (h : LL B u) : LL B (u.1, u.2 + 2) := by
  rcases h with ⟨i, hi0, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rcases Nat.lt_or_ge i B.len with hl | hl
    · exact Or.inr ⟨i, hl, rfl⟩
    · obtain rfl : i = B.len := by omega
      exact absurd hw hu
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact absurd rfl hu
    · refine Or.inl ⟨i, hi0, hi.le, ?_⟩
      simp only [z_22]

omit hB hne in
theorem LL_ne (u : s.Leg) (hu : u.1 ≠ B.start.1) : LL B (u.1, u.2 + 2) ↔ LL B u := by
  refine ⟨fun h => ?_, LL_ne1 hw u hu⟩
  have := LL_ne1 hw (u.1, u.2 + 2) hu h
  simpa only [z_22, Prod.mk.eta] using this

omit hB hw hne in
theorem lconn_fst (d : s.Leg) :
    (lconn B.start.1 B.start.2 (B.pass B.len).2 d).1 = d.1 := by
  unfold lconn; split_ifs <;> rfl

theorem lconn_ok : s.M.ConnOK B.cross (lconn B.start.1 B.start.2 (B.pass B.len).2) := by
  intro d hd
  refine ⟨by rw [lconn_fst]; exact hd, lconn_invol _ _ _ d, ?_⟩
  · by_cases h : d.1 = B.start.1
    · rw [lconn_w h]
      intro e
      exact z_ne _ _ _ (a_ne_j hw hne) (j_ne_a2 hB hw) (congrArg Prod.snd e)
    · rw [lconn_nw h]
      intro e
      exact (by decide : ∀ i : ZMod 4, i + 2 ≠ i) d.2 (congrArg Prod.snd e)

theorem LL_conn (u : s.Leg) (_hu : u.1 ∈ B.cross) :
    LL B (lconn B.start.1 B.start.2 (B.pass B.len).2 u) ↔ LL B u := by
  by_cases h : u.1 = B.start.1
  · rw [lconn_w h]
    have e1 := LL_w hB hw hne (u.1, B.start.2 + (B.pass B.len).2 + 2 - u.2) h
    have e2 := LL_w hB hw hne u h
    rw [e1, e2]
    exact z_mem _ _ _
  · rw [lconn_nw h]
    exact LL_ne hw u h

theorem LL_shape (u : s.Leg) (hu : u.1 ∈ B.cross) (hL : ¬ LL B u) :
    lconn B.start.1 B.start.2 (B.pass B.len).2 u = (u.1, u.2 - 1) ∨
      lconn B.start.1 B.start.2 (B.pass B.len).2 u = (u.1, u.2 + 1) ∨
        (lconn B.start.1 B.start.2 (B.pass B.len).2 u = (u.1, u.2 + 2) ∧ LL B (u.1, u.2 + 1)) := by
  by_cases h : u.1 = B.start.1
  · rw [lconn_w h]
    rcases z_nb B.start.2 (B.pass B.len).2 u.2 (a_ne_j hw hne) (j_ne_a2 hB hw) with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (Or.inl (by rw [e]))
  · rw [lconn_nw h]
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    obtain ⟨i, hi, hpi⟩ := (mem_cross_iff B _).1 hu
    have hi0 : i ≠ 0 := by rintro rfl; exact h hpi.symm
    have h1 : u.2 ≠ (B.pass i).2 := fun e =>
      hL (Or.inl ⟨i, Nat.pos_of_ne_zero hi0, hi.le, Prod.ext hpi e.symm⟩)
    have h2 : u.2 ≠ (B.pass i).2 + 2 := fun e => hL (Or.inr ⟨i, hi, Prod.ext hpi e.symm⟩)
    rcases z_nb2 _ _ h1 h2 with e | e
    · exact Or.inl ⟨i, Nat.pos_of_ne_zero hi0, hi.le, Prod.ext hpi e.symm⟩
    · exact Or.inr ⟨i, hi, Prod.ext hpi e.symm⟩

/-- The lobe smoothed at its crossing, with the loop erased, is planar. -/
theorem planar_lconn (hP : s.M.Planar) :
    (s.M.splice B.cross (lconn B.start.1 B.start.2 (B.pass B.len).2)).Planar := by
  classical
  exact P3.planar_splice s.M B.cross _ (lconn_ok hB hw hne) lconn_fst (LL B)
    (LL_mem hw hne) (LL_α) (LL_conn hB hw hne) (LL_shape hB hw hne) hP

end lobe

end U4X

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode OCode

namespace U4X

/-- The walk of the erasure of an arc. -/
abbrev wE (s : OCode) (B : s.Arc) : Equiv.Perm s.Leg := s.M.walk B.cross fun d => (d.1, d.2 + 2)

/-- The walk of the splice with the lobe connection. -/
abbrev wC (s : OCode) (B : s.Arc) : Equiv.Perm s.Leg :=
  s.M.walk B.cross (lconn B.start.1 B.start.2 (B.pass B.len).2)

section walks
variable {s : OCode} {B : s.Arc}

theorem wE_mem {u : s.Leg} (hu : u.1 ∈ B.cross) : wE s B u = s.next u := by
  rw [wE, walk_apply, effConn_of_mem _ _ _ (connOK_erase _ _) _ hu]; rfl

theorem wE_not {u : s.Leg} (hu : u.1 ∉ B.cross) : wE s B u = s.M.α u := by
  rw [wE, walk_apply, effConn_of_not_mem _ _ _ _ hu]

theorem wC_not {u : s.Leg} (hu : u.1 ∉ B.cross) : wC s B u = s.M.α u := by
  rw [wC, walk_apply, effConn_of_not_mem _ _ _ _ hu]

/-- The legs after the arc's passes. -/
def qq (B : s.Arc) (i : ℕ) : s.Leg := ((B.pass i).1, (B.pass i).2 + 2)

variable (hB : B.OK) (hw : (B.pass B.len).1 = B.start.1) (hne : B.pass B.len ≠ B.start)
include hB hw hne

theorem wC_mem {u : s.Leg} (hu : u.1 ∈ B.cross) :
    wC s B u = s.M.α (lconn B.start.1 B.start.2 (B.pass B.len).2 u) := by
  rw [wC, walk_apply, effConn_of_mem _ _ _ (lconn_ok hB hw hne) _ hu]

omit hB hw hne in
theorem pass_iter (k : ℕ) (hk : k ≤ B.len) : (wE s B ^ k) B.start = B.pass k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), wE_mem (pass_mem B k (by omega)),
      pass_succ]

omit hB in
theorem pass_fst_mem (i : ℕ) (hi : i ≤ B.len) : (B.pass i).1 ∈ B.cross := by
  rcases Nat.lt_or_ge i B.len with h | h
  · exact pass_mem B i h
  · obtain rfl : i = B.len := by omega
    rw [hw]; exact pass_mem B 0 (len_pos hne)

omit hB in
theorem back_iter (k : ℕ) (hk : k ≤ B.len) : (wE s B ^ k) (qq B B.len) = qq B (B.len - k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    obtain ⟨i, hi⟩ : ∃ i, B.len - k = i + 1 := ⟨B.len - k - 1, by omega⟩
    rw [hi, show B.len - (k + 1) = i by omega,
      wE_mem (u := qq B (i + 1)) (pass_fst_mem hw hne (i + 1) (by omega))]
    show s.M.α ((B.pass (i + 1)).1, (B.pass (i + 1)).2 + 2 + 2) = qq B i
    rw [z_22, Prod.mk.eta, pass_succ]
    exact s.M.α_α _

theorem wC_eq_wE (u : s.Leg) (hu : u.1 ≠ B.start.1) : wC s B u = wE s B u := by
  by_cases h : u.1 ∈ B.cross
  · rw [wC_mem hB hw hne h, lconn_nw hu, wE_mem h]; rfl
  · rw [wC_not h, wE_not h]

omit hB hne in
theorem LL_wE (u : s.Leg) (hu : u.1 ≠ B.start.1) : LL B (wE s B u) ↔ LL B u := by
  by_cases h : u.1 ∈ B.cross
  · rw [wE_mem h]
    exact (LL_α _).trans (LL_ne hw u hu)
  · rw [wE_not h]
    exact LL_α u

theorem LL_wC (u : s.Leg) (hu : u.1 ∈ B.cross) : LL B (wC s B u) ↔ LL B u := by
  rw [wC_mem hB hw hne hu]
  exact (LL_α _).trans (LL_conn hB hw hne u hu)

/-- From a leg at the lobe crossing off the loop, the splice walk skips the lobe. -/
theorem wC_skip (d : s.Leg) (hd : d.1 = B.start.1) (hL : ¬ LL B d) :
    wC s B d = (wE s B ^ (B.len + 1)) d ∧ ∀ k, 0 < k → k ≤ B.len → LL B ((wE s B ^ k) d) := by
  have hdS : d.1 ∈ B.cross := hd ▸ pass_mem B 0 (len_pos hne)
  rcases z_out _ _ _ (a_ne_j hw hne) (j_ne_a2 hB hw)
    (fun h => hL ((LL_w hB hw hne d hd).2 h)) with e | e
  · obtain rfl : d = B.start := Prod.ext hd e
    refine ⟨?_, fun k hk0 hk => ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, pass_iter B.len le_rfl,
        wE_mem (pass_fst_mem hw hne B.len le_rfl), wC_mem hB hw hne hdS, lconn_w rfl]
      show s.M.α (B.start.1, B.start.2 + (B.pass B.len).2 + 2 - B.start.2) =
        s.M.α ((B.pass B.len).1, (B.pass B.len).2 + 2)
      rw [hw, show B.start.2 + (B.pass B.len).2 + 2 - B.start.2 = (B.pass B.len).2 + 2 by ring]
    · rw [pass_iter k hk]; exact Or.inl ⟨k, hk0, hk, rfl⟩
  · obtain rfl : d = qq B B.len := Prod.ext (hd.trans hw.symm) e
    refine ⟨?_, fun k hk0 hk => ?_⟩
    · rw [pow_succ', Equiv.Perm.mul_apply, back_iter hw hne B.len le_rfl, Nat.sub_self,
        wE_mem (u := qq B 0) (pass_fst_mem hw hne 0 (Nat.zero_le _)), wC_mem hB hw hne hdS,
        lconn_w hd]
      show s.M.α ((B.pass B.len).1,
          B.start.2 + (B.pass B.len).2 + 2 - ((B.pass B.len).2 + 2)) =
        s.M.α (B.start.1, B.start.2 + 2 + 2)
      rw [hw, z_22, show B.start.2 + (B.pass B.len).2 + 2 - ((B.pass B.len).2 + 2) = B.start.2
        by ring]
    · rw [back_iter hw hne k hk]; exact Or.inr ⟨B.len - k, by omega, rfl⟩

/-- Every stretch of the erasure walk between two legs off the erased crossings is also a
stretch of the splice walk. -/
theorem walk_skip (n : ℕ) : ∀ d : s.Leg, ¬ LL B d → ((wE s B ^ (n + 1)) d).1 ∉ B.cross →
    (∀ k < n, ((wE s B ^ (k + 1)) d).1 ∈ B.cross) →
    ∃ m, (wC s B ^ (m + 1)) d = (wE s B ^ (n + 1)) d ∧
      ∀ k < m, ((wC s B ^ (k + 1)) d).1 ∈ B.cross := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hL hout hin
  by_cases hd : d.1 = B.start.1
  · have hdS : d.1 ∈ B.cross := hd ▸ pass_mem B 0 (len_pos hne)
    obtain ⟨hWd, hLk⟩ := wC_skip hB hw hne d hd hL
    have hlen : B.len ≤ n := by
      by_contra hlt
      exact hout (LL_mem hw hne _ (hLk (n + 1) (by omega) (by omega)))
    rcases Nat.eq_or_lt_of_le hlen with heq | hlt
    · subst heq
      exact ⟨0, by rw [zero_add, pow_one, hWd], fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · have hL' : ¬ LL B (wC s B d) := fun h => hL ((LL_wC hB hw hne d hdS).1 h)
      have eq : ∀ k, (wE s B ^ (k + 1)) (wC s B d) = (wE s B ^ (k + B.len + 2)) d := by
        intro k
        rw [hWd, ← Equiv.Perm.mul_apply, ← pow_add]
        congr 2
        omega
      obtain ⟨m, hm, hmin⟩ := ih (n - B.len - 1) (by omega) (wC s B d) hL'
        (by rw [eq, show n - B.len - 1 + B.len + 2 = n + 1 by omega]; exact hout)
        (fun k hk => by
          rw [eq, show k + B.len + 2 = (k + B.len + 1) + 1 by omega]
          exact hin _ (by omega))
      refine ⟨m + 1, ?_, fun k hk => ?_⟩
      · rw [pow_succ _ (m + 1), Equiv.Perm.mul_apply, hm, eq,
          show n - B.len - 1 + B.len + 2 = n + 1 by omega]
      · rcases k with _ | k
        · rw [zero_add, pow_one, hWd]; exact hin B.len hlt
        · rw [pow_succ _ (k + 1), Equiv.Perm.mul_apply]; exact hmin k (by omega)
  · have e0 : wC s B d = wE s B d := wC_eq_wE hB hw hne d hd
    rcases n with _ | n
    · exact ⟨0, by rw [zero_add, pow_one, pow_one, e0], fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · have hL' : ¬ LL B (wE s B d) := fun h => hL ((LL_wE hw d hd).1 h)
      have eq : ∀ k, (wE s B ^ (k + 1)) (wE s B d) = (wE s B ^ (k + 2)) d := fun k => by
        rw [pow_succ _ (k + 1), Equiv.Perm.mul_apply]
      obtain ⟨m, hm, hmin⟩ := ih n (by omega) (wE s B d) hL' (by rw [eq]; exact hout)
        (fun k hk => by rw [eq]; exact hin (k + 1) (by omega))
      refine ⟨m + 1, ?_, fun k hk => ?_⟩
      · rw [pow_succ _ (m + 1), Equiv.Perm.mul_apply, e0, hm, eq]
      · rcases k with _ | k
        · rw [zero_add, pow_one, e0]
          have := hin 0 (by omega)
          rwa [zero_add, pow_one] at this
        · rw [pow_succ _ (k + 1), Equiv.Perm.mul_apply, e0]; exact hmin k (by omega)

/-- The erasure of a lobe and the splice with the lobe connection have the same edges. -/
theorem alpha_eq (d : (s.M.erase B.cross).C × ZMod 4) :
    (s.M.erase B.cross).α d =
      (s.M.splice B.cross (lconn B.start.1 B.start.2 (B.pass B.len).2)).α d := by
  obtain ⟨n, hn, hk⟩ := (s.M.splice_α_eq_iff B.cross (fun d => (d.1, d.2 + 2)) d
    ((s.M.erase B.cross).α d)).1 rfl
  obtain ⟨m, hm, hmk⟩ := walk_skip hB hw hne n (d.1.1, d.2)
    (fun h => d.1.2 (LL_mem hw hne _ h)) (by rw [hn]; exact ((s.M.erase B.cross).α d).1.2) hk
  exact ((s.M.splice_α_eq_iff B.cross (lconn B.start.1 B.start.2 (B.pass B.len).2) d _).2
    ⟨m, hm.trans hn, hmk⟩).symm

end walks

end U4X

namespace P5B

/-- Erasing a lobe (an arc from one pass of a crossing up to its other pass) keeps planarity:
the erasure is the smoothing at that crossing with the closed loop erased. -/
theorem planar_erase_lobe (s : OCode) (hP : s.M.Planar) (B : s.Arc) (hB : B.OK)
    (hw : (B.pass B.len).1 = B.start.1) (hne : B.pass B.len ≠ B.start) :
    (s.erase B.cross).M.Planar :=
  planar_of_legEquiv (M := s.M.splice B.cross (U4X.lconn B.start.1 B.start.2 (B.pass B.len).2))
    (M' := s.M.erase B.cross) (Equiv.refl _) (fun d => U4X.alpha_eq hB hw hne d)
    (fun _ _ => rfl) (U4X.planar_lconn hB hw hne hP)

end P5B

end Khovanov.Code.Params
