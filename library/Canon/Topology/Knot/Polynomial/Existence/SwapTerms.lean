import Canon.Topology.Knot.Polynomial.Existence.SwapHead

namespace Khovanov.Code.Params
open LinkCode

namespace U0

section

open OCode

variable (s : OCode)

/-- Same cycle through natural powers. -/
theorem sameCycle_iff_pow {s : OCode} (x y : s.Leg) :
    s.next.SameCycle x y ↔ ∃ k : ℕ, (s.next ^ k) x = y :=
  ⟨fun h => let ⟨k, _, hk⟩ := h.exists_pow_eq'; ⟨k, hk⟩,
    fun ⟨k, hk⟩ => ⟨k, by rw [zpow_natCast]; exact hk⟩⟩

/-- The successor of an incoming leg is incoming. -/
theorem inc_next (d : s.Leg) (h : s.Inc d) : s.Inc (s.next d) := by
  change s.o.out (s.M.α (d.1, d.2 + 2)) = false
  rw [s.o.edge, s.o.opp]
  simpa [Inc] using h

/-- The bound on positions along a strand cycle. -/
def K : ℕ := 4 * s.card + 1

/-- The position of `u` along the strand from `e`. -/
def pos (e u : s.Leg) : ℕ := (List.range (K s)).findIdx fun k => decide ((s.next ^ k) e = u)

/-- Every leg of a strand cycle is reached within the position bound. -/
theorem reach {e u : s.Leg} (h : s.next.SameCycle e u) : ∃ k < K s, (s.next ^ k) e = u := by
  by_cases he : e ∈ s.next.support
  · obtain ⟨i, hi, hiu⟩ := h.exists_pow_eq_of_mem_support he
    refine ⟨i, lt_of_lt_of_le hi ?_, hiu⟩
    calc (s.next.cycleOf e).support.card ≤ Fintype.card s.Leg := Finset.card_le_univ _
      _ = 4 * s.card := by simp [Fintype.card_prod, OCode.card, mul_comm]
      _ ≤ K s := Nat.le_succ _
  · exact ⟨0, Nat.succ_pos _, (h.eq_of_left (Equiv.Perm.notMem_support.1 he)).symm ▸ rfl⟩

/-- The position is the least power reaching the leg. -/
theorem pos_spec {e u : s.Leg} (h : s.next.SameCycle e u) :
    pos s e u < K s ∧ (s.next ^ pos s e u) e = u ∧ ∀ m < pos s e u, (s.next ^ m) e ≠ u := by
  obtain ⟨k, hk, hku⟩ := reach s h
  have hl : pos s e u < (List.range (K s)).length :=
    List.findIdx_lt_length_of_exists ⟨k, List.mem_range.2 hk, by simpa using hku⟩
  rw [List.length_range] at hl
  refine ⟨hl, ?_, fun m hm => ?_⟩
  · have := List.findIdx_getElem (w := by rw [List.length_range]; exact hl)
      (p := fun k => decide ((s.next ^ k) e = u)) (xs := List.range (K s))
    simpa [pos] using this
  · have := List.not_of_lt_findIdx (p := fun k => decide ((s.next ^ k) e = u))
      (xs := List.range (K s)) hm
    simpa [List.getElem_range] using this

/-- Characterisation of the position as a least power. -/
theorem pos_eq {e u : s.Leg} {k : ℕ} (hk : (s.next ^ k) e = u) (hK : k < K s)
    (hmin : ∀ m < k, (s.next ^ m) e ≠ u) : pos s e u = k := by
  unfold pos
  rw [List.findIdx_eq (by simpa using hK)]
  refine ⟨by simpa using hk, fun m hm => by simpa using hmin m hm⟩

/-- A pass lies on the cycle of only one start of a valid base. -/
theorem idx_unique {b : s.Starts} (hb : s.Valid b) {i i' : ℕ} (hi : i < b.length)
    (hi' : i' < b.length) {u : s.Leg} (h : s.next.SameCycle b[i] u)
    (h' : s.next.SameCycle b[i'] u) : i = i' := by
  by_contra hne
  have hp := List.pairwise_iff_getElem.1 hb.2.1
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp i i' hi hi' hlt (h.trans h'.symm)
  · exact hp i' i hi' hi hlt (h'.trans h.symm)

/-- The rank along a valid base: index of the start times the bound, plus position. -/
theorem rank_eq {b : s.Starts} (hb : s.Valid b) {i : ℕ} (hi : i < b.length) {u : s.Leg}
    (h : s.next.SameCycle b[i] u) : s.rank b u = i * K s + pos s b[i] u := by
  have hf : b.findIdx (fun e => decide (s.next.SameCycle e u)) = i := by
    rw [List.findIdx_eq hi]
    refine ⟨by simpa using h, fun m hm => ?_⟩
    have := List.pairwise_iff_getElem.1 hb.2.1 m i (by omega) hi hm
    simp only [decide_eq_false_iff_not]
    exact fun h' => this (h'.trans h.symm)
  unfold rank
  simp only
  rw [hf, List.getD_eq_getElem _ _ hi]
  rfl

/-- Every incoming leg lies on the cycle of some start of a valid base. -/
theorem exists_idx {b : s.Starts} (hb : s.Valid b) {u : s.Leg} (hu : s.Inc u) :
    ∃ i, ∃ hi : i < b.length, s.next.SameCycle b[i] u := by
  obtain ⟨e, he, heu⟩ := hb.2.2 u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ⟨i, hi, heu⟩

/-- Lexicographic comparison of `i * k + p` with `p < k`. -/
theorem lex_lt {i i' p p' k : ℕ} (hp : p < k) (hp' : p' < k) :
    i * k + p < i' * k + p' ↔ i < i' ∨ (i = i' ∧ p < p') := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i i' with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (i' + 1) * k ≤ i * k := Nat.mul_le_mul_right _ hgt
      rw [Nat.succ_mul] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (i + 1) * k ≤ i' * k := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      omega
    · omega

/-- A leg and its successor lie on one cycle. -/
theorem sameCycle_next (d : s.Leg) : s.next.SameCycle d (s.next d) :=
  (Equiv.Perm.SameCycle.refl _ _).apply_right

/-- The under pass is incoming. -/
theorem underIn_inc (c : s.M.C) : s.Inc (s.underIn c) := by
  unfold underIn Inc
  split_ifs with h
  · rw [show (2 : ZMod 4) = 0 + 2 from rfl, s.o.opp, h]; rfl
  · simpa using h

/-- The over pass is incoming. -/
theorem overIn_inc (c : s.M.C) : s.Inc (s.overIn c) := by
  unfold overIn Inc
  split_ifs with h
  · rw [show (3 : ZMod 4) = 1 + 2 from rfl, s.o.opp, h]; rfl
  · simpa using h

/-- The under pass lies at its crossing. -/
theorem underIn_fst (c : s.M.C) : (s.underIn c).1 = c := by
  unfold underIn; split_ifs <;> rfl

/-- The over pass lies at its crossing. -/
theorem overIn_fst (c : s.M.C) : (s.overIn c).1 = c := by
  unfold overIn; split_ifs <;> rfl

/-- The two passes of a crossing differ. -/
theorem underIn_ne_overIn (c : s.M.C) : s.underIn c ≠ s.overIn c := by
  unfold underIn overIn
  split_ifs <;> simp <;> decide

/-- An incoming leg is the under or the over pass of its crossing. -/
theorem inc_cases (d : s.Leg) (h : s.Inc d) : d = s.underIn d.1 ∨ d = s.overIn d.1 := by
  obtain ⟨c, i⟩ := d
  unfold Inc at h
  unfold underIn overIn
  have h2 : ∀ k, s.o.out (c, k + 2) = !s.o.out (c, k) := s.o.opp c
  have e2 := h2 0
  have e3 := h2 1
  simp only [zero_add] at e2
  rw [show (1 : ZMod 4) + 2 = 3 from rfl] at e3
  rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
    rfl | rfl | rfl | rfl <;>
    cases h0 : s.o.out (c, 0) <;> cases h1 : s.o.out (c, 1) <;> simp_all

theorem isPeriodicPt (s : OCode) (d : s.Leg) :
    Function.IsPeriodicPt s.next (orderOf s.next) d := by
  show (⇑s.next)^[orderOf s.next] d = d
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl

theorem period_pos (s : OCode) (d : s.Leg) : 0 < Function.minimalPeriod s.next d :=
  (isPeriodicPt s d).minimalPeriod_pos (orderOf_pos _)

theorem pow_period (s : OCode) (d : s.Leg) :
    (s.next ^ Function.minimalPeriod s.next d) d = d := by
  rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod

theorem pow_inj (s : OCode) (d : s.Leg) {i j : ℕ} (hi : i < Function.minimalPeriod s.next d)
    (hj : j < Function.minimalPeriod s.next d) (h : (s.next ^ i) d = (s.next ^ j) d) :
    i = j := by
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h

variable (s : OCode) (x : s.M.C)

/-- The flag of the oriented smoothing at `x`. -/
abbrev sb : Bool := decide (s.M.sign s.o x = -1)

/-- The smoothing connection followed by the shift: exchange of the two strands at `x`. -/
def tauF (d : s.Leg) : s.Leg := if d.1 = x then (x, smoothConn (sb s x) d.2 + 2) else d

theorem smoothConn_inv : ∀ (b : Bool) (i : ZMod 4), smoothConn b (smoothConn b i + 2) + 2 = i := by
  decide

theorem tauF_inv : Function.Involutive (tauF s x) := by
  intro d
  unfold tauF
  by_cases h : d.1 = x
  · simp only [h, if_true, smoothConn_inv]
    exact Prod.ext h.symm rfl
  · simp [h]

/-- The exchange at `x` as a permutation. -/
def tau : Equiv.Perm s.Leg := (tauF_inv s x).toPerm _

/-- The successor with the jump exchanged at `x`. -/
def sig : Equiv.Perm s.Leg := s.next * tau s x

theorem tau_apply (d : s.Leg) : tau s x d = tauF s x d := rfl

theorem tau_ne (d : s.Leg) (h : d.1 ≠ x) : tau s x d = d := by
  rw [tau_apply, tauF, if_neg h]

theorem sig_ne (d : s.Leg) (h : d.1 ≠ x) : sig s x d = s.next d := by
  change s.next (tau s x d) = _
  rw [tau_ne s x d h]

/-- A leg of the smoothing as a leg of the code. -/
def emb (d : (s.smooth x).Leg) : s.Leg := (d.1.1, d.2)

theorem emb_inj {d e : (s.smooth x).Leg} (h : emb s x d = emb s x e) : d = e := by
  obtain ⟨⟨c, hc⟩, i⟩ := d
  obtain ⟨⟨c', hc'⟩, i'⟩ := e
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem emb_ne (d : (s.smooth x).Leg) : (emb s x d).1 ≠ x := by
  have := d.1.2
  simpa [emb] using this

/-- A leg away from `x` as a leg of the smoothing. -/
def lift (a : s.Leg) (h : a.1 ≠ x) : (s.smooth x).Leg := (⟨a.1, by simpa using h⟩, a.2)

@[simp] theorem emb_lift (a : s.Leg) (h : a.1 ≠ x) : emb s x (lift s x a h) = a := rfl

/-- The successor of the smoothing is the first return of `sig`. -/
theorem smooth_next (d : (s.smooth x).Leg) :
    ∃ n, emb s x ((s.smooth x).next d) = (sig s x ^ (n + 1)) (emb s x d) ∧
      ∀ k < n, ((sig s x ^ (k + 1)) (emb s x d)).1 = x := by
  obtain ⟨n, hn, hk⟩ := (LinkCode.spliceα_eq_iff s.M {x}
    (fun d => (d.1, smoothConn (sb s x) d.2)) (d.1, d.2 + 2) _).1 rfl
  have key : ∀ k ≤ n, (s.M.walk {x} (fun d => (d.1, smoothConn (sb s x) d.2)) ^ (k + 1))
      (d.1.1, d.2 + 2) = (sig s x ^ (k + 1)) (emb s x d) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ d.1.2, sig_ne s x _ (emb_ne s x d)]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _ hm,
        pow_succ' (sig s x) (k + 1), Equiv.Perm.mul_apply]
      rw [Finset.mem_singleton] at hm
      change _ = s.M.α (((tau s x) _).1, ((tau s x) _).2 + 2)
      rw [tau_apply, tauF, if_pos hm]
      simp only [hm, add_assoc]
      rw [show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  refine ⟨n, ?_, fun k hk' => ?_⟩
  · rw [← key n le_rfl]
    exact hn.symm
  · have := hk k hk'
    rw [key k (by omega)] at this
    simpa using this

/-- The exchange at `x` swaps the two passes and the two exits. -/
theorem tau_local : tau s x (s.underIn x) = s.overIn x ∧ tau s x (s.overIn x) = s.underIn x ∧
    tau s x ((s.underIn x).1, (s.underIn x).2 + 2) = ((s.overIn x).1, (s.overIn x).2 + 2) ∧
    tau s x ((s.overIn x).1, (s.overIn x).2 + 2) = ((s.underIn x).1, (s.underIn x).2 + 2) := by
  have h3 : s.o.out (x, 3) = !s.o.out (x, 1) := s.o.opp x 1
  have hs : s.o.out (x, if s.o.out (x, 0) then 3 else 1) =
      (if s.o.out (x, 0) then !s.o.out (x, 1) else s.o.out (x, 1)) := by
    split_ifs <;> simp [h3]
  simp only [tau_apply, tauF, underIn, overIn, sb, LinkCode.sign, hs]
  generalize s.o.out (x, 0) = a
  generalize s.o.out (x, 1) = b
  cases a <;> cases b <;> simp <;> decide

/-- The four legs at `x`. -/
theorem legs_at (i : ZMod 4) : (x, i) = s.underIn x ∨ (x, i) = s.overIn x ∨
    (x, i) = ((s.underIn x).1, (s.underIn x).2 + 2) ∨
    (x, i) = ((s.overIn x).1, (s.overIn x).2 + 2) := by
  simp only [underIn, overIn]
  generalize s.o.out (x, 0) = a
  generalize s.o.out (x, 1) = b
  cases a <;> cases b <;> simp <;> revert i <;> decide

/-- Away from `x`, one step of `sig` is one step of the smoothing. -/
theorem next_lift (a : s.Leg) (h : a.1 ≠ x) (h' : (sig s x a).1 ≠ x) :
    (s.smooth x).next (lift s x a h) = lift s x (sig s x a) h' := by
  obtain ⟨n, hn, hk⟩ := smooth_next s x (lift s x a h)
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · apply emb_inj
    rw [hn, emb_lift, emb_lift, zero_add, pow_one]
  · exact absurd (by simpa using hk 0 hpos) h'

/-- Strand cycles of the smoothing are the cycles of `sig` away from `x`. -/
theorem sameCycle_smooth (d e : (s.smooth x).Leg) :
    (s.smooth x).next.SameCycle d e ↔ (sig s x).SameCycle (emb s x d) (emb s x e) := by
  constructor
  · intro h
    suffices H : ∀ n : ℕ, (sig s x).SameCycle (emb s x d) (emb s x (((s.smooth x).next ^ n) d)) by
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact H n
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm, _⟩ := smooth_next s x (((s.smooth x).next ^ n) d)
      rw [hm]
      exact ih.trans (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, Equiv.Perm.one_apply] at hn
        rw [emb_inj s x hn]
      · obtain ⟨m, hm, hk⟩ := smooth_next s x d
        have hle : m + 1 ≤ n := by
          by_contra hlt
          have := hk (n - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, hn] at this
          exact emb_ne s x e this
        have h2 : (sig s x ^ (n - (m + 1))) (emb s x ((s.smooth x).next d)) = emb s x e := by
          rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        exact Equiv.Perm.SameCycle.trans
          (⟨1, by simp⟩ : (s.smooth x).next.SameCycle d ((s.smooth x).next d))
          (ih _ (by omega) _ ⟨((n - (m + 1) : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2)

theorem smooth_out (d : (s.smooth x).Leg) : (s.smooth x).o.out d = s.o.out (emb s x d) := rfl

theorem inc_smooth (d : (s.smooth x).Leg) : (s.smooth x).Inc d ↔ s.Inc (emb s x d) := Iff.rfl

theorem emb_underIn (c : (s.smooth x).M.C) :
    emb s x ((s.smooth x).underIn c) = s.underIn c.1 := by
  unfold OCode.underIn
  cases h : s.o.out (c.1, 0) <;> simp [smooth_out, h, emb]

theorem emb_overIn (c : (s.smooth x).M.C) :
    emb s x ((s.smooth x).overIn c) = s.overIn c.1 := by
  unfold OCode.overIn
  cases h : s.o.out (c.1, 1) <;> simp [smooth_out, h, emb]

theorem sign_smooth (c : (s.smooth x).M.C) : (s.smooth x).sign c = s.sign c.1 := rfl

theorem self_smooth (c : (s.smooth x).M.C) :
    (s.smooth x).Self c ↔ (sig s x).SameCycle (s.underIn c.1) (s.overIn c.1) := by
  unfold OCode.Self
  rw [sameCycle_smooth, emb_underIn, emb_overIn]

end

section

open OCode

variable (t : OCode) (x : t.M.C)

theorem sameCycle_nat {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (a b : α) :
    f.SameCycle a b ↔ ∃ k : ℕ, (f ^ k) a = b :=
  ⟨fun h => h.exists_nat_pow_eq, fun ⟨k, hk⟩ => ⟨k, by rw [zpow_natCast]; exact hk⟩⟩

/-- A leg on the strand cycle of one of the two passes at `x`. -/
def Touch (a : t.Leg) : Prop :=
  t.next.SameCycle (t.underIn x) a ∨ t.next.SameCycle (t.overIn x) a

theorem inc_pow' (a : t.Leg) (ha : t.Inc a) (k : ℕ) : t.Inc ((t.next ^ k) a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_next t _ ih

theorem sig_inc (a : t.Leg) (ha : t.Inc a) (hu : a ≠ t.underIn x) (hv : a ≠ t.overIn x) :
    sig t x a = t.next a := by
  refine sig_ne t x a fun h => ?_
  rcases inc_cases t a ha with e | e
  · rw [h] at e; exact hu e
  · rw [h] at e; exact hv e

theorem touch_iff (a b : t.Leg) (h : t.next.SameCycle a b) : Touch t x a ↔ Touch t x b := by
  unfold Touch
  exact ⟨fun h' => h'.imp (·.trans h) (·.trans h), fun h' => h'.imp (·.trans h.symm)
    (·.trans h.symm)⟩

theorem sig_pow_off (a : t.Leg) (ha : t.Inc a) (hT : ¬ Touch t x a) (k : ℕ) :
    (sig t x ^ k) a = (t.next ^ k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : t.next.SameCycle a ((t.next ^ k) a) := ⟨k, by rw [zpow_natCast]⟩
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    refine sig_inc t x _ (inc_pow' t a ha k) (fun h => hT ?_) (fun h => hT ?_)
    · exact Or.inl (h ▸ hk).symm
    · exact Or.inr (h ▸ hk).symm

theorem sig_sameCycle_off (a b : t.Leg) (ha : t.Inc a) (hT : ¬ Touch t x a) :
    (sig t x).SameCycle a b ↔ t.next.SameCycle a b := by
  rw [sameCycle_nat, sameCycle_nat]
  simp only [sig_pow_off t x a ha hT]

variable {t x}

theorem run (hx : ¬ t.Self x) {p q : t.Leg}
    (hpq : (p = t.underIn x ∧ q = t.overIn x) ∨ (p = t.overIn x ∧ q = t.underIn x))
    (htau : tau t x q = p) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ Function.minimalPeriod t.next p) :
    (sig t x ^ m) q = (t.next ^ m) p := by
  have hpq' : ¬ t.next.SameCycle p q := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact fun h => hx h.symm
  have hp : t.Inc p := by
    rcases hpq with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact underIn_inc t x
    · exact overIn_inc t x
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · show t.next (tau t x q) = _
      rw [htau, pow_one]
    rw [pow_succ', Equiv.Perm.mul_apply, ih hm0 (by omega), pow_succ' t.next,
      Equiv.Perm.mul_apply]
    have hne : (t.next ^ m) p ≠ p := by
      intro h
      have := pow_inj t p (i := m) (j := 0) (by omega) (period_pos t p) (by rw [h]; rfl)
      omega
    have hne' : (t.next ^ m) p ≠ q := fun h => hpq' ⟨m, by rw [zpow_natCast]; exact h⟩
    refine sig_inc t x _ (inc_pow' t p hp m) ?_ ?_
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne'
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne'
      · exact hne

theorem touch_sig (hx : ¬ t.Self x) {p q : t.Leg}
    (hpq : (p = t.underIn x ∧ q = t.overIn x) ∨ (p = t.overIn x ∧ q = t.underIn x))
    (htau : tau t x q = p) (a : t.Leg) (ha : t.next.SameCycle p a) :
    (sig t x).SameCycle q a := by
  obtain ⟨k, hk⟩ := (sameCycle_nat _ _ _).1 ha
  set P := Function.minimalPeriod t.next p
  have hP := period_pos t p
  have hk' : (t.next ^ (k % P)) p = a := by
    rw [← hk, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  rcases Nat.eq_zero_or_pos (k % P) with h0 | h0
  · refine (sameCycle_nat _ _ _).2 ⟨P, ?_⟩
    rw [run hx hpq htau P hP le_rfl, pow_period, ← hk', h0, pow_zero]; rfl
  · refine (sameCycle_nat _ _ _).2 ⟨k % P, ?_⟩
    rw [run hx hpq htau _ h0 (Nat.mod_lt _ hP).le, hk']

theorem touch_sig_v (hx : ¬ t.Self x) (a : t.Leg) (ha : Touch t x a) :
    (sig t x).SameCycle (t.overIn x) a := by
  have h1 := touch_sig hx (Or.inl ⟨rfl, rfl⟩) (tau_local t x).2.1
  have h2 := touch_sig hx (Or.inr ⟨rfl, rfl⟩) (tau_local t x).1
  rcases ha with ha | ha
  · exact h1 a ha
  · exact (h1 _ (Equiv.Perm.SameCycle.refl _ _)).trans (h2 a ha)

/-- Smoothing a crossing between two strand cycles merges them. -/
theorem sig_sameCycle (hx : ¬ t.Self x) (a b : t.Leg) (ha : t.Inc a) (hb : t.Inc b) :
    (sig t x).SameCycle a b ↔ t.next.SameCycle a b ∨ (Touch t x a ∧ Touch t x b) := by
  constructor
  · intro h
    by_cases hTa : Touch t x a
    · by_cases hTb : Touch t x b
      · exact Or.inr ⟨hTa, hTb⟩
      · exact Or.inl ((sig_sameCycle_off t x b a hb hTb).1 h.symm).symm
    · exact Or.inl ((sig_sameCycle_off t x a b ha hTa).1 h)
  · rintro (h | ⟨hTa, hTb⟩)
    · by_cases hTa : Touch t x a
      · exact (touch_sig_v hx a hTa).symm.trans
          (touch_sig_v hx b ((touch_iff t x a b h).1 hTa))
      · exact (sig_sameCycle_off t x a b ha hTa).2 h
    · exact (touch_sig_v hx a hTa).symm.trans (touch_sig_v hx b hTb)

end

section

open OCode

/-- Images of two maps with the same fibres on a set have the same size. -/
theorem card_image_congr {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (F : α → β) (G : α → γ) (h : ∀ a ∈ S, ∀ b ∈ S, F a = F b ↔ G a = G b) :
    (S.image F).card = (S.image G).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h' : ∀ a ∈ S, ∀ b ∈ S, F a = F b ↔ G a = G b := fun a' ha' b hb =>
      h a' (Finset.mem_insert_of_mem ha') b (Finset.mem_insert_of_mem hb)
    rw [Finset.image_insert, Finset.image_insert]
    have e : F a ∈ S.image F ↔ G a ∈ S.image G := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨b, hb, e⟩ => ⟨b, hb, (h b (Finset.mem_insert_of_mem hb) a
          (Finset.mem_insert_self _ _)).1 e⟩,
        fun ⟨b, hb, e⟩ => ⟨b, hb, (h b (Finset.mem_insert_of_mem hb) a
          (Finset.mem_insert_self _ _)).2 e⟩⟩
    by_cases hF : F a ∈ S.image F
    · rw [Finset.insert_eq_of_mem hF, Finset.insert_eq_of_mem (e.1 hF), ih h']
    · rw [Finset.card_insert_of_notMem hF, Finset.card_insert_of_notMem (mt e.2 hF), ih h']

/-- Splitting a set along a predicate constant on the fibres of a map. -/
theorem card_image_split {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (F : α → β) (p : α → Prop) [DecidablePred p]
    (h : ∀ a ∈ S, ∀ b ∈ S, F a = F b → (p a ↔ p b)) :
    (S.image F).card =
      ((S.filter p).image F).card + ((S.filter (fun a => ¬ p a)).image F).card := by
  rw [← Finset.card_union_of_disjoint, ← Finset.image_union, Finset.filter_union_filter_not_eq]
  rw [Finset.disjoint_left]
  intro y hy hy'
  simp only [Finset.mem_image, Finset.mem_filter] at hy hy'
  obtain ⟨a, ⟨ha, hpa⟩, rfl⟩ := hy
  obtain ⟨b, ⟨hb, hpb⟩, e⟩ := hy'
  exact hpb ((h b hb a ha e).2 hpa)

/-- The image of a constant map. -/
theorem card_image_const {α β : Type*} [DecidableEq β] (S : Finset α) (F : α → β) (y : β)
    (h : ∀ a ∈ S, F a = y) : (S.image F).card = if S.Nonempty then 1 else 0 := by
  split_ifs with hS
  · rw [Finset.card_eq_one]
    refine ⟨y, ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact h a ha
    · rintro rfl; obtain ⟨a, ha⟩ := hS; exact ⟨a, ha, h a ha⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]

/-- The cycle of a point, as a finset. -/
def cls {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (a : α) : Finset α :=
  Finset.univ.filter fun e => f.SameCycle a e

theorem cls_eq {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (a b : α) :
    cls f a = cls f b ↔ f.SameCycle a b := by
  constructor
  · intro h
    have : b ∈ cls f b := by simp [cls, Equiv.Perm.SameCycle.refl]
    rw [← h] at this
    simpa [cls] using this
  · intro h
    ext e
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

variable (t : OCode) (x : t.M.C)

instance (a : t.Leg) : Decidable (Touch t x a) := by unfold Touch; infer_instance

/-- The incoming legs of the smoothing are the incoming legs away from `x`. -/
theorem image_emb : (Finset.univ.filter (t.smooth x).Inc).image (emb t x) =
    Finset.univ.filter (fun a : t.Leg => t.Inc a ∧ a.1 ≠ x) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨hd, emb_ne t x d⟩
  · rintro ⟨ha, hax⟩; exact ⟨lift t x a hax, ha, rfl⟩

theorem ncycles_smooth_eq : (t.smooth x).ncycles =
    ((Finset.univ.filter (fun a : t.Leg => t.Inc a ∧ a.1 ≠ x)).image (cls (sig t x))).card := by
  change ((Finset.univ.filter (t.smooth x).Inc).image (cls (t.smooth x).next)).card = _
  rw [← image_emb, Finset.image_image]
  refine card_image_congr _ _ _ fun a _ b _ => ?_
  rw [Function.comp_apply, Function.comp_apply, cls_eq, cls_eq, sameCycle_smooth]

/-- Incoming legs away from `x` off the two cycles through `x`. -/
def Off (t : OCode) (x : t.M.C) : Finset t.Leg :=
  Finset.univ.filter fun a => t.Inc a ∧ ¬ Touch t x a

/-- Strand cycles of `t` away from the two cycles through `x`. -/
noncomputable def noff (t : OCode) (x : t.M.C) : ℕ := ((Off t x).image (cls t.next)).card

variable {t x}

theorem touch_of_at (a : t.Leg) (ha : t.Inc a) (hax : a.1 = x) : Touch t x a := by
  rcases inc_cases t a ha with e | e
  · rw [hax] at e; exact Or.inl (e ▸ Equiv.Perm.SameCycle.refl _ _)
  · rw [hax] at e; exact Or.inr (e ▸ Equiv.Perm.SameCycle.refl _ _)

theorem ncycles_t (hx : ¬ t.Self x) : t.ncycles = 2 + noff t x := by
  change ((Finset.univ.filter t.Inc).image (cls t.next)).card = _
  rw [card_image_split _ _ (Touch t x) (fun a _ b _ e => touch_iff t x a b ((cls_eq _ _ _).1 e))]
  have hOff : (Finset.univ.filter t.Inc).filter (fun a => ¬ Touch t x a) = Off t x := by
    ext a; simp [Off]
  rw [hOff, noff]
  congr 1
  rw [card_image_split _ _ (fun a => t.next.SameCycle (t.underIn x) a)
    (fun a _ b _ e => by
      rw [cls_eq] at e
      exact ⟨fun h => h.trans e, fun h => h.trans e.symm⟩)]
  rw [card_image_const _ _ (cls t.next (t.underIn x)) (fun a ha => by
      simp only [Finset.mem_filter] at ha
      rw [cls_eq]; exact ha.2.symm),
    card_image_const _ _ (cls t.next (t.overIn x)) (fun a ha => by
      simp only [Finset.mem_filter] at ha
      rw [cls_eq]
      rcases ha.1.2 with h | h
      · exact absurd h ha.2
      · exact h.symm), if_pos, if_pos]
  · refine ⟨t.overIn x, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨overIn_inc t x, Or.inr (Equiv.Perm.SameCycle.refl _ _)⟩, hx⟩
  · exact ⟨t.underIn x, by simp [underIn_inc t x, Touch, Equiv.Perm.SameCycle.refl]⟩

/-- Incoming legs away from `x` on the merged cycle. -/
def OnM (t : OCode) (x : t.M.C) : Finset t.Leg :=
  Finset.univ.filter fun a => (t.Inc a ∧ a.1 ≠ x) ∧ Touch t x a

theorem ncycles_smooth' (hx : ¬ t.Self x) :
    (t.smooth x).ncycles = noff t x + if (OnM t x).Nonempty then 1 else 0 := by
  rw [ncycles_smooth_eq, card_image_split _ _ (Touch t x) (fun a ha b hb e => by
    simp only [Finset.mem_filter] at ha hb
    rw [cls_eq, sig_sameCycle hx a b ha.2.1 hb.2.1] at e
    rcases e with e | e
    · exact touch_iff t x a b e
    · exact iff_of_true e.1 e.2)]
  rw [add_comm]
  congr 1
  · rw [noff]
    have hOff : (Finset.univ.filter fun a : t.Leg => t.Inc a ∧ a.1 ≠ x).filter
        (fun a => ¬ Touch t x a) = Off t x := by
      ext a
      simp only [Off, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hx' => h.2 (touch_of_at a h.1 hx')⟩, h.2⟩⟩
    rw [hOff]
    refine (card_image_congr _ _ _ fun a ha b _ => ?_).symm
    simp only [Off, Finset.mem_filter] at ha
    rw [cls_eq, cls_eq, sig_sameCycle_off t x a b ha.2.1 ha.2.2]
  · rw [card_image_const _ _ (cls (sig t x) (t.overIn x)) (fun a ha => by
      simp only [Finset.mem_filter] at ha
      rw [cls_eq]; exact (touch_sig_v hx a ha.2).symm)]
    rw [OnM, Finset.filter_filter]

end

section

open OCode

variable (t : OCode) (x : t.M.C)

/-- The smoothing connection at `x`. -/
abbrev sconn : t.Leg → t.Leg := fun d => (d.1, smoothConn (sb t x) d.2)

/-- The walk of the smoothing at `x`. -/
abbrev W : Equiv.Perm t.Leg := t.M.walk {x} (sconn t x)

/-- The walk cycle of `d` stays at `x`. -/
def InS (d : t.Leg) : Prop := ∀ e, (W t x).SameCycle d e → e.1 ∈ ({x} : Finset t.M.C)

theorem out_smoothConn (i : ZMod 4) :
    t.o.out (x, smoothConn (sb t x) i) = !t.o.out (x, i) := by
  have h2 : t.o.out (x, 2) = !t.o.out (x, 0) := t.o.opp x 0
  have h3 : t.o.out (x, 3) = !t.o.out (x, 1) := t.o.opp x 1
  set u := t.o.out (x, 0) with hu
  set v := t.o.out (x, 1) with hv
  have hF : ∀ j, t.o.out (x, j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [sb, LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = !crossF u v i := by decide
  exact key u v i

theorem W_at (d : t.Leg) (hd : d.1 = x) : W t x d = sig t x d := by
  rw [W, walk_apply, effConn_of_mem _ _ _ (connOK_smooth _ _ _) _ (by simpa using hd)]
  change _ = t.M.α (((tau t x) d).1, ((tau t x) d).2 + 2)
  rw [tau_apply, tauF, if_pos hd]
  simp only [add_assoc]
  rw [show (2 : ZMod 4) + 2 = 0 by decide, add_zero, hd]

theorem inS_at (d : t.Leg) (h : InS t x d) : d.1 = x := by
  simpa using h d (Equiv.Perm.SameCycle.refl _ _)

theorem W_pow (d : t.Leg) (h : InS t x d) (k : ℕ) : (W t x ^ k) d = (sig t x ^ k) d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hat : ((W t x ^ k) d).1 = x := by
      have := h _ ⟨k, by rw [zpow_natCast]⟩
      simpa using this
    rw [pow_succ', Equiv.Perm.mul_apply, W_at t x _ hat, ih, pow_succ' (sig t x),
      Equiv.Perm.mul_apply]

theorem inS_conn (d : t.Leg) (h : InS t x d) : InS t x (t.M.effConn {x} (sconn t x) d) := by
  set C := t.M.connPerm {x} (sconn t x)
  have h1 : C * C = 1 := t.M.connPerm_mul_self _ _
  have hCi : C⁻¹ = C := (eq_inv_of_mul_eq_one_left h1).symm
  have hαi : (t.M.αPerm)⁻¹ = t.M.αPerm :=
    (eq_inv_of_mul_eq_one_left t.M.αPerm_mul_self).symm
  have hσ : C * W t x * C⁻¹ = (W t x)⁻¹ := by
    rw [hCi, W, walk, mul_inv_rev, hCi, hαi, mul_assoc, mul_assoc, h1, mul_one]
  intro e he
  obtain ⟨k, hk⟩ := he
  have hCe : C e = ((W t x)⁻¹ ^ k) d := by
    rw [← hσ, conj_zpow, ← hk, hCi]
    rfl
  have : (C e).1 ∈ ({x} : Finset t.M.C) := h _ ⟨-k, by rw [hCe, zpow_neg, inv_zpow]⟩
  exact (t.M.effConn_mem _ _ e).1 this

variable {t x}

theorem not_inS_inc (hx : ¬ t.Self x) (a : t.Leg) (ha : a ∈ OnM t x) (d : t.Leg)
    (hd : InS t x d) (hi : t.Inc d) : False := by
  simp only [OnM, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hdx := inS_at t x d hd
  have hs : (sig t x).SameCycle d a :=
    (touch_sig_v hx d (touch_of_at d hi hdx)).symm.trans (touch_sig_v hx a ha.2)
  obtain ⟨k, hk⟩ := (sameCycle_nat _ _ _).1 hs
  have := hd ((W t x ^ k) d) ⟨k, by rw [zpow_natCast]⟩
  rw [W_pow t x d hd, hk] at this
  exact ha.1.2 (by simpa using this)

theorem loopOrbits_A (hx : ¬ t.Self x) (hA : (OnM t x).Nonempty) :
    t.M.loopOrbits {x} (sconn t x) = 0 := by
  obtain ⟨a, ha⟩ := hA
  unfold loopOrbits
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro d _ hd
  have hd' : InS t x d := hd
  by_cases hi : t.Inc d
  · exact not_inS_inc hx a ha d hd' hi
  · refine not_inS_inc hx a ha _ (inS_conn t x d hd') ?_
    have hdx := inS_at t x d hd'
    rw [effConn_of_mem _ _ _ (connOK_smooth _ _ _) _ (by simpa using hdx)]
    unfold Inc at hi ⊢
    obtain ⟨c, i⟩ := d
    simp only at hdx
    subst hdx
    rw [out_smoothConn]
    simpa using hi

theorem next_fix (hx : ¬ t.Self x) (hB : ¬ (OnM t x).Nonempty) (p : t.Leg)
    (hp : p = t.underIn x ∨ p = t.overIn x) : t.next p = p := by
  have hpi : t.Inc p := by
    rcases hp with rfl | rfl
    · exact underIn_inc t x
    · exact overIn_inc t x
  have hi : t.Inc (t.next p) := inc_next t p hpi
  have hT : Touch t x (t.next p) := (touch_iff t x p _ (sameCycle_next t p)).1
    (touch_of_at p hpi (by rcases hp with rfl | rfl; exacts [underIn_fst t x, overIn_fst t x]))
  have hfx : (t.next p).1 = x := by
    by_contra h
    exact hB ⟨_, by simp only [OnM, Finset.mem_filter, Finset.mem_univ, true_and]; exact
      ⟨⟨hi, h⟩, hT⟩⟩
  have hsn := sameCycle_next t p
  rcases inc_cases t _ hi with e | e <;> rw [hfx] at e <;> rcases hp with rfl | rfl
  · exact e
  · have h' : t.next.SameCycle (t.overIn x) (t.underIn x) := e ▸ hsn
    exact absurd h'.symm hx
  · have h' : t.next.SameCycle (t.underIn x) (t.overIn x) := e ▸ hsn
    exact absurd h' hx
  · exact e

theorem next_out (p : t.Leg) (h : t.next p = p) : t.next (p.1, p.2 + 2) = (p.1, p.2 + 2) := by
  have h1 : t.M.α (p.1, p.2 + 2) = p := h
  have h2 : t.M.α p = (p.1, p.2 + 2) := by
    conv_lhs => rw [← h1]
    exact t.M.α_α _
  change t.M.α (p.1, p.2 + 2 + 2) = _
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  exact h2

theorem W_two {p q : t.Leg} (hp : W t x p = q) (hq : W t x q = p) (k : ℕ) :
    (W t x ^ k) p = p ∨ (W t x ^ k) p = q := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr hp
    · exact Or.inl hq

theorem inS_two {p q : t.Leg} (hp : W t x p = q) (hq : W t x q = p) (hp1 : p.1 = x)
    (hq1 : q.1 = x) : InS t x p := by
  intro e he
  obtain ⟨k, rfl⟩ := (sameCycle_nat _ _ _).1 he
  rcases W_two hp hq k with h | h <;> rw [h] <;> simpa

theorem loopOrbits_B (hx : ¬ t.Self x) (hB : ¬ (OnM t x).Nonempty) :
    t.M.loopOrbits {x} (sconn t x) = 2 := by
  set u := t.underIn x
  set v := t.overIn x
  have hu1 : u.1 = x := underIn_fst t x
  have hv1 : v.1 = x := overIn_fst t x
  have nu := next_fix hx hB u (Or.inl rfl)
  have nv := next_fix hx hB v (Or.inr rfl)
  have Wu : W t x u = v := by
    rw [W_at t x u hu1]; show t.next (tau t x u) = v; rw [(tau_local t x).1, nv]
  have Wv : W t x v = u := by
    rw [W_at t x v hv1]; show t.next (tau t x v) = u; rw [(tau_local t x).2.1, nu]
  have Wu' : W t x (u.1, u.2 + 2) = (v.1, v.2 + 2) := by
    rw [W_at t x (u.1, u.2 + 2) hu1]; show t.next (tau t x _) = _
    rw [(tau_local t x).2.2.1, next_out v nv]
  have Wv' : W t x (v.1, v.2 + 2) = (u.1, u.2 + 2) := by
    rw [W_at t x (v.1, v.2 + 2) hv1]; show t.next (tau t x _) = _
    rw [(tau_local t x).2.2.2, next_out u nu]
  have iu := inS_two Wu Wv hu1 hv1
  have iu' := inS_two Wu' Wv' hu1 hv1
  have hcls : ∀ d, InS t x d → cls (W t x) d = cls (W t x) u ∨
      cls (W t x) d = cls (W t x) (u.1, u.2 + 2) := by
    intro d hd
    have hdx := inS_at t x d hd
    obtain ⟨c, i⟩ := d
    simp only at hdx
    subst hdx
    simp only [cls_eq]
    rcases legs_at t c i with e | e | e | e <;> rw [e]
    · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
    · exact Or.inl ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq, Wu]⟩
    · exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
    · exact Or.inr ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq, Wu']⟩
  have hne : cls (W t x) u ≠ cls (W t x) (u.1, u.2 + 2) := by
    rw [Ne, cls_eq]
    intro h
    obtain ⟨k, hk⟩ := (sameCycle_nat _ _ _).1 h
    have ho : t.o.out (u.1, u.2 + 2) = true := by
      rw [t.o.opp]; simpa [Inc] using underIn_inc t x
    rcases W_two Wu Wv k with e | e <;> rw [e] at hk <;> rw [← hk] at ho
    · exact absurd ho (by simpa [Inc] using underIn_inc t x)
    · exact absurd ho (by simpa [Inc] using overIn_inc t x)
  unfold loopOrbits
  rw [Finset.card_eq_two]
  refine ⟨cls (W t x) u, cls (W t x) (u.1, u.2 + 2), hne, ?_⟩
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hcls d fun e he => by simpa using hd e he
  · rintro (rfl | rfl)
    · exact ⟨u, fun e he => by simpa using iu e he, rfl⟩
    · exact ⟨_, fun e he => by simpa using iu' e he, rfl⟩

/-- Smoothing a crossing between two components joins them. -/
theorem ncomp_smooth' (hx : ¬ t.Self x) : (t.smooth x).ncomp + 1 = t.ncomp := by
  have hf : (t.smooth x).M.free = t.M.free + t.M.loopOrbits {x} (sconn t x) / 2 := rfl
  unfold OCode.ncomp
  rw [hf, ncycles_smooth' hx, ncycles_t hx]
  by_cases hA : (OnM t x).Nonempty
  · rw [if_pos hA, loopOrbits_A hx hA]; omega
  · rw [if_neg hA, loopOrbits_B hx hA]; omega

end

section

open OCode

variable {t : OCode} {x : t.M.C}

/-- Sums over the crossings of the smoothing are sums over the other crossings. -/
theorem sum_smooth (Φ : t.M.C → Prop) [DecidablePred Φ] :
    ∑ c ∈ (Finset.univ : Finset (t.smooth x).M.C).filter (fun c => Φ c.1),
      ((t.smooth x).sign c : ℤ) =
    ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧ Φ c), (t.sign c : ℤ) := by
  rw [Finset.sum_filter]
  have e : Finset.univ.filter (fun c => c ≠ x ∧ Φ c) =
      (Finset.univ.filter (fun c => c ∉ ({x} : Finset t.M.C))).filter Φ := by
    ext c; simp
  rw [e, Finset.sum_filter,
    Finset.sum_subtype (p := fun c => c ∉ ({x} : Finset t.M.C)) _ (fun c => by simp)]
  rfl

variable (t x)

/-- A crossing between the two strand cycles through `x`. -/
def Btw (c : t.M.C) : Prop :=
  (t.next.SameCycle (t.underIn x) (t.underIn c) ∧ t.next.SameCycle (t.overIn x) (t.overIn c)) ∨
    (t.next.SameCycle (t.underIn x) (t.overIn c) ∧ t.next.SameCycle (t.overIn x) (t.underIn c))

instance (c : t.M.C) : Decidable (Btw t x c) := by unfold Btw; infer_instance

variable {t x}

theorem self_or_btw (hx : ¬ t.Self x) (c : t.M.C) :
    (sig t x).SameCycle (t.underIn c) (t.overIn c) ↔
      t.Self c ∨ Btw t x c := by
  show (sig t x).SameCycle (t.underIn c) (t.overIn c) ↔ _
  rw [sig_sameCycle hx _ _ (underIn_inc t c) (overIn_inc t c)]
  unfold Touch Btw OCode.Self
  constructor
  · rintro (h | ⟨h1 | h1, h2 | h2⟩)
    · exact Or.inl h
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inl (h1.symm.trans h2)
  · rintro (h | (⟨h1, h2⟩ | ⟨h1, h2⟩))
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h1, Or.inr h2⟩
    · exact Or.inr ⟨Or.inr h2, Or.inl h1⟩

theorem not_self_btw (hx : ¬ t.Self x) (c : t.M.C) (h : t.Self c) : ¬ Btw t x c := by
  unfold Btw OCode.Self at *
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hx (h1.trans (h.trans h2.symm))
  · exact hx (h1.trans (h.symm.trans h2.symm))

/-- Self-writhe after smoothing a crossing between two components. -/
theorem sw_smooth_ns (hx : ¬ t.Self x) : (t.smooth x).sw =
    t.sw + ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧ Btw t x c), (t.sign c : ℤ) := by
  unfold OCode.sw
  have e1 : (Finset.univ : Finset (t.smooth x).M.C).filter (t.smooth x).Self =
      Finset.univ.filter (fun c => (t.Self c.1 ∨ Btw t x c.1)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [self_smooth]
    exact self_or_btw hx c.1
  rw [e1]
  refine (sum_smooth (fun c => t.Self c ∨ Btw t x c)).trans ?_
  have e2 : Finset.univ.filter (fun c => c ≠ x ∧ (t.Self c ∨ Btw t x c)) =
      Finset.univ.filter t.Self ∪ Finset.univ.filter (fun c => c ≠ x ∧ Btw t x c) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hc, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hc, h⟩
    · rintro (h | ⟨hc, h⟩)
      · exact ⟨fun hc => hx (hc ▸ h), Or.inl h⟩
      · exact ⟨hc, Or.inr h⟩
  rw [e2, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro c h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact not_self_btw hx c h1 h2.2

end

section

open OCode P5B

theorem sign_switch_self (s : OCode) (c : s.M.C) : (s.switch c).sign c = -s.sign c := by
  have e : ∀ i : ZMod 4, (s.switch c).o.out (c, i) = s.o.out (c, i - 1) := by
    intro i
    show s.o.out (s.M.turn c (-1) (c, i)) = _
    simp [LinkCode.turn, sub_eq_add_neg]
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  unfold OCode.sign LinkCode.sign
  rw [e, e, e0]
  cases h0 : s.o.out (c, 0) <;> cases h1 : s.o.out (c, 1) <;>
    simp [h0, h1, h2, h3, e3]

theorem btw_switch (s : OCode) (c x y : s.M.C) : Btw (s.switch c) x y ↔ Btw s x y := by
  unfold Btw
  simp only [underIn_switch, overIn_switch, sameCycle_switch]
  split_ifs <;> tauto

theorem btw_swList : ∀ k (s : OCode) (xs : List s.M.C) (x y : s.M.C),
    Btw (swList k s xs) (crEquiv k s xs x) (crEquiv k s xs y) ↔ Btw s x y
  | k + 1, s, z :: xs, x, y => (btw_swList k (s.switch z) xs x y).trans (btw_switch s z x y)
  | 0, _, _, _, _ => Iff.rfl
  | _ + 1, _, [], _, _ => Iff.rfl

theorem sign_swList' : ∀ k (s : OCode) (xs : List s.M.C), xs.Nodup → ∀ y : s.M.C,
    (swList k s xs).sign (crEquiv k s xs y) = if y ∈ xs.take k then -s.sign y else s.sign y
  | k + 1, s, z :: xs, hn, y => by
    have ih : (swList k (s.switch z) xs).sign (crEquiv k (s.switch z) xs y) =
        if y ∈ (xs.take k : List s.M.C) then -(s.switch z).sign y else (s.switch z).sign y :=
      sign_swList' k (s.switch z) xs (List.nodup_cons.1 hn).2 y
    change (swList k (s.switch z) xs).sign (crEquiv k (s.switch z) xs y) = _
    rw [ih, List.take_succ_cons]
    by_cases hy : y = z
    · subst hy
      have : y ∉ xs.take k := fun h => (List.nodup_cons.1 hn).1 (List.mem_of_mem_take h)
      rw [if_neg this, sign_switch_self, if_pos List.mem_cons_self]
    · rw [sign_switch_ne s z y hy]
      by_cases hm : y ∈ List.take k xs <;> simp [hm, hy]
  | 0, _, _, _, _ => by simp; rfl
  | _ + 1, _, [], _, _ => by simp; rfl

theorem sw_swList : ∀ k (s : OCode) (xs : List s.M.C), (∀ x ∈ xs, ¬ s.Self x) →
    (swList k s xs).sw = s.sw
  | k + 1, s, x :: xs, h => by
    have ih := sw_swList k (s.switch x) xs fun y hy =>
      (self_switch s x y).not.2 (h y (List.mem_cons_of_mem _ hy))
    change (swList k (s.switch x) xs).sw = _
    rw [ih, sw_switch s x (h x (by simp))]
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl

end

section

open OCode P5B

theorem self_swList : ∀ k (s : OCode) (xs : List s.M.C) (y : s.M.C),
    (swList k s xs).Self (crEquiv k s xs y) ↔ s.Self y
  | k + 1, s, x :: xs, y => (self_swList k (s.switch x) xs y).trans (self_switch s x y)
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, [], _ => Iff.rfl

theorem ncomp_swList : ∀ k (s : OCode) (xs : List s.M.C), (swList k s xs).ncomp = s.ncomp
  | k + 1, s, x :: xs => (ncomp_swList k (s.switch x) xs).trans (ncomp_switch s x)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl

theorem not_self_of_bad_swap (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) (x : s.M.C)
    (hx : s.Bad (l₁ ++ e :: d :: l₂) x) : ¬ s.Self x := by
  intro hS
  obtain ⟨h1, h2⟩ := (bad_swap_iff s l₁ d e l₂ hb hd x).1 hx
  exact not_sameCycle_de s hb (h1.trans (hS.symm.trans h2.symm))

theorem revList_perm (s : OCode) (b b' : s.Starts) :
    (revList s b b').Perm (Finset.univ.filter (s.Bad b')).toList :=
  List.mergeSort_perm _ _

theorem revList_nodup (s : OCode) (b b' : s.Starts) : (revList s b b').Nodup :=
  (revList_perm s b b').nodup_iff.2 (Finset.nodup_toList _)

theorem mem_revList (s : OCode) (b b' : s.Starts) (x : s.M.C) :
    x ∈ revList s b b' ↔ s.Bad b' x := by
  rw [(revList_perm s b b').mem_iff]
  simp

/-- The signs of the crossings between the swapped components sum to zero. -/
theorem sum_revList (s : OCode) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg)
    (l₂ : s.Starts) (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    ((revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)).map
      fun x => (s.sign x : ℤ)).sum = 0 := by
  rw [((revList_perm s _ _).map _).sum_eq, Finset.sum_map_toList,
    Finset.filter_congr fun x _ => bad_swap_iff s l₁ d e l₂ hb hd x,
    intersection_zero s hP d e (not_sameCycle_de s hb)]
  refine Finset.sum_eq_zero fun x hx => ?_
  exact absurd (Finset.mem_filter.1 hx).2 (desc_not_over s l₁ d e l₂ hb hd x)

theorem sum_map_neg' {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun c => -f c).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- For a descending base, the crossings between the two swapped components are the new bad
crossings. -/
theorem btw_iff_mem (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) (x c : s.M.C)
    (hx : x ∈ revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)) :
    Btw s x c ↔ c ∈ revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂) := by
  rw [mem_revList, bad_swap_iff s l₁ d e l₂ hb hd] at hx ⊢
  unfold Btw
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hx.1.trans h2, hx.2.trans h1⟩
    · exact absurd ⟨hx.2.trans h1, hx.1.trans h2⟩ (desc_not_over s l₁ d e l₂ hb hd c)
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨hx.2.symm.trans h2, hx.1.symm.trans h1⟩

/-- A signed sum over a nodup list with one entry removed, split at that entry. -/
theorem sum_split' {α : Type*} [DecidableEq α] (L₁ L₂ : List α) (a : α)
    (hn : (L₁ ++ a :: L₂).Nodup) (f : α → ℤ) :
    ∑ c ∈ (L₁ ++ a :: L₂).toFinset.erase a, (if c ∈ L₁ then -f c else f c) =
      ((L₁ ++ a :: L₂).map f).sum - (L₁.map f).sum - ((L₁ ++ [a]).map f).sum := by
  have hdis := (List.nodup_append.1 hn).2.2
  have hnot : a ∉ L₁ := fun h => hdis _ h _ List.mem_cons_self rfl
  rw [Finset.sum_erase_eq_sub (List.mem_toFinset.2 (by simp)), List.sum_toFinset _ hn, if_neg hnot]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil,
    List.sum_nil]
  rw [if_neg hnot, List.map_congr_left (l := L₁) (g := fun c => -f c) (fun c hc => if_pos hc),
    List.map_congr_left (l := L₂) (g := f) (fun c hc => if_neg fun h' =>
      hdis _ h' _ (List.mem_cons_of_mem _ hc) rfl), sum_map_neg']
  ring

theorem sum_split {α : Type*} [DecidableEq α] (Y : List α) (hn : Y.Nodup) (f : α → ℤ) (i : ℕ)
    (hi : i < Y.length) :
    ∑ c ∈ Y.toFinset.erase Y[i], (if c ∈ Y.take i then -f c else f c) =
      (Y.map f).sum - ((Y.take i).map f).sum - ((Y.take (i + 1)).map f).sum := by
  have hY : Y = Y.take i ++ Y[i] :: Y.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have key := sum_split' (Y.take i) (Y.drop (i + 1)) Y[i] (hY ▸ hn) f
  rw [← hY] at key
  rw [key, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

end

end U0

namespace U3

section

open OCode U0

section

variable {t : OCode} {x : t.M.C}

/-- Number of legs away from `x` among the first `k` iterates of `sig` from `a`. -/
noncomputable def cnt (t : OCode) (x : t.M.C) (a : t.Leg) (k : ℕ) : ℕ :=
  Nat.count (fun j => ((sig t x ^ j) a).1 ≠ x) k

theorem cnt_run (a : t.Leg) (k n : ℕ) (h : ∀ j < n, ((sig t x ^ (k + 1 + j)) a).1 = x) :
    cnt t x a (k + 1 + n) = cnt t x a (k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← add_assoc, cnt, Nat.count_succ, ← cnt, ih (fun j hj => h j (by omega))]
    simp [h n (by omega)]

/-- The `m`-th step of the smoothing from the first leg away from `x`. -/
theorem steps (a : t.Leg) (k0 : ℕ) (hk0 : ((sig t x ^ k0) a).1 ≠ x)
    (hmin : ∀ j < k0, ((sig t x ^ j) a).1 = x) (m : ℕ) :
    ∃ k, ∃ hk : ((sig t x ^ k) a).1 ≠ x, cnt t x a k = m ∧
      ((t.smooth x).next ^ m) (lift t x _ hk0) = lift t x _ hk := by
  induction m with
  | zero =>
    refine ⟨k0, hk0, ?_, rfl⟩
    exact Nat.count_iff_forall_not.2 fun j hj h => h (hmin j hj)
  | succ m ih =>
    obtain ⟨k, hk, hc, he⟩ := ih
    obtain ⟨n, hn, hnx⟩ := smooth_next t x (lift t x _ hk)
    rw [emb_lift] at hn hnx
    have e1 : (sig t x ^ (n + 1)) ((sig t x ^ k) a) = (sig t x ^ (k + 1 + n)) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]; congr 2; omega
    have hk' : ((sig t x ^ (k + 1 + n)) a).1 ≠ x := by
      rw [← e1, ← hn]; exact emb_ne t x _
    refine ⟨k + 1 + n, hk', ?_, ?_⟩
    · rw [cnt_run a k n fun j hj => ?_, cnt, Nat.count_succ, ← cnt, hc, if_pos hk]
      have := hnx j hj
      rwa [← Equiv.Perm.mul_apply, ← pow_add, show j + 1 + k = k + 1 + j by omega] at this
    · rw [pow_succ', Equiv.Perm.mul_apply, he]
      apply emb_inj
      rw [hn, emb_lift, e1]

/-- Positions in the smoothing along a cycle of `sig`, from its first leg away from `x`, count the
legs away from `x`. -/
theorem pos_smooth (a : t.Leg) (k0 : ℕ) (hk0 : ((sig t x ^ k0) a).1 ≠ x)
    (hmin : ∀ j < k0, ((sig t x ^ j) a).1 = x) (k : ℕ) (hk : ((sig t x ^ k) a).1 ≠ x)
    (hkmin : ∀ j < k, (sig t x ^ j) a ≠ (sig t x ^ k) a) :
    (t.smooth x).next.SameCycle (lift t x _ hk0) (lift t x _ hk) ∧
      pos (t.smooth x) (lift t x _ hk0) (lift t x _ hk) = cnt t x a k := by
  obtain ⟨k', hk', hc', he'⟩ := steps a k0 hk0 hmin (cnt t x a k)
  obtain rfl : k' = k := Nat.count_injective hk' hk hc'
  have hsc : (t.smooth x).next.SameCycle (lift t x _ hk0) (lift t x _ hk) :=
    (sameCycle_iff_pow _ _).2 ⟨_, he'⟩
  refine ⟨hsc, ?_⟩
  obtain ⟨-, hpe, hpmin⟩ := pos_spec (t.smooth x) hsc
  set m := pos (t.smooth x) (lift t x _ hk0) (lift t x _ hk')
  obtain ⟨k2, hk2, hc2, he2⟩ := steps a k0 hk0 hmin m
  have heq : (sig t x ^ k2) a = (sig t x ^ k') a := by
    have := congrArg (emb t x) (he2.symm.trans hpe)
    simpa using this
  have hle : m ≤ cnt t x a k' := by
    by_contra hlt
    exact hpmin _ (by omega) he'
  have hk2le : k2 ≤ k' := by
    by_contra hlt
    have := Nat.count_strict_mono (p := fun j => ((sig t x ^ j) a).1 ≠ x) (n := k2) hk'
      (by omega)
    rw [← cnt, ← cnt, hc2] at this
    omega
  rcases Nat.lt_or_eq_of_le hk2le with hlt | rfl
  · exact absurd heq (hkmin _ hlt)
  · exact hc2.symm

end

end

section

open OCode U0

section

variable {t : OCode} {x : t.M.C}

/-- `sig` keeps incoming legs incoming. -/
theorem inc_sig (a : t.Leg) (ha : t.Inc a) : t.Inc (sig t x a) := by
  by_cases h : a.1 = x
  · change t.Inc (t.next (tau t x a))
    apply inc_next
    rcases inc_cases t a ha with e | e <;> rw [e, h]
    · rw [(tau_local t x).1]; exact overIn_inc t x
    · rw [(tau_local t x).2.1]; exact underIn_inc t x
  · rw [sig_ne t x a h]; exact inc_next t a ha

theorem inc_sig_pow (a : t.Leg) (ha : t.Inc a) (k : ℕ) : t.Inc ((sig t x ^ k) a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_sig _ ih

/-- An incoming leg at `x` touches the cycles through `x`. -/
theorem touch_of_x (a : t.Leg) (ha : t.Inc a) (h : a.1 = x) : Touch t x a := by
  rcases inc_cases t a ha with e | e <;> rw [e, h]
  · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
  · exact Or.inr (Equiv.Perm.SameCycle.refl _ _)

/-- The position along a cycle is below the period. -/
theorem pos_lt_period {e a : t.Leg} (h : t.next.SameCycle e a) :
    pos t e a < Function.minimalPeriod t.next e := by
  obtain ⟨-, h1, h2⟩ := pos_spec t h
  by_contra hlt
  have hP := period_pos t e
  set P := Function.minimalPeriod t.next e
  set q := pos t e a
  refine h2 (q - P) (by omega) (Eq.trans ?_ h1)
  rw [show q = q - P + P by omega, pow_add, Equiv.Perm.mul_apply, pow_period,
    Nat.add_sub_cancel]

theorem period_pow (a : t.Leg) (k : ℕ) :
    Function.minimalPeriod t.next ((t.next ^ k) a) = Function.minimalPeriod t.next a := by
  rw [← Equiv.Perm.iterate_eq_pow]
  exact Function.minimalPeriod_apply_iterate
    (Function.mk_mem_periodicPts (orderOf_pos t.next) (isPeriodicPt t a)) k

/-- A shortest power of `sig` reaching a leg. -/
theorem exists_min {a b : t.Leg} (h : ∃ k, (sig t x ^ k) a = b) :
    ∃ k, (sig t x ^ k) a = b ∧ ∀ j < k, (sig t x ^ j) a ≠ b := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

variable (hx : ¬ t.Self x) {d : t.Leg} (hd : t.Inc d)
  (hdv : t.next.SameCycle d (t.overIn x))
include hx hd hdv

/-- Before `x`, `sig` follows the strand of `d`. -/
theorem R1 : ∀ k ≤ pos t d (t.overIn x), (sig t x ^ k) d = (t.next ^ k) d := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨-, -, hmin⟩ := pos_spec t hdv
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
    refine U0.sig_inc t x _ (inc_pow' t d hd k) (fun h => hx ?_) (hmin k (by omega))
    have : t.next.SameCycle d (t.underIn x) := (sameCycle_iff_pow _ _).2 ⟨k, h⟩
    exact this.symm.trans hdv

/-- After `x`, `sig` runs once round the strand of the under pass. -/
theorem R2 (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ Function.minimalPeriod t.next (t.underIn x)) :
    (sig t x ^ (pos t d (t.overIn x) + m)) d = (t.next ^ m) (t.underIn x) := by
  rw [add_comm, pow_add, Equiv.Perm.mul_apply, R1 hx hd hdv _ le_rfl, (pos_spec t hdv).2.1]
  exact run hx (Or.inl ⟨rfl, rfl⟩) (tau_local t x).2.1 m h1 hm

/-- Then `sig` continues along the strand of `d` after `x`. -/
theorem R3 (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ Function.minimalPeriod t.next (t.overIn x)) :
    (sig t x ^ (pos t d (t.overIn x) + Function.minimalPeriod t.next (t.underIn x) + m)) d =
      (t.next ^ (pos t d (t.overIn x) + m)) d := by
  rw [add_comm _ m, pow_add, Equiv.Perm.mul_apply,
    R2 hx hd hdv _ (period_pos t _) le_rfl, pow_period,
    run hx (Or.inr ⟨rfl, rfl⟩) (tau_local t x).1 m h1 hm, add_comm, pow_add,
    Equiv.Perm.mul_apply, (pos_spec t hdv).2.1]

/-- The first power of `sig` from `d` reaching a leg of the strand of `d`: before `x` it is the
position, after `x` the position plus the length of the other strand. -/
theorem merged_C1 (a : t.Leg) (ha : a.1 ≠ x) (hda : t.next.SameCycle d a) :
    ∃ k, (sig t x ^ k) d = a ∧ (∀ j < k, (sig t x ^ j) d ≠ a) ∧
      ((pos t d a < pos t d (t.overIn x) ∧ k = pos t d a) ∨
       (pos t d (t.overIn x) < pos t d a ∧
         k = Function.minimalPeriod t.next (t.underIn x) + pos t d a)) := by
  have hv := (pos_spec t hdv).2.1
  have hjlt : pos t d a < Function.minimalPeriod t.next (t.overIn x) := by
    rw [← hv, period_pow]; exact pos_lt_period hda
  obtain ⟨-, hj, hjmin⟩ := pos_spec t hda
  set p := pos t d (t.overIn x) with hp
  set P2 := Function.minimalPeriod t.next (t.underIn x)
  set j := pos t d a with hjd
  have hne : j ≠ p := fun h => ha (by rw [← hj, h, hv, overIn_fst])
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨j, ?_, fun i hi h => hjmin i hi ?_, Or.inl ⟨hlt, rfl⟩⟩
    · rw [R1 hx hd hdv j hlt.le, hj]
    · rwa [R1 hx hd hdv i (by omega)] at h
  · refine ⟨P2 + j, ?_, fun i hi h => ?_, Or.inr ⟨hgt, rfl⟩⟩
    · have := R3 hx hd hdv (j - p) (by omega) (by omega)
      rw [show p + P2 + (j - p) = P2 + j by omega, show p + (j - p) = j by omega, hj] at this
      exact this
    · rcases Nat.lt_or_ge p i with hpi | hip
      · rcases Nat.lt_or_ge (p + P2) i with hpi2 | hip2
        · have := R3 hx hd hdv (i - p - P2) (by omega) (by omega)
          rw [show p + P2 + (i - p - P2) = i by omega, h] at this
          exact hjmin (p + (i - p - P2)) (by omega) this.symm
        · have := R2 hx hd hdv (i - p) (by omega) (by omega)
          rw [show p + (i - p) = i by omega, h] at this
          apply hx
          have h1 : t.next.SameCycle (t.underIn x) a := (sameCycle_iff_pow _ _).2 ⟨_, this.symm⟩
          exact h1.trans (hda.symm.trans hdv)
      · rw [R1 hx hd hdv i hip] at h
        exact hjmin i (by omega) h

/-- The first power of `sig` from `d` reaching a leg of the other strand lies in the run of that
strand. -/
theorem merged_C2 (a : t.Leg) (ha : a.1 ≠ x) (hua : t.next.SameCycle (t.underIn x) a) :
    ∃ k, (sig t x ^ k) d = a ∧ (∀ j < k, (sig t x ^ j) d ≠ a) ∧
      pos t d (t.overIn x) < k ∧
        k < pos t d (t.overIn x) + Function.minimalPeriod t.next (t.underIn x) := by
  obtain ⟨-, hm, -⟩ := pos_spec t hua
  have hmlt := pos_lt_period hua
  have hm0 : pos t (t.underIn x) a ≠ 0 := fun h => ha (by
    rw [← hm, h, pow_zero, Equiv.Perm.one_apply, underIn_fst])
  have e2 := R2 hx hd hdv (pos t (t.underIn x) a) (by omega) hmlt.le
  rw [hm] at e2
  obtain ⟨k, hk, hkmin⟩ := exists_min ⟨_, e2⟩
  have hkle : k ≤ pos t d (t.overIn x) + pos t (t.underIn x) a := by
    by_contra hlt
    exact hkmin _ (by omega) e2
  refine ⟨k, hk, hkmin, ?_, by omega⟩
  by_contra hle
  rw [R1 hx hd hdv k (by omega)] at hk
  apply hx
  have : t.next.SameCycle d a := (sameCycle_iff_pow _ _).2 ⟨k, hk⟩
  exact hua.trans (this.symm.trans hdv)

end

end

section

open OCode U0

section

set_option linter.unusedSectionVars false

variable (t : OCode) (x : t.M.C)

/-- A leg as a leg of the smoothing, if it is away from `x`. -/
def liftO (a : t.Leg) : Option (t.smooth x).Leg :=
  if h : a.1 = x then none else some (lift t x a h)

/-- The first leg away from `x` along `sig` from `d`, if any. -/
noncomputable def mid (d : t.Leg) : List t.Leg := by
  classical
  exact if h : ∃ k, ((sig t x ^ k) d).1 ≠ x then [(sig t x ^ Nat.find h) d] else []

/-- The base of the smoothing: `d` and `e` replaced by the first leg away from `x` along `sig`
from `d`. -/
noncomputable def sbase (l₁ : t.Starts) (d : t.Leg) (l₂ : t.Starts) : (t.smooth x).Starts :=
  (l₁ ++ mid t x d ++ l₂).filterMap (liftO t x)

variable {t x}

theorem map_filterMap (l : List t.Leg) (h : ∀ a ∈ l, a.1 ≠ x) :
    (l.filterMap (liftO t x)).map (emb t x) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    simp only [List.filterMap_cons, liftO, dif_neg ha, List.map_cons, emb_lift]
    rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

theorem mid_spec {d : t.Leg} (h : ∃ k, ((sig t x ^ k) d).1 ≠ x) :
    ∃ k0, mid t x d = [(sig t x ^ k0) d] ∧ ((sig t x ^ k0) d).1 ≠ x ∧
      ∀ j < k0, ((sig t x ^ j) d).1 = x := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun j hj => not_not.1 (Nat.find_min h hj)⟩
  unfold mid
  rw [dif_pos h]

theorem mid_nil {d : t.Leg} (h : ¬ ∃ k, ((sig t x ^ k) d).1 ≠ x) : mid t x d = [] := by
  unfold mid
  rw [dif_neg h]

theorem pos_smooth' (a0 b : t.Leg) (hb : b.1 ≠ x) (k0 : ℕ) (hk0 : (sig t x ^ k0) a0 = b)
    (hmin : ∀ j < k0, ((sig t x ^ j) a0).1 = x) (k : ℕ) (c : t.Leg) (hc : c.1 ≠ x)
    (hk : (sig t x ^ k) a0 = c) (hkmin : ∀ j < k, (sig t x ^ j) a0 ≠ c) :
    (t.smooth x).next.SameCycle (lift t x b hb) (lift t x c hc) ∧
      pos (t.smooth x) (lift t x b hb) (lift t x c hc) = cnt t x a0 k := by
  subst hk0 hk
  exact pos_smooth a0 k0 hb hmin k hc hkmin

/-- Away from the cycles through `x`, positions in the smoothing are positions in the code. -/
theorem pos_off (b : t.Leg) (hbi : t.Inc b) (hT : ¬ Touch t x b) (hb : b.1 ≠ x) (a : t.Leg)
    (hax : a.1 ≠ x) (hba : t.next.SameCycle b a) :
    (t.smooth x).next.SameCycle (lift t x b hb) (lift t x a hax) ∧
      pos (t.smooth x) (lift t x b hb) (lift t x a hax) = pos t b a := by
  obtain ⟨-, hk, hkmin⟩ := pos_spec t hba
  have e := sig_pow_off t x b hbi hT
  have h := pos_smooth' b b hb 0 rfl (fun j hj => absurd hj (Nat.not_lt_zero _)) (pos t b a) a
    hax (by rw [e, hk]) (fun j hj h => hkmin j hj (by rwa [e] at h))
  refine ⟨h.1, h.2.trans (Nat.count_iff_forall.2 fun j _ hj => hT ?_)⟩
  rw [e] at hj
  exact (touch_iff t x b _ ((sameCycle_iff_pow _ _).2 ⟨j, rfl⟩)).2
    (touch_of_x _ (inc_pow' t b hbi j) hj)

variable (hx : ¬ t.Self x) {l₁ : t.Starts} {d e : t.Leg} {l₂ : t.Starts}
  (hv : t.Valid (l₁ ++ d :: e :: l₂)) (hdv : t.next.SameCycle d (t.overIn x))
  (heu : t.next.SameCycle e (t.underIn x))
include hx hv hdv heu

theorem sep_l (a : t.Leg) (h : a ∈ l₁ ++ l₂) :
    ¬ t.next.SameCycle a d ∧ ¬ t.next.SameCycle a e := by
  obtain ⟨-, hP2, hP12⟩ := List.pairwise_append.1 hv.2.1
  rcases List.mem_append.1 h with h | h
  · exact ⟨hP12 a h d (by simp), hP12 a h e (by simp)⟩
  · obtain ⟨hd', hP3⟩ := List.pairwise_cons.1 hP2
    exact ⟨fun h' => hd' a (by simp [h]) h'.symm,
      fun h' => (List.pairwise_cons.1 hP3).1 a h h'.symm⟩

theorem not_touch_l (a : t.Leg) (h : a ∈ l₁ ++ l₂) : t.Inc a ∧ ¬ Touch t x a ∧ a.1 ≠ x := by
  have hinc : t.Inc a := hv.1 a (by
    rcases List.mem_append.1 h with h | h <;> simp [h])
  have hT : ¬ Touch t x a := by
    obtain ⟨h1, h2⟩ := sep_l hx hv hdv heu a h
    rintro (h' | h')
    · exact h2 (h'.symm.trans heu.symm)
    · exact h1 (h'.symm.trans hdv.symm)
  exact ⟨hinc, hT, fun h' => hT (touch_of_x a hinc h')⟩

theorem inc_d : t.Inc d := hv.1 d (by simp)

theorem touch_d : Touch t x d := Or.inr hdv.symm

theorem sig_touch (a : t.Leg) (ha : t.Inc a) (hT : Touch t x a) : (sig t x).SameCycle d a :=
  (sig_sameCycle hx d a (inc_d hx hv hdv heu) ha).2 (Or.inr ⟨touch_d hx hv hdv heu, hT⟩)

theorem mid_mem (a : t.Leg) (h : a ∈ mid t x d) : t.Inc a ∧ Touch t x a ∧ a.1 ≠ x := by
  by_cases hex : ∃ k, ((sig t x ^ k) d).1 ≠ x
  · obtain ⟨k0, hm, hk0, -⟩ := mid_spec hex
    rw [hm, List.mem_singleton] at h
    subst h
    have hinc := inc_sig_pow (x := x) d (inc_d hx hv hdv heu) k0
    refine ⟨hinc, ?_, hk0⟩
    rcases (sig_sameCycle hx d _ (inc_d hx hv hdv heu) hinc).1
      ((sameCycle_nat _ _ _).2 ⟨k0, rfl⟩) with h' | h'
    · exact (touch_iff t x _ _ h').1 (touch_d hx hv hdv heu)
    · exact h'.2
  · rw [mid_nil hex] at h
    simp at h

theorem map_sbase : (sbase t x l₁ d l₂).map (emb t x) = l₁ ++ mid t x d ++ l₂ := by
  refine map_filterMap _ fun a h => ?_
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact (not_touch_l hx hv hdv heu a (List.mem_append_left _ h)).2.2
    · exact (mid_mem hx hv hdv heu a h).2.2
  · exact (not_touch_l hx hv hdv heu a (List.mem_append_right _ h)).2.2

theorem sbase_get {k : ℕ} {a : t.Leg} (h : (l₁ ++ mid t x d ++ l₂)[k]? = some a) :
    ∃ e', (sbase t x l₁ d l₂)[k]? = some e' ∧ emb t x e' = a := by
  have e := congrArg (·[k]?) (map_sbase hx hv hdv heu)
  simp only [List.getElem?_map] at e
  rw [h, Option.map_eq_some_iff] at e
  exact e

/-- A leg on the merged cycle: position in the smoothing from the new start. -/
theorem touch_pos (a : t.Leg) (hax : a.1 ≠ x) (k : ℕ) (hk : (sig t x ^ k) d = a)
    (hkmin : ∀ j < k, (sig t x ^ j) d ≠ a) :
    (mid t x d).length = 1 ∧ ∃ e', (sbase t x l₁ d l₂)[l₁.length]? = some e' ∧
      (t.smooth x).next.SameCycle e' (lift t x a hax) ∧
      pos (t.smooth x) e' (lift t x a hax) = cnt t x d k := by
  obtain ⟨k0, hm, hk0, hmin⟩ := mid_spec ⟨k, hk ▸ hax⟩
  have hL : (l₁ ++ mid t x d ++ l₂)[l₁.length]? = some ((sig t x ^ k0) d) := by
    rw [hm, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  obtain ⟨e', he', hee⟩ := sbase_get hx hv hdv heu hL
  have hel : e' = lift t x _ hk0 := emb_inj t x (by rw [hee, emb_lift])
  subst hel
  refine ⟨by rw [hm]; rfl, _, he', pos_smooth' d _ hk0 k0 rfl hmin k a hax hk hkmin⟩

theorem touch_cnt (a : t.Leg) (hax : a.1 ≠ x) (k : ℕ) (hk : (sig t x ^ k) d = a)
    (hkmin : ∀ j < k, (sig t x ^ j) d ≠ a) (e' : (t.smooth x).Leg)
    (he' : (sbase t x l₁ d l₂)[l₁.length]? = some e') :
    pos (t.smooth x) e' (lift t x a hax) = cnt t x d k := by
  obtain ⟨-, e'', h1, -, h3⟩ := touch_pos hx hv hdv heu a hax k hk hkmin
  rw [he', Option.some.injEq] at h1
  rw [h1, h3]

/-- Where a pass away from `x` lies for the base and for the new base of the smoothing. -/
theorem locate (a : t.Leg) (ha : t.Inc a) (hax : a.1 ≠ x) :
    ∃ i q i', ∃ e' : (t.smooth x).Leg, t.rank (l₁ ++ d :: e :: l₂) a = i * K t + q ∧
      q < K t ∧ (sbase t x l₁ d l₂)[i']? = some e' ∧
      (t.smooth x).next.SameCycle e' (lift t x a hax) ∧
      (t.next.SameCycle d a ↔ i = l₁.length) ∧ (t.next.SameCycle e a ↔ i = l₁.length + 1) ∧
      ((i < l₁.length ∧ i' = i ∧ pos (t.smooth x) e' (lift t x a hax) = q) ∨
        (l₁.length + 2 ≤ i ∧ i' = i + (mid t x d).length - 2 ∧
          pos (t.smooth x) e' (lift t x a hax) = q) ∨
        (i = l₁.length ∧ i' = l₁.length ∧ (mid t x d).length = 1 ∧ t.next.SameCycle d a ∧
          q = pos t d a) ∨
        (i = l₁.length + 1 ∧ i' = l₁.length ∧ (mid t x d).length = 1 ∧
          t.next.SameCycle (t.underIn x) a)) := by
  obtain ⟨i, hi, hia⟩ := exists_idx t hv ha
  have hrank := rank_eq t hv hi hia
  have hq := (pos_spec t hia).1
  have hlen : (l₁ ++ d :: e :: l₂).length = l₁.length + 2 + l₂.length := by simp; omega
  have hid : t.next.SameCycle d a ↔ i = l₁.length := by
    constructor
    · intro h
      exact idx_unique t hv hi (by omega) hia (by simpa using h)
    · rintro rfl; simpa using hia
  have hie : t.next.SameCycle e a ↔ i = l₁.length + 1 := by
    constructor
    · intro h
      exact idx_unique t hv hi (by omega) hia (by simpa using h)
    · rintro rfl; simpa using hia
  have touchcase : Touch t x a → ∃ e', (sbase t x l₁ d l₂)[l₁.length]? = some e' ∧
      (t.smooth x).next.SameCycle e' (lift t x a hax) ∧ (mid t x d).length = 1 := by
    intro hT
    obtain ⟨k, hk, hkmin⟩ :=
      exists_min ((sameCycle_nat _ _ _).1 (sig_touch hx hv hdv heu a ha hT))
    obtain ⟨h1, e', h2, h3, -⟩ := touch_pos hx hv hdv heu a hax k hk hkmin
    exact ⟨e', h2, h3, h1⟩
  have offcase : ∀ b ∈ l₁ ++ l₂, ∀ n : ℕ, (l₁ ++ mid t x d ++ l₂)[n]? = some b →
      t.next.SameCycle b a → ∃ e', (sbase t x l₁ d l₂)[n]? = some e' ∧
        (t.smooth x).next.SameCycle e' (lift t x a hax) ∧
        pos (t.smooth x) e' (lift t x a hax) = pos t b a := by
    intro b hb n hn hba
    obtain ⟨hbi, hbT, hbx⟩ := not_touch_l hx hv hdv heu b hb
    obtain ⟨e', he', hee⟩ := sbase_get hx hv hdv heu hn
    have hel : e' = lift t x b hbx := emb_inj t x (by rw [hee, emb_lift])
    subst hel
    exact ⟨_, he', pos_off b hbi hbT hbx a hax hba⟩
  rcases lt_trichotomy i l₁.length with hlt | heq | hgt
  · have hb : (l₁ ++ d :: e :: l₂)[i] = l₁[i] := List.getElem_append_left hlt
    have hmem : l₁[i] ∈ l₁ ++ l₂ := List.mem_append_left _ (List.getElem_mem _)
    rw [hb] at hia hrank hq
    have hL : (l₁ ++ mid t x d ++ l₂)[i]? = some l₁[i] := by
      rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    obtain ⟨e', h1, h2, h3⟩ := offcase _ hmem i hL hia
    exact ⟨_, _, _, e', hrank, hq, h1, h2, hid, hie, Or.inl ⟨hlt, rfl, h3⟩⟩
  · subst heq
    have hb : (l₁ ++ d :: e :: l₂)[l₁.length] = d := by simp
    rw [hb] at hia hrank hq
    obtain ⟨e', h1, h2, h3⟩ := touchcase ((touch_iff t x d a hia).1 (touch_d hx hv hdv heu))
    exact ⟨_, _, _, e', hrank, hq, h1, h2, hid, hie,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h3, hia, rfl⟩))⟩
  · rcases Nat.lt_or_ge i (l₁.length + 2) with hlt2 | hge
    · obtain rfl : i = l₁.length + 1 := by omega
      have hb : (l₁ ++ d :: e :: l₂)[l₁.length + 1] = e := by simp
      rw [hb] at hia hrank hq
      have hua : t.next.SameCycle (t.underIn x) a := heu.symm.trans hia
      obtain ⟨e', h1, h2, h3⟩ := touchcase (Or.inl hua)
      exact ⟨_, _, _, e', hrank, hq, h1, h2, hid, hie, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h3, hua⟩))⟩
    · have hb : (l₁ ++ d :: e :: l₂)[i]? = l₂[i - l₁.length - 2]? := by
        rw [List.getElem?_append_right (by omega),
          show i - l₁.length = i - l₁.length - 2 + 1 + 1 by omega]
        rfl
      rw [List.getElem?_eq_getElem hi] at hb
      have hmem : (l₁ ++ d :: e :: l₂)[i] ∈ l₁ ++ l₂ :=
        List.mem_append_right _ (List.mem_of_getElem? hb.symm)
      have hL : (l₁ ++ mid t x d ++ l₂)[i + (mid t x d).length - 2]? =
          some (l₁ ++ d :: e :: l₂)[i] := by
        rw [List.getElem?_append_right (by simp; omega), hb]
        congr 1
        simp only [List.length_append]
        omega
      obtain ⟨e', h1, h2, h3⟩ := offcase _ hmem _ hL hia
      exact ⟨_, _, _, e', hrank, hq, h1, h2, hid, hie, Or.inr (Or.inl ⟨hge, rfl, h3⟩)⟩

theorem lift_emb' (d' : (t.smooth x).Leg) : lift t x (emb t x d') (emb_ne t x d') = d' :=
  emb_inj t x rfl

theorem pairwise_L0 :
    (l₁ ++ mid t x d ++ l₂).Pairwise (fun a c => ¬ (sig t x).SameCycle a c) := by
  have hsub : (l₁ ++ l₂).Sublist (l₁ ++ d :: e :: l₂) :=
    List.Sublist.append_left ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)) l₁
  have h12 : (l₁ ++ l₂).Pairwise (fun a c => ¬ (sig t x).SameCycle a c) := by
    refine (hv.2.1.sublist hsub).imp_of_mem fun {a c} ha hc h h' => h ?_
    have ta := not_touch_l hx hv hdv heu a ha
    have tc := not_touch_l hx hv hdv heu c hc
    exact ((sig_sameCycle hx a c ta.1 tc.1).1 h').resolve_right fun h'' => ta.2.1 h''.1
  have hm : ∀ a ∈ l₁ ++ l₂, ∀ c ∈ mid t x d, ¬ (sig t x).SameCycle a c := by
    intro a ha c hc h
    have ta := not_touch_l hx hv hdv heu a ha
    have tc := mid_mem hx hv hdv heu c hc
    rcases (sig_sameCycle hx a c ta.1 tc.1).1 h with h' | h'
    · exact ta.2.1 ((touch_iff t x a c h').2 tc.2.1)
    · exact ta.2.1 h'.1
  have hmp : (mid t x d).Pairwise (fun a c => ¬ (sig t x).SameCycle a c) := by
    by_cases hex : ∃ k, ((sig t x ^ k) d).1 ≠ x
    · obtain ⟨k0, hmid, -, -⟩ := mid_spec hex
      rw [hmid]; exact List.pairwise_singleton _ _
    · rw [mid_nil hex]; exact List.Pairwise.nil
  obtain ⟨p1, p2, p12⟩ := List.pairwise_append.1 h12
  refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨p1, hmp, fun a ha c hc =>
    hm a (List.mem_append_left _ ha) c hc⟩, p2, fun a ha c hc => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact p12 a ha c hc
  · exact fun h => hm c (List.mem_append_right _ hc) a ha h.symm

/-- The new base is valid. -/
theorem valid_sbase : (t.smooth x).Valid (sbase t x l₁ d l₂) := by
  have hmap := map_sbase hx hv hdv heu
  have memL : ∀ a ∈ l₁ ++ mid t x d ++ l₂, t.Inc a := by
    intro a h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact (not_touch_l hx hv hdv heu a (List.mem_append_left _ h)).1
      · exact (mid_mem hx hv hdv heu a h).1
    · exact (not_touch_l hx hv hdv heu a (List.mem_append_right _ h)).1
  refine ⟨fun d' hd' => ?_, ?_, fun d' hd' => ?_⟩
  · exact memL _ (hmap ▸ List.mem_map_of_mem hd')
  · have hP := pairwise_L0 hx hv hdv heu
    rw [← hmap, List.pairwise_map] at hP
    exact hP.imp fun h h' => h ((sameCycle_smooth t x _ _).1 h')
  · obtain ⟨_, _, _, e', _, _, h1, h2, _⟩ :=
      locate hx hv hdv heu (emb t x d') hd' (emb_ne t x d')
    rw [lift_emb' hx hv hdv heu] at h2
    exact ⟨e', List.mem_of_getElem? h1, h2⟩

end

end

section

open OCode U0

section

set_option linter.unusedSectionVars false

variable {t : OCode} {x : t.M.C}
variable (hx : ¬ t.Self x) {l₁ : t.Starts} {d e : t.Leg} {l₂ : t.Starts}
  (hv : t.Valid (l₁ ++ d :: e :: l₂)) (hdv : t.next.SameCycle d (t.overIn x))
  (heu : t.next.SameCycle e (t.underIn x))
include hx hv hdv heu

/-- The new base is descending when the only bad crossings have the second strand over the first,
the second strand has no self-crossing, and the first strand is over before `x` and under after
`x` at the crossings between the two. -/
theorem desc_sbase
    (G1 : ∀ c, t.Bad (l₁ ++ d :: e :: l₂) c →
      t.next.SameCycle d (t.underIn c) ∧ t.next.SameCycle e (t.overIn c))
    (G2 : ∀ c, ¬ (t.next.SameCycle e (t.underIn c) ∧ t.next.SameCycle e (t.overIn c)))
    (G3 : ∀ c, t.next.SameCycle d (t.overIn c) → t.next.SameCycle e (t.underIn c) →
      pos t d (t.overIn c) ≤ pos t d (t.overIn x))
    (G4 : ∀ c, t.next.SameCycle e (t.overIn c) → t.next.SameCycle d (t.underIn c) →
      pos t d (t.overIn x) < pos t d (t.underIn c)) :
    (t.smooth x).Desc (sbase t x l₁ d l₂) := by
  have hvs := valid_sbase hx hv hdv heu
  have hd := inc_d hx hv hdv heu
  intro c hbad
  unfold Bad at hbad
  have hc : c.1 ≠ x := by simpa using c.2
  have h1 : (t.underIn c.1).1 ≠ x := by rw [underIn_fst]; exact hc
  have h2 : (t.overIn c.1).1 ≠ x := by rw [overIn_fst]; exact hc
  rw [show (t.smooth x).underIn c = lift t x _ h1 from
      emb_inj t x (by rw [emb_underIn, emb_lift]),
    show (t.smooth x).overIn c = lift t x _ h2 from
      emb_inj t x (by rw [emb_overIn, emb_lift])] at hbad
  obtain ⟨iU, qU, iU', eU, rU, hqU, gU, sU, dU, eU', cU⟩ :=
    locate hx hv hdv heu _ (underIn_inc t c.1) h1
  obtain ⟨iV, qV, iV', eV, rV, hqV, gV, sV, dV, eV', cV⟩ :=
    locate hx hv hdv heu _ (overIn_inc t c.1) h2
  obtain ⟨hiU, hbU⟩ := List.getElem?_eq_some_iff.1 gU
  obtain ⟨hiV, hbV⟩ := List.getElem?_eq_some_iff.1 gV
  have RU := rank_eq (t.smooth x) hvs hiU (u := lift t x _ h1) (by rw [hbU]; exact sU)
  have RV := rank_eq (t.smooth x) hvs hiV (u := lift t x _ h2) (by rw [hbV]; exact sV)
  rw [hbU] at RU
  rw [hbV] at RV
  have PU := (pos_spec (t.smooth x) sU).1
  have PV := (pos_spec (t.smooth x) sV).1
  rw [RU, RV, lex_lt PU PV] at hbad
  have hG1 : ¬ (iU < iV ∨ (iU = iV ∧ qU < qV)) ∨ (iU = l₁.length ∧ iV = l₁.length + 1) := by
    by_cases h : iU < iV ∨ (iU = iV ∧ qU < qV)
    · have hb : t.Bad (l₁ ++ d :: e :: l₂) c.1 := by
        unfold Bad; rw [rU, rV, lex_lt hqU hqV]; exact h
      obtain ⟨a, b⟩ := G1 c.1 hb
      exact Or.inr ⟨dU.1 a, eV'.1 b⟩
    · exact Or.inl h
  have TT : ∀ kU kV, (sig t x ^ kU) d = t.underIn c.1 →
      (∀ j < kU, (sig t x ^ j) d ≠ t.underIn c.1) → (sig t x ^ kV) d = t.overIn c.1 →
      (∀ j < kV, (sig t x ^ j) d ≠ t.overIn c.1) → iU' = l₁.length → iV' = l₁.length →
      kV ≤ kU → False := by
    intro kU kV hkU hkUm hkV hkVm hU hV hle
    subst hU hV
    have eUV : eU = eV := Option.some.inj (gU.symm.trans gV)
    subst eUV
    have cntU := touch_cnt hx hv hdv heu _ h1 kU hkU hkUm eU gU
    have cntV := touch_cnt hx hv hdv heu _ h2 kV hkV hkVm eU gV
    have hlt : pos (t.smooth x) eU (lift t x _ h1) < pos (t.smooth x) eU (lift t x _ h2) := by
      omega
    rw [cntU, cntV] at hlt
    rcases Nat.lt_or_eq_of_le hle with h | h
    · have := Nat.count_strict_mono (p := fun j => ((sig t x ^ j) d).1 ≠ x) (m := kV) (n := kU)
        (by show ((sig t x ^ kV) d).1 ≠ x; rw [hkV]; exact h2) h
      unfold cnt at hlt
      omega
    · subst h
      omega
  rcases cU with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases cV with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4⟩ <;>
    try omega
  ·
    obtain ⟨kU, hkU, hkUm, hU⟩ := merged_C1 hx hd hdv _ h1 a4
    obtain ⟨kV, hkV, hkVm, hV⟩ := merged_C1 hx hd hdv _ h2 b4
    exact TT kU kV hkU hkUm hkV hkVm a2 b2 (by omega)
  ·
    have hp := G4 c.1 (heu.trans b4) a4
    obtain ⟨kU, hkU, hkUm, hU⟩ := merged_C1 hx hd hdv _ h1 a4
    obtain ⟨kV, hkV, hkVm, hV⟩ := merged_C2 hx hd hdv _ h2 b4
    exact TT kU kV hkU hkUm hkV hkVm a2 b2 (by omega)
  ·
    have hp := G3 c.1 b4 (heu.trans a4)
    obtain ⟨kU, hkU, hkUm, hU⟩ := merged_C2 hx hd hdv _ h1 a4
    obtain ⟨kV, hkV, hkVm, hV⟩ := merged_C1 hx hd hdv _ h2 b4
    exact TT kU kV hkU hkUm hkV hkVm a2 b2 (by omega)
  · exact G2 c.1 ⟨heu.trans a4, heu.trans b4⟩

end

end

section

open OCode U0 P5B

/-- Legs of `s` as legs of `swList k s xs`. -/
def fmap : (k : ℕ) → (s : OCode) → (xs : List s.M.C) → s.Leg → (swList k s xs).Leg
  | k + 1, s, c :: xs => fun a => fmap k (s.switch c) xs (s.M.turn c 1 a)
  | 0, _, _ => id
  | _ + 1, _, [] => id

theorem bswList_eq : ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts),
    bswList k s xs β = β.map (fmap k s xs)
  | k + 1, s, c :: xs, β => by
    exact (bswList_eq k (s.switch c) xs _).trans (List.map_map ..)
  | 0, _, _, β => (List.map_id β).symm
  | _ + 1, _, [], β => (List.map_id β).symm

theorem fmap_inj : ∀ k (s : OCode) (xs : List s.M.C), Function.Injective (fmap k s xs)
  | k + 1, s, c :: xs => fun a b h => by
    have h' : s.M.turn c 1 a = s.M.turn c 1 b := fmap_inj k (s.switch c) xs h
    have := congrArg (s.M.turn c (-1)) h'
    rwa [LinkCode.turn_neg_turn, LinkCode.turn_neg_turn] at this
  | 0, _, _ => Function.injective_id
  | _ + 1, _, [] => Function.injective_id

theorem fmap_next : ∀ k (s : OCode) (xs : List s.M.C) (a : s.Leg),
    (swList k s xs).next (fmap k s xs a) = fmap k s xs (s.next a)
  | k + 1, s, c :: xs, a => by
    change (swList k (s.switch c) xs).next (fmap k (s.switch c) xs (s.M.turn c 1 a)) =
      fmap k (s.switch c) xs (s.M.turn c 1 (s.next a))
    exact (fmap_next k (s.switch c) xs _).trans (congrArg _ (nextSw_σ s c a))
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl

theorem fmap_pow (k : ℕ) (s : OCode) (xs : List s.M.C) (n : ℕ) (a : s.Leg) :
    ((swList k s xs).next ^ n) (fmap k s xs a) = fmap k s xs ((s.next ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, fmap_next, pow_succ', Equiv.Perm.mul_apply]

theorem sameCycle_fmap (k : ℕ) (s : OCode) (xs : List s.M.C) (a b : s.Leg) :
    (swList k s xs).next.SameCycle (fmap k s xs a) (fmap k s xs b) ↔ s.next.SameCycle a b := by
  rw [sameCycle_iff_pow, sameCycle_iff_pow]
  simp only [fmap_pow, (fmap_inj k s xs).eq_iff]

theorem pos_fmap (k : ℕ) (s : OCode) (xs : List s.M.C) (a b : s.Leg) :
    pos (swList k s xs) (fmap k s xs a) (fmap k s xs b) = pos s a b := by
  unfold pos K
  rw [card_swList]
  simp only [fmap_pow, (fmap_inj k s xs).eq_iff]

theorem rank_fmap : ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts) (a : s.Leg),
    (swList k s xs).rank (bswList k s xs β) (fmap k s xs a) = s.rank β a
  | k + 1, s, c :: xs, β, a =>
    (rank_fmap k (s.switch c) xs (s.bswitch β c) (s.M.turn c 1 a)).trans (rank_switch s c β a)
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], _, _ => rfl

theorem inOut_fmap : ∀ k (s : OCode) (xs : List s.M.C), xs.Nodup → ∀ y : s.M.C,
    (y ∈ xs.take k → (swList k s xs).underIn (crEquiv k s xs y) = fmap k s xs (s.overIn y) ∧
      (swList k s xs).overIn (crEquiv k s xs y) = fmap k s xs (s.underIn y)) ∧
    (y ∉ xs.take k → (swList k s xs).underIn (crEquiv k s xs y) = fmap k s xs (s.underIn y) ∧
      (swList k s xs).overIn (crEquiv k s xs y) = fmap k s xs (s.overIn y))
  | k + 1, s, c :: xs, hn, y => by
    obtain ⟨ihp, ihn⟩ := inOut_fmap k (s.switch c) xs (List.nodup_cons.1 hn).2 y
    have hc : c ∉ xs := (List.nodup_cons.1 hn).1
    constructor
    · intro hm
      rcases List.mem_cons.1 hm with rfl | hm'
      · obtain ⟨a1, a2⟩ := ihn (fun h => hc (List.mem_of_mem_take h))
        refine ⟨a1.trans ?_, a2.trans ?_⟩
        · show fmap k (s.switch y) xs ((s.switch y).underIn y) = fmap k (s.switch y) xs _
          rw [underIn_switch, if_pos rfl]; rfl
        · show fmap k (s.switch y) xs ((s.switch y).overIn y) = fmap k (s.switch y) xs _
          rw [overIn_switch, if_pos rfl]; rfl
      · have hy : y ≠ c := fun e => hc (e ▸ List.mem_of_mem_take hm')
        obtain ⟨a1, a2⟩ := ihp hm'
        refine ⟨a1.trans ?_, a2.trans ?_⟩
        · show fmap k (s.switch c) xs ((s.switch c).overIn y) = fmap k (s.switch c) xs _
          rw [overIn_switch, if_neg hy]; rfl
        · show fmap k (s.switch c) xs ((s.switch c).underIn y) = fmap k (s.switch c) xs _
          rw [underIn_switch, if_neg hy]; rfl
    · intro hm
      have hy : y ≠ c := fun e => hm (e ▸ List.mem_cons_self)
      obtain ⟨a1, a2⟩ := ihn (fun h => hm (List.mem_cons_of_mem _ h))
      refine ⟨a1.trans ?_, a2.trans ?_⟩
      · show fmap k (s.switch c) xs ((s.switch c).underIn y) = fmap k (s.switch c) xs _
        rw [underIn_switch, if_neg hy]; rfl
      · show fmap k (s.switch c) xs ((s.switch c).overIn y) = fmap k (s.switch c) xs _
        rw [overIn_switch, if_neg hy]; rfl
  | 0, _, _, _, _ => ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩
  | _ + 1, _, [], _, _ => ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl⟩⟩

/-- A crossing change carries valid bases to valid bases. -/
theorem valid_bswitch' (s : OCode) (b : s.Starts) (c : s.M.C) (h : s.Valid b) :
    (s.switch c).Valid (s.bswitch b c) := by
  refine ⟨fun d hd => ?_, List.pairwise_map.2 (h.2.1.imp fun h' h'' =>
    h' ((sameCycle_switch s c _ _).1 h'')), fun d hd => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact (inc_switch s c a).2 (h.1 a ha)
  · have e1 : σ s c (s.M.turn c (-1) d) = d := LinkCode.turn_turn_neg s.M c 1 d
    have ha : s.Inc (s.M.turn c (-1) d) := (inc_switch s c _).1 (by rw [e1]; exact hd)
    obtain ⟨e, he, hea⟩ := h.2.2 _ ha
    have := (sameCycle_switch s c e _).2 hea
    rw [e1] at this
    exact ⟨s.M.turn c 1 e, List.mem_map_of_mem he, this⟩

theorem valid_bswList' : ∀ k (s : OCode) (xs : List s.M.C) (β : s.Starts), s.Valid β →
    (swList k s xs).Valid (bswList k s xs β)
  | k + 1, s, x :: xs, β, h => valid_bswList' k (s.switch x) xs _ (valid_bswitch' s β x h)
  | 0, _, _, _, h => h
  | _ + 1, _, [], _, h => h

end

section

open OCode U0 P5B

/-- `desc_term`, with the smoothing base `sbase` on the switched code. -/
theorem desc_term_aux (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length), ∃ bs : ((swList i s Y).smooth (crEquiv i s Y Y[i])).Starts,
      ((swList i s Y).smooth (crEquiv i s Y Y[i])).Valid bs ∧
        ((swList i s Y).smooth (crEquiv i s Y Y[i])).Desc bs := by
  intro Y i hi
  have hn : Y.Nodup := revList_nodup _ _ _
  have hmem : ∀ y, y ∈ Y ↔
      s.next.SameCycle d (s.overIn y) ∧ s.next.SameCycle e (s.underIn y) :=
    fun y => (mem_revList _ _ _ y).trans (bad_swap_iff s l₁ d e l₂ hb hd y)
  have hYi : Y[i] ∈ Y := List.getElem_mem hi
  have htake : ∀ j (hj : j < Y.length), Y[j] ∈ Y.take i ↔ j < i := by
    intro j hj
    constructor
    · intro h
      obtain ⟨j', hj', hje⟩ := List.mem_take_iff_getElem.1 h
      have := (hn.getElem_inj_iff).1 hje
      omega
    · intro h
      exact List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
  have hnt : Y[i] ∉ Y.take i := fun h => absurd ((htake i hi).1 h) (lt_irrefl _)
  have hsort : Y.Pairwise (fun a c => decide (s.rank (l₁ ++ d :: e :: l₂) (s.overIn c) ≤
      s.rank (l₁ ++ d :: e :: l₂) (s.overIn a)) = true) :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) _
  have hrk : ∀ a, s.next.SameCycle d a →
      s.rank (l₁ ++ d :: e :: l₂) a = l₁.length * K s + pos s d a := by
    intro a h
    have := rank_eq s hb (i := l₁.length) (by simp) (u := a) (by simpa using h)
    simpa using this
  have hle_rank : ∀ j (hj : j < Y.length), i < j →
      s.rank (l₁ ++ d :: e :: l₂) (s.overIn Y[j]) ≤
        s.rank (l₁ ++ d :: e :: l₂) (s.overIn Y[i]) := by
    intro j hj hij
    have h1 := List.pairwise_iff_getElem.1 hsort i j hi hj hij
    simpa using h1
  have hlt_rank : ∀ j (hj : j < Y.length), j < i →
      s.rank (l₁ ++ d :: e :: l₂) (s.overIn Y[i]) <
        s.rank (l₁ ++ d :: e :: l₂) (s.overIn Y[j]) := by
    intro j hj hji
    have h1 := List.pairwise_iff_getElem.1 hsort j i hj hi hji
    simp only [decide_eq_true_eq] at h1
    refine lt_of_le_of_ne h1 fun h => ?_
    have := P5B.rank_inj s _ hb _ _ (overIn_inc s _) (overIn_inc s _) h
    have := congrArg Prod.fst this
    rw [overIn_fst, overIn_fst] at this
    have := (hn.getElem_inj_iff).1 this
    omega
  have hbt : bswList i s Y (l₁ ++ d :: e :: l₂) = l₁.map (fmap i s Y) ++
      fmap i s Y d :: fmap i s Y e :: l₂.map (fmap i s Y) := by
    rw [bswList_eq]; simp
  have hv := valid_bswList' i s Y _ hb
  rw [hbt] at hv
  have hx : ¬ (swList i s Y).Self (crEquiv i s Y Y[i]) :=
    (self_swList i s Y Y[i]).not.2
      (not_self_of_bad_swap s l₁ d e l₂ hb hd _ ((mem_revList _ _ _ _).1 hYi))
  obtain ⟨hux, hox⟩ := (inOut_fmap i s Y hn Y[i]).2 hnt
  have hdv : (swList i s Y).next.SameCycle (fmap i s Y d)
      ((swList i s Y).overIn (crEquiv i s Y Y[i])) := by
    rw [hox, sameCycle_fmap]; exact ((hmem _).1 hYi).1
  have heu : (swList i s Y).next.SameCycle (fmap i s Y e)
      ((swList i s Y).underIn (crEquiv i s Y Y[i])) := by
    rw [hux, sameCycle_fmap]; exact ((hmem _).1 hYi).2
  refine ⟨sbase _ _ (l₁.map (fmap i s Y)) (fmap i s Y d) (l₂.map (fmap i s Y)),
    valid_sbase hx hv hdv heu, desc_sbase hx hv hdv heu ?_ ?_ ?_ ?_⟩
  · intro c hc
    obtain ⟨y, rfl⟩ := (crEquiv i s Y).surjective c
    obtain ⟨hp, hq⟩ := inOut_fmap i s Y hn y
    by_cases hy : y ∈ Y.take i
    · obtain ⟨a1, a2⟩ := hp hy
      rw [a1, a2, sameCycle_fmap, sameCycle_fmap]
      exact (hmem y).1 (List.mem_of_mem_take hy)
    · exfalso
      obtain ⟨a1, a2⟩ := hq hy
      rw [← hbt] at hc
      unfold Bad at hc
      rw [a1, a2, rank_fmap, rank_fmap] at hc
      exact hd y hc
  · intro c
    obtain ⟨y, rfl⟩ := (crEquiv i s Y).surjective c
    obtain ⟨hp, hq⟩ := inOut_fmap i s Y hn y
    by_cases hy : y ∈ Y.take i
    · obtain ⟨a1, a2⟩ := hp hy
      rw [a1, a2, sameCycle_fmap, sameCycle_fmap]
      exact fun h => hC y ⟨h.2, h.1⟩
    · obtain ⟨a1, a2⟩ := hq hy
      rw [a1, a2, sameCycle_fmap, sameCycle_fmap]
      exact hC y
  · intro c
    obtain ⟨y, rfl⟩ := (crEquiv i s Y).surjective c
    intro h1 h2
    obtain ⟨hp, hq⟩ := inOut_fmap i s Y hn y
    by_cases hy : y ∈ Y.take i
    · obtain ⟨a1, a2⟩ := hp hy
      rw [a2, sameCycle_fmap] at h1
      rw [a1, sameCycle_fmap] at h2
      exact absurd ⟨h2, h1⟩ (desc_not_over s l₁ d e l₂ hb hd y)
    · obtain ⟨a1, a2⟩ := hq hy
      rw [a2, sameCycle_fmap] at h1
      rw [a1, sameCycle_fmap] at h2
      rw [hox, a2, pos_fmap, pos_fmap]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem _).2 ⟨h1, h2⟩)
      have hji : i ≤ j := by
        by_contra hlt
        exact hy ((htake j hj).2 (by omega))
      rcases Nat.lt_or_eq_of_le hji with hlt | rfl
      · have := hle_rank j hj hlt
        rw [hrk _ h1, hrk _ ((hmem _).1 hYi).1] at this
        exact (Nat.add_le_add_iff_left).1 this
      · exact le_rfl
  · intro c
    obtain ⟨y, rfl⟩ := (crEquiv i s Y).surjective c
    intro h1 h2
    obtain ⟨hp, hq⟩ := inOut_fmap i s Y hn y
    by_cases hy : y ∈ Y.take i
    · obtain ⟨a1, a2⟩ := hp hy
      rw [a2, sameCycle_fmap] at h1
      rw [a1, sameCycle_fmap] at h2
      rw [hox, a1, pos_fmap, pos_fmap]
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hmem _).2 ⟨h2, h1⟩)
      have := hlt_rank j hj ((htake j hj).1 hy)
      rw [hrk _ h2, hrk _ ((hmem _).1 hYi).1] at this
      exact (Nat.add_lt_add_iff_left).1 this
    · obtain ⟨a1, a2⟩ := hq hy
      rw [a2, sameCycle_fmap] at h1
      rw [a1, sameCycle_fmap] at h2
      exact absurd ⟨h1, h2⟩ (desc_not_over s l₁ d e l₂ hb hd y)

end

end U3

namespace P5B
open OCode U0

/-- Smoothing a crossing between two components joins them. -/
theorem ncomp_smooth (t : OCode) (x : t.M.C) (h : ¬ t.Self x) :
    (t.smooth x).ncomp + 1 = t.ncomp :=
  ncomp_smooth' h

/-- The self-writhe of the `i`-th term of the swap: `sw s - S_i - S_{i+1}`, with `S` the
prefix sums of the signs along `revList`. -/
theorem sw_term (s : OCode) (hP : s.M.Planar) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂)) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length), ((swList i s Y).smooth (crEquiv i s Y Y[i])).sw =
      s.sw - ((Y.take i).map fun x => (s.sign x : ℤ)).sum -
        ((Y.take (i + 1)).map fun x => (s.sign x : ℤ)).sum := by
  intro Y i hi
  have hn : Y.Nodup := revList_nodup _ _ _
  have hNS : ∀ c ∈ Y, ¬ s.Self c := fun c hc =>
    not_self_of_bad_swap s l₁ d e l₂ hb hd c ((mem_revList _ _ _ _).1 hc)
  have hYi : Y[i] ∈ Y := List.getElem_mem hi
  have hx : ¬ (swList i s Y).Self (crEquiv i s Y Y[i]) :=
    (self_swList i s Y Y[i]).not.2 (hNS _ hYi)
  rw [sw_smooth_ns hx, sw_swList i s Y hNS]
  have hsum : ∑ c ∈ Finset.univ.filter (fun c => c ≠ crEquiv i s Y Y[i] ∧
      Btw (swList i s Y) (crEquiv i s Y Y[i]) c), ((swList i s Y).sign c : ℤ) =
      ∑ c ∈ Y.toFinset.erase Y[i],
        (if c ∈ Y.take i then -(s.sign c : ℤ) else (s.sign c : ℤ)) := by
    have e1 : Y.toFinset.erase Y[i] = Finset.univ.filter (fun c => c ≠ Y[i] ∧ c ∈ Y) := by
      ext c; simp
    rw [e1, Finset.sum_filter, Finset.sum_filter]
    refine (Equiv.sum_comp (crEquiv i s Y) _).symm.trans (Finset.sum_congr rfl fun c _ => ?_)
    have h1 : (crEquiv i s Y c ≠ crEquiv i s Y Y[i] ∧
        Btw (swList i s Y) (crEquiv i s Y Y[i]) (crEquiv i s Y c)) ↔ (c ≠ Y[i] ∧ c ∈ Y) := by
      rw [(crEquiv i s Y).injective.ne_iff, btw_swList, btw_iff_mem s l₁ d e l₂ hb hd _ _ hYi]
    by_cases hc : c ≠ Y[i] ∧ c ∈ Y
    · rw [if_pos (h1.2 hc), if_pos hc, sign_swList' i s Y hn c]
      split_ifs <;> simp
    · rw [if_neg (mt h1.1 hc), if_neg hc]
  rw [hsum, sum_split Y hn _ i hi, sum_revList s hP l₁ d e l₂ hb hd]
  ring

/-- If the second swapped component has no self-crossing, every term of the swap has a
descending base (the merged component starts at `d`). -/
theorem desc_term (s : OCode) (l₁ : s.Starts) (d e : s.Leg) (l₂ : s.Starts)
    (hb : s.Valid (l₁ ++ d :: e :: l₂)) (hd : s.Desc (l₁ ++ d :: e :: l₂))
    (hC : ∀ x, ¬ (s.next.SameCycle e (s.underIn x) ∧ s.next.SameCycle e (s.overIn x))) :
    let Y := revList s (l₁ ++ d :: e :: l₂) (l₁ ++ e :: d :: l₂)
    ∀ i (hi : i < Y.length), ∃ bs : ((swList i s Y).smooth (crEquiv i s Y Y[i])).Starts,
      ((swList i s Y).smooth (crEquiv i s Y Y[i])).Valid bs ∧
        ((swList i s Y).smooth (crEquiv i s Y Y[i])).Desc bs :=
  U3.desc_term_aux s l₁ d e l₂ hb hd hC

end P5B

end Khovanov.Code.Params
