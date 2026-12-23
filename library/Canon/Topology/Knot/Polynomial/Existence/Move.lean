import Canon.Topology.Knot.Polynomial.Existence.Bot

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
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

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
open OCode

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

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
open OCode

/-- A point of period `n` reaches its cycle in fewer than `n` steps. -/
theorem cyc_lt {α : Type*} (f : Equiv.Perm α) {n : ℕ} (hn : 0 < n) {y z : α}
    (hy : (f ^ n) y = y) (h : f.SameCycle y z) : ∃ k < n, (f ^ k) y = z := by
  obtain ⟨m, hm⟩ := h
  have hq : ∀ q : ℤ, (f ^ ((n : ℤ) * q)) y = y := fun q => by
    rw [zpow_mul, zpow_natCast]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hy q
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hlt : m % n < n := Int.emod_lt_of_pos _ hn'
  have hge : 0 ≤ m % n := Int.emod_nonneg _ hn'.ne'
  refine ⟨(m % n).toNat, by omega, ?_⟩
  have e : ((m % n).toNat : ℤ) = m % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  rw [← zpow_natCast, e, ← hm]
  conv_rhs => rw [← Int.emod_add_mul_ediv m n, zpow_add, Equiv.Perm.mul_apply, hq]

variable (s : OCode) (x : s.M.C)

/-- The period of the cycle through the over pass of `x`. -/
noncomputable def per : ℕ := Function.minimalPeriod s.next (s.overIn x)

/-- The passes from the over pass of `x`. -/
def w (i : ℕ) : s.Leg := (s.next ^ i) (s.overIn x)

/-- The position of the under pass after the over pass. -/
noncomputable def rr : ℕ := pos s (s.overIn x) (s.underIn x)

theorem w_zero : w s x 0 = s.overIn x := rfl

theorem w_per : w s x (per s x) = s.overIn x := pow_period s _

theorem w_succ (i : ℕ) : s.next (w s x i) = w s x (i + 1) := by
  unfold w; rw [pow_succ', Equiv.Perm.mul_apply]

theorem w_inj {i j : ℕ} (hi : i < per s x) (hj : j < per s x) (h : w s x i = w s x j) : i = j :=
  pow_inj s _ hi hj h

theorem per_pos : 0 < per s x := period_pos s _

/-- Every leg of the cycle is some `w i` with `i` below the period. -/
theorem w_of_sameCycle {a : s.Leg} (h : s.next.SameCycle (s.overIn x) a) :
    ∃ i < per s x, w s x i = a :=
  cyc_lt s.next (per_pos s x) (w_per s x) h

theorem w_inc (i : ℕ) : s.Inc (w s x i) := by
  unfold w
  induction i with
  | zero => exact overIn_inc s x
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_next s _ ih

variable {s x} (hx : s.Self x)
include hx

theorem w_rr : w s x (rr s x) = s.underIn x := (pos_spec s hx.symm).2.1

theorem rr_lt : rr s x < per s x := by
  obtain ⟨i, hi, hw⟩ := w_of_sameCycle s x hx.symm
  have hmin := (pos_spec s hx.symm).2.2
  by_contra hle
  exact hmin i (by unfold rr at hle; omega) hw

theorem rr_pos : 0 < rr s x := by
  rcases Nat.eq_zero_or_pos (rr s x) with h | h
  · have := w_rr hx
    rw [h, w_zero] at this
    exact absurd this.symm (underIn_ne_overIn s x)
  · exact h

/-- Passes of the cycle other than the two passes at `x` lie away from `x`. -/
theorem w_ne_x {i : ℕ} (h0 : 0 < i) (hp : i < per s x) (hr : i ≠ rr s x) : (w s x i).1 ≠ x := by
  intro h
  rcases inc_cases s _ (w_inc s x i) with e | e <;> rw [h] at e
  · rw [← w_rr hx] at e; exact hr (w_inj s x hp (rr_lt hx) e)
  · rw [← w_zero] at e; exact (Nat.pos_iff_ne_zero.1 h0) (w_inj s x hp (per_pos s x) e)

theorem sig_w {i : ℕ} (h0 : 0 < i) (hp : i < per s x) (hr : i ≠ rr s x) :
    sig s x (w s x i) = w s x (i + 1) := by
  rw [sig_ne s x _ (w_ne_x hx h0 hp hr), w_succ]

omit hx in
theorem sig_u : sig s x (s.underIn x) = w s x 1 := by
  change s.next (tau s x _) = _
  rw [(tau_local s x).1]; rfl

theorem sig_v : sig s x (s.overIn x) = w s x (rr s x + 1) := by
  change s.next (tau s x _) = _
  rw [(tau_local s x).2.1, ← w_rr hx, w_succ]

/-- The first half: from the successor of the over pass to the under pass. -/
theorem runP (m : ℕ) (hm : 1 + m ≤ rr s x) : (sig s x ^ m) (w s x 1) = w s x (1 + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
      sig_w hx (by omega) (by have := rr_lt hx; omega) (by omega)]
    rfl

/-- The second half: from the successor of the under pass back to the over pass. -/
theorem runQ (m : ℕ) (hm : rr s x + 1 + m ≤ per s x) :
    (sig s x ^ m) (w s x (rr s x + 1)) = w s x (rr s x + 1 + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
      sig_w hx (by omega) (by omega) (by omega)]
    rfl

theorem sig_pow_u (k : ℕ) (hk : 0 < k) (hkr : k ≤ rr s x) :
    (sig s x ^ k) (s.underIn x) = w s x k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ, Equiv.Perm.mul_apply, sig_u, runP hx m (by omega), add_comm]

/-- The two halves are different cycles of `sig`. -/
theorem not_sameCycle_uv : ¬ (sig s x).SameCycle (s.underIn x) (s.overIn x) := by
  intro h
  have hr := rr_pos hx
  have hper : (sig s x ^ rr s x) (s.underIn x) = s.underIn x := by
    rw [sig_pow_u hx _ hr le_rfl, w_rr hx]
  obtain ⟨k, hk, hkv⟩ := cyc_lt _ hr hper h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact underIn_ne_overIn s x hkv
  · rw [sig_pow_u hx k hk0 hk.le, ← w_zero] at hkv
    have := w_inj s x (by have := rr_lt hx; omega) (per_pos s x) hkv
    omega

/-- A pass of the cycle of `x` lies on one of the two halves. -/
theorem halves {a : s.Leg} (h : s.next.SameCycle (s.overIn x) a) :
    (sig s x).SameCycle (s.underIn x) a ∨ (sig s x).SameCycle (s.overIn x) a := by
  obtain ⟨i, hi, rfl⟩ := w_of_sameCycle s x h
  have hr := rr_lt hx
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact Or.inr (Equiv.Perm.SameCycle.refl _ _)
  by_cases hir : i ≤ rr s x
  · left
    exact ⟨((i : ℕ) : ℤ), by rw [zpow_natCast, sig_pow_u hx i h0 hir]⟩
  · right
    refine ⟨((i - rr s x : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, show i - rr s x = (i - rr s x - 1) + 1 by omega, pow_succ,
      Equiv.Perm.mul_apply, sig_v hx, runQ hx _ (by omega)]
    congr 1; omega

omit hx in
theorem inc_pow {a : s.Leg} (ha : s.Inc a) (k : ℕ) : s.Inc ((s.next ^ k) a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_next s _ ih

/-- An incoming leg at `x` lies on the cycle of `x`. -/
theorem at_x {y : s.Leg} (hy : s.Inc y) (h : y.1 = x) : s.next.SameCycle (s.overIn x) y := by
  rcases inc_cases s y hy with e | e <;> rw [h] at e
  · rw [e]; exact hx.symm
  · rw [e]

/-- Off the cycle of `x`, `sig` is the successor. -/
theorem off_cycle {a : s.Leg} (ha : s.Inc a) (hc : ¬ s.next.SameCycle (s.overIn x) a) (k : ℕ) :
    ((s.next ^ k) a).1 ≠ x ∧ (sig s x ^ k) a = (s.next ^ k) a := by
  have hne : ∀ k, ((s.next ^ k) a).1 ≠ x := fun k h =>
    hc ((at_x hx (inc_pow ha k) h).trans ⟨-(k : ℤ), by
      rw [zpow_neg, zpow_natCast]; simp⟩)
  refine ⟨hne k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, sig_ne s x _ (hne k), ← Equiv.Perm.mul_apply,
      ← pow_succ']

/-- The orbit of an incoming leg under `sig` stays incoming and on its strand cycle. -/
theorem sig_orbit {a : s.Leg} (ha : s.Inc a) (k : ℕ) :
    s.Inc ((sig s x ^ k) a) ∧ s.next.SameCycle a ((sig s x ^ k) a) := by
  induction k with
  | zero => exact ⟨ha, Equiv.Perm.SameCycle.refl _ _⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    set y := (sig s x ^ k) a
    rw [pow_succ', Equiv.Perm.mul_apply]
    change s.Inc (s.next (tau s x y)) ∧ s.next.SameCycle a (s.next (tau s x y))
    have ht : s.Inc (tau s x y) ∧ s.next.SameCycle y (tau s x y) := by
      by_cases hy : y.1 = x
      · rcases inc_cases s y h1 with e | e <;> rw [hy] at e <;> rw [e]
        · rw [(tau_local s x).1]; exact ⟨overIn_inc s x, hx⟩
        · rw [(tau_local s x).2.1]; exact ⟨underIn_inc s x, hx.symm⟩
      · rw [tau_ne s x y hy]; exact ⟨h1, Equiv.Perm.SameCycle.refl _ _⟩
    exact ⟨inc_next s _ ht.1, h2.trans (ht.2.trans (sameCycle_next s _))⟩

/-- The cycles of `sig` on incoming legs: strand cycles, with the cycle of `x` cut in two. -/
theorem sameCycle_sig_iff {a a' : s.Leg} (ha : s.Inc a) :
    (sig s x).SameCycle a a' ↔ s.next.SameCycle a a' ∧
      ((sig s x).SameCycle (s.underIn x) a ↔ (sig s x).SameCycle (s.underIn x) a') := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    exact ⟨hk ▸ (sig_orbit hx ha k).2, ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩⟩
  · rintro ⟨h1, h2⟩
    by_cases hc : s.next.SameCycle (s.overIn x) a
    · rcases halves hx hc with e | e
      · exact e.symm.trans (h2.1 e)
      · rcases halves hx (hc.trans h1) with e' | e'
        · exact absurd (h2.2 e') fun h => not_sameCycle_uv hx (h.trans e.symm)
        · exact e.symm.trans e'
    · obtain ⟨k, hk⟩ := (sameCycle_iff_pow a a').1 h1
      exact ⟨k, by rw [zpow_natCast, (off_cycle hx ha hc k).2, hk]⟩

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
open OCode

variable {s : OCode} {x : s.M.C}

/-- Sums over the crossings of the smoothing are sums over the other crossings. -/
theorem sum_smooth (Φ : s.M.C → Prop) [DecidablePred Φ] :
    ∑ c ∈ (Finset.univ : Finset (s.smooth x).M.C).filter (fun c => Φ c.1),
      ((s.smooth x).sign c : ℤ) =
    ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧ Φ c), (s.sign c : ℤ) := by
  rw [Finset.sum_filter]
  have e : Finset.univ.filter (fun c => c ≠ x ∧ Φ c) =
      (Finset.univ.filter (fun c => c ∉ ({x} : Finset s.M.C))).filter Φ := by
    ext c; simp
  rw [e, Finset.sum_filter,
    Finset.sum_subtype (p := fun c => c ∉ ({x} : Finset s.M.C)) _ (fun c => by simp)]
  rfl

variable (hx : s.Self x)
include hx

omit hx in
/-- Position along the cycle of `x`, from the over pass. -/
theorem pos_w {k : ℕ} (hk : k < per s x) : pos s (s.overIn x) (w s x k) = k := by
  have hsc : s.next.SameCycle (s.overIn x) (w s x k) := ⟨k, by rw [zpow_natCast]; rfl⟩
  obtain ⟨-, h1, h2⟩ := pos_spec s hsc
  have hle : pos s (s.overIn x) (w s x k) ≤ k := by
    by_contra h; exact h2 k (by omega) rfl
  exact w_inj s x (by omega) hk h1

/-- Which half a pass of the cycle of `x` lies on. -/
theorem half_w {i : ℕ} (hi : i < per s x) :
    ((sig s x).SameCycle (s.underIn x) (w s x i) ↔ 1 ≤ i ∧ i ≤ rr s x) ∧
    ((sig s x).SameCycle (s.overIn x) (w s x i) ↔ ¬ (1 ≤ i ∧ i ≤ rr s x)) := by
  have hP : 1 ≤ i ∧ i ≤ rr s x → (sig s x).SameCycle (s.underIn x) (w s x i) := fun h =>
    ⟨((i : ℕ) : ℤ), by rw [zpow_natCast, sig_pow_u hx i h.1 h.2]⟩
  have hQ : ¬ (1 ≤ i ∧ i ≤ rr s x) → (sig s x).SameCycle (s.overIn x) (w s x i) := by
    intro h
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact Equiv.Perm.SameCycle.refl _ _
    · refine ⟨((i - rr s x : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, show i - rr s x = (i - rr s x - 1) + 1 by omega, pow_succ,
        Equiv.Perm.mul_apply, sig_v hx, runQ hx _ (by omega)]
      congr 1; omega
  have hn := not_sameCycle_uv hx
  by_cases h : 1 ≤ i ∧ i ≤ rr s x
  · exact ⟨⟨fun _ => h, fun _ => hP h⟩,
      ⟨fun e => absurd (hP h |>.trans e.symm) hn, fun e => absurd h e⟩⟩
  · exact ⟨⟨fun e => absurd (e.trans (hQ h).symm) hn, fun e => absurd e h⟩,
      ⟨fun _ => h, fun _ => hQ h⟩⟩

/-- A leg on the `sig`-cycle of an incoming pass of the cycle of `x` lies on that cycle. -/
theorem onC_of_sig {a : s.Leg} {y : s.Leg} (hy : s.Inc y) (hyC : s.next.SameCycle (s.overIn x) y)
    (h : (sig s x).SameCycle y a) : ∃ i < per s x, w s x i = a := by
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  exact w_of_sameCycle s x (hyC.trans (hk ▸ (sig_orbit hx hy k).2))

/-- A self-crossing other than `x` splits three ways. -/
theorem self_split (c : s.M.C) :
    s.Self c ↔ (sig s x).SameCycle (s.underIn c) (s.overIn c) ∨
      ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
        (sig s x).SameCycle (s.underIn x) (s.overIn c)) ∨
      ((sig s x).SameCycle (s.underIn x) (s.underIn c) ∧
        (sig s x).SameCycle (s.overIn x) (s.overIn c)) := by
  have hn := not_sameCycle_uv hx
  have hsub : ∀ {a a'}, s.Inc a → (sig s x).SameCycle a a' → s.next.SameCycle a a' :=
    fun ha h => ((sameCycle_sig_iff hx ha).1 h).1
  have hu := underIn_inc s x
  have hv := overIn_inc s x
  rw [sameCycle_sig_iff hx (underIn_inc s c)]
  unfold OCode.Self
  constructor
  · intro h
    by_cases hP : (sig s x).SameCycle (s.underIn x) (s.underIn c) ↔
        (sig s x).SameCycle (s.underIn x) (s.overIn c)
    · exact Or.inl ⟨h, hP⟩
    · by_cases h1 : (sig s x).SameCycle (s.underIn x) (s.underIn c)
      · have hC : s.next.SameCycle (s.overIn x) (s.overIn c) :=
          (hx.symm.trans (hsub hu h1)).trans h
        rcases halves hx hC with e | e
        · exact absurd ⟨fun _ => e, fun _ => h1⟩ hP
        · exact Or.inr (Or.inr ⟨h1, e⟩)
      · have h2 : (sig s x).SameCycle (s.underIn x) (s.overIn c) := by
          by_contra h2; exact hP ⟨fun e => absurd e h1, fun e => absurd e h2⟩
        have hC : s.next.SameCycle (s.overIn x) (s.underIn c) :=
          (hx.symm.trans (hsub hu h2)).trans h.symm
        rcases halves hx hC with e | e
        · exact absurd e h1
        · exact Or.inr (Or.inl ⟨e, h2⟩)
  · rintro (⟨h, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact (hsub hv h1).symm.trans (hx.symm.trans (hsub hu h2))
    · exact (hsub hu h1).symm.trans (hx.trans (hsub hv h2))

/-- On a descending base started at the over pass of `x`, no other crossing has its under pass on
the half of the under pass of `x` and its over pass on the other half. -/
theorem no_D2 {b : s.Starts} (hb : s.Valid b) (hd : s.Desc b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) (c : s.M.C) (hc : c ≠ x)
    (h1 : (sig s x).SameCycle (s.underIn x) (s.underIn c))
    (h2 : (sig s x).SameCycle (s.overIn x) (s.overIn c)) : False := by
  obtain ⟨i, hi, hwi⟩ := onC_of_sig hx (underIn_inc s x) hx.symm h1
  obtain ⟨k, hk, hwk⟩ := onC_of_sig hx (overIn_inc s x) (Equiv.Perm.SameCycle.refl _ _) h2
  have hi' := (half_w hx hi).1.1 (hwi ▸ h1)
  have hk' := (half_w hx hk).2.1 (hwk ▸ h2)
  have hir : i ≠ rr s x := fun e =>
    hc (by rw [← underIn_fst s c, ← hwi, e, w_rr hx, underIn_fst])
  have hk0 : k ≠ 0 := fun e => hc (by rw [← overIn_fst s c, ← hwk, e, w_zero, overIn_fst])
  apply hd c
  unfold Bad
  have hsc : ∀ m, s.next.SameCycle b[j] (w s x m) := fun m => by
    rw [ho]; exact ⟨m, by rw [zpow_natCast]; rfl⟩
  rw [← hwi, ← hwk, rank_eq s hb hj (hsc i), rank_eq s hb hj (hsc k), ho, pos_w hi, pos_w hk]
  have : i < k := by omega
  exact Nat.add_lt_add_left this _

/-- Self-writhe after smoothing, from the vanishing of the second split sum. -/
theorem sw_smooth_of (hP : s.M.Planar)
    (hD2 : ∀ c, c ≠ x → (sig s x).SameCycle (s.underIn x) (s.underIn c) →
      (sig s x).SameCycle (s.overIn x) (s.overIn c) → False) :
    (s.smooth x).sw = s.sw - (s.sign x : ℤ) := by
  have hn := not_sameCycle_uv hx
  have hD1 : ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
      ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
        (sig s x).SameCycle (s.underIn x) (s.overIn c))), (s.sign c : ℤ) = 0 := by
    by_cases hne : ∃ c, c ≠ x ∧ ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
        (sig s x).SameCycle (s.underIn x) (s.overIn c))
    · obtain ⟨c0, hc0, h1, h2⟩ := hne
      have hu0 : (s.overIn c0).1 ≠ x := by rw [overIn_fst]; exact hc0
      have hv0 : (s.underIn c0).1 ≠ x := by rw [underIn_fst]; exact hc0
      have hde : ¬ (s.smooth x).next.SameCycle (lift s x _ hu0) (lift s x _ hv0) := by
        rw [sameCycle_smooth, emb_lift, emb_lift]
        intro h; exact hn (h2.trans (h.trans h1.symm))
      have hz := intersection_zero (s.smooth x) (planar_smooth s x hP) _ _ hde
      have eL : ∑ c ∈ Finset.univ.filter (fun c : (s.smooth x).M.C =>
          (s.smooth x).next.SameCycle (lift s x _ hu0) ((s.smooth x).overIn c) ∧
          (s.smooth x).next.SameCycle (lift s x _ hv0) ((s.smooth x).underIn c)),
          ((s.smooth x).sign c : ℤ) = ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
          ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
            (sig s x).SameCycle (s.underIn x) (s.overIn c))), (s.sign c : ℤ) := by
        rw [← sum_smooth]
        refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
        rw [sameCycle_smooth, sameCycle_smooth, emb_lift, emb_lift, emb_overIn, emb_underIn]
        exact ⟨fun h => ⟨h1.trans h.2, h2.trans h.1⟩,
          fun h => ⟨h2.symm.trans h.2, h1.symm.trans h.1⟩⟩
      have eR : ∑ c ∈ Finset.univ.filter (fun c : (s.smooth x).M.C =>
          (s.smooth x).next.SameCycle (lift s x _ hv0) ((s.smooth x).overIn c) ∧
          (s.smooth x).next.SameCycle (lift s x _ hu0) ((s.smooth x).underIn c)),
          ((s.smooth x).sign c : ℤ) = ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
          ((sig s x).SameCycle (s.underIn x) (s.underIn c) ∧
            (sig s x).SameCycle (s.overIn x) (s.overIn c))), (s.sign c : ℤ) := by
        rw [← sum_smooth]
        refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
        rw [sameCycle_smooth, sameCycle_smooth, emb_lift, emb_lift, emb_overIn, emb_underIn]
        exact ⟨fun h => ⟨h2.trans h.2, h1.trans h.1⟩,
          fun h => ⟨h1.symm.trans h.2, h2.symm.trans h.1⟩⟩
      rw [eL, eR] at hz
      rw [hz]
      exact Finset.sum_eq_zero fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact absurd (hD2 c hc.1 hc.2.1 hc.2.2) id
    · exact Finset.sum_eq_zero fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact absurd ⟨c, hc⟩ hne
  have hsw' : (s.smooth x).sw = ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
      (sig s x).SameCycle (s.underIn c) (s.overIn c)), (s.sign c : ℤ) := by
    unfold OCode.sw
    rw [← sum_smooth]
    exact Finset.sum_congr (Finset.filter_congr fun c _ => self_smooth s x c) fun _ _ => rfl
  have hsw : s.sw = (s.sign x : ℤ) + ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
      (sig s x).SameCycle (s.underIn c) (s.overIn c)), (s.sign c : ℤ) +
      ∑ c ∈ Finset.univ.filter (fun c => c ≠ x ∧
      ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
        (sig s x).SameCycle (s.underIn x) (s.overIn c))), (s.sign c : ℤ) := by
    unfold OCode.sw
    simp only [Finset.sum_filter]
    rw [show (s.sign x : ℤ) = ∑ c, if c = x then (s.sign c : ℤ) else 0 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcx : c = x
    · subst hcx; simp [hx]
    · have hs := self_split hx c
      have h3 := hD2 c hcx
      have hAD : ¬ ((sig s x).SameCycle (s.underIn c) (s.overIn c) ∧
          ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
            (sig s x).SameCycle (s.underIn x) (s.overIn c))) := fun h =>
        hn (h.2.2.trans (h.1.symm.trans h.2.1.symm))
      have hS : s.Self c ↔ ((sig s x).SameCycle (s.underIn c) (s.overIn c) ∨
          ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
            (sig s x).SameCycle (s.underIn x) (s.overIn c))) := by
        rw [hs]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd (h3 h.1 h.2) id
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      simp only [hcx, if_false, ne_eq, not_false_eq_true, true_and, zero_add]
      by_cases hA : (sig s x).SameCycle (s.underIn c) (s.overIn c) <;>
        by_cases hB : ((sig s x).SameCycle (s.overIn x) (s.underIn c) ∧
          (sig s x).SameCycle (s.underIn x) (s.overIn c))
      · exact absurd ⟨hA, hB⟩ hAD
      · rw [if_pos (hS.2 (Or.inl hA)), if_pos hA, if_neg hB, add_zero]
      · rw [if_pos (hS.2 (Or.inr hB)), if_neg hA, if_pos hB, zero_add]
      · rw [if_neg (fun h => (hS.1 h).elim hA hB), if_neg hA, if_neg hB, add_zero]
  rw [hsw', hsw, hD1]
  ring

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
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

theorem ncycles_eq (t : OCode) :
    t.ncycles = ((Finset.univ.filter t.Inc).image (cls t.next)).card := rfl

variable {s : OCode} {x : s.M.C} (hx : s.Self x)
include hx

/-- Strand cycles off the cycle of `x`. -/
noncomputable def noff (s : OCode) (x : s.M.C) : ℕ :=
  (((Finset.univ.filter s.Inc).filter fun a => ¬ s.next.SameCycle (s.overIn x) a).image
    (cls s.next)).card

omit hx in
theorem ncycles_s : s.ncycles = 1 + noff s x := by
  rw [ncycles_eq, card_image_split _ _ (fun a => s.next.SameCycle (s.overIn x) a)
    (fun a _ b _ e => by
      rw [cls_eq] at e
      exact ⟨fun h => h.trans e, fun h => h.trans e.symm⟩)]
  congr 1
  rw [card_image_const _ _ (cls s.next (s.overIn x)) (fun a ha => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [cls_eq]; exact ha.2.symm), if_pos]
  exact ⟨s.overIn x, by simp [overIn_inc s x, Equiv.Perm.SameCycle.refl]⟩

omit hx in
/-- The incoming legs of the smoothing are the incoming legs away from `x`. -/
theorem image_emb : (Finset.univ.filter (s.smooth x).Inc).image (emb s x) =
    Finset.univ.filter (fun a : s.Leg => s.Inc a ∧ a.1 ≠ x) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨hd, emb_ne s x d⟩
  · rintro ⟨ha, hax⟩; exact ⟨lift s x a hax, ha, rfl⟩

/-- The half of the under pass lies on the cycle of `x`. -/
theorem onC_u {a : s.Leg} (h : (sig s x).SameCycle (s.underIn x) a) :
    s.next.SameCycle (s.overIn x) a := by
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  exact hx.symm.trans (hk ▸ (sig_orbit hx (underIn_inc s x) k).2)

theorem nonempty_P : ((Finset.univ.filter (fun a : s.Leg => s.Inc a ∧ a.1 ≠ x)).filter
    (fun a => s.next.SameCycle (s.overIn x) a) |>.filter
    (fun a => (sig s x).SameCycle (s.underIn x) a)).Nonempty ↔ 1 < rr s x := by
  have hr := rr_lt hx
  constructor
  · rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨⟨-, hax⟩, hC⟩, hq⟩ := ha
    obtain ⟨i, hi, rfl⟩ := w_of_sameCycle s x hC
    have h1 := (half_w hx hi).1.1 hq
    have hir : i ≠ rr s x := fun e => hax (by rw [e, w_rr hx, underIn_fst])
    omega
  · intro h
    refine ⟨w s x 1, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨⟨w_inc s x 1, w_ne_x hx (by omega) (by omega) (by omega)⟩,
      ⟨1, by rw [zpow_one]; rfl⟩⟩, (half_w hx (by omega)).1.2 ⟨le_rfl, h.le⟩⟩

theorem nonempty_Q : ((Finset.univ.filter (fun a : s.Leg => s.Inc a ∧ a.1 ≠ x)).filter
    (fun a => s.next.SameCycle (s.overIn x) a) |>.filter
    (fun a => ¬ (sig s x).SameCycle (s.underIn x) a)).Nonempty ↔ rr s x + 1 < per s x := by
  have hr := rr_lt hx
  have h0 := rr_pos hx
  constructor
  · rintro ⟨a, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨⟨-, hax⟩, hC⟩, hq⟩ := ha
    obtain ⟨i, hi, rfl⟩ := w_of_sameCycle s x hC
    have h1 : ¬ (1 ≤ i ∧ i ≤ rr s x) := fun h => hq ((half_w hx hi).1.2 h)
    have hi0 : i ≠ 0 := fun e => hax (by rw [e, w_zero, overIn_fst])
    omega
  · intro h
    refine ⟨w s x (rr s x + 1), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨⟨w_inc s x _, w_ne_x hx (by omega) h (by omega)⟩,
      ⟨(rr s x + 1 : ℕ), by rw [zpow_natCast]; rfl⟩⟩, fun hq => ?_⟩
    have := (half_w hx h).1.1 hq
    omega

theorem ncycles_smooth : (s.smooth x).ncycles =
    (if 1 < rr s x then 1 else 0) + (if rr s x + 1 < per s x then 1 else 0) + noff s x := by
  set G₀ : s.Leg → Finset s.Leg × Bool := fun a =>
    (cls s.next a, decide ((sig s x).SameCycle (s.underIn x) a)) with hG₀
  rw [ncycles_eq, card_image_congr _ _ (G₀ ∘ emb s x) (fun d hd e _ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [cls_eq, sameCycle_smooth, sameCycle_sig_iff hx (show s.Inc (emb s x d) from hd)]
      simp only [Function.comp_apply, hG₀, Prod.mk.injEq, cls_eq, decide_eq_decide])]
  rw [← Finset.image_image, image_emb]
  rw [card_image_split _ G₀ (fun a => s.next.SameCycle (s.overIn x) a) (fun a _ b _ e => by
      have := congrArg Prod.fst e
      simp only [hG₀, cls_eq] at this
      exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩)]
  congr 1
  · rw [card_image_split _ G₀ (fun a => (sig s x).SameCycle (s.underIn x) a) (fun a _ b _ e => by
      have := congrArg Prod.snd e
      simpa [hG₀] using this)]
    congr 1
    · rw [card_image_const _ _ (cls s.next (s.overIn x), true) (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [hG₀, Prod.mk.injEq, cls_eq, decide_eq_true_eq]
        exact ⟨ha.1.2.symm, ha.2⟩)]
      simp only [nonempty_P hx]
    · rw [card_image_const _ _ (cls s.next (s.overIn x), false) (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [hG₀, Prod.mk.injEq, cls_eq, decide_eq_false_iff_not]
        exact ⟨ha.1.2.symm, ha.2⟩)]
      simp only [nonempty_Q hx]
  · have e : (Finset.univ.filter (fun a : s.Leg => s.Inc a ∧ a.1 ≠ x)).filter
        (fun a => ¬ s.next.SameCycle (s.overIn x) a) =
        (Finset.univ.filter s.Inc).filter (fun a => ¬ s.next.SameCycle (s.overIn x) a) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hax => h.2 (at_x hx h.1 hax)⟩, h.2⟩⟩
    rw [e, noff]
    refine (card_image_congr _ _ _ fun a ha b hb => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hna : ¬ (sig s x).SameCycle (s.underIn x) a := fun h => ha.2 (onC_u hx h)
    have hnb : ¬ (sig s x).SameCycle (s.underIn x) b := fun h => hb.2 (onC_u hx h)
    simp only [hG₀, Prod.mk.injEq, hna, hnb, decide_false, and_true]

/-- The opposite leg at the same crossing. -/
def opp (a : s.Leg) : s.Leg := (a.1, a.2 + 2)

omit hx in
theorem opp_opp (a : s.Leg) : opp (opp a) = a := by
  unfold opp
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

omit hx in
theorem next_opp_next (a : s.Leg) : s.next (opp (s.next a)) = opp a := by
  change s.M.α ((s.next a).1, (s.next a).2 + 2 + 2) = _
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]
  change s.M.α (s.M.α (a.1, a.2 + 2)) = _
  rw [s.M.α_α]; rfl

omit hx in
theorem inc_opp (a : s.Leg) : s.Inc (opp a) ↔ ¬ s.Inc a := by
  unfold Inc opp
  rw [s.o.opp]
  cases s.o.out a <;> simp

omit hx in
/-- At `x` the walk of the splice is `sig`. -/
theorem walk_at (y : s.Leg) (hy : y.1 = x) :
    s.M.walk {x} (fun d => (d.1, smoothConn (sb s x) d.2)) y = sig s x y := by
  rw [LinkCode.walk_apply, LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _
    (by simp [hy])]
  change _ = s.M.α (((tau s x) y).1, ((tau s x) y).2 + 2)
  rw [tau_apply, tauF, if_pos hy]
  simp only [hy, add_assoc]
  rw [show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

theorem at_x_w {i : ℕ} (hi : i < per s x) (h : (w s x i).1 = x) : i = rr s x ∨ i = 0 := by
  rcases inc_cases s _ (w_inc s x i) with e | e <;> rw [h] at e
  · left; rw [← w_rr hx] at e; exact w_inj s x hi (rr_lt hx) e
  · right; rw [← w_zero] at e; exact w_inj s x hi (per_pos s x) e

theorem sig_u' : sig s x (opp (s.underIn x)) = opp (w s x (per s x - 1)) := by
  change s.next (tau s x _) = _
  rw [show tau s x (opp (s.underIn x)) = opp (s.overIn x) from (tau_local s x).2.2.1,
    ← w_per s x, show per s x = (per s x - 1) + 1 by have := rr_lt hx; have := rr_pos hx; omega,
    ← w_succ,
    next_opp_next, Nat.add_sub_cancel]

theorem sig_v' : sig s x (opp (s.overIn x)) = opp (w s x (rr s x - 1)) := by
  change s.next (tau s x _) = _
  rw [show tau s x (opp (s.overIn x)) = opp (s.underIn x) from (tau_local s x).2.2.2,
    ← w_rr hx, show rr s x = (rr s x - 1) + 1 by have := rr_pos hx; omega, ← w_succ,
    next_opp_next, Nat.add_sub_cancel]

theorem fix_u : sig s x (s.underIn x) = s.underIn x ↔ rr s x = 1 := by
  have := rr_lt hx
  have := rr_pos hx
  rw [sig_u, ← w_rr hx]
  exact ⟨fun h => (w_inj s x (by omega) (rr_lt hx) h).symm, fun h => by rw [h]⟩

theorem fix_v : sig s x (s.overIn x) = s.overIn x ↔ rr s x + 1 = per s x := by
  have := rr_lt hx
  rw [sig_v hx]
  constructor
  · intro h
    by_contra hne
    rw [← w_zero] at h
    have := w_inj s x (by omega) (per_pos s x) h
    omega
  · intro h; rw [h, w_per]

theorem fix_u' : sig s x (opp (s.underIn x)) = opp (s.underIn x) ↔ rr s x + 1 = per s x := by
  have := rr_lt hx
  rw [sig_u' hx, ← w_rr hx]
  constructor
  · intro h
    have h' : w s x (per s x - 1) = w s x (rr s x) := by
      have := congrArg opp h
      rwa [opp_opp, opp_opp] at this
    have := w_inj s x (by omega) (rr_lt hx) h'
    omega
  · intro h; rw [show per s x - 1 = rr s x by omega]

theorem fix_v' : sig s x (opp (s.overIn x)) = opp (s.overIn x) ↔ rr s x = 1 := by
  have := rr_lt hx
  have := rr_pos hx
  rw [sig_v' hx, ← w_zero]
  constructor
  · intro h
    have h' : w s x (rr s x - 1) = w s x 0 := by
      have := congrArg opp h
      rwa [opp_opp, opp_opp] at this
    have := w_inj s x (by omega) (per_pos s x) h'
    omega
  · intro h; rw [h]

/-- A leg at `x` sent by `sig` to a leg at `x` is fixed. -/
theorem fixed_at (y : s.Leg) (hy : y.1 = x) (h : (sig s x y).1 = x) : sig s x y = y := by
  have hr := rr_lt hx
  have h0 := rr_pos hx
  have hy' : y = (x, y.2) := Prod.ext hy rfl
  rcases legs_at s x y.2 with e | e | e | e <;> rw [← hy'] at e <;> subst e
  · rw [sig_u] at h
    rcases at_x_w hx (by omega) h with e | e
    · exact (fix_u hx).2 e.symm
    · omega
  · apply (fix_v hx).2
    by_contra hne
    rw [sig_v hx] at h
    rcases at_x_w hx (by omega) h with e | e <;> omega
  · change sig s x (opp (s.underIn x)) = opp (s.underIn x)
    apply (fix_u' hx).2
    change (sig s x (opp (s.underIn x))).1 = x at h
    rw [sig_u' hx] at h
    rcases at_x_w hx (by omega) h with e | e <;> omega
  · change sig s x (opp (s.overIn x)) = opp (s.overIn x)
    apply (fix_v' hx).2
    change (sig s x (opp (s.overIn x))).1 = x at h
    rw [sig_v' hx] at h
    rcases at_x_w hx (by omega) h with e | e <;> omega

/-- The loops of the smoothing made only of legs at `x` are the fixed points of `sig` at `x`. -/
theorem loopOrbits_eq : s.M.loopOrbits {x} (fun d => (d.1, smoothConn (sb s x) d.2)) =
    (Finset.univ.filter (fun d : s.Leg => d.1 = x ∧ sig s x d = d)).card := by
  have hF : (Finset.univ.filter fun d : s.Leg => ∀ e,
      (s.M.walk {x} (fun d => (d.1, smoothConn (sb s x) d.2))).SameCycle d e →
        e.1 ∈ ({x} : Finset s.M.C)) =
      Finset.univ.filter (fun d : s.Leg => d.1 = x ∧ sig s x d = d) := by
    refine Finset.filter_congr fun d _ => ⟨fun h => ?_, fun h e he => ?_⟩
    · have h1 : d.1 = x := by simpa using h d (Equiv.Perm.SameCycle.refl _ _)
      have h2 := h _ (Equiv.Perm.SameCycle.refl _ d).apply_right
      rw [Finset.mem_singleton, walk_at d h1] at h2
      exact ⟨h1, fixed_at hx d h1 h2⟩
    · have hW : Function.IsFixedPt
          (s.M.walk {x} (fun d => (d.1, smoothConn (sb s x) d.2))) d := by
        unfold Function.IsFixedPt
        rw [walk_at d h.1]; exact h.2
      rw [← he.eq_of_left hW, Finset.mem_singleton]; exact h.1
  unfold LinkCode.loopOrbits
  rw [hF, card_image_congr _ _ id (fun a ha b hb => ?_), Finset.image_id]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have hW : Function.IsFixedPt (s.M.walk {x} (fun d => (d.1, smoothConn (sb s x) d.2))) a := by
    unfold Function.IsFixedPt
    rw [walk_at a ha.1]; exact ha.2
  change cls _ a = cls _ b ↔ a = b
  rw [cls_eq]
  exact ⟨fun h => h.eq_of_left hW, fun h => h ▸ Equiv.Perm.SameCycle.refl _ _⟩

/-- The fixed points of `sig` at `x`: two for each half reduced to one pass. -/
theorem card_fixed : (Finset.univ.filter (fun d : s.Leg => d.1 = x ∧ sig s x d = d)).card =
    2 * (if rr s x = 1 then 1 else 0) + 2 * (if rr s x + 1 = per s x then 1 else 0) := by
  have e : Finset.univ.filter (fun d : s.Leg => d.1 = x ∧ sig s x d = d) =
      ({s.underIn x, s.overIn x, opp (s.underIn x), opp (s.overIn x)} : Finset s.Leg).filter
        (fun d => sig s x d = d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hy' : d = (x, d.2) := Prod.ext h1 rfl
      rw [hy']; exact legs_at s x d.2
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rcases h1 with rfl | rfl | rfl | rfl
      · exact underIn_fst s x
      · exact overIn_fst s x
      · exact underIn_fst s x
      · exact overIn_fst s x
  have iu := underIn_inc s x
  have iv := overIn_inc s x
  have iu' := (inc_opp (s.underIn x)).not.2 (not_not.2 iu)
  have iv' := (inc_opp (s.overIn x)).not.2 (not_not.2 iv)
  have hUV := underIn_ne_overIn s x
  have hUU' : s.underIn x ≠ opp (s.underIn x) := fun h => iu' (h ▸ iu)
  have hUV' : s.underIn x ≠ opp (s.overIn x) := fun h => iv' (h ▸ iu)
  have hVU' : s.overIn x ≠ opp (s.underIn x) := fun h => iu' (h ▸ iv)
  have hVV' : s.overIn x ≠ opp (s.overIn x) := fun h => iv' (h ▸ iv)
  have hU'V' : opp (s.underIn x) ≠ opp (s.overIn x) := fun h => hUV (by
    have := congrArg opp h; rwa [opp_opp, opp_opp] at this)
  rw [e, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]
  simp only [fix_u hx, fix_v hx, fix_u' hx, fix_v' hx]
  by_cases h1 : rr s x = 1 <;> by_cases h2 : rr s x + 1 = per s x
  · simp only [if_pos h1, if_pos h2]
    rw [Finset.card_insert_of_notMem (by simp [hUV, hUU', hUV']),
      Finset.card_insert_of_notMem (by simp [hVU', hVV']), Finset.card_pair hU'V']
  · simp only [if_pos h1, if_neg h2]
    rw [Finset.card_pair hUV']
  · simp only [if_neg h1, if_pos h2]
    rw [Finset.insert_empty, Finset.card_pair hVU']
  · simp only [if_neg h1, if_neg h2]
    rfl

/-- Smoothing a self-crossing adds one component. -/
theorem ncomp_smooth_of : (s.smooth x).ncomp = s.ncomp + 1 := by
  have h1 := ncycles_smooth hx
  have h2 := ncycles_s (s := s) (x := x)
  have h3 : (s.smooth x).M.free =
      s.M.free + s.M.loopOrbits {x} (fun d => (d.1, smoothConn (sb s x) d.2)) / 2 := rfl
  rw [loopOrbits_eq hx, card_fixed hx] at h3
  unfold OCode.ncomp
  rw [h1, h2, h3]
  have := rr_lt hx
  have := rr_pos hx
  split_ifs <;> omega

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5C
open OCode

/-- The position is the least power reaching the leg. -/
theorem pos_eq' (t : OCode) {e a : t.Leg} {k : ℕ} (hk : (t.next ^ k) e = a)
    (hmin : ∀ m < k, (t.next ^ m) e ≠ a) : pos t e a = k := by
  have hsc : t.next.SameCycle e a := (sameCycle_iff_pow e a).2 ⟨k, hk⟩
  obtain ⟨-, h1, h2⟩ := pos_spec t hsc
  rcases lt_trichotomy (pos t e a) k with h | h | h
  · exact absurd h1 (hmin _ h)
  · exact h
  · exact absurd hk (h2 k h)

variable (s : OCode) (x : s.M.C)

/-- A leg as a leg of the smoothing, if it is away from `x`. -/
def liftO (a : s.Leg) : Option (s.smooth x).Leg :=
  if h : a.1 = x then none else some (lift s x a h)

theorem map_filterMap (l : List s.Leg) (h : ∀ a ∈ l, a.1 ≠ x) :
    (l.filterMap (liftO s x)).map (emb s x) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    simp only [List.filterMap_cons, liftO, dif_neg ha, List.map_cons, emb_lift]
    rw [ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

/-- One step of the smoothing, when `sig` does not land at `x`. -/
theorem emb_next (d : (s.smooth x).Leg) (h : (sig s x (emb s x d)).1 ≠ x) :
    emb s x ((s.smooth x).next d) = sig s x (emb s x d) := by
  obtain ⟨n, hn, hk⟩ := smooth_next s x d
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [hn, zero_add, pow_one]
  · exact absurd (by simpa using hk 0 hpos) h

/-- Whether the first half keeps a pass. -/
noncomputable def e1 : ℕ := if 1 < rr s x then 1 else 0

/-- Whether the second half keeps a pass. -/
noncomputable def e2 : ℕ := if rr s x + 1 < per s x then 1 else 0

/-- The starts of the two halves that survive the smoothing. -/
noncomputable def mid : List s.Leg :=
  (if 1 < rr s x then [w s x 1] else []) ++
    (if rr s x + 1 < per s x then [w s x (rr s x + 1)] else [])

/-- The new starts, as legs of the code. -/
noncomputable def l0 (b : s.Starts) (j : ℕ) : List s.Leg :=
  b.take j ++ mid s x ++ b.drop (j + 1)

/-- The new base. -/
noncomputable def b0 (b : s.Starts) (j : ℕ) : (s.smooth x).Starts :=
  (l0 s x b j).filterMap (liftO s x)

theorem mid_length : (mid s x).length = e1 s x + e2 s x := by
  unfold mid e1 e2; split_ifs <;> rfl

theorem mem_mid {a : s.Leg} (h : a ∈ mid s x) :
    (a = w s x 1 ∧ 1 < rr s x) ∨ (a = w s x (rr s x + 1) ∧ rr s x + 1 < per s x) := by
  unfold mid at h
  split_ifs at h with h1 h2 <;> simp_all

variable {s x}

/-- Along the cycle of `x`, away from the two passes at `x`, the smoothing follows the code. -/
theorem emb_run (hx : s.Self x) (d : (s.smooth x).Leg) (i : ℕ) (hd : emb s x d = w s x i) :
    ∀ m, (∀ l ≤ m, 0 < i + l ∧ i + l < per s x ∧ i + l ≠ rr s x) →
      emb s x (((s.smooth x).next ^ m) d) = w s x (i + m) := by
  intro m
  induction m with
  | zero => intro _; simpa using hd
  | succ m ih =>
    intro hp
    have h0 := hp m (by omega)
    have h1 := hp (m + 1) le_rfl
    have e := ih (fun l hl => hp l (by omega))
    rw [pow_succ', Equiv.Perm.mul_apply, emb_next s x _ (by
        rw [e, sig_w hx h0.1 h0.2.1 h0.2.2]
        exact w_ne_x hx h1.1 h1.2.1 h1.2.2),
      e, sig_w hx h0.1 h0.2.1 h0.2.2]
    rfl

/-- Off the cycle of `x`, the smoothing follows the code. -/
theorem emb_run_off (hx : s.Self x) (d : (s.smooth x).Leg) (hd : s.Inc (emb s x d))
    (hc : ¬ s.next.SameCycle (s.overIn x) (emb s x d)) (m : ℕ) :
    emb s x (((s.smooth x).next ^ m) d) = (s.next ^ m) (emb s x d) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h0 := off_cycle hx hd hc m
    have h1 := off_cycle hx hd hc (m + 1)
    have e : sig s x ((s.next ^ m) (emb s x d)) = (s.next ^ (m + 1)) (emb s x d) := by
      rw [sig_ne s x _ h0.1, pow_succ', Equiv.Perm.mul_apply]
    rw [pow_succ', Equiv.Perm.mul_apply, emb_next s x _ (by rw [ih, e]; exact h1.1), ih, e]

/-- Starts other than the `j`-th are off the cycle of `x`. -/
theorem off_of_ne {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) {i : ℕ} (hi : i < b.length) (hij : i ≠ j) {a : s.Leg}
    (h : s.next.SameCycle b[i] a) : ¬ s.next.SameCycle (s.overIn x) a := fun h' =>
  hij (idx_unique s hb hi hj h (by rw [ho]; exact h'))

theorem mem_l0 (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) {a : s.Leg} (h : a ∈ l0 s x b j) : s.Inc a ∧ a.1 ≠ x := by
  have hr := rr_lt hx
  unfold l0 at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 h
      have hi' : i < b.length := by omega
      have hinc := hb.1 _ (List.getElem_mem hi')
      exact ⟨hinc, fun hx' => off_of_ne hb hj ho hi' (by omega)
        (Equiv.Perm.SameCycle.refl _ _) (at_x hx hinc hx')⟩
    · rcases mem_mid s x h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · exact ⟨w_inc s x 1, w_ne_x hx (by omega) (by omega) (by omega)⟩
      · exact ⟨w_inc s x _, w_ne_x hx (by omega) h1 (by omega)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 h
    have hi' : j + 1 + i < b.length := by omega
    have hinc := hb.1 _ (List.getElem_mem hi')
    exact ⟨hinc, fun hx' => off_of_ne hb hj ho hi' (by omega)
      (Equiv.Perm.SameCycle.refl _ _) (at_x hx hinc hx')⟩

theorem map_b0 (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) : (b0 s x b j).map (emb s x) = l0 s x b j :=
  map_filterMap s x _ fun _ h => (mem_l0 hx hb hj ho h).2

theorem b0_get (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) {k : ℕ} {a : s.Leg} (h : (l0 s x b j)[k]? = some a) :
    ∃ d, (b0 s x b j)[k]? = some d ∧ emb s x d = a := by
  have e := congrArg (·[k]?) (map_b0 hx hb hj ho)
  simp only [List.getElem?_map] at e
  rw [h, Option.map_eq_some_iff] at e
  exact e

theorem l0_lt {b : s.Starts} {j : ℕ} (hj : j < b.length) {i : ℕ} (hij : i < j) :
    (l0 s x b j)[i]? = b[i]? := by
  unfold l0
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt hij]

theorem l0_gt {b : s.Starts} {j : ℕ} (hj : j < b.length) {i : ℕ} (hij : j < i) :
    (l0 s x b j)[i + e1 s x + e2 s x - 1]? = b[i]? := by
  unfold l0
  rw [List.getElem?_append_right (by simp [mid_length]; omega), List.getElem?_drop]
  congr 1
  simp [mid_length]
  omega

theorem l0_j {b : s.Starts} {j : ℕ} (hj : j < b.length) (h : 1 < rr s x) :
    (l0 s x b j)[j]? = some (w s x 1) := by
  unfold l0
  rw [List.getElem?_append_left (by simp [mid_length, e1, h]; omega),
    List.getElem?_append_right (by simp)]
  rw [show j - (List.take j b).length = 0 by simp; omega]
  simp [mid, h]

theorem l0_j1 {b : s.Starts} {j : ℕ} (hj : j < b.length) (h : rr s x + 1 < per s x) :
    (l0 s x b j)[j + e1 s x]? = some (w s x (rr s x + 1)) := by
  unfold l0
  rw [List.getElem?_append_left (by simp [mid_length, e2, h]; omega),
    List.getElem?_append_right (by simp)]
  rw [show j + e1 s x - (List.take j b).length = e1 s x by simp; omega]
  unfold mid e1
  split_ifs <;> simp

/-- Where a pass away from `x` lies before and after the smoothing: start index and position. -/
theorem locate (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) {a : s.Leg} (ha : s.Inc a) (hax : a.1 ≠ x) :
    ∃ i q i' q', ∃ e' : (s.smooth x).Leg, s.rank b a = i * K s + q ∧ q < K s ∧
      (b0 s x b j)[i']? = some e' ∧ (s.smooth x).next.SameCycle e' (lift s x a hax) ∧
      pos (s.smooth x) e' (lift s x a hax) = q' ∧
      (i < j → i' = i ∧ q' = q) ∧ (j < i → i' = i + e1 s x + e2 s x - 1 ∧ q' = q) ∧
      (i = j → (1 ≤ q ∧ q < rr s x ∧ i' = j ∧ q' = q - 1 ∧ 1 < rr s x) ∨
        (rr s x < q ∧ q < per s x ∧ i' = j + e1 s x ∧ q' = q - rr s x - 1 ∧
          rr s x + 1 < per s x)) := by
  have hr := rr_lt hx
  have hr0 := rr_pos hx
  obtain ⟨i, hi, hia⟩ := exists_idx s hb ha
  have hrank := rank_eq s hb hi hia
  obtain ⟨hq, hqa, hqmin⟩ := pos_spec s hia
  by_cases hij : i = j
  · have hbi : b[i] = s.overIn x := by subst hij; exact ho
    have hC : s.next.SameCycle (s.overIn x) a := by rw [← hbi]; exact hia
    obtain ⟨k, hk, rfl⟩ := w_of_sameCycle s x hC
    have hpos : pos s b[i] (w s x k) = k := by rw [hbi]; exact pos_w hk
    have hk0 : k ≠ 0 := fun e => hax (by rw [e, w_zero, overIn_fst])
    have hkr : k ≠ rr s x := fun e => hax (by rw [e, w_rr hx, underIn_fst])
    rcases Nat.lt_or_gt_of_ne hkr with hlt | hgt
    · obtain ⟨d, hd, hde⟩ := b0_get hx hb hj ho (l0_j hj (by omega))
      have hrun := emb_run hx d 1 hde
      have hreach : ((s.smooth x).next ^ (k - 1)) d = lift s x (w s x k) hax := by
        apply emb_inj
        rw [hrun (k - 1) (fun l hl => ⟨by omega, by omega, by omega⟩), emb_lift]
        congr 1; omega
      refine ⟨i, k, j, k - 1, d, by rw [hrank, hpos], hpos ▸ hq, hd, ?_, ?_,
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => Or.inl ⟨by omega, hlt, rfl, rfl, by omega⟩⟩
      · exact (sameCycle_iff_pow _ _).2 ⟨_, hreach⟩
      · refine pos_eq' _ hreach fun m hm he => ?_
        have := congrArg (emb s x) he
        rw [hrun m (fun l hl => ⟨by omega, by omega, by omega⟩), emb_lift] at this
        have := w_inj s x (by omega) hk this
        omega
    · obtain ⟨d, hd, hde⟩ := b0_get hx hb hj ho (l0_j1 hj (by omega))
      have hrun := emb_run hx d (rr s x + 1) hde
      have hreach : ((s.smooth x).next ^ (k - rr s x - 1)) d = lift s x (w s x k) hax := by
        apply emb_inj
        rw [hrun _ (fun l hl => ⟨by omega, by omega, by omega⟩), emb_lift]
        congr 1; omega
      refine ⟨i, k, j + e1 s x, k - rr s x - 1, d, by rw [hrank, hpos], hpos ▸ hq, hd, ?_, ?_,
        fun h => absurd h (by omega), fun h => absurd h (by omega),
        fun _ => Or.inr ⟨hgt, hk, rfl, rfl, by omega⟩⟩
      · exact (sameCycle_iff_pow _ _).2 ⟨_, hreach⟩
      · refine pos_eq' _ hreach fun m hm he => ?_
        have := congrArg (emb s x) he
        rw [hrun m (fun l hl => ⟨by omega, by omega, by omega⟩), emb_lift] at this
        have := w_inj s x (by omega) hk this
        omega
  · have hoff0 := off_of_ne hb hj ho hi hij (Equiv.Perm.SameCycle.refl _ _)
    have hinc := hb.1 _ (List.getElem_mem hi)
    have key : ∀ {i' : ℕ}, (l0 s x b j)[i']? = some b[i] → ∃ e', (b0 s x b j)[i']? = some e' ∧
        (s.smooth x).next.SameCycle e' (lift s x a hax) ∧
        pos (s.smooth x) e' (lift s x a hax) = pos s b[i] a := by
      intro i' hl
      obtain ⟨d, hd, hde⟩ := b0_get hx hb hj ho hl
      have hrun := emb_run_off hx d (by rw [hde]; exact hinc) (by rw [hde]; exact hoff0)
      have hreach : ((s.smooth x).next ^ pos s b[i] a) d = lift s x a hax := by
        apply emb_inj; rw [hrun, hde, emb_lift, hqa]
      refine ⟨d, hd, (sameCycle_iff_pow _ _).2 ⟨_, hreach⟩, pos_eq' _ hreach fun m hm he => ?_⟩
      have := congrArg (emb s x) he
      rw [hrun, hde, emb_lift] at this
      exact hqmin m hm this
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨e', h1, h2, h3⟩ := key (by rw [l0_lt hj hlt, List.getElem?_eq_getElem hi])
      exact ⟨i, _, i, _, e', hrank, hq, h1, h2, h3, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd h (by omega), fun h => absurd h hij⟩
    · obtain ⟨e', h1, h2, h3⟩ := key (by rw [l0_gt hj hgt, List.getElem?_eq_getElem hi])
      exact ⟨i, _, _, _, e', hrank, hq, h1, h2, h3, fun h => absurd h (by omega),
        fun _ => ⟨rfl, rfl⟩, fun h => absurd h hij⟩

/-- The new starts lie on different cycles of `sig`. -/
theorem pairwise_l0 (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ}
    (hj : j < b.length) (ho : b[j] = s.overIn x) :
    (l0 s x b j).Pairwise (fun a c => ¬ (sig s x).SameCycle a c) := by
  have hbp := hb.2.1
  rw [← List.take_append_drop j b, List.drop_eq_getElem_cons hj] at hbp
  obtain ⟨hP1, hP2, hP12⟩ := List.pairwise_append.1 hbp
  obtain ⟨hPj, hP3⟩ := List.pairwise_cons.1 hP2
  rw [ho] at hPj hP12
  have sub : ∀ {a c}, a ∈ b → (sig s x).SameCycle a c → s.next.SameCycle a c :=
    fun ha h => ((sameCycle_sig_iff hx (hb.1 _ ha)).1 h).1
  have hmid : ∀ a ∈ mid s x, s.Inc a ∧ s.next.SameCycle (s.overIn x) a := by
    intro a ha
    rcases mem_mid s x ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨w_inc s x _, ⟨(1 : ℕ), by rw [zpow_natCast]; rfl⟩⟩
    · exact ⟨w_inc s x _, ⟨((rr s x + 1 : ℕ) : ℤ), by rw [zpow_natCast]; rfl⟩⟩
  have hr := rr_lt hx
  have hpm : (mid s x).Pairwise (fun a c => ¬ (sig s x).SameCycle a c) := by
    by_cases h1 : 1 < rr s x <;> by_cases h2 : rr s x + 1 < per s x <;>
      simp only [mid, h1, h2, if_true, if_false]
    · rw [List.singleton_append, List.pairwise_pair]
      intro h
      exact not_sameCycle_uv hx (((half_w hx (by omega)).1.2 ⟨le_rfl, h1.le⟩).trans
        (h.trans ((half_w hx h2).2.2 (by omega)).symm))
    · simp
    · simp
    · simp
  unfold l0
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hP1.imp_of_mem fun ha _ h h' => h (sub (List.mem_of_mem_take ha) h'), hpm,
    fun a ha c hc h => ?_⟩, hP3.imp_of_mem fun ha _ h h' => h (sub (List.mem_of_mem_drop ha) h'),
    fun a ha c hc h => ?_⟩
  · exact hP12 a ha _ List.mem_cons_self
      ((sub (List.mem_of_mem_take ha) h).trans (hmid c hc).2.symm)
  · rcases List.mem_append.1 ha with ha | ha
    · exact hP12 a ha c (List.mem_cons_of_mem _ hc) (sub (List.mem_of_mem_take ha) h)
    · have hma := hmid a ha
      exact hPj c hc (hma.2.trans (((sameCycle_sig_iff hx hma.1).1 h).1))

theorem lift_emb (d : (s.smooth x).Leg) : lift s x (emb s x d) (emb_ne s x d) = d :=
  emb_inj s x rfl

/-- The new base is valid. -/
theorem valid_b0 (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) : (s.smooth x).Valid (b0 s x b j) := by
  have hmap := map_b0 hx hb hj ho
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · have : emb s x d ∈ l0 s x b j := hmap ▸ List.mem_map_of_mem hd
    exact (mem_l0 hx hb hj ho this).1
  · have hP := pairwise_l0 hx hb hj ho
    rw [← hmap, List.pairwise_map] at hP
    exact hP.imp fun h h' => h ((sameCycle_smooth s x _ _).1 h')
  · obtain ⟨_, _, _, _, e', _, _, h1, h2, _⟩ :=
      locate hx hb hj ho (a := emb s x d) hd (emb_ne s x d)
    rw [lift_emb] at h2
    exact ⟨e', List.mem_of_getElem? h1, h2⟩

/-- Comparison of lexicographic ranks through the relabelling of starts and positions. -/
theorem lex_arith {i q i' q' k t k' t' j r p E1 E2 : ℕ}
    (hE1 : (1 < r ∧ E1 = 1) ∨ (¬ 1 < r ∧ E1 = 0))
    (hE2 : (r + 1 < p ∧ E2 = 1) ∨ (¬ r + 1 < p ∧ E2 = 0))
    (c1 : i < j → i' = i ∧ q' = q) (c2 : j < i → i' = i + E1 + E2 - 1 ∧ q' = q)
    (c3 : i = j → (1 ≤ q ∧ q < r ∧ i' = j ∧ q' = q - 1 ∧ 1 < r) ∨
      (r < q ∧ q < p ∧ i' = j + E1 ∧ q' = q - r - 1 ∧ r + 1 < p))
    (d1 : k < j → k' = k ∧ t' = t) (d2 : j < k → k' = k + E1 + E2 - 1 ∧ t' = t)
    (d3 : k = j → (1 ≤ t ∧ t < r ∧ k' = j ∧ t' = t - 1 ∧ 1 < r) ∨
      (r < t ∧ t < p ∧ k' = j + E1 ∧ t' = t - r - 1 ∧ r + 1 < p)) :
    (i' < k' ∨ i' = k' ∧ q' < t') ↔ (i < k ∨ i = k ∧ q < t) := by
  have A : (i < j ∧ i' = i ∧ q' = q) ∨ (j < i ∧ i' = i + E1 + E2 - 1 ∧ q' = q) ∨
      (i = j ∧ ((1 ≤ q ∧ q < r ∧ i' = j ∧ q' = q - 1 ∧ 1 < r) ∨
      (r < q ∧ q < p ∧ i' = j + E1 ∧ q' = q - r - 1 ∧ r + 1 < p))) := by
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl ⟨h, c1 h⟩
    · exact Or.inr (Or.inr ⟨h, c3 h⟩)
    · exact Or.inr (Or.inl ⟨h, c2 h⟩)
  have B : (k < j ∧ k' = k ∧ t' = t) ∨ (j < k ∧ k' = k + E1 + E2 - 1 ∧ t' = t) ∨
      (k = j ∧ ((1 ≤ t ∧ t < r ∧ k' = j ∧ t' = t - 1 ∧ 1 < r) ∨
      (r < t ∧ t < p ∧ k' = j + E1 ∧ t' = t - r - 1 ∧ r + 1 < p))) := by
    rcases lt_trichotomy k j with h | h | h
    · exact Or.inl ⟨h, d1 h⟩
    · exact Or.inr (Or.inr ⟨h, d3 h⟩)
    · exact Or.inr (Or.inl ⟨h, d2 h⟩)
  constructor <;> intro h <;> omega

theorem e1_cases : (1 < rr s x ∧ e1 s x = 1) ∨ (¬ 1 < rr s x ∧ e1 s x = 0) := by
  unfold e1; split_ifs with h <;> simp [h]

theorem e2_cases : (rr s x + 1 < per s x ∧ e2 s x = 1) ∨
    (¬ rr s x + 1 < per s x ∧ e2 s x = 0) := by
  unfold e2; split_ifs with h <;> simp [h]

/-- The smoothing keeps the order of passes away from `x`. -/
theorem rank_lt (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
    (ho : b[j] = s.overIn x) {a a' : s.Leg} (ha : s.Inc a) (ha' : s.Inc a') (hax : a.1 ≠ x)
    (hax' : a'.1 ≠ x) :
    (s.smooth x).rank (b0 s x b j) (lift s x a hax) <
      (s.smooth x).rank (b0 s x b j) (lift s x a' hax') ↔ s.rank b a < s.rank b a' := by
  have hv := valid_b0 hx hb hj ho
  obtain ⟨i, q, i', q', e', r1, hq, g1, g2, g3, c1, c2, c3⟩ := locate hx hb hj ho ha hax
  obtain ⟨k, t, k', t', f', r2, ht, g1', g2', g3', d1, d2, d3⟩ := locate hx hb hj ho ha' hax'
  obtain ⟨hi', hbi⟩ := List.getElem?_eq_some_iff.1 g1
  obtain ⟨hk', hbk⟩ := List.getElem?_eq_some_iff.1 g1'
  rw [← hbi] at g2 g3
  rw [← hbk] at g2' g3'
  have R1 := rank_eq (s.smooth x) hv hi' g2
  have R2 := rank_eq (s.smooth x) hv hk' g2'
  have P1 := (pos_spec (s.smooth x) g2).1
  have P2 := (pos_spec (s.smooth x) g2').1
  rw [g3] at R1 P1
  rw [g3'] at R2 P2
  rw [R1, R2, r1, r2, lex_lt P1 P2, lex_lt hq ht]
  exact lex_arith (e1_cases (s := s) (x := x)) (e2_cases (s := s) (x := x)) c1 c2 c3 d1 d2 d3

/-- The new base is descending. -/
theorem desc_b0 (hx : s.Self x) {b : s.Starts} (hb : s.Valid b) (hd : s.Desc b) {j : ℕ}
    (hj : j < b.length) (ho : b[j] = s.overIn x) : (s.smooth x).Desc (b0 s x b j) := by
  intro c hbad
  unfold Bad at hbad
  have hc : c.1 ≠ x := by simpa using c.2
  have h1 : (s.underIn c.1).1 ≠ x := by rw [underIn_fst]; exact hc
  have h2 : (s.overIn c.1).1 ≠ x := by rw [overIn_fst]; exact hc
  rw [show (s.smooth x).underIn c = lift s x _ h1 from emb_inj s x (by rw [emb_underIn, emb_lift]),
    show (s.smooth x).overIn c = lift s x _ h2 from emb_inj s x (by rw [emb_overIn, emb_lift]),
    rank_lt hx hb hj ho (underIn_inc s _) (overIn_inc s _)] at hbad
  exact hd c.1 hbad

end P5C

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace P5A
open OCode

variable (s : OCode)

/-- From a descending base with the over pass of a self-crossing `x` as a start, the oriented
smoothing at `x` has a descending base: the two halves of the split strand, in traversal order. -/
theorem smooth_desc_base (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ)
    (hj : j < b.length) (x : s.M.C) (hx : s.Self x) (ho : b[j] = s.overIn x) :
    ∃ b₀, (s.smooth x).Valid b₀ ∧ (s.smooth x).Desc b₀ :=
  ⟨P5C.b0 s x b j, P5C.valid_b0 hx hb hj ho, P5C.desc_b0 hx hb hd hj ho⟩

/-- Smoothing a self-crossing splits its component in two. -/
theorem ncomp_smooth (x : s.M.C) (hx : s.Self x) : (s.smooth x).ncomp = s.ncomp + 1 :=
  P5C.ncomp_smooth_of hx

/-- Self-writhe after smoothing a self-crossing whose over pass starts a descending base: the
two halves cross with intersection number zero, and the first lies over the second. -/
theorem sw_smooth (hP : s.M.Planar) (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ)
    (hj : j < b.length) (x : s.M.C) (hx : s.Self x) (ho : b[j] = s.overIn x) :
    (s.smooth x).sw = s.sw - (s.sign x : ℤ) :=
  P5C.sw_smooth_of hx hP fun c hc h1 h2 => P5C.no_D2 hx hb hd hj ho c hc h1 h2

end P5A

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace P5A
open OCode

variable (s : OCode)

/-- Turning at `c` commutes with the shift by two. -/
theorem turn_shift2 (c : s.M.C) (d : s.Leg) :
    s.shift2 (s.M.turn c 1 d) = s.M.turn c 1 (s.shift2 d) := by
  obtain ⟨c', i⟩ := d
  simp only [shift2, Equiv.prodCongrRight_apply, Equiv.coe_addRight, turn_eq]
  ext <;> simp [add_right_comm]

/-- The successor of the switched code is conjugate to the old one by the turn. -/
theorem next_switch (c : s.M.C) (d : s.Leg) :
    (s.switch c).next (s.M.turn c 1 d) = s.M.turn c 1 (s.next d) := by
  change (s.M.switch c).α ((s.switch c).shift2 (s.M.turn c 1 d)) = s.M.turn c 1 (s.M.α _)
  rw [show (s.switch c).shift2 (s.M.turn c 1 d) = s.M.turn c 1 (s.shift2 d) from
    turn_shift2 s c d, switch_α_turn]

/-- Powers of the successor commute with the turn. -/
theorem next_pow_switch (c : s.M.C) (k : ℕ) (d : s.Leg) :
    ((s.switch c).next ^ k) (s.M.turn c 1 d) = s.M.turn c 1 ((s.next ^ k) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    erw [pow_succ', Equiv.Perm.mul_apply, ih, next_switch, pow_succ', Equiv.Perm.mul_apply]

/-- The turn is injective. -/
theorem turn_inj (c : s.M.C) {d e : s.Leg} (h : s.M.turn c 1 d = s.M.turn c 1 e) : d = e := by
  have := congrArg (s.M.turn c (-1)) h
  rwa [turn_neg_turn, turn_neg_turn] at this

/-- Integer powers of the successor commute with the turn. -/
theorem next_zpow_switch (c : s.M.C) (k : ℤ) (d : s.Leg) :
    ((s.switch c).next ^ k) (s.M.turn c 1 d) = s.M.turn c 1 ((s.next ^ k) d) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · erw [zpow_natCast, next_pow_switch, zpow_natCast]
  · erw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq,
      next_pow_switch]
    simp
    rfl

/-- Strand cycles are carried along a crossing change. -/
theorem sameCycle_switch (c : s.M.C) (d e : s.Leg) :
    (s.switch c).next.SameCycle (s.M.turn c 1 d) (s.M.turn c 1 e) ↔ s.next.SameCycle d e := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, turn_inj s c (by rw [← next_zpow_switch]; exact hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [next_zpow_switch, hk]⟩

/-- Incoming legs are carried along a crossing change. -/
theorem inc_switch (c : s.M.C) (d : s.Leg) : (s.switch c).Inc (s.M.turn c 1 d) ↔ s.Inc d := by
  change s.o.out (s.M.turn c (-1) (s.M.turn c 1 d)) = false ↔ _
  rw [turn_neg_turn]; rfl

/-- Away from `c` the under pass is unchanged. -/
theorem underIn_switch_ne (c c' : s.M.C) (h : c' ≠ c) :
    (s.switch c).underIn c' = s.M.turn c 1 (s.underIn c') := by
  unfold underIn
  change (if s.o.out (s.M.turn c (-1) (c', 0)) then _ else _) = _
  simp only [turn_eq, h, if_false, add_zero]
  split_ifs <;> rfl

/-- Away from `c` the over pass is unchanged. -/
theorem overIn_switch_ne (c c' : s.M.C) (h : c' ≠ c) :
    (s.switch c).overIn c' = s.M.turn c 1 (s.overIn c') := by
  unfold overIn
  change (if s.o.out (s.M.turn c (-1) (c', 1)) then _ else _) = _
  simp only [turn_eq, h, if_false, add_zero]
  split_ifs <;> rfl

/-- At `c` the new under pass is the turned old over pass. -/
theorem underIn_switch (c : s.M.C) :
    (s.switch c).underIn c = s.M.turn c 1 (s.overIn c) := by
  unfold underIn overIn
  change (if s.o.out (s.M.turn c (-1) (c, 0)) then _ else _) = _
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  simp only [turn_eq, if_true]
  rw [show (0 : ZMod 4) + -1 = 3 by decide, h3]
  cases s.o.out (c, 1) <;> simp <;> rfl

/-- At `c` the new over pass is the turned old under pass. -/
theorem overIn_switch (c : s.M.C) :
    (s.switch c).overIn c = s.M.turn c 1 (s.underIn c) := by
  unfold underIn overIn
  change (if s.o.out (s.M.turn c (-1) (c, 1)) then _ else _) = _
  simp only [turn_eq, if_true]
  rw [show (1 : ZMod 4) + -1 = 0 by decide]
  cases s.o.out (c, 0) <;> simp <;> rfl

/-- Same cycle through natural powers. -/
theorem sameCycle_iff_pow {s : OCode} (x y : s.Leg) :
    s.next.SameCycle x y ↔ ∃ k : ℕ, (s.next ^ k) x = y :=
  ⟨fun h => let ⟨k, _, hk⟩ := h.exists_pow_eq'; ⟨k, hk⟩,
    fun ⟨k, hk⟩ => ⟨k, by rw [zpow_natCast]; exact hk⟩⟩

/-- Ranks are carried along a leg map commuting with the successor. -/
theorem rank_map {s t : OCode} (φ : s.Leg → t.Leg) (hinj : Function.Injective φ)
    (hn : ∀ d, t.next (φ d) = φ (s.next d)) (hc : t.card = s.card) (b : s.Starts)
    (d : s.Leg) : t.rank (b.map φ) (φ d) = s.rank b d := by
  have hp : ∀ k : ℕ, ∀ e, (t.next ^ k) (φ e) = φ ((s.next ^ k) e) := by
    intro k; induction k with
    | zero => intro e; rfl
    | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, ih, hn, ← Equiv.Perm.mul_apply,
        ← pow_succ']
  have hs : ∀ e, t.next.SameCycle (φ e) (φ d) ↔ s.next.SameCycle e d := by
    intro e
    rw [sameCycle_iff_pow, sameCycle_iff_pow]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hinj (by rw [← hp]; exact hk)⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hp, hk]⟩⟩
  unfold rank
  simp only
  rw [List.findIdx_map, hc]
  have hi : ((fun e => decide (t.next.SameCycle e (φ d))) ∘ φ) =
      fun e => decide (s.next.SameCycle e d) := by
    funext e
    simp only [Function.comp_apply]
    exact decide_eq_decide.2 (hs e)
  rw [hi, List.getD_map]
  congr 2
  funext k
  exact decide_eq_decide.2 ⟨fun h => hinj (by rw [← hp]; exact h), fun h => by rw [hp, h]⟩

/-- A leg, seen in the switched code. -/
def tl (c : s.M.C) (d : s.Leg) : (s.switch c).Leg := s.M.turn c 1 d

/-- A crossing, seen in the switched code. -/
def tc (c : s.M.C) (c' : s.M.C) : (s.switch c).M.C := c'

/-- The turn into the switched code is injective. -/
theorem tl_inj (c : s.M.C) : Function.Injective (tl s c) := fun _ _ h => turn_inj s c h

/-- Ranks are carried along a crossing change. -/
theorem rank_switch (b : s.Starts) (c : s.M.C) (d : s.Leg) :
    (s.switch c).rank (s.bswitch b c) (tl s c d) = s.rank b d :=
  rank_map (tl s c) (tl_inj s c) (next_switch s c) rfl b d

/-- Away from `c`, badness is unchanged by switching `c`. -/
theorem bad_switch_ne (b : s.Starts) (c c' : s.M.C) (h : c' ≠ c) :
    (s.switch c).Bad (s.bswitch b c) (tc s c c') ↔ s.Bad b c' := by
  unfold Bad
  rw [show (s.switch c).underIn (tc s c c') = tl s c (s.underIn c') from
      underIn_switch_ne s c c' h,
    show (s.switch c).overIn (tc s c c') = tl s c (s.overIn c') from
      overIn_switch_ne s c c' h, rank_switch, rank_switch]

/-- A bad crossing is no longer bad after it is switched. -/
theorem not_bad_switch (b : s.Starts) (c : s.M.C) (h : s.Bad b c) :
    ¬ (s.switch c).Bad (s.bswitch b c) (tc s c c) := by
  unfold Bad at *
  rw [show (s.switch c).underIn (tc s c c) = tl s c (s.overIn c) from underIn_switch s c,
    show (s.switch c).overIn (tc s c c) = tl s c (s.underIn c) from overIn_switch s c,
    rank_switch, rank_switch]
  omega

/-- Switching a bad crossing lowers the number of bad crossings by one. -/
theorem nbad_switch (b : s.Starts) (c : s.M.C) (h : s.Bad b c) :
    (Finset.univ.filter ((s.switch c).Bad (s.bswitch b c))).card + 1 =
      (Finset.univ.filter (s.Bad b)).card := by
  have e0 : (Finset.univ.filter ((s.switch c).Bad (s.bswitch b c))).card =
      (Finset.univ.filter fun c' : s.M.C => (s.switch c).Bad (s.bswitch b c) (tc s c c')).card :=
    rfl
  have hn : c ∉ Finset.univ.filter fun c' : s.M.C =>
      (s.switch c).Bad (s.bswitch b c) (tc s c c') := by
    simpa using not_bad_switch s b c h
  have e : Finset.univ.filter (s.Bad b) =
      insert c (Finset.univ.filter fun c' : s.M.C =>
        (s.switch c).Bad (s.bswitch b c) (tc s c c')) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hc : c' = c
    · subst hc; simp [h]
    · rw [bad_switch_ne s b c c' hc]; simp [hc]
  rw [e0, e, Finset.card_insert_of_notMem hn]

/-- Switching the only bad crossing gives a descending base. -/
theorem desc_switch (b : s.Starts) (c : s.M.C) (hb : s.Bad b c)
    (h : ∀ c', s.Bad b c' → c' = c) : (s.switch c).Desc (s.bswitch b c) := by
  intro c' hc'
  by_cases hc : (c' : s.M.C) = c
  · have e : c' = tc s c c := hc
    rw [e] at hc'
    exact not_bad_switch s b c hb hc'
  · exact hc (h c' ((bad_switch_ne s b c c' hc).1 hc'))

/-- Self-crossings are unchanged by a crossing change. -/
theorem self_switch (c c' : s.M.C) : (s.switch c).Self (tc s c c') ↔ s.Self c' := by
  unfold Self
  by_cases h : c' = c
  · rw [h, show (s.switch c).underIn (tc s c c) = tl s c (s.overIn c) from underIn_switch s c,
      show (s.switch c).overIn (tc s c c) = tl s c (s.underIn c) from overIn_switch s c]
    exact (sameCycle_switch s c _ _).trans ⟨fun h => h.symm, fun h => h.symm⟩
  · rw [show (s.switch c).underIn (tc s c c') = tl s c (s.underIn c') from
      underIn_switch_ne s c c' h,
      show (s.switch c).overIn (tc s c c') = tl s c (s.overIn c') from
      overIn_switch_ne s c c' h]
    exact sameCycle_switch s c _ _

/-- Signs away from `c` are unchanged by switching `c`. -/
theorem sign_switch_ne (c c' : s.M.C) (h : c' ≠ c) : (s.switch c).sign c' = s.sign c' := by
  unfold OCode.sign LinkCode.sign
  change (if s.o.out (s.M.turn c (-1) (c', if s.o.out (s.M.turn c (-1) (c', 0)) then 3 else 1))
    then _ else _) = _
  simp only [turn_eq, h, if_false, add_zero]

/-- Switching `c` negates its sign. -/
theorem sign_switch (c : s.M.C) : (s.switch c).sign c = - s.sign c := by
  unfold OCode.sign LinkCode.sign
  change (if s.o.out (s.M.turn c (-1) (c, if s.o.out (s.M.turn c (-1) (c, 0)) then 3 else 1))
    then _ else _) = _
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  simp only [turn_eq, if_true]
  rw [show (0 : ZMod 4) + -1 = 3 by decide, h3]
  cases h0 : s.o.out (c, 0) <;> cases h1 : s.o.out (c, 1) <;>
    simp [show (3 : ZMod 4) + -1 = 2 by decide, show (1 : ZMod 4) + -1 = 0 by decide, h0, h1, h2,
      h3]

/-- Switching a self-crossing changes the self-writhe by twice its sign. -/
theorem sw_switch (c : s.M.C) (hc : s.Self c) :
    (s.switch c).sw = s.sw - 2 * (s.sign c : ℤ) := by
  have e0 : (s.switch c).sw = ∑ c' ∈ Finset.univ.filter fun c' : s.M.C =>
      (s.switch c).Self (tc s c c'), ((s.switch c).sign (tc s c c') : ℤ) := rfl
  have e1 : (Finset.univ.filter fun c' : s.M.C => (s.switch c).Self (tc s c c')) =
      Finset.univ.filter s.Self := Finset.filter_congr fun c' _ => self_switch s c c'
  have hm : c ∈ Finset.univ.filter s.Self := by simpa using hc
  rw [e0, e1, sw, ← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm,
    show (s.switch c).sign (tc s c c) = - s.sign c from sign_switch s c,
    Finset.sum_congr rfl fun c' hc' => by
      rw [show (s.switch c).sign (tc s c c') = s.sign c' from
        sign_switch_ne s c c' (Finset.ne_of_mem_erase hc')]]
  push_cast
  ring

/-- The number of strand cycles is carried along a leg equivalence. -/
theorem ncycles_map {s t : OCode} (φ : s.Leg ≃ t.Leg)
    (hn : ∀ d, t.next (φ d) = φ (s.next d)) (hi : ∀ d, t.Inc (φ d) ↔ s.Inc d) :
    t.ncycles = s.ncycles := by
  have hp : ∀ k : ℕ, ∀ e, (t.next ^ k) (φ e) = φ ((s.next ^ k) e) := by
    intro k; induction k with
    | zero => intro e; rfl
    | succ k ih => intro e; rw [pow_succ', Equiv.Perm.mul_apply, ih, hn, ← Equiv.Perm.mul_apply,
        ← pow_succ']
  have hs : ∀ d e, t.next.SameCycle (φ d) (φ e) ↔ s.next.SameCycle d e := by
    intro d e
    rw [sameCycle_iff_pow, sameCycle_iff_pow]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, φ.injective (by rw [← hp]; exact hk)⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hp, hk]⟩⟩
  have h1 : Finset.univ.filter t.Inc = (Finset.univ.filter s.Inc).map φ.toEmbedding := by
    ext d
    obtain ⟨d, rfl⟩ := φ.surjective d
    simp [hi]
  have h2 : ∀ d, (Finset.univ.filter fun e => t.next.SameCycle (φ d) e) =
      (Finset.univ.filter fun e => s.next.SameCycle d e).map φ.toEmbedding := by
    intro d
    ext e
    obtain ⟨e, rfl⟩ := φ.surjective e
    simp [hs]
  unfold ncycles
  rw [h1, Finset.map_eq_image, Finset.image_image]
  have h3 : ((fun d => Finset.univ.filter fun e => t.next.SameCycle d e) ∘ φ.toEmbedding) =
      (fun u => u.map φ.toEmbedding) ∘ fun d => Finset.univ.filter fun e => s.next.SameCycle d e
      := by
    funext d; exact h2 d
  rw [h3, ← Finset.image_image, Finset.card_image_of_injective _ (Finset.map_injective _)]

/-- The turn at a crossing, as an equivalence onto the legs of the switched code. -/
def tlE (c : s.M.C) : s.Leg ≃ (s.switch c).Leg := s.M.turnEquiv c 1

/-- A crossing change keeps the number of components. -/
theorem ncomp_switch (c : s.M.C) : (s.switch c).ncomp = s.ncomp := by
  unfold ncomp
  rw [ncycles_map (tlE s c) (next_switch s c) (inc_switch s c)]
  rfl

/-- The stacked value after switching a self-crossing. -/
theorem stacked_switch (c : s.M.C) (hc : s.Self c) :
    P.stacked (s.switch c) = ((P.a ^ (s.sw - 2 * (s.sign c : ℤ)) : Rˣ) : R) *
      P.δ ^ (s.ncomp - 1) := by
  rw [stacked, sw_switch s c hc, ncomp_switch]

/-- A carried base has the same length. -/
theorem length_bswitch (b : s.Starts) (c : s.M.C) : (s.bswitch b c).length = b.length :=
  List.length_map _

/-- Moving a start commutes with carrying the base along a crossing change. -/
theorem bswitch_move (b : s.Starts) (c : s.M.C) (j : ℕ) (h : j < b.length) :
    s.bswitch (b.set j (s.next b[j])) c =
      (s.bswitch b c).set j
        ((s.switch c).next ((s.bswitch b c)[j]'(by rw [length_bswitch]; exact h))) := by
  have e1 := List.map_set (f := tl s c) (l := b) (i := j) (a := s.next b[j])
  have e2 : tl s c (s.next b[j]) =
      (s.switch c).next ((b.map (tl s c))[j]'(by simpa using h)) := by
    rw [List.getElem_map]; exact (next_switch s c b[j]).symm
  rw [e2] at e1
  exact e1

/-- The successor of an incoming leg is incoming. -/
theorem inc_next (d : s.Leg) (h : s.Inc d) : s.Inc (s.next d) := by
  change s.o.out (s.M.α (d.1, d.2 + 2)) = false
  rw [s.o.edge, s.o.opp]
  simpa [Inc] using h

/-- Moving a start one pass forward keeps the base valid. -/
theorem valid_move (b : s.Starts) (hb : s.Valid b) (j : ℕ) (h : j < b.length) :
    s.Valid (b.set j (s.next b[j])) := by
  have hsc : ∀ i (hi : i < (b.set j (s.next b[j])).length),
      s.next.SameCycle (b.set j (s.next b[j]))[i] (b[i]'(by simpa using hi)) := by
    intro i hi
    rw [List.getElem_set]
    split_ifs with hij
    · subst hij; exact (Equiv.Perm.SameCycle.refl _ _).apply_left
    · exact Equiv.Perm.SameCycle.refl _ _
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun d hd => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [List.getElem_set]
    split_ifs with hij
    · exact inc_next s _ (h1 _ (List.getElem_mem _))
    · exact h1 _ (List.getElem_mem _)
  · rw [List.pairwise_iff_getElem] at h2 ⊢
    intro i k hi hk hik hs
    exact h2 i k (by simpa using hi) (by simpa using hk) hik
      (((hsc i hi).symm.trans hs).trans (hsc k hk))
  · obtain ⟨e, he, hed⟩ := h3 d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, List.getElem_mem (l := b.set j (s.next b[j])) (by simpa using hi),
      (hsc i (by simpa using hi)).trans hed⟩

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

/-- Positions from the successor of the start drop by one. -/
theorem pos_next {d u : s.Leg} (h : s.next.SameCycle d u) (hu : u ≠ d) :
    pos s (s.next d) u + 1 = pos s d u := by
  obtain ⟨hK, hp, hmin⟩ := pos_spec s h
  obtain ⟨q, hq⟩ : ∃ q, pos s d u = q + 1 := by
    rcases Nat.eq_zero_or_pos (pos s d u) with h0 | h0
    · exact absurd (by rw [← hp, h0]; rfl) hu
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [hq] at hK hp hmin ⊢
  have e : ∀ m, (s.next ^ m) (s.next d) = (s.next ^ (m + 1)) d := fun m => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  rw [pos_eq s (k := q) (by rw [e]; exact hp) (by omega)
    (fun m hm => by rw [e]; exact hmin _ (by omega))]

/-- From the successor of the start, the old start comes last. -/
theorem pos_last {d u : s.Leg} (h : s.next.SameCycle d u) (hu : u ≠ d) :
    pos s (s.next d) u < pos s (s.next d) d := by
  have hn := pos_next s h hu
  obtain ⟨_, hp, hmin⟩ := pos_spec s h
  obtain ⟨_, hm, -⟩ := pos_spec s (sameCycle_next s d).symm
  set m := pos s (s.next d) d
  have hm' : (s.next ^ (m + 1)) d = d := by rw [pow_succ, Equiv.Perm.mul_apply]; exact hm
  by_contra hlt
  set p := pos s d u
  have hsplit : (s.next ^ p) d = (s.next ^ (p - (m + 1))) d := by
    rw [show p = (p - (m + 1)) + (m + 1) by omega, pow_add, Equiv.Perm.mul_apply, hm',
      Nat.add_sub_cancel]
  exact hmin (p - (m + 1)) (by omega) (hsplit ▸ hp)

variable {s} in
/-- Rank data of one pass before and after the move of start `j`. -/
theorem move_rank {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length) {u : s.Leg}
    (hu : s.Inc u) : ∃ i p p', s.rank b u = i * K s + p ∧
      s.rank (b.set j (s.next b[j])) u = i * K s + p' ∧ p < K s ∧ p' < K s ∧
      (i ≠ j → p' = p) ∧ (i = j → u ≠ b[j] → p' + 1 = p) ∧
      (i = j → s.next.SameCycle b[j] u) ∧
      (i = j → u = b[j] → p = 0) := by
  have hb' := valid_move s b hb j hj
  obtain ⟨i, hi, hiu⟩ := exists_idx s hb hu
  have hi' : i < (b.set j (s.next b[j])).length := by simpa using hi
  by_cases hij : i = j
  · subst hij
    have h1 : s.next.SameCycle (b.set i (s.next b[i]))[i] u := by
      rw [List.getElem_set_self]; exact (sameCycle_next s _).symm.trans hiu
    refine ⟨i, _, _, rank_eq s hb hi hiu, rank_eq s hb' hi' h1, (pos_spec s hiu).1,
      (pos_spec s h1).1, fun h => absurd rfl h, fun _ hne => ?_, fun _ => hiu, fun _ he => ?_⟩
    · simp only [List.getElem_set_self]; exact pos_next s hiu hne
    · subst he; exact pos_eq s rfl (Nat.succ_pos _) fun m hm => absurd hm (Nat.not_lt_zero _)
  · have he : (b.set j (s.next b[j]))[i] = b[i] := List.getElem_set_ne (Ne.symm hij) _
    have h1 : s.next.SameCycle (b.set j (s.next b[j]))[i] u := he ▸ hiu
    refine ⟨i, _, _, rank_eq s hb hi hiu, rank_eq s hb' hi' h1, (pos_spec s hiu).1,
      (pos_spec s h1).1, fun _ => by rw [he], fun h => absurd h hij, fun h => absurd h hij,
      fun h => absurd h hij⟩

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

section move
variable {s} {b : s.Starts} (hb : s.Valid b) {j : ℕ} (hj : j < b.length)
include hb

/-- Moving a start keeps the order of passes other than the moved one. -/
theorem move_lt_same {u v : s.Leg} (hu : s.Inc u) (hv : s.Inc v) (hud : u ≠ b[j])
    (hvd : v ≠ b[j]) : s.rank (b.set j (s.next b[j])) u < s.rank (b.set j (s.next b[j])) v ↔
      s.rank b u < s.rank b v := by
  obtain ⟨i, p, p', h1, h2, h3, h4, h5, h6, -, -⟩ := move_rank hb hj hu
  obtain ⟨k, q, q', g1, g2, g3, g4, g5, g6, -, -⟩ := move_rank hb hj hv
  rw [h1, h2, g1, g2, lex_lt h4 g4, lex_lt h3 g3]
  by_cases hi : i = j <;> by_cases hk : k = j
  · have := h6 hi hud; have := g6 hk hvd; omega
  · have := h6 hi hud; have := g5 hk; omega
  · have := h5 hi; have := g6 hk hvd; omega
  · have := h5 hi; have := g5 hk; omega

/-- The moved pass keeps its order with passes on other cycles. -/
theorem move_lt_other {v : s.Leg} (hv : s.Inc v) (hvd : ¬ s.next.SameCycle b[j] v) :
    (s.rank (b.set j (s.next b[j])) b[j] < s.rank (b.set j (s.next b[j])) v ↔
      s.rank b b[j] < s.rank b v) ∧
    (s.rank (b.set j (s.next b[j])) v < s.rank (b.set j (s.next b[j])) b[j] ↔
      s.rank b v < s.rank b b[j]) := by
  have hd : s.Inc b[j] := hb.1 _ (List.getElem_mem _)
  obtain ⟨i, p, p', h1, h2, h3, h4, h5, -, -, -⟩ := move_rank hb hj hd
  obtain ⟨k, q, q', g1, g2, g3, g4, g5, -, g7, -⟩ := move_rank hb hj hv
  have hk : k ≠ j := fun h => hvd (g7 h)
  have := g5 hk
  rw [h1, h2, g1, g2, lex_lt h4 g4, lex_lt h3 g3, lex_lt g4 h4, lex_lt g3 h3]
  by_cases hi : i = j
  · constructor <;> omega
  · have := h5 hi; constructor <;> omega

/-- On its own cycle the moved pass goes from first to last. -/
theorem move_lt_cycle {v : s.Leg} (hvd : v ≠ b[j])
    (hc : s.next.SameCycle b[j] v) : s.rank b b[j] < s.rank b v ∧
      s.rank (b.set j (s.next b[j])) v < s.rank (b.set j (s.next b[j])) b[j] := by
  have hb' := valid_move s b hb j hj
  have hj' : j < (b.set j (s.next b[j])).length := by simpa using hj
  have e : (b.set j (s.next b[j]))[j] = s.next b[j] := List.getElem_set_self _
  have hc' : s.next.SameCycle (b.set j (s.next b[j]))[j] v := by
    rw [e]; exact (sameCycle_next s _).symm.trans hc
  have hd' : s.next.SameCycle (b.set j (s.next b[j]))[j] b[j] := by
    rw [e]; exact (sameCycle_next s _).symm
  rw [rank_eq s hb hj hc, rank_eq s hb hj (Equiv.Perm.SameCycle.refl _ _), rank_eq s hb' hj' hc',
    rank_eq s hb' hj' hd', e, show pos s b[j] b[j] = 0 from pos_eq s (k := 0) rfl
      (Nat.succ_pos _) (fun m hm => absurd hm (Nat.not_lt_zero _))]
  have h1 := pos_next s hc hvd
  have h2 := pos_last s hc hvd
  constructor <;> omega

/-- After moving a start of a descending base, either the base stays descending, or the moved
pass is the over pass of a self-crossing, which is then the only bad crossing. -/
theorem desc_move (hd : s.Desc b) : s.Desc (b.set j (s.next b[j])) ∨
    (s.Self b[j].1 ∧ b[j] = s.overIn b[j].1 ∧
      ∀ c, s.Bad (b.set j (s.next b[j])) c ↔ c = b[j].1) := by
  have hinc : s.Inc b[j] := hb.1 _ (List.getElem_mem _)
  set x := b[j].1 with hx
  have hne : ∀ c, c ≠ x → ¬ s.Bad (b.set j (s.next b[j])) c := by
    intro c hc hbad
    have h1 : s.underIn c ≠ b[j] := fun h => hc (by rw [hx, ← h, underIn_fst])
    have h2 : s.overIn c ≠ b[j] := fun h => hc (by rw [hx, ← h, overIn_fst])
    exact hd c ((move_lt_same hb hj (underIn_inc s c) (overIn_inc s c) h1 h2).1 hbad)
  have hux := hd x
  unfold Bad at hux
  rcases inc_cases s _ hinc with h | h <;> rw [← hx] at h
  ·
    have hov : s.overIn x ≠ b[j] := fun e => underIn_ne_overIn s x (h.symm.trans e.symm)
    have hnc : ¬ s.next.SameCycle b[j] (s.overIn x) := fun hc =>
      hux (by rw [← h]; exact (move_lt_cycle hb hj hov hc).1)
    left
    intro c hbad
    by_cases hc : c = x
    · subst hc
      unfold Bad at hbad
      rw [← h] at hbad hux
      exact hux ((move_lt_other hb hj (overIn_inc s _) hnc).1.1 hbad)
    · exact hne c hc hbad
  · have hun : s.underIn x ≠ b[j] := fun e => underIn_ne_overIn s x (e.trans h)
    by_cases hc : s.next.SameCycle b[j] (s.underIn x)
    · right
      refine ⟨?_, h, fun c => ⟨fun hbad => by_contra fun hcx => hne c hcx hbad, ?_⟩⟩
      · unfold Self; rw [← h]; exact hc.symm
      · rintro rfl
        unfold Bad
        have := (move_lt_cycle hb hj hun hc).2
        rw [← h]; exact this
    · left
      intro c hbad
      by_cases hcx : c = x
      · subst hcx
        unfold Bad at hbad
        rw [← h] at hbad hux
        exact hux ((move_lt_other hb hj (underIn_inc s _) hc).2.1 hbad)
      · exact hne c hcx hbad

end move

/-- The only bad crossing is the first bad crossing. -/
theorem firstBad_of_unique (b : s.Starts) (x : s.M.C) (h : ∀ c, s.Bad b c ↔ c = x) :
    s.firstBad b = some x := by
  have hne : (Finset.univ.filter (s.Bad b)).Nonempty := ⟨x, by simp [h]⟩
  unfold firstBad
  rw [dif_pos hne]
  congr 1
  have := (Classical.choose_spec
    (Finset.exists_min_image _ (fun c => s.rank b (s.underIn c)) hne)).1
  exact (h _).1 (by simpa using this)

/-- A code with a pass has a component. -/
theorem ncomp_pos (d : s.Leg) (hd : s.Inc d) : 0 < s.ncomp := by
  have : 0 < s.ncycles := Finset.card_pos.2 (Finset.Nonempty.image ⟨d, by simpa using hd⟩ _)
  unfold ncomp; omega

/-- The identity behind the base move: `a ^ ε - a ^ (-ε) = ε z δ`. -/
theorem stacked_step (k : ℤ) (N : ℕ) (ε : ℤˣ) :
    ((P.a ^ k : Rˣ) : R) * P.δ ^ N = ((P.a ^ (k - 2 * (ε : ℤ)) : Rˣ) : R) * P.δ ^ N +
      (ε : ℤ) * P.z * (((P.a ^ (k - (ε : ℤ)) : Rˣ) : R) * P.δ ^ (N + 1)) := by
  have hr := P.rel
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e1 : P.a ^ k = P.a ^ (k - 1) * P.a := by rw [← zpow_add_one, sub_add_cancel]
    have e2 : P.a ^ (k - 2 * ((1 : ℤˣ) : ℤ)) = P.a ^ (k - 1) * P.a⁻¹ := by
      rw [← zpow_sub_one]; congr 1; push_cast; ring
    rw [e1, e2, show k - ((1 : ℤˣ) : ℤ) = k - 1 by simp]
    push_cast
    linear_combination (((P.a ^ (k - 1) : Rˣ) : R) * P.δ ^ N) * hr
  · have e1 : P.a ^ k = P.a ^ (k + 1) * P.a⁻¹ := by rw [← zpow_sub_one, add_sub_cancel_right]
    have e2 : P.a ^ (k - 2 * ((-1 : ℤˣ) : ℤ)) = P.a ^ (k + 1) * P.a := by
      rw [← zpow_add_one]; congr 1; push_cast; ring
    rw [e1, e2, show k - ((-1 : ℤˣ) : ℤ) = k + 1 by simp]
    push_cast
    linear_combination (-(((P.a ^ (k + 1) : Rˣ) : R) * P.δ ^ N)) * hr

/-- The base move on a descending base. -/
theorem move_desc {n : ℕ} (ih : P.IH n) (hs : s.card = n) (hP : s.M.Planar)
    (b : s.Starts) (hb : s.Valid b) (hd : s.Desc b) (j : ℕ) (hj : j < b.length) :
    P.valueAt s b = P.valueAt s (b.set j (s.next b[j])) := by
  have hb' := valid_move s b hb j hj
  rw [valueAt_desc P s b hd]
  rcases desc_move hb hj hd with hd' | ⟨hx, ho, hu⟩
  · rw [valueAt_desc P s _ hd']
  · set x := b[j].1 with hxdef
    have hbx : s.Bad (b.set j (s.next b[j])) x := (hu x).2 rfl
    rw [valueAt_bad P s _ hb' x (firstBad_of_unique s _ x hu),
      valueAt_desc P _ _ (desc_switch s _ x hbx fun c hc => (hu c).1 hc),
      stacked_switch P s x hx]
    obtain ⟨b₀, hv₀, hd₀⟩ := smooth_desc_base s b hb hd j hj x hx ho
    have hcard : (s.smooth x).card < n := by
      have h1 : (s.smooth x).card = s.card - 1 := LinkCode.card_smooth s.M x _
      have h2 : 0 < s.card := Fintype.card_pos_iff.2 ⟨x⟩
      omega
    rw [← ih.indep _ hcard (planar_smooth s x hP) b₀ hv₀, valueAt_desc P _ b₀ hd₀]
    unfold stacked
    rw [sw_smooth s hP b hb hd j hj x hx ho, ncomp_smooth s x hx]
    have hN := ncomp_pos s b[j] (hb.1 _ (List.getElem_mem _))
    rw [show s.ncomp + 1 - 1 = (s.ncomp - 1) + 1 by omega]
    exact stacked_step P s.sw (s.ncomp - 1) (s.sign x)

end P5A

/-- Moving a start past a pass does not change the value. -/
theorem move_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (s : OCode) (hs : s.card = n) : P.MoveAt s := by
  suffices H : ∀ k, ∀ s : OCode, s.card = n → s.M.Planar → ∀ b, s.Valid b →
      (Finset.univ.filter (s.Bad b)).card = k → ∀ j (h : j < b.length),
      P.valueAt s b = P.valueAt s (b.set j (s.next b[j])) from
    fun hP b hb j h => H _ s hs hP b hb rfl j h
  intro k
  induction k with
  | zero =>
    intro s hs hP b hb hk j hj
    have hd : s.Desc b := fun c hc => by
      rw [Finset.card_eq_zero] at hk
      have : c ∈ Finset.univ.filter (s.Bad b) := by simpa using hc
      rw [hk] at this
      simp at this
    exact P5A.move_desc P s ih hs hP b hb hd j hj
  | succ k IH =>
    intro s hs hP b hb hk j hj
    obtain ⟨c, hc⟩ : ∃ c, s.Bad b c := by
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter (s.Bad b)).card)
      exact ⟨c, by simpa using hc⟩
    have hb' := P5A.valid_move s b hb j hj
    rw [hsw s hs hP b hb c, hsw s hs hP _ hb' c, P5A.bswitch_move s b c j hj]
    congr 1
    exact IH (s.switch c) hs (LinkCode.planar_switch s.M c hP) _ (valid_bswitch s b c hb)
      (by have := P5A.nbad_switch s b c hc; omega) j (by rw [P5A.length_bswitch]; exact hj)

end Khovanov.Code.Params
