import Canon.Topology.Knot.Polynomial.Existence.ArcSmooth

namespace Khovanov.Code.Params
open LinkCode

namespace O4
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

end O4

namespace O4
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

theorem emb_underIn (c : (s.smooth x).M.C) :
    emb s x ((s.smooth x).underIn c) = s.underIn c.1 := by
  unfold OCode.underIn
  cases h : s.o.out (c.1, 0) <;> simp [smooth_out, h, emb]

theorem emb_overIn (c : (s.smooth x).M.C) :
    emb s x ((s.smooth x).overIn c) = s.overIn c.1 := by
  unfold OCode.overIn
  cases h : s.o.out (c.1, 1) <;> simp [smooth_out, h, emb]

theorem self_smooth (c : (s.smooth x).M.C) :
    (s.smooth x).Self c ↔ (sig s x).SameCycle (s.underIn c.1) (s.overIn c.1) := by
  unfold OCode.Self
  rw [sameCycle_smooth, emb_underIn, emb_overIn]

end O4

namespace O4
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

end O4

namespace O4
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

end O4

namespace O4
open OCode

/-- Same cycle through natural powers, for any permutation of a finite type. -/
theorem sc_iff_nat {α : Type*} [Finite α] (f : Equiv.Perm α) (a b : α) :
    f.SameCycle a b ↔ ∃ k : ℕ, (f ^ k) a = b :=
  ⟨fun h => let ⟨k, _, hk⟩ := h.exists_pow_eq'; ⟨k, hk⟩,
    fun ⟨k, hk⟩ => ⟨k, by rw [zpow_natCast]; exact hk⟩⟩

/-- Self-writhe of the smoothing: signs of the other crossings whose two passes lie on one cycle
of `sig`. -/
theorem sw_smooth_sig (s : OCode) (x : s.M.C) :
    (s.smooth x).sw = ∑ d ∈ Finset.univ.filter (fun d => d ≠ x ∧
      (sig s x).SameCycle (s.underIn d) (s.overIn d)), (s.sign d : ℤ) := by
  rw [← sum_smooth (x := x) (fun d => (sig s x).SameCycle (s.underIn d) (s.overIn d))]
  unfold OCode.sw
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  exact self_smooth s x c

/-- The change of the contribution of `d` to the self-writhe when `x` is smoothed. -/
noncomputable def wt (s : OCode) (x d : s.M.C) : ℤ :=
  (if d ≠ x ∧ (sig s x).SameCycle (s.underIn d) (s.overIn d) then (s.sign d : ℤ) else 0) -
    (if s.Self d then (s.sign d : ℤ) else 0)

theorem dsw_eq (s : OCode) (x : s.M.C) : (s.smooth x).sw - s.sw = ∑ d, wt s x d := by
  rw [sw_smooth_sig, OCode.sw, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl

/-- Splitting the change along a set of crossings. -/
theorem dsw_split (s : OCode) (x : s.M.C) (S : Finset s.M.C) :
    (s.smooth x).sw - s.sw = ∑ d ∈ S, wt s x d + ∑ d ∈ Finset.univ.filter (· ∉ S), wt s x d := by
  rw [dsw_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  congr 1
  congr 1; ext; simp

/-- Away from `x` along the whole orbit, `sig` is the successor. -/
theorem sig_pow_off (s : OCode) (x : s.M.C) (a : s.Leg) (k : ℕ)
    (h : ∀ j < k, ((s.next ^ j) a).1 ≠ x) : (sig s x ^ k) a = (s.next ^ k) a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (fun j hj => h j (by omega)),
      sig_ne s x _ (h k (by omega)), ← Equiv.Perm.mul_apply, ← pow_succ']

/-- A strand cycle avoiding `x` is a cycle of `sig`. -/
theorem sig_sc_off (s : OCode) (x : s.M.C) (a b : s.Leg) (h : ∀ j, ((s.next ^ j) a).1 ≠ x) :
    (sig s x).SameCycle a b ↔ s.next.SameCycle a b := by
  rw [sc_iff_nat, sc_iff_nat]
  simp only [sig_pow_off s x a _ (fun j _ => h j)]

/-- `sig` preserves incoming legs. -/
theorem inc_sig (s : OCode) (x : s.M.C) (a : s.Leg) (ha : s.Inc a) : s.Inc (sig s x a) := by
  change s.Inc (s.next (tau s x a))
  apply inc_next
  by_cases hx : a.1 = x
  · rcases inc_cases s a ha with e | e <;> rw [hx] at e <;> rw [e]
    · rw [(tau_local s x).1]; exact overIn_inc s x
    · rw [(tau_local s x).2.1]; exact underIn_inc s x
  · rw [tau_ne s x a hx]; exact ha

theorem inc_sig_pow (s : OCode) (x : s.M.C) (a : s.Leg) (ha : s.Inc a) (k : ℕ) :
    s.Inc ((sig s x ^ k) a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact inc_sig s x _ ih

/-- An incoming leg at `x` is one of its two passes. -/
theorem inc_at (s : OCode) (x : s.M.C) (w : s.Leg) (hw : s.Inc w) (h : w.1 = x) :
    w = s.underIn x ∨ w = s.overIn x := by
  rcases inc_cases s w hw with e | e <;> rw [h] at e
  · exact Or.inl e
  · exact Or.inr e

/-- A strand cycle meeting `x` passes through one of its passes. -/
theorem meets_x (s : OCode) (x : s.M.C) (a : s.Leg) (ha : s.Inc a) (j : ℕ)
    (h : ((s.next ^ j) a).1 = x) : s.next.SameCycle a (s.underIn x) ∨
      s.next.SameCycle a (s.overIn x) := by
  rcases inc_at s x _ (inc_pow ha j) h with e | e
  · exact Or.inl ⟨j, by rw [zpow_natCast, e]⟩
  · exact Or.inr ⟨j, by rw [zpow_natCast, e]⟩

section merge
variable (s : OCode) (x : s.M.C)

/-- At a crossing between two components, `sig` runs from one pass around the cycle of the other
pass. -/
theorem merge_pass (y z : s.Leg) (hz : s.Inc z) (hyz : tau s x y = z)
    (hat : ∀ w, s.Inc w → w.1 = x → w = y ∨ w = z) (hn : ¬ s.next.SameCycle z y) (b : s.Leg)
    (hb : s.next.SameCycle z b) : (sig s x).SameCycle y b := by
  set p := Function.minimalPeriod s.next z
  have key : ∀ j, 1 ≤ j → j ≤ p → (sig s x ^ j) y = (s.next ^ j) z := by
    intro j h1 h2
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · change s.next (tau s x y) = _
        rw [hyz]; rfl
      · rw [pow_succ', Equiv.Perm.mul_apply, ih hj (by omega), sig_ne]
        · rw [← Equiv.Perm.mul_apply, ← pow_succ']
        · intro hx
          rcases hat _ (inc_pow hz j) hx with e | e
          · exact hn ⟨j, by rw [zpow_natCast, e]⟩
          · have := pow_inj s z (i := j) (j := 0) (by omega) (period_pos s z)
              (by rw [e, pow_zero]; rfl)
            omega
  obtain ⟨k, hk, hkb⟩ := cyc_lt s.next (period_pos s z) (pow_period s z) hb
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, Equiv.Perm.one_apply] at hkb
    refine ⟨p, ?_⟩
    rw [zpow_natCast, key p (period_pos s z) le_rfl, pow_period, hkb]
  · exact ⟨k, by rw [zpow_natCast, key k hk0 hk.le, hkb]⟩

/-- The invariant set of the `sig`-orbit of `a` when `x` joins two components. -/
theorem merge_orbit (a : s.Leg) (ha : s.Inc a) (k : ℕ) :
    s.next.SameCycle a ((sig s x ^ k) a) ∨
      ((s.next.SameCycle a (s.underIn x) ∨ s.next.SameCycle a (s.overIn x)) ∧
      (s.next.SameCycle ((sig s x ^ k) a) (s.underIn x) ∨
        s.next.SameCycle ((sig s x ^ k) a) (s.overIn x))) := by
  induction k with
  | zero => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
  | succ k ih =>
    set w := (sig s x ^ k) a
    have hw : s.Inc w := inc_sig_pow s x a ha k
    rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases hx : w.1 = x
    · have hax : s.next.SameCycle a (s.underIn x) ∨ s.next.SameCycle a (s.overIn x) := by
        rcases ih with h | ⟨h, -⟩
        · rcases inc_at s x w hw hx with e | e
          · exact Or.inl (e ▸ h)
          · exact Or.inr (e ▸ h)
        · exact h
      refine Or.inr ⟨hax, ?_⟩
      change s.next.SameCycle (s.next (tau s x w)) _ ∨ s.next.SameCycle (s.next (tau s x w)) _
      rcases inc_at s x w hw hx with e | e <;> rw [e]
      · rw [(tau_local s x).1]; exact Or.inr (sameCycle_next s _).symm
      · rw [(tau_local s x).2.1]; exact Or.inl (sameCycle_next s _).symm
    · rw [sig_ne s x w hx]
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (h.trans (sameCycle_next s w))
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl ((sameCycle_next s w).symm.trans h2)
        · exact Or.inr ((sameCycle_next s w).symm.trans h2)

variable {s x}

/-- At a crossing between two components, the cycles of `sig` on incoming legs are the strand
cycles, with the two cycles through `x` joined. -/
theorem sig_sc_merge (hx : ¬ s.Self x) {a b : s.Leg} (ha : s.Inc a) :
    (sig s x).SameCycle a b ↔ s.next.SameCycle a b ∨
      ((s.next.SameCycle a (s.underIn x) ∨ s.next.SameCycle a (s.overIn x)) ∧
      (s.next.SameCycle b (s.underIn x) ∨ s.next.SameCycle b (s.overIn x))) := by
  have hat : ∀ w, s.Inc w → w.1 = x → w = s.underIn x ∨ w = s.overIn x :=
    fun w hw h => inc_at s x w hw h
  have hu : ∀ b, s.next.SameCycle (s.underIn x) b → (sig s x).SameCycle (s.overIn x) b :=
    merge_pass s x _ _ (underIn_inc s x) (tau_local s x).2.1 (fun w hw h => (hat w hw h).symm)
      (fun h => hx h)
  have hv : ∀ b, s.next.SameCycle (s.overIn x) b → (sig s x).SameCycle (s.underIn x) b :=
    merge_pass s x _ _ (overIn_inc s x) (tau_local s x).1 hat (fun h => hx h.symm)
  have huv : (sig s x).SameCycle (s.underIn x) (s.overIn x) :=
    hv _ (Equiv.Perm.SameCycle.refl _ _)
  have hC : ∀ c, (s.next.SameCycle c (s.underIn x) ∨ s.next.SameCycle c (s.overIn x)) →
      (sig s x).SameCycle (s.underIn x) c := by
    rintro c (h | h)
    · exact huv.trans (hu c h.symm)
    · exact hv c h.symm
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sc_iff_nat _ _ _).1 h
    rw [← hk]
    exact merge_orbit s x a ha k
  · rintro (h | ⟨h1, h2⟩)
    · by_cases hoff : ∀ j, ((s.next ^ j) a).1 ≠ x
      · exact (sig_sc_off s x a b hoff).2 h
      · push Not at hoff
        obtain ⟨j, hj⟩ := hoff
        have h1 := meets_x s x a ha j hj
        have h2 : s.next.SameCycle b (s.underIn x) ∨ s.next.SameCycle b (s.overIn x) := by
          rcases h1 with h1 | h1
          · exact Or.inl (h.symm.trans h1)
          · exact Or.inr (h.symm.trans h1)
        exact (hC a h1).symm.trans (hC b h2)
    · exact (hC a h1).symm.trans (hC b h2)

end merge

end O4

namespace O4
open OCode

/-- Finite sums: the part on `S` of an intersection-zero identity, when `S` lies on the first
side, equals a difference of sums off `S`. -/
theorem core_sum {C : Type*} [Fintype C] [DecidableEq C] (sg : C → ℤ) (S : Finset C)
    (D PA QR PR QA : C → Prop) [DecidablePred D] [DecidablePred PA] [DecidablePred QR]
    [DecidablePred PR] [DecidablePred QA]
    (hiz : ∑ d ∈ Finset.univ.filter (fun d => D d ∧ PA d ∧ QR d), sg d =
      ∑ d ∈ Finset.univ.filter (fun d => D d ∧ PR d ∧ QA d), sg d)
    (hS : ∀ d ∈ S, D d ∧ PA d ∧ ¬ PR d) :
    ∑ d ∈ S, (if QR d then sg d else 0) = ∑ d ∈ Finset.univ.filter (· ∉ S),
      ((if D d ∧ PR d ∧ QA d then sg d else 0) - (if D d ∧ PA d ∧ QR d then sg d else 0)) := by
  rw [Finset.sum_filter, Finset.sum_filter] at hiz
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)] at hiz
  have e : Finset.univ.filter (· ∈ S) = S := by ext; simp
  rw [e] at hiz
  have h1 : ∑ d ∈ S, (if D d ∧ PA d ∧ QR d then sg d else 0) =
      ∑ d ∈ S, (if QR d then sg d else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨h1, h2, -⟩ := hS d hd
    simp [h1, h2]
  have h2 : ∑ d ∈ S, (if D d ∧ PR d ∧ QA d then sg d else 0) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨-, -, h3⟩ := hS d hd
    simp [h3]
  rw [h1, h2, zero_add] at hiz
  rw [Finset.sum_sub_distrib]
  linarith

/-- Intersection zero for the cycles of a permutation `F` of the legs, over the crossings
satisfying `D`. -/
def IZ (s : OCode) (F : Equiv.Perm s.Leg) (D : s.M.C → Prop) [DecidablePred D] : Prop :=
  ∀ a r : s.Leg, ¬ F.SameCycle a r →
    ∑ d ∈ Finset.univ.filter (fun d => D d ∧ F.SameCycle a (s.overIn d) ∧
      F.SameCycle r (s.underIn d)), (s.sign d : ℤ) =
    ∑ d ∈ Finset.univ.filter (fun d => D d ∧ F.SameCycle r (s.overIn d) ∧
      F.SameCycle a (s.underIn d)), (s.sign d : ℤ)

/-- Strand cycles of a planar code. -/
theorem iz_next (s : OCode) (hP : s.M.Planar) : IZ s s.next (fun _ => True) := by
  intro a r h
  simpa using intersection_zero s hP a r h

/-- A `sig`-cycle all of whose legs lie at `x`. -/
theorem sig_at_x {s : OCode} {x : s.M.C} {a : s.Leg} (h : ∀ k : ℕ, ((sig s x ^ k) a).1 = x)
    {d : s.M.C} (hd : d ≠ x) (l : s.Leg) (hl : l.1 = d) : ¬ (sig s x).SameCycle a l := by
  intro hs
  obtain ⟨k, hk⟩ := (sc_iff_nat _ _ _).1 hs
  exact hd (hl ▸ hk ▸ h k)

/-- Cycles of `sig` in a planar code, over the crossings other than `x`. -/
theorem iz_sig (s : OCode) (hP : s.M.Planar) (x : s.M.C) : IZ s (sig s x) (· ≠ x) := by
  intro a r h
  by_cases ha : ∀ k : ℕ, ((sig s x ^ k) a).1 = x
  · rw [Finset.filter_false_of_mem, Finset.filter_false_of_mem]
    · rintro d - ⟨hd, -, h2⟩
      exact sig_at_x ha hd _ (underIn_fst s d) h2
    · rintro d - ⟨hd, h1, -⟩
      exact sig_at_x ha hd _ (overIn_fst s d) h1
  by_cases hr : ∀ k : ℕ, ((sig s x ^ k) r).1 = x
  · rw [Finset.filter_false_of_mem, Finset.filter_false_of_mem]
    · rintro d - ⟨hd, h1, -⟩
      exact sig_at_x hr hd _ (overIn_fst s d) h1
    · rintro d - ⟨hd, -, h2⟩
      exact sig_at_x hr hd _ (underIn_fst s d) h2
  push Not at ha hr
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hr
  set a' := (sig s x ^ i) a
  set r' := (sig s x ^ j) r
  have haa : (sig s x).SameCycle a a' := ⟨i, by rw [zpow_natCast]⟩
  have hrr : (sig s x).SameCycle r r' := ⟨j, by rw [zpow_natCast]⟩
  have hne : ¬ (s.smooth x).next.SameCycle (lift s x a' hi) (lift s x r' hj) := by
    rw [sameCycle_smooth, emb_lift, emb_lift]
    exact fun h' => h (haa.trans (h'.trans hrr.symm))
  have hz := intersection_zero (s.smooth x) (planar_smooth s x hP) _ _ hne
  simp only [sameCycle_smooth, emb_lift, emb_overIn, emb_underIn] at hz
  have e1 := sum_smooth (s := s) (x := x) (fun d => (sig s x).SameCycle a' (s.overIn d) ∧
    (sig s x).SameCycle r' (s.underIn d))
  have e2 := sum_smooth (s := s) (x := x) (fun d => (sig s x).SameCycle r' (s.overIn d) ∧
    (sig s x).SameCycle a' (s.underIn d))
  have key := e1.symm.trans (hz.trans e2)
  have sl : ∀ l, (sig s x).SameCycle a l ↔ (sig s x).SameCycle a' l :=
    fun l => ⟨fun h' => haa.symm.trans h', fun h' => haa.trans h'⟩
  have sr : ∀ l, (sig s x).SameCycle r l ↔ (sig s x).SameCycle r' l :=
    fun l => ⟨fun h' => hrr.symm.trans h', fun h' => hrr.trans h'⟩
  simp only [sl, sr]
  exact key

/-- The pass of `d` on the arc: over for top arcs (`t = true`), under for bottom arcs. -/
def pA (s : OCode) (t : Bool) (d : s.M.C) : s.Leg := if t then s.overIn d else s.underIn d

/-- The other pass of `d`. -/
def pB (s : OCode) (t : Bool) (d : s.M.C) : s.Leg := if t then s.underIn d else s.overIn d

theorem pA_inc (s : OCode) (t : Bool) (d : s.M.C) : s.Inc (pA s t d) := by
  cases t
  · exact underIn_inc s d
  · exact overIn_inc s d

theorem pB_inc (s : OCode) (t : Bool) (d : s.M.C) : s.Inc (pB s t d) := by
  cases t
  · exact overIn_inc s d
  · exact underIn_inc s d

theorem self_pAB (s : OCode) (t : Bool) (d : s.M.C) :
    s.Self d ↔ s.next.SameCycle (pA s t d) (pB s t d) := by
  cases t
  · rfl
  · exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem sc_pAB (s : OCode) (F : Equiv.Perm s.Leg) (t : Bool) (d : s.M.C) :
    F.SameCycle (s.underIn d) (s.overIn d) ↔ F.SameCycle (pA s t d) (pB s t d) := by
  cases t
  · rfl
  · exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Intersection zero with the arc pass first. -/
theorem iz_pq {s : OCode} {F : Equiv.Perm s.Leg} {D : s.M.C → Prop} [DecidablePred D]
    (h : IZ s F D) (t : Bool) (a r : s.Leg) (hn : ¬ F.SameCycle a r) :
    ∑ d ∈ Finset.univ.filter (fun d => D d ∧ F.SameCycle a (pA s t d) ∧
      F.SameCycle r (pB s t d)), (s.sign d : ℤ) =
    ∑ d ∈ Finset.univ.filter (fun d => D d ∧ F.SameCycle r (pA s t d) ∧
      F.SameCycle a (pB s t d)), (s.sign d : ℤ) := by
  cases t
  · have := h r a fun h' => hn h'.symm
    simp only [pA, pB, Bool.false_eq_true, if_false]
    convert this using 3 <;> simp [and_comm]
  · exact h a r hn

/-- The arc part after smoothing at a self-crossing `x`, as a difference of indicators. -/
theorem diff_split {s : OCode} {x : s.M.C} (hx : s.Self x) {m b : s.Leg} (hm : s.Inc m)
    (hmx : s.next.SameCycle m (s.underIn x) ∨ s.next.SameCycle m (s.overIn x))
    (g : ℤ) : (if (sig s x).SameCycle m b then g else 0) -
      (if s.next.SameCycle m b then g else 0) =
    -(if (sig s x).SameCycle (if (sig s x).SameCycle m (s.underIn x) then s.overIn x
      else s.underIn x) b then g else 0) := by
  have hmC : s.next.SameCycle (s.overIn x) m := by
    rcases hmx with h | h
    · exact (h.trans hx).symm
    · exact h.symm
  have hsub : ∀ c, (sig s x).SameCycle m c → s.next.SameCycle m c :=
    fun c h => ((sameCycle_sig_iff hx hm).1 h).1
  by_cases hmb : s.next.SameCycle m b
  · have hbC : s.next.SameCycle (s.overIn x) b := hmC.trans hmb
    have huv := not_sameCycle_uv hx
    rcases halves hx hbC with hbu | hbv <;>
    · by_cases hmu : (sig s x).SameCycle m (s.underIn x)
      · have : (sig s x).SameCycle m b ↔ ¬ (sig s x).SameCycle (s.overIn x) b :=
          ⟨fun h h' => huv ((hmu.symm.trans h).trans h'.symm),
           fun h => by
            rcases halves hx hbC with e | e
            · exact hmu.trans e
            · exact absurd e h⟩
        simp only [hmu, if_true, hmb, this]
        split_ifs <;> simp
      · rcases halves hx hmC with e | e
        · exact absurd e.symm hmu
        have : (sig s x).SameCycle m b ↔ ¬ (sig s x).SameCycle (s.underIn x) b :=
          ⟨fun h h' => huv (h'.trans (e.trans h).symm),
           fun h => by
            rcases halves hx hbC with e' | e'
            · exact absurd e' h
            · exact e.symm.trans e'⟩
        simp only [hmu, if_false, hmb, this]
        split_ifs <;> simp
  · have h1 : ¬ (sig s x).SameCycle m b := fun h => hmb (hsub b h)
    have h2 : ¬ (sig s x).SameCycle (if (sig s x).SameCycle m (s.underIn x) then s.overIn x
        else s.underIn x) b := by
      intro h
      have hr : s.next.SameCycle m (if (sig s x).SameCycle m (s.underIn x) then s.overIn x
          else s.underIn x) := by
        split_ifs
        · exact hmC.symm
        · exact hmC.symm.trans hx.symm
      have hi : s.Inc (if (sig s x).SameCycle m (s.underIn x) then s.overIn x
          else s.underIn x) := by
        split_ifs
        · exact overIn_inc s x
        · exact underIn_inc s x
      exact hmb (hr.trans ((sameCycle_sig_iff hx hi).1 h).1)
    simp [h1, hmb, h2]

/-- The arc part after smoothing at a crossing between two components. -/
theorem diff_merge {s : OCode} {x : s.M.C} (hx : ¬ s.Self x) {m b : s.Leg} (hm : s.Inc m)
    (hmx : s.next.SameCycle m (s.underIn x) ∨ s.next.SameCycle m (s.overIn x))
    (g : ℤ) : (if (sig s x).SameCycle m b then g else 0) -
      (if s.next.SameCycle m b then g else 0) =
    (if s.next.SameCycle (if s.next.SameCycle m (s.underIn x) then s.overIn x
      else s.underIn x) b then g else 0) := by
  have hσ := sig_sc_merge hx hm (b := b)
  by_cases hmu : s.next.SameCycle m (s.underIn x)
  · simp only [hmu, if_true]
    by_cases hvb : s.next.SameCycle (s.overIn x) b
    · have h1 : ¬ s.next.SameCycle m b := fun h => hx (hmu.symm.trans (h.trans hvb.symm))
      have h2 : (sig s x).SameCycle m b := hσ.2 (Or.inr ⟨Or.inl hmu, Or.inr hvb.symm⟩)
      simp [h1, h2, hvb]
    · have h3 : (sig s x).SameCycle m b ↔ s.next.SameCycle m b := by
        refine ⟨fun h => ?_, fun h => hσ.2 (Or.inl h)⟩
        rcases hσ.1 h with h | ⟨-, h | h⟩
        · exact h
        · exact hmu.trans h.symm
        · exact absurd h.symm hvb
      by_cases hmb : s.next.SameCycle m b <;> simp [hmb, hvb, h3]
  · have hmv : s.next.SameCycle m (s.overIn x) := hmx.resolve_left hmu
    simp only [hmu, if_false]
    by_cases hub : s.next.SameCycle (s.underIn x) b
    · have h1 : ¬ s.next.SameCycle m b := fun h => hmu (h.trans hub.symm)
      have h2 : (sig s x).SameCycle m b := hσ.2 (Or.inr ⟨Or.inr hmv, Or.inl hub.symm⟩)
      simp [h1, h2, hub]
    · have h3 : (sig s x).SameCycle m b ↔ s.next.SameCycle m b := by
        refine ⟨fun h => ?_, fun h => hσ.2 (Or.inl h)⟩
        rcases hσ.1 h with h | ⟨-, h | h⟩
        · exact h
        · exact absurd h.symm hub
        · exact hmv.trans h.symm
      by_cases hmb : s.next.SameCycle m b <;> simp [hmb, hub, h3]

end O4

namespace O4
open OCode

/-- The change of self-writhe at the crossings off `S`. -/
noncomputable def Off (s : OCode) (S : Finset s.M.C) (x : s.M.C) : ℤ :=
  ∑ d ∈ Finset.univ.filter (· ∉ S), wt s x d

/-- Signed crossings off `S` between the `F`-cycles of `m` and `r`: those with the arc pass on
the cycle of `r`, minus those with the arc pass on the cycle of `m`. -/
noncomputable def Y (s : OCode) (S : Finset s.M.C) (t : Bool) (F : Equiv.Perm s.Leg)
    (D : s.M.C → Prop) [DecidablePred D] (m r : s.Leg) : ℤ :=
  ∑ d ∈ Finset.univ.filter (· ∉ S),
    ((if D d ∧ F.SameCycle r (pA s t d) ∧ F.SameCycle m (pB s t d) then (s.sign d : ℤ) else 0) -
      (if D d ∧ F.SameCycle m (pA s t d) ∧ F.SameCycle r (pB s t d) then (s.sign d : ℤ) else 0))

/-- The pass of `x` on the other side from `m`. -/
def opp (s : OCode) (F : Equiv.Perm s.Leg) (x : s.M.C) (m : s.Leg) : s.Leg :=
  if F.SameCycle m (s.underIn x) then s.overIn x else s.underIn x

/-- The arc part of the change of self-writhe, seen from the leg `m` on the strand of the arc. -/
noncomputable def Tm (s : OCode) (S : Finset s.M.C) (t : Bool) (x : s.M.C) (m : s.Leg) : ℤ :=
  if s.next.SameCycle m (s.underIn x) ∨ s.next.SameCycle m (s.overIn x) then
    (if s.Self x then -Y s S t (sig s x) (· ≠ x) m (opp s (sig s x) x m)
      else Y s S t s.next (fun _ => True) m (opp s s.next x m))
  else 0

theorem pass_mem (s : OCode) (A : s.Arc) (i : ℕ) (hi : i < A.len) :
    ((s.next ^ i) A.start).1 ∈ A.cross := by
  simp only [Arc.cross, Arc.passes, Finset.mem_image, Finset.mem_range]
  exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

/-- The weight of an arc crossing, from a leg `m` on the cycles of its arc pass. -/
theorem wt_arc (s : OCode) (x d : s.M.C) (t : Bool) (m : s.Leg) (hdx : d ≠ x)
    (hσ : (sig s x).SameCycle m (pA s t d)) (hn : s.next.SameCycle m (pA s t d)) :
    wt s x d = (if (sig s x).SameCycle m (pB s t d) then (s.sign d : ℤ) else 0) -
      (if s.next.SameCycle m (pB s t d) then (s.sign d : ℤ) else 0) := by
  unfold wt
  have e1 : d ≠ x ∧ (sig s x).SameCycle (s.underIn d) (s.overIn d) ↔
      (sig s x).SameCycle m (pB s t d) := by
    rw [sc_pAB s _ t d]
    exact ⟨fun h => hσ.trans h.2, fun h => ⟨hdx, hσ.symm.trans h⟩⟩
  have e2 : s.Self d ↔ s.next.SameCycle m (pB s t d) := by
    rw [self_pAB s t d]
    exact ⟨fun h => hn.trans h, fun h => hn.symm.trans h⟩
  simp only [e1, e2]

section arc
variable {s : OCode} (x : s.M.C) (A : s.Arc) (t : Bool)
  (harc : ∀ d ∈ A.cross, ∃ i < A.len, A.pass i = pA s t d) (hx : x ∉ A.cross)
include harc hx

/-- Passes of the arc avoid `x`; `sig` follows the arc. -/
theorem arc_sc (d : s.M.C) (hd : d ∈ A.cross) :
    d ≠ x ∧ (sig s x).SameCycle A.start (pA s t d) ∧ s.next.SameCycle A.start (pA s t d) := by
  obtain ⟨i, hi, hpi⟩ := harc d hd
  refine ⟨fun h => hx (h ▸ hd), ⟨i, ?_⟩, ⟨i, ?_⟩⟩
  · rw [zpow_natCast, sig_pow_off s x _ i (fun k hk h => hx (h ▸ pass_mem s A k (by omega)))]
    exact hpi
  · rw [zpow_natCast]; exact hpi

/-- An arc on a strand cycle avoiding `x` does not change the self-writhe. -/
theorem arc_off (hoff : ∀ k, ((s.next ^ k) A.start).1 ≠ x) : ∑ d ∈ A.cross, wt s x d = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨hdx, hσ, hn⟩ := arc_sc x A t harc hx d hd
  rw [wt_arc s x d t _ hdx hσ hn]
  simp only [sig_sc_off s x _ _ hoff, sub_self]

/-- The arc part of the change of self-writhe in a planar code, from a leg `m` reached from the
arc through crossings of the arc. -/
theorem arc_part (hP : s.M.Planar) (ha : s.Inc A.start) (m : s.Leg) (j : ℕ)
    (hm : (s.next ^ j) A.start = m) (hj : ∀ k < j, ((s.next ^ k) A.start).1 ∈ A.cross) :
    ∑ d ∈ A.cross, wt s x d = Tm s A.cross t x m := by
  have hmσ : (sig s x).SameCycle A.start m :=
    ⟨j, by rw [zpow_natCast, sig_pow_off s x _ j (fun k hk h => hx (h ▸ hj k hk)), hm]⟩
  have hmn : s.next.SameCycle A.start m := ⟨j, by rw [zpow_natCast, hm]⟩
  have hmI : s.Inc m := hm ▸ inc_pow ha j
  have hS : ∀ d ∈ A.cross, d ≠ x ∧ (sig s x).SameCycle m (pA s t d) ∧
      s.next.SameCycle m (pA s t d) := fun d hd => by
    obtain ⟨h1, h2, h3⟩ := arc_sc x A t harc hx d hd
    exact ⟨h1, hmσ.symm.trans h2, hmn.symm.trans h3⟩
  have hw : ∀ d ∈ A.cross, wt s x d =
      (if (sig s x).SameCycle m (pB s t d) then (s.sign d : ℤ) else 0) -
      (if s.next.SameCycle m (pB s t d) then (s.sign d : ℤ) else 0) := fun d hd =>
    wt_arc s x d t m (hS d hd).1 (hS d hd).2.1 (hS d hd).2.2
  rw [Finset.sum_congr rfl hw]
  unfold Tm
  by_cases hmx : s.next.SameCycle m (s.underIn x) ∨ s.next.SameCycle m (s.overIn x)
  · rw [if_pos hmx]
    by_cases hs : s.Self x
    · rw [if_pos hs]
      set r := opp s (sig s x) x m
      have hmr : ¬ (sig s x).SameCycle m r := by
        unfold r opp
        split_ifs with h
        · exact fun h' => not_sameCycle_uv hs (h.symm.trans h')
        · exact h
      rw [Finset.sum_congr rfl fun d _ => diff_split hs hmI hmx _, Finset.sum_neg_distrib]
      congr 1
      exact core_sum _ _ (· ≠ x) (fun d => (sig s x).SameCycle m (pA s t d))
        (fun d => (sig s x).SameCycle r (pB s t d)) (fun d => (sig s x).SameCycle r (pA s t d))
        (fun d => (sig s x).SameCycle m (pB s t d)) (iz_pq (iz_sig s hP x) t m r hmr)
        fun d hd => ⟨(hS d hd).1, (hS d hd).2.1, fun h => hmr ((hS d hd).2.1.trans h.symm)⟩
    · rw [if_neg hs]
      set r := opp s s.next x m
      have hmr : ¬ s.next.SameCycle m r := by
        unfold r opp
        split_ifs with h
        · exact fun h' => hs (h.symm.trans h')
        · exact h
      rw [Finset.sum_congr rfl fun d _ => diff_merge hs hmI hmx _]
      have := core_sum (fun d => (s.sign d : ℤ)) A.cross (fun _ => True)
        (fun d => s.next.SameCycle m (pA s t d))
        (fun d => s.next.SameCycle r (pB s t d)) (fun d => s.next.SameCycle r (pA s t d))
        (fun d => s.next.SameCycle m (pB s t d)) (iz_pq (iz_next s hP) t m r hmr)
        fun d hd => ⟨trivial, (hS d hd).2.2, fun h => hmr ((hS d hd).2.2.trans h.symm)⟩
      exact this
  · rw [if_neg hmx]
    have hoff : ∀ k, ((s.next ^ k) A.start).1 ≠ x := by
      intro k hk
      rcases meets_x s x _ ha k hk with h | h
      · exact hmx (Or.inl (hmn.symm.trans h))
      · exact hmx (Or.inr (hmn.symm.trans h))
    rw [← Finset.sum_congr rfl hw]
    exact arc_off x A t harc hx hoff

end arc

end O4

namespace O4
open OCode

/-- Cycles of a first-return map are the cycles of the map among the returning points. -/
theorem sc_first_return {α β : Type*} [Finite α] [Finite β] (f : Equiv.Perm α)
    (g : Equiv.Perm β) (e : β → α) (he : Function.Injective e) (K : α → Prop)
    (hK : ∀ b, ¬ K (e b))
    (hfr : ∀ d, ∃ n, e (g d) = (f ^ (n + 1)) (e d) ∧ ∀ k < n, K ((f ^ (k + 1)) (e d)))
    (a b : β) : f.SameCycle (e a) (e b) ↔ g.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (sc_iff_nat _ _ _).1 h
    clear h
    induction i using Nat.strong_induction_on generalizing a with
    | _ i IH =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [pow_zero, Equiv.Perm.one_apply] at hi
      rw [he hi]
    · obtain ⟨m, hm, hk⟩ := hfr a
      have hmi : m + 1 ≤ i := by
        by_contra hlt
        have := hk (i - 1) (by omega)
        rw [Nat.sub_add_cancel hpos, hi] at this
        exact hK b this
      have hrest : (f ^ (i - (m + 1))) (e (g a)) = e b := by
        rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hmi, hi]
      exact (show g.SameCycle a (g a) from ⟨1, by simp⟩).trans (IH _ (by omega) _ hrest)
  · intro h
    obtain ⟨i, rfl⟩ := (sc_iff_nat _ _ _).1 h
    clear h
    induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      refine ih.trans ?_
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm, -⟩ := hfr ((g ^ i) a)
      rw [hm]
      exact ⟨(m + 1 : ℕ), by rw [zpow_natCast]⟩

theorem smoothConn_add_r : ∀ (b : Bool) (i r : ZMod 4), r = 0 ∨ r = 2 →
    smoothConn b (i + r) = smoothConn b i + r := by decide

/-- The exchange at `x` commutes with oriented isomorphisms. -/
theorem tau_leg {s t : OCode} (φ : OIso s.o t.o) (x : s.M.C) (d : s.Leg) :
    tau t (φ.e x) (φ.leg d) = φ.leg (tau s x d) := by
  have hsb : sb t (φ.e x) = sb s x := by
    simp only [sb]
    rw [show t.M.sign t.o (φ.e x) = s.M.sign s.o x from OIso.sign_eq φ x]
  rw [tau_apply, tau_apply]
  unfold tauF
  by_cases h : d.1 = x
  · have h' : (φ.leg d).1 = φ.e x := by simp [Iso.leg, h]
    rw [if_pos h', if_pos h, hsb]
    obtain ⟨c, i⟩ := d
    simp only at h
    subst h
    simp only [Iso.leg]
    rw [smoothConn_add_r _ _ _ (φ.r_even c)]
    ext <;> simp [add_right_comm]
  · have h' : (φ.leg d).1 ≠ φ.e x := by
      simp only [Iso.leg]; exact fun h'' => h (φ.e.injective h'')
    rw [if_neg h', if_neg h]

theorem sig_leg {s t : OCode} (φ : OIso s.o t.o) (x : s.M.C) (d : s.Leg) :
    sig t (φ.e x) (φ.leg d) = φ.leg (sig s x d) := by
  change t.next (tau t (φ.e x) (φ.leg d)) = φ.leg (s.next (tau s x d))
  rw [tau_leg, P4B.next_leg]

/-- `sig` is carried by oriented isomorphisms. -/
theorem sig_oiso_sc {s t : OCode} (φ : OIso s.o t.o) (x : s.M.C) (a b : s.Leg) :
    (sig t (φ.e x)).SameCycle (φ.leg a) (φ.leg b) ↔ (sig s x).SameCycle a b := by
  have hp : ∀ k : ℕ, (sig t (φ.e x) ^ k) (φ.leg a) = φ.leg ((sig s x ^ k) a) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, sig_leg, ← Equiv.Perm.mul_apply,
        ← pow_succ']
  rw [sc_iff_nat, sc_iff_nat]
  simp only [hp]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, φ.toIso.legEquiv.injective hk⟩, fun ⟨k, hk⟩ => ⟨k, hk ▸ rfl⟩⟩

/-- The exchange at `x` commutes with erasing crossings other than `x`. -/
theorem tau_ι (N : OCode) (S : Finset N.M.C) (x : N.M.C) (hx : x ∉ S) (d : (N.erase S).Leg) :
    P4A.ι (tau (N.erase S) ⟨x, hx⟩ d) = tau N x (P4A.ι d) := by
  change P4A.ι (tauF (N.erase S) ⟨x, hx⟩ d) = tauF N x (P4A.ι d)
  unfold tauF
  by_cases h : d.1 = ⟨x, hx⟩
  · have h' : (P4A.ι d).1 = x := by simp [P4A.ι, h]
    rw [if_pos h, if_pos h']
    rfl
  · have h' : (P4A.ι d).1 ≠ x := fun h'' => h (Subtype.ext h'')
    rw [if_neg h, if_neg h']

/-- `sig` of an erasure is the first return of `sig`. -/
theorem sig_erase_sc (N : OCode) (S : Finset N.M.C) (x : N.M.C) (hx : x ∉ S)
    (a b : (N.erase S).Leg) : (sig N x).SameCycle (P4A.ι a) (P4A.ι b) ↔
      (sig (N.erase S) ⟨x, hx⟩).SameCycle a b := by
  refine sc_first_return _ _ P4A.ι (fun _ _ h => P4A.ι_inj h) (fun y => y.1 ∈ S)
    (fun b => b.1.2) (fun d => ?_) a b
  obtain ⟨m, hm, hk⟩ := P4A.erase_next N S (tau (N.erase S) ⟨x, hx⟩ d)
  rw [tau_ι] at hm hk
  have key : ∀ k ≤ m, (sig N x ^ (k + 1)) (P4A.ι d) =
      (N.next ^ (k + 1)) (tau N x (P4A.ι d)) := by
    intro k hkm
    rw [pow_succ, Equiv.Perm.mul_apply]
    change (sig N x ^ k) (N.next (tau N x (P4A.ι d))) = _
    rw [sig_pow_off N x _ k (fun j hj h => hx (h ▸ ?_)), ← Equiv.Perm.mul_apply, ← pow_succ]
    have := hk j (by omega)
    rwa [pow_succ, Equiv.Perm.mul_apply] at this
  refine ⟨m, ?_, fun k hkm => ?_⟩
  · change P4A.ι ((N.erase S).next (tau (N.erase S) ⟨x, hx⟩ d)) = _
    rw [hm, key m le_rfl]
  · rw [key k hkm.le]; exact hk k hkm

end O4

namespace O4
open OCode

/-- A correspondence from a code `s` onto the crossings of `t` off `T`: crossings, signs and
passes match, and so do the cycles of the successor and of `sig` at `x` and `y`. -/
structure Corr (s t : OCode) (T : Finset t.M.C) (x : s.M.C) (y : t.M.C) where
  ec : s.M.C ≃ {c // c ∉ T}
  L : s.Leg → t.Leg
  hxy : (ec x).1 = y
  sign : ∀ c, t.sign (ec c).1 = s.sign c
  und : ∀ c, t.underIn (ec c).1 = L (s.underIn c)
  ovr : ∀ c, t.overIn (ec c).1 = L (s.overIn c)
  nsc : ∀ a b, t.next.SameCycle (L a) (L b) ↔ s.next.SameCycle a b
  ssc : ∀ a b, (sig t y).SameCycle (L a) (L b) ↔ (sig s x).SameCycle a b

namespace Corr
variable {s t : OCode} {T : Finset t.M.C} {x : s.M.C} {y : t.M.C} (φ : Corr s t T x y)

theorem sum_eq (f : t.M.C → ℤ) :
    ∑ c ∈ Finset.univ.filter (· ∉ T), f c = ∑ d, f (φ.ec d).1 := by
  rw [Finset.sum_subtype (p := fun c => c ∉ T) _ (fun c => by simp)]
  exact (Equiv.sum_comp φ.ec (fun c => f c.1)).symm

theorem sum_empty (f : s.M.C → ℤ) : ∑ c ∈ Finset.univ.filter (· ∉ (∅ : Finset s.M.C)), f c =
    ∑ d, f d := by
  congr 1; ext; simp

theorem ne_iff (d : s.M.C) : (φ.ec d).1 ≠ y ↔ d ≠ x := by
  constructor
  · intro h h'; subst h'; exact h φ.hxy
  · intro h h'; exact h (φ.ec.injective (Subtype.ext (h'.trans φ.hxy.symm)))

theorem pA_eq (tt : Bool) (d : s.M.C) : pA t tt (φ.ec d).1 = φ.L (pA s tt d) := by
  cases tt
  · exact φ.und d
  · exact φ.ovr d

theorem pB_eq (tt : Bool) (d : s.M.C) : pB t tt (φ.ec d).1 = φ.L (pB s tt d) := by
  cases tt
  · exact φ.ovr d
  · exact φ.und d

theorem self_iff (d : s.M.C) : t.Self (φ.ec d).1 ↔ s.Self d := by
  unfold OCode.Self; rw [φ.und, φ.ovr, φ.nsc]

theorem under_y : t.underIn y = φ.L (s.underIn x) := by
  have := φ.und x; rw [φ.hxy] at this; exact this

theorem over_y : t.overIn y = φ.L (s.overIn x) := by
  have := φ.ovr x; rw [φ.hxy] at this; exact this

theorem wt_eq (d : s.M.C) : wt t y (φ.ec d).1 = wt s x d := by
  unfold wt
  simp only [φ.sign, φ.ne_iff, φ.und, φ.ovr, φ.ssc, φ.self_iff]

include φ in
theorem off_eq : Off t T y = Off s ∅ x := by
  unfold Off
  rw [φ.sum_eq, sum_empty]
  exact Finset.sum_congr rfl fun d _ => φ.wt_eq d

theorem Y_eq (tt : Bool) (F : Equiv.Perm s.Leg) (G : Equiv.Perm t.Leg)
    (hF : ∀ a b, G.SameCycle (φ.L a) (φ.L b) ↔ F.SameCycle a b) (Ds : s.M.C → Prop)
    [DecidablePred Ds] (Dt : t.M.C → Prop) [DecidablePred Dt] (hD : ∀ d, Dt (φ.ec d).1 ↔ Ds d)
    (m r : s.Leg) : Y t T tt G Dt (φ.L m) (φ.L r) = Y s ∅ tt F Ds m r := by
  unfold Y
  rw [φ.sum_eq, sum_empty]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [φ.pA_eq, φ.pB_eq, hF, hD, φ.sign]

theorem opp_eq (F : Equiv.Perm s.Leg) (G : Equiv.Perm t.Leg)
    (hF : ∀ a b, G.SameCycle (φ.L a) (φ.L b) ↔ F.SameCycle a b) (m : s.Leg) :
    opp t G y (φ.L m) = φ.L (opp s F x m) := by
  unfold opp
  simp only [φ.under_y, hF]
  split_ifs
  · exact φ.over_y
  · rfl

theorem Tm_eq (tt : Bool) (m : s.Leg) : Tm t T tt y (φ.L m) = Tm s ∅ tt x m := by
  have hs : t.Self y ↔ s.Self x := by
    have := φ.self_iff x; rw [φ.hxy] at this; exact this
  unfold Tm
  simp only [φ.under_y, φ.over_y, φ.nsc, hs]
  rw [φ.opp_eq _ _ φ.ssc, φ.opp_eq _ _ φ.nsc,
    φ.Y_eq tt _ _ φ.ssc (· ≠ x) (· ≠ y) φ.ne_iff,
    φ.Y_eq tt _ _ φ.nsc (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)]

end Corr

/-- The correspondence of an erasure. -/
def corrErase (N : OCode) (S : Finset N.M.C) (x : N.M.C) (hx : x ∉ S) :
    Corr (N.erase S) N S ⟨x, hx⟩ x where
  ec := Equiv.refl _
  L := P4A.ι
  hxy := rfl
  sign _ := rfl
  und c := (P4A.ι_underIn N S c.1 c.2).symm
  ovr c := (P4A.ι_overIn N S c.1 c.2).symm
  nsc a b := ⟨P4A.sameCycle_to_erase N S a b, P4A.sameCycle_of_erase N S a b⟩
  ssc := sig_erase_sc N S x hx

/-- The correspondence of an oriented isomorphism. -/
def corrOIso {s t : OCode} (φ : OIso s.o t.o) (x : s.M.C) : Corr s t ∅ x (φ.e x) where
  ec := φ.e.trans (Equiv.subtypeUnivEquiv (fun c => Finset.notMem_empty c)).symm
  L := φ.leg
  hxy := rfl
  sign c := OIso.sign_eq φ c
  und c := P4B.underIn_leg φ c
  ovr c := P4B.overIn_leg φ c
  nsc := P4B.sameCycle_leg φ
  ssc := sig_oiso_sc φ x

end O4

namespace O4
open OCode

theorem mark_some' (s : OCode) (A : s.Arc) (m : (s.erase A.cross).Leg) (h : A.mark = some m) :
    ∃ j, (s.next ^ j) A.start = P4A.ι m ∧ ∀ k < j, ((s.next ^ k) A.start).1 ∈ A.cross := by
  unfold Arc.mark at h
  split at h
  · cases h
  · rename_i j hj
    split_ifs at h with hm
    cases h
    obtain ⟨-, -, hmin⟩ := List.find?_range_eq_some.1 hj
    refine ⟨j, rfl, fun k hk => ?_⟩
    have := hmin k hk
    by_cases hkl : k < A.len
    · exact pass_mem s A k hkl
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_and,
        not_not] at this
      exact this (by omega)

theorem mark_none' (t : OCode) (A : t.Arc) (h : A.mark = none) (j : ℕ) (hj : j ≤ 4 * t.card)
    (hl : A.len ≤ j) : (A.pass j).1 ∈ A.cross := by
  unfold OCode.Arc.mark at h
  split at h
  · rename_i hf
    have := List.find?_eq_none.1 hf j (List.mem_range.2 (by omega))
    simpa [hl] using this
  · rename_i j' hf
    split_ifs at h with hm
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact absurd hm this.2

theorem period_le (s : OCode) (d : s.Leg) : Function.minimalPeriod s.next d ≤ 4 * s.card := by
  have := Fintype.card_le_of_injective (fun i : Fin (Function.minimalPeriod s.next d) =>
    (s.next ^ i.1) d) (fun i j h => Fin.ext (pow_inj s d i.2 j.2 h))
  simpa [Fintype.card_prod, ZMod.card, OCode.card, mul_comm] using this

/-- With no mark, the strand of the arc runs through crossings of the arc only. -/
theorem mark_none_off (s : OCode) (A : s.Arc) (h : A.mark = none) (x : s.M.C)
    (hx : x ∉ A.cross) (k : ℕ) : ((s.next ^ k) A.start).1 ≠ x := by
  set p := Function.minimalPeriod s.next A.start
  have e : (s.next ^ k) A.start = (s.next ^ (k % p)) A.start := by
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
      Function.iterate_mod_minimalPeriod_eq]
  have hlt : k % p < p := Nat.mod_lt _ (period_pos s _)
  have hle : p ≤ 4 * s.card := period_le s A.start
  rw [e]
  intro hk
  apply hx
  rw [← hk]
  by_cases hl : k % p < A.len
  · exact pass_mem s A _ hl
  · exact mark_none' s A h _ (by omega) (by omega)

/-- A closed arc runs through crossings of the arc only. -/
theorem closed_off (s : OCode) (U : s.Arc) (hC : U.Closed) (hpos : 0 < U.len) (x : s.M.C)
    (hx : x ∉ U.cross) (k : ℕ) : ((s.next ^ k) U.start).1 ≠ x := by
  have hper : Function.IsPeriodicPt s.next U.len U.start := by
    show (⇑s.next)^[U.len] U.start = U.start
    rw [Equiv.Perm.iterate_eq_pow]; exact hC
  have e : (s.next ^ k) U.start = (s.next ^ (k % U.len)) U.start := by
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow, hper.iterate_mod_apply]
  rw [e]
  intro hk
  apply hx
  rw [← hk]
  exact pass_mem s U _ (Nat.mod_lt _ hpos)

/-- The change of self-writhe under smoothing off an arc, read in the erasure of the arc. -/
theorem dsw_arc (N : OCode) (hN : N.M.Planar) (A : N.Arc) (tt : Bool) (ha : N.Inc A.start)
    (harc : ∀ d ∈ A.cross, ∃ i < A.len, A.pass i = pA N tt d) (c : (N.erase A.cross).M.C) :
    (N.smooth c.1).sw - N.sw = Off (N.erase A.cross) ∅ c +
      A.mark.elim 0 (Tm (N.erase A.cross) ∅ tt c) := by
  rw [dsw_split N c.1 A.cross, add_comm]
  rw [show ∑ d ∈ Finset.univ.filter (· ∉ A.cross), wt N c.1 d = Off N A.cross c.1 from rfl,
    (corrErase N A.cross c.1 c.2).off_eq]
  congr 1
  cases hm : A.mark with
  | none => exact arc_off c.1 A tt harc c.2 (mark_none_off N A hm c.1 c.2)
  | some m =>
    obtain ⟨j, hj, hk⟩ := mark_some' N A m hm
    rw [arc_part c.1 A tt harc c.2 hN ha _ j hj hk]
    exact (corrErase N A.cross c.1 c.2).Tm_eq tt m

/-- The change of self-writhe under smoothing off a closed arc, read in its erasure. -/
theorem dsw_closed (N : OCode) (U : N.Arc) (tt : Bool)
    (harc : ∀ d ∈ U.cross, ∃ i < U.len, U.pass i = pA N tt d) (hC : U.Closed)
    (c : (N.erase U.cross).M.C) :
    (N.smooth c.1).sw - N.sw = Off (N.erase U.cross) ∅ c := by
  rw [dsw_split N c.1 U.cross,
    show ∑ d ∈ Finset.univ.filter (· ∉ U.cross), wt N c.1 d = Off N U.cross c.1 from rfl,
    (corrErase N U.cross c.1 c.2).off_eq]
  rcases Nat.eq_zero_or_pos U.len with h0 | hpos
  · have : U.cross = ∅ := by simp [Arc.cross, Arc.passes, h0]
    have h0' : ∑ d ∈ U.cross, wt N c.1 d = 0 :=
      Finset.sum_eq_zero fun d hd => absurd (this ▸ hd) (Finset.notMem_empty d)
    rw [h0', zero_add]
    rfl
  · rw [arc_off c.1 U tt harc c.2 (closed_off N U hC hpos c.1 c.2), zero_add]
    rfl

/-- The change of self-writhe under a smoothing, as the sum of its weights. -/
theorem dsw_free (T : OCode) (y : T.M.C) : (T.smooth y).sw - T.sw = Off T ∅ y := by
  rw [dsw_split T y ∅, Finset.sum_empty, zero_add]
  rfl

/-- Common form of the arc statements: the change of self-writhe under smoothing a crossing off
the arcs agrees on both sides of arc replacement data. -/
theorem dsw_common (N N' : OCode) (hN : N.M.Planar) (hN' : N'.M.Planar) (A : N.Arc)
    (A' : N'.Arc) (tt : Bool) (ha : N.Inc A.start) (ha' : N'.Inc A'.start)
    (harc : ∀ d ∈ A.cross, ∃ i < A.len, A.pass i = pA N tt d)
    (harc' : ∀ d ∈ A'.cross, ∃ i < A'.len, A'.pass i = pA N' tt d)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : (N.erase A.cross).M.C) :
    (N.smooth c.1).sw - N.sw = (N'.smooth (i.e c).1).sw - N'.sw := by
  rw [dsw_arc N hN A tt ha harc c, dsw_arc N' hN' A' tt ha' harc' (i.e c), ← hi,
    (corrOIso i c).off_eq]
  congr 1
  cases A.mark with
  | none => rfl
  | some m => exact ((corrOIso i c).Tm_eq tt m).symm

/-- Common form of the closed statements. -/
theorem dsw_common_closed (N T : OCode) (U : N.Arc) (tt : Bool)
    (harc : ∀ d ∈ U.cross, ∃ i < U.len, U.pass i = pA N tt d) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : (N.erase U.cross).M.C) :
    (N.smooth c.1).sw - N.sw = (T.smooth (j.e c)).sw - T.sw := by
  rw [dsw_closed N U tt harc hC c, dsw_free T (j.e c), (corrOIso j c).off_eq]

theorem harc_top {N : OCode} {A : N.Arc} (hA : A.IsTop) :
    ∀ d ∈ A.cross, ∃ i < A.len, A.pass i = pA N true d := fun d hd => by
  obtain ⟨i, hi, h, -⟩ := hA.2 d hd
  exact ⟨i, hi, h⟩

theorem harc_bot {N : OCode} {A : N.Arc} (hA : A.IsBottom) :
    ∀ d ∈ A.cross, ∃ i < A.len, A.pass i = pA N false d := fun d hd => by
  obtain ⟨i, hi, h, -⟩ := hA.2 d hd
  exact ⟨i, hi, h⟩

end O4

namespace O4
open OCode

/-- Self-writhe change of a smoothing off a top arc is the same on both sides. -/
theorem sw_smooth_top (N N' : OCode) (hN : N.M.Planar) (hN' : N'.M.Planar) (A : N.Arc)
    (A' : N'.Arc) (hA : A.IsTop) (hA' : A'.IsTop)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) :
    (N.smooth c).sw - N.sw = (N'.smooth (i.e ⟨c, hc⟩).1).sw - N'.sw :=
  dsw_common N N' hN hN' A A' true hA.1.1 hA'.1.1 (harc_top hA) (harc_top hA') i hi ⟨c, hc⟩

/-- Self-writhe change of a smoothing off a closed top component is the same after erasing
it. -/
theorem sw_smooth_closed (N T : OCode) (U : N.Arc) (hU : U.IsTop) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) :
    (N.smooth c).sw - N.sw = (T.smooth (j.e ⟨c, hc⟩)).sw - T.sw :=
  dsw_common_closed N T U true (harc_top hU) hC j ⟨c, hc⟩

/-- Self-writhe after a smoothing off a bottom arc: the change agrees on both sides of arc
replacement data (intersection numbers of closed curves vanish in planar codes). -/
theorem bot_smooth_sw (N N' : OCode) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc)
    (A' : N'.Arc) (hA : A.IsBottom) (hA' : A'.IsBottom)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (g : N.M.C) (hg : g ∉ A.cross) (g' : N'.M.C)
    (hg' : g' = (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).1) :
    (N.smooth g).sw - N.sw = (N'.smooth g').sw - N'.sw := by
  subst hg'
  exact dsw_common N N' hP hP' A A' false hA.1.1 hA'.1.1 (harc_bot hA) (harc_bot hA') i hi
    ⟨g, hg⟩

/-- Self-writhe after a smoothing off a closed bottom component: the change agrees with the one
in a code oriented-isomorphic to its erasure. -/
theorem cbot_smooth_sw (N N'' : OCode) (hP : N.M.Planar) (U : N.Arc) (hU : U.IsBottom)
    (hc : U.Closed) (j : OIso (N.erase U.cross).o N''.o) (g : N.M.C) (hg : g ∉ U.cross)
    (g'' : N''.M.C) (hg'' : g'' = j.e (⟨g, hg⟩ : {c // c ∉ U.cross})) :
    (N.smooth g).sw - N.sw = (N''.smooth g'').sw - N''.sw := by
  subst hg''
  exact dsw_common_closed N N'' U false (harc_bot hU) hc j ⟨g, hg⟩

end O4

end Khovanov.Code.Params
