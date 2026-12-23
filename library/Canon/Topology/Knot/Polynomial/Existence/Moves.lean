import Canon.Topology.Knot.Polynomial.Existence.Swap

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)

namespace P6

variable {P}

theorem next_apply (s : OCode) (d : s.Leg) : s.next d = s.M.α (d.1, d.2 + 2) := rfl

theorem inc_next (s : OCode) (d : s.Leg) : s.Inc (s.next d) ↔ s.Inc d := by
  unfold OCode.Inc
  rw [next_apply, s.o.edge, s.o.opp]
  simp

theorem inc_pow (s : OCode) (d : s.Leg) (j : ℕ) : s.Inc ((s.next ^ j) d) ↔ s.Inc d := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, inc_next, ih]

/-- The incoming leg on the strand through leg `i` at `c`. -/
def incAt (s : OCode) (c : s.M.C) (i : ZMod 4) : s.Leg :=
  if s.o.out (c, i) then (c, i + 2) else (c, i)

theorem incAt_add_two (s : OCode) (c : s.M.C) (i : ZMod 4) :
    incAt s c (i + 2) = incAt s c i := by
  unfold incAt
  rw [s.o.opp]
  cases h : s.o.out (c, i) <;> simp [add_assoc]
  rfl

theorem underIn_eq (s : OCode) (c : s.M.C) : s.underIn c = incAt s c 0 := by
  unfold OCode.underIn incAt; simp

theorem overIn_eq (s : OCode) (c : s.M.C) : s.overIn c = incAt s c 1 := by
  unfold OCode.overIn incAt; split_ifs <;> rfl

theorem incAt_even (s : OCode) (c : s.M.C) (i : ZMod 4) (h : i.val % 2 = 0) :
    incAt s c i = s.underIn c := by
  rw [underIn_eq]
  have : i = 0 ∨ i = 0 + 2 := by revert h; revert i; decide
  rcases this with rfl | rfl
  · rfl
  · exact incAt_add_two s c 0

theorem incAt_odd (s : OCode) (c : s.M.C) (i : ZMod 4) (h : i.val % 2 = 1) :
    incAt s c i = s.overIn c := by
  rw [overIn_eq]
  have : i = 1 ∨ i = 1 + 2 := by revert h; revert i; decide
  rcases this with rfl | rfl
  · rfl
  · exact incAt_add_two s c 1

theorem inc_overIn (s : OCode) (c : s.M.C) : s.Inc (s.overIn c) := by
  unfold OCode.overIn OCode.Inc
  split_ifs with h
  · have := s.o.opp c 1
    rw [show (1 : ZMod 4) + 2 = 3 by decide] at this
    rw [this, h]; rfl
  · simpa using h

theorem underIn_ne_overIn (s : OCode) (c c' : s.M.C) : s.underIn c ≠ s.overIn c' := by
  unfold OCode.underIn OCode.overIn
  intro h
  have := congrArg Prod.snd h
  split_ifs at this <;> simp at this <;> exact absurd this (by decide)

theorem overIn_fst (s : OCode) (c : s.M.C) : (s.overIn c).1 = c := by
  unfold OCode.overIn; split_ifs <;> rfl

theorem underIn_fst (s : OCode) (c : s.M.C) : (s.underIn c).1 = c := by
  unfold OCode.underIn; split_ifs <;> rfl

/-- The two ends of an edge lie on one strand cycle (through their incoming legs). -/
theorem sameCycle_edge (s : OCode) (x y : s.M.C) (i j : ZMod 4) (h : s.M.α (x, i) = (y, j)) :
    s.next.SameCycle (incAt s x i) (incAt s y j) := by
  have hj : s.o.out (y, j) = !s.o.out (x, i) := by rw [← h, s.o.edge]
  unfold incAt
  cases hx : s.o.out (x, i)
  · rw [hx] at hj
    simp only [hj, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    refine Equiv.Perm.SameCycle.symm (⟨1, ?_⟩ : s.next.SameCycle (y, j + 2) (x, i))
    rw [zpow_one, next_apply]
    simp only [add_assoc]
    rw [show (2 + 2 : ZMod 4) = 0 by decide, add_zero, ← h, s.M.α_α]
  · rw [hx] at hj
    simp only [hj, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    refine ⟨1, ?_⟩
    rw [zpow_one, next_apply]
    simp only [add_assoc]
    rw [show (2 + 2 : ZMod 4) = 0 by decide, add_zero, h]

theorem mem_cross (s : OCode) (A : s.Arc) (c : s.M.C) :
    c ∈ A.cross ↔ ∃ j < A.len, (A.pass j).1 = c := by
  simp [OCode.Arc.cross, OCode.Arc.passes]

end P6

namespace P6

variable {P}

theorem loopOrbits_nil (M : LinkCode) (S : Finset M.C) (hS : ∀ c, c ∉ S)
    (conn : M.C × ZMod 4 → M.C × ZMod 4) : M.loopOrbits S conn = 0 := by
  unfold LinkCode.loopOrbits
  rw [Finset.filter_false_of_mem (fun d _ h => hS d.1 (h d (Equiv.Perm.SameCycle.refl _ _)))]
  simp

/-- Erasing no crossing is an oriented isomorphism. -/
def eraseNil (t : OCode) (S : Finset t.M.C) (hS : ∀ c, c ∉ S) : OIso t.o (t.erase S).o :=
  OIso.ofLegEquiv
    { toFun := fun d => (⟨d.1, hS d.1⟩, d.2)
      invFun := fun d => (d.1.1, d.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun d => LinkCode.splice_α_one _ _ _ (⟨d.1, hS d.1⟩, d.2) (hS _))
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (by
      show t.M.free = t.M.free + t.M.loopOrbits S _ / 2
      rw [loopOrbits_nil _ _ hS]; rfl)
    (fun _ => rfl)

theorem mark_len_zero (t : OCode) (A : t.Arc) (h0 : A.len = 0) (h : A.start.1 ∉ A.cross) :
    A.mark = some (⟨A.start.1, h⟩, A.start.2) := by
  unfold OCode.Arc.mark
  rw [List.range_succ_eq_map, List.find?_cons_of_pos]
  · simp [OCode.Arc.pass, h]
  · simpa [h0, OCode.Arc.pass] using h

theorem mark_some (t : OCode) (A : t.Arc) (d : (t.erase A.cross).Leg) (h : A.mark = some d) :
    ∃ j, (d.1.1, d.2) = A.pass j := by
  unfold OCode.Arc.mark at h
  split at h
  · cases h
  · rename_i j _
    split_ifs at h
    cases h
    exact ⟨j, rfl⟩

theorem mark_none (t : OCode) (A : t.Arc) (h : A.mark = none) (j : ℕ) (hj : j ≤ 4 * t.card)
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

theorem period_le (s : OCode) (d : s.Leg) : Function.minimalPeriod s.next d ≤ 4 * s.card := by
  have := Fintype.card_le_of_injective (fun i : Fin (Function.minimalPeriod s.next d) =>
    (s.next ^ i.1) d) (fun i j h => Fin.ext (pow_inj s d i.2 j.2 h))
  simpa [Fintype.card_prod, ZMod.card, OCode.card, mul_comm] using this

/-- A top arc whose mark is `none` extends to a closed top arc with the same crossings. -/
theorem closed_of_mark_none (s : OCode) (A : s.Arc) (hA : A.IsTop) (h : A.mark = none) :
    ∃ U : s.Arc, U.IsTop ∧ U.Closed ∧ U.cross = A.cross := by
  set m := Function.minimalPeriod s.next A.start
  have hlen : A.len ≤ m := by
    by_contra hlt
    have := hA.1.2 m (by omega) 0 (by omega) (by
      show (s.next ^ m) A.start = (s.next ^ 0) A.start
      rw [pow_period, pow_zero]; rfl)
    exact absurd this (period_pos s A.start).ne'
  have hcross : (⟨A.start, m⟩ : s.Arc).cross = A.cross := by
    ext c
    rw [mem_cross, mem_cross]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjl : j < A.len
      · exact ⟨j, hjl, rfl⟩
      · exact (mem_cross s A _).1 (mark_none s A h j (le_trans hj.le (period_le s _))
          (by omega))
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by simp; omega, rfl⟩
  refine ⟨⟨A.start, m⟩, ⟨⟨hA.1.1, fun i hi j hj hij => pow_inj s A.start hi hj hij⟩,
    fun c hc => ?_⟩, pow_period s A.start, hcross⟩
  rw [hcross] at hc
  obtain ⟨i, hi, hpi, hlt⟩ := hA.2 c hc
  refine ⟨i, by simp; omega, hpi, fun j hj hpj => ?_⟩
  by_cases hjl : j < A.len
  · exact hlt j hjl hpj
  · omega

end P6

namespace P6

variable {P}

/-- A top arc can be erased, up to the normalisation. -/
theorem norm_erase_top (ih : ∀ n, P.IH n) (s : OCode) (A : s.Arc) (hA : A.IsTop)
    (hs : s.M.Planar) (he : (s.erase A.cross).M.Planar) :
    P.norm s = P.norm (s.erase A.cross) := by
  have hlt : s.card < s.card + 1 := Nat.lt_succ_self _
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := closed_of_mark_none s A hA hm
    have := (ih (s.card + 1)).ctop s hlt hs U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (s.erase A.cross).card < s.card + 1 := by
      show Fintype.card (s.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)
    let A' : (s.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (mem_cross _ A' c).1 hc; exact absurd hj (Nat.not_lt_zero _)
    refine (ih (s.card + 1)).top s _ hlt hN' hs he A A' hA
      ⟨⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun c hc => absurd hc (hA'c c)⟩
      ⟨eraseNil _ A'.cross hA'c, ?_⟩
    · obtain ⟨j, hj⟩ := mark_some s A d hm
      show s.o.out (d.1.1, d.2) = false
      rw [hj]; exact (inc_pow s A.start j).2 hA.1.1
    · rw [hm, mark_len_zero _ A' rfl (hA'c _)]
      simp only [eraseNil, OIso.ofLegEquiv, Iso.ofLegEquiv, Option.map_some, A']
      exact congrArg some (Prod.ext rfl (add_zero d.2))

/-- Equal normalised values give the values up to a power of `a`. -/
theorem value_of_norm (s t : OCode) (h : P.norm s = P.norm t) :
    P.value s = ((P.a ^ (s.sw - t.sw) : Rˣ) : R) * P.value t := by
  unfold Params.norm at h
  have h2 := congrArg (fun r => ((P.a ^ s.sw : Rˣ) : R) * r) h
  simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul] at h2
  rw [h2, sub_eq_add_neg]

end P6

namespace P6

variable {P}

/-- A leg of an erasure as a leg of the code. -/
def emb (s : OCode) (S : Finset s.M.C) (d : (s.erase S).Leg) : s.Leg := (d.1.1, d.2)

theorem emb_inj (s : OCode) (S : Finset s.M.C) {d e : (s.erase S).Leg}
    (h : emb s S d = emb s S e) : d = e := by
  obtain ⟨⟨c, hc⟩, i⟩ := d
  obtain ⟨⟨c', hc'⟩, i'⟩ := e
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- The strand successor of an erasure is the first return of the strand successor. -/
theorem erase_next (s : OCode) (S : Finset s.M.C) (d : (s.erase S).Leg) :
    ∃ n, emb s S ((s.erase S).next d) = (s.next ^ (n + 1)) (emb s S d) ∧
      ∀ k < n, ((s.next ^ (k + 1)) (emb s S d)).1 ∈ S := by
  obtain ⟨n, hn, hk⟩ := (LinkCode.splice_α_eq_iff s.M S (fun d => (d.1, d.2 + 2))
    (d.1, d.2 + 2) _).1 rfl
  have key : ∀ k ≤ n, (s.M.walk S (fun d => (d.1, d.2 + 2)) ^ (k + 1)) (d.1.1, d.2 + 2) =
      (s.next ^ (k + 1)) (emb s S d) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ d.1.2]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_erase _ _) _ hm,
        pow_succ' s.next (k + 1), Equiv.Perm.mul_apply]
      rfl
  refine ⟨n, ?_, fun k hk' => ?_⟩
  · rw [← key n le_rfl]
    exact hn.symm
  · have := hk k hk'
    rwa [key k (by omega)] at this

theorem sameCycle_erase (s : OCode) (S : Finset s.M.C) (d e : (s.erase S).Leg) :
    (s.erase S).next.SameCycle d e ↔ s.next.SameCycle (emb s S d) (emb s S e) := by
  constructor
  · intro h
    suffices H : ∀ n : ℕ, s.next.SameCycle (emb s S d) (emb s S (((s.erase S).next ^ n) d)) by
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact H n
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm, _⟩ := erase_next s S (((s.erase S).next ^ n) d)
      rw [hm]
      exact ih.trans (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing d with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, Equiv.Perm.one_apply] at hn
        rw [emb_inj s S hn]
      · obtain ⟨m, hm, hk⟩ := erase_next s S d
        have hle : m + 1 ≤ n := by
          by_contra hlt
          have := hk (n - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, hn] at this
          exact e.1.2 this
        have h2 : (s.next ^ (n - (m + 1))) (emb s S ((s.erase S).next d)) = emb s S e := by
          rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        exact Equiv.Perm.SameCycle.trans
          (⟨1, by simp⟩ : (s.erase S).next.SameCycle d ((s.erase S).next d))
          (ih _ (by omega) _ ⟨((n - (m + 1) : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2)

theorem erase_out (s : OCode) (S : Finset s.M.C) (d : (s.erase S).Leg) :
    (s.erase S).o.out d = s.o.out (d.1.1, d.2) := rfl

theorem emb_underIn (s : OCode) (S : Finset s.M.C) (c : (s.erase S).M.C) :
    emb s S ((s.erase S).underIn c) = s.underIn c.1 := by
  unfold OCode.underIn
  cases h : s.o.out (c.1, 0) <;> simp [erase_out, h, emb]

theorem emb_overIn (s : OCode) (S : Finset s.M.C) (c : (s.erase S).M.C) :
    emb s S ((s.erase S).overIn c) = s.overIn c.1 := by
  unfold OCode.overIn
  cases h : s.o.out (c.1, 1) <;> simp [erase_out, h, emb]

theorem self_erase (s : OCode) (S : Finset s.M.C) (c : (s.erase S).M.C) :
    (s.erase S).Self c ↔ s.Self c.1 := by
  unfold OCode.Self
  rw [sameCycle_erase, emb_underIn, emb_overIn]

theorem sign_erase (s : OCode) (S : Finset s.M.C) (c : (s.erase S).M.C) :
    (s.erase S).sign c = s.sign c.1 := rfl

/-- Self-writhe after erasing crossings: the erased self-crossings drop out. -/
theorem sw_erase (s : OCode) (S : Finset s.M.C) :
    s.sw = ∑ c ∈ S.filter s.Self, (s.sign c : ℤ) + (s.erase S).sw := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  congr 1
  · congr 1
    ext c; simp
  · rw [Finset.sum_subtype (p := fun c => c ∉ S) _ (fun c => by simp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : s.Self c.1
    · rw [if_pos h]
      exact (if_pos ((self_erase s S c).2 h)).symm
    · rw [if_neg h]
      exact (if_neg (mt (self_erase s S c).1 h)).symm

end P6

namespace P6

variable {P}

/-- An edge joins two consecutive passes (in one of its two directions). -/
theorem next_edge (s : OCode) (x y : s.M.C) (i j : ZMod 4) (h : s.M.α (x, i) = (y, j)) :
    s.next (incAt s x i) = incAt s y j ∨ s.next (incAt s y j) = incAt s x i := by
  have hj : s.o.out (y, j) = !s.o.out (x, i) := by rw [← h, s.o.edge]
  have h4 : ∀ a : ZMod 4, a + 2 + 2 = a := fun a => by
    rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]
  unfold incAt
  cases hx : s.o.out (x, i)
  · rw [hx] at hj
    simp only [hj, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    right
    rw [next_apply, h4, ← h, s.M.α_α]
  · rw [hx] at hj
    simp only [hj, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    left
    rw [next_apply, h4, h]

theorem parity (k : ZMod 4) : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega

theorem parity_succ (k : ZMod 4) : (k.val % 2 = 0 → (k + 1).val % 2 = 1) ∧
    (k.val % 2 = 1 → (k + 1).val % 2 = 0) := by
  revert k; decide

/-- A curl is a self-crossing. -/
theorem self_curl (s : OCode) (x : s.M.C) (k : ZMod 4) (hx : s.M.α (x, k) = (x, k + 1)) :
    s.Self x := by
  have h := sameCycle_edge s x x k (k + 1) hx
  unfold OCode.Self
  rcases parity k with hk | hk
  · rwa [incAt_even s x k hk, incAt_odd s x _ ((parity_succ k).1 hk)] at h
  · rw [incAt_odd s x k hk, incAt_even s x _ ((parity_succ k).2 hk)] at h
    exact h.symm

/-- The over pass of a crossing as a one-pass arc. -/
def overArc (s : OCode) (x : s.M.C) : s.Arc := ⟨s.overIn x, 1⟩

theorem overArc_cross (s : OCode) (x : s.M.C) : (overArc s x).cross = {x} := by
  ext c
  rw [mem_cross, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain rfl : j = 0 := by simp [overArc] at hj; omega
    exact overIn_fst s x
  · rintro rfl
    exact ⟨0, Nat.one_pos, overIn_fst s _⟩

theorem overArc_top (s : OCode) (x : s.M.C) : (overArc s x).IsTop := by
  refine ⟨⟨inc_overIn s x, fun i hi j hj _ => by simp [overArc] at hi hj; omega⟩,
    fun c hc => ?_⟩
  rw [overArc_cross, Finset.mem_singleton] at hc
  subst hc
  refine ⟨0, Nat.one_pos, rfl, fun j hj hpj => ?_⟩
  obtain rfl : j = 0 := by simp [overArc] at hj; omega
  exact absurd hpj.symm (underIn_ne_overIn s _ _)

/-- The arc of two passes from the over pass at `u`. -/
def overArc2 (s : OCode) (u : s.M.C) : s.Arc := ⟨s.overIn u, 2⟩

theorem overArc2_cross (s : OCode) (u v : s.M.C) (h : s.next (s.overIn u) = s.overIn v) :
    (overArc2 s u).cross = {u, v} := by
  ext c
  rw [mem_cross, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [overArc2] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · left; exact overIn_fst s u
    · right
      show (s.next (s.overIn u)).1 = v
      rw [h, overIn_fst]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [overArc2], overIn_fst s _⟩
    · refine ⟨1, by simp [overArc2], ?_⟩
      show (s.next (s.overIn u)).1 = c
      rw [h, overIn_fst]

theorem overArc2_top (s : OCode) (u v : s.M.C) (huv : u ≠ v)
    (h : s.next (s.overIn u) = s.overIn v) : (overArc2 s u).IsTop := by
  have p0 : (overArc2 s u).pass 0 = s.overIn u := rfl
  have p1 : (overArc2 s u).pass 1 = s.overIn v := h
  have hne : s.overIn u ≠ s.overIn v := fun e => huv (by
    rw [← overIn_fst s u, e, overIn_fst])
  refine ⟨⟨inc_overIn s u, fun i hi j hj hij => ?_⟩, fun c hc => ?_⟩
  · simp only [overArc2] at hi hj
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rfl
    · rw [p0, p1] at hij; exact absurd hij hne
    · rw [p0, p1] at hij; exact absurd hij.symm hne
    · rfl
  · rw [overArc2_cross s u v h, Finset.mem_insert, Finset.mem_singleton] at hc
    have hlt : ∀ j, j < (overArc2 s u).len → (j = 0 ∨ j = 1) := fun j hj => by
      simp only [overArc2] at hj; omega
    rcases hc with rfl | rfl
    · refine ⟨0, by simp [overArc2], p0, fun j hj hpj => ?_⟩
      rcases hlt j hj with rfl | rfl
      · exact absurd (p0 ▸ hpj).symm (underIn_ne_overIn s _ _)
      · exact Nat.one_pos
    · refine ⟨1, by simp [overArc2], p1, fun j hj hpj => ?_⟩
      rcases hlt j hj with rfl | rfl
      · exact absurd (congrArg Prod.fst hpj) (by rw [p0, overIn_fst, underIn_fst]; exact huv)
      · exact absurd (p1 ▸ hpj).symm (underIn_ne_overIn s _ _)

/-- The sign of a crossing from the orientation at legs 0 and 1. -/
def sgnF (a b : Bool) : ℤ := if crossF a b (if crossF a b 0 then 3 else 1) then 1 else -1

theorem out_crossF (s : OCode) (c : s.M.C) (j : ZMod 4) :
    s.o.out (c, j) = crossF (s.o.out (c, 0)) (s.o.out (c, 1)) j := by
  have h2 : s.o.out (c, 2) = !s.o.out (c, 0) := s.o.opp c 0
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  fin_cases j
  · rfl
  · rfl
  · exact h2
  · exact h3

theorem sign_eq_sgnF (s : OCode) (c : s.M.C) :
    (s.sign c : ℤ) = sgnF (s.o.out (c, 0)) (s.o.out (c, 1)) := by
  unfold OCode.sign LinkCode.sign sgnF
  have h3 : s.o.out (c, 3) = !s.o.out (c, 1) := s.o.opp c 1
  cases ha : s.o.out (c, 0) <;> cases hb : s.o.out (c, 1) <;>
    simp [hb, h3, crossF] <;> decide

theorem sgnF_bigon : ∀ (a b a' b' : Bool) (k l : ZMod 4), (k - l).val % 2 = 0 →
    crossF a' b' l = !crossF a b k → crossF a' b' (l - 1) = !crossF a b (k + 1) →
    sgnF a' b' = - sgnF a b := by
  unfold sgnF; decide

end P6

namespace P6

variable {P}

/-- An over edge between distinct crossings gives a top arc through them, in some order. -/
theorem pair_of_edge (s : OCode) (x y : s.M.C) (i j : ZMod 4) (hxy : x ≠ y)
    (h : s.M.α (x, i) = (y, j)) (hi : i.val % 2 = 1) (hj : j.val % 2 = 1) :
    ∃ u v : s.M.C, u ≠ v ∧ ({u, v} : Finset s.M.C) = {x, y} ∧
      s.next (s.overIn u) = s.overIn v := by
  rcases next_edge s x y i j h with h' | h'
  · rw [incAt_odd s x i hi, incAt_odd s y j hj] at h'
    exact ⟨x, y, hxy, rfl, h'⟩
  · rw [incAt_odd s x i hi, incAt_odd s y j hj] at h'
    exact ⟨y, x, hxy.symm, Finset.pair_comm _ _, h'⟩

/-- The code after the third Reidemeister move. -/
abbrev r3Code (s : OCode) (t : s.M.Triangle) : OCode := ⟨LinkCode.r3 t, s.o.r3 t⟩

/-- The crossings of the top strand of a layered triangle. -/
def topS (s : OCode) (t : s.M.Triangle) : Finset s.M.C :=
  if t.p.val % 2 = 1 ∧ t.q.val % 2 = 1 then {t.x, t.y}
  else if t.q.val % 2 = 0 ∧ t.r.val % 2 = 1 then {t.y, t.z} else {t.z, t.x}

theorem r3α_loc {M : LinkCode} (t : M.Triangle) (a : Fin 3 × ZMod 4)
    (ha : LinkCode.Triangle.srcF a = true) :
    (LinkCode.r3 t).α (t.loc a) = t.loc (LinkCode.Triangle.innerF a) := by
  show t.r3α (t.loc a) = _
  have hs : t.IsSrc (t.loc a) := by
    unfold LinkCode.Triangle.IsSrc; rw [t.unloc_loc]; simp [ha]
  unfold LinkCode.Triangle.r3α LinkCode.Triangle.inner LinkCode.Triangle.lift
  rw [if_pos hs, t.unloc_loc]

theorem loc_eq {M : LinkCode} (t : M.Triangle) (k : ZMod 4) :
    t.loc (0, k) = (t.x, t.p + k) ∧ t.loc (1, k) = (t.y, t.q + k) ∧
      t.loc (2, k) = (t.z, t.r + k) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [LinkCode.Triangle.loc]

end P6

namespace P6

theorem slotF_add_two : ∀ a : Fin 3 × ZMod 4, LinkCode.Triangle.slotF (a.1, a.2 + 2) =
    ((LinkCode.Triangle.slotF a).1, (LinkCode.Triangle.slotF a).2 + 2) := by decide

theorem srcF_slotF : ∀ a : Fin 3 × ZMod 4, LinkCode.Triangle.srcF a = true →
    LinkCode.Triangle.srcF (LinkCode.Triangle.slotF a) = false := by decide

theorem innerF_eq : ∀ a : Fin 3 × ZMod 4, LinkCode.Triangle.srcF a = true →
    LinkCode.Triangle.innerF a =
      LinkCode.Triangle.slotF (LinkCode.Triangle.αF (LinkCode.Triangle.slotF a)) := by decide

open LinkCode.Triangle in
theorem unloc_add_two {M : LinkCode} (t : M.Triangle) (d : M.C × ZMod 4) :
    t.unloc (d.1, d.2 + 2) = (t.unloc d).map fun a => (a.1, a.2 + 2) := by
  obtain ⟨c, k⟩ := d
  unfold unloc
  split_ifs <;> simp [add_sub_right_comm]

theorem loc_add_two {M : LinkCode} (t : M.Triangle) (a : Fin 3 × ZMod 4) :
    t.loc (a.1, a.2 + 2) = ((t.loc a).1, (t.loc a).2 + 2) := by
  unfold LinkCode.Triangle.loc
  split_ifs <;> simp [add_assoc]

theorem slot_loc {M : LinkCode} (t : M.Triangle) (a : Fin 3 × ZMod 4) :
    t.slot (t.loc a) = t.loc (LinkCode.Triangle.slotF a) := by
  unfold LinkCode.Triangle.slot LinkCode.Triangle.lift
  rw [t.unloc_loc]

theorem inner_loc {M : LinkCode} (t : M.Triangle) (a : Fin 3 × ZMod 4) :
    t.inner (t.loc a) = t.loc (LinkCode.Triangle.innerF a) := by
  unfold LinkCode.Triangle.inner LinkCode.Triangle.lift
  rw [t.unloc_loc]

theorem slot_of_none {M : LinkCode} (t : M.Triangle) (d : M.C × ZMod 4)
    (h : t.unloc d = none) : t.slot d = d := by
  unfold LinkCode.Triangle.slot LinkCode.Triangle.lift
  rw [h]

theorem slot_add_two {M : LinkCode} (t : M.Triangle) (d : M.C × ZMod 4) :
    t.slot (d.1, d.2 + 2) = ((t.slot d).1, (t.slot d).2 + 2) := by
  cases h : t.unloc d with
  | none =>
    rw [slot_of_none t d h, slot_of_none t _ (by rw [unloc_add_two, h]; rfl)]
  | some a =>
    rw [← t.loc_of_unloc h, ← loc_add_two, slot_loc, slot_loc, ← loc_add_two, slotF_add_two]

/-- The edges after the third Reidemeister move are the old edges conjugated by the slots. -/
theorem r3α_eq {M : LinkCode} (t : M.Triangle) (d : M.C × ZMod 4) :
    (LinkCode.r3 t).α d = t.slot (M.α (t.slot d)) := by
  show t.r3α d = _
  unfold LinkCode.Triangle.r3α
  split_ifs with h
  · unfold LinkCode.Triangle.IsSrc at h
    cases hd : t.unloc d with
    | none => rw [hd] at h; simp at h
    | some a =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← t.loc_of_unloc hd, inner_loc, slot_loc, t.α_loc _ (srcF_slotF a h), slot_loc,
        innerF_eq a h]
  · rfl

theorem next_r3 (s : OCode) (t : s.M.Triangle) (d : s.Leg) :
    (r3Code s t).next d = t.slot (s.next (t.slot d)) := by
  have h := r3α_eq t (d.1, d.2 + 2)
  rw [slot_add_two] at h
  exact h

/-- Every leg lies on the strand cycle of its slot. -/
theorem sameCycle_slot (s : OCode) (t : s.M.Triangle) (d : s.Leg) :
    s.next.SameCycle d (t.slot d) := by
  cases hd : t.unloc d with
  | none => rw [slot_of_none t d hd]
  | some a =>
    rw [← t.loc_of_unloc hd, slot_loc]
    have hn : ∀ b : Fin 3 × ZMod 4, LinkCode.Triangle.srcF (b.1, b.2 + 2) = false →
        s.next (t.loc b) = t.loc (LinkCode.Triangle.αF (b.1, b.2 + 2)) := fun b hb => by
      rw [next_apply, ← loc_add_two, t.α_loc _ hb]
    have key : ∀ a : Fin 3 × ZMod 4, (LinkCode.Triangle.srcF (a.1, a.2 + 2) = false ∧
        LinkCode.Triangle.αF (a.1, a.2 + 2) = LinkCode.Triangle.slotF a) ∨
        (LinkCode.Triangle.srcF ((LinkCode.Triangle.slotF a).1,
          (LinkCode.Triangle.slotF a).2 + 2) = false ∧
        LinkCode.Triangle.αF ((LinkCode.Triangle.slotF a).1,
          (LinkCode.Triangle.slotF a).2 + 2) = a) := by decide
    rcases key a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by rw [zpow_one, hn a h1, h2]⟩
    · exact Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hn _ h1, h2]⟩

/-- The slots as a permutation of the legs. -/
def slotPerm {M : LinkCode} (t : M.Triangle) : Equiv.Perm (M.C × ZMod 4) :=
  ⟨t.slot, t.slot, t.slot_slot, t.slot_slot⟩

/-- The third Reidemeister move keeps the strand cycles. -/
theorem sameCycle_r3 (s : OCode) (t : s.M.Triangle) (d e : s.Leg) :
    (r3Code s t).next.SameCycle d e ↔ s.next.SameCycle d e := by
  have hconj : (r3Code s t).next = slotPerm t * s.next * (slotPerm t)⁻¹ :=
    Equiv.ext fun d => next_r3 s t d
  rw [hconj]
  refine (Equiv.Perm.sameCycle_conj (g := slotPerm t) (f := s.next) (x := d) (y := e)).trans ?_
  change s.next.SameCycle (t.slot d) (t.slot e) ↔ _
  have hd := sameCycle_slot s t d
  have he := sameCycle_slot s t e
  exact ⟨fun h => (hd.trans h).trans he.symm, fun h => (hd.symm.trans h).trans he⟩

/-- The third Reidemeister move keeps the self-writhe. -/
theorem sw_r3 (s : OCode) (t : s.M.Triangle) : (r3Code s t).sw = s.sw := by
  unfold OCode.sw
  have hf : Finset.univ.filter (r3Code s t).Self = Finset.univ.filter s.Self :=
    Finset.ext fun c => Finset.mem_filter.trans ((and_congr_right fun _ =>
      sameCycle_r3 s t _ _).trans (Finset.mem_filter (p := s.Self) (a := c)).symm)
  exact Finset.sum_congr hf fun _ _ => rfl

end P6

namespace P6B

variable {X : Type*}

/-- `d'` is the first value outside `B` along `f` from `d`, reached after `n + 1` steps. -/
def FR (f : X → X) (B : X → Prop) (d d' : X) (n : ℕ) : Prop :=
  f^[n + 1] d = d' ∧ ∀ k < n, B (f^[k + 1] d)

theorem fr_cons {f : X → X} {B : X → Prop} {d c d' : X} {n : ℕ} (hc : f d = c) (hB : B c)
    (h : FR f B c d' n) : FR f B d d' (n + 1) := by
  refine ⟨by rw [Function.iterate_succ_apply, hc]; exact h.1, fun k hk => ?_⟩
  rcases k with _ | k
  · simpa [hc] using hB
  · rw [Function.iterate_succ_apply, hc]; exact h.2 k (by omega)

theorem fr_tail {f : X → X} {B : X → Prop} {d d' : X} {n : ℕ} (h : FR f B d d' (n + 1)) :
    B (f d) ∧ FR f B (f d) d' n :=
  ⟨by simpa using h.2 0 (Nat.succ_pos _), by rw [← Function.iterate_succ_apply]; exact h.1,
    fun k hk => by rw [← Function.iterate_succ_apply]; exact h.2 (k + 1) (by omega)⟩

theorem fr_unique {f : X → X} {B : X → Prop} {d d₁ d₂ : X} {n₁ n₂ : ℕ}
    (h₁ : FR f B d d₁ n₁) (h₂ : FR f B d d₂ n₂) (hd₁ : ¬ B d₁) (hd₂ : ¬ B d₂) : d₁ = d₂ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · exact absurd (h₁.1 ▸ h₂.2 n₁ h) hd₁
  · exact h₁.1.symm.trans h₂.1
  · exact absurd (h₂.1 ▸ h₁.2 n₂ h) hd₂

/-- Skipping `b`: the predecessor of `b` is sent to the successor of `b`, and `b` is fixed. -/
def skip [DecidableEq X] (f : X → X) (b x : X) : X :=
  if x = b then b else if f x = b then f b else f x

theorem iterate_skip [DecidableEq X] (f : X → X) (b : X) (k : ℕ) : (skip f b)^[k] b = b :=
  Function.iterate_fixed (by simp [skip]) k

theorem fr_skip [DecidableEq X] {f : X → X} {B : X → Prop} {b d' : X} (hb : B b)
    (hd' : ¬ B d') : ∀ n d, d ≠ b → FR f B d d' n → ∃ m, FR (skip f b) B d d' m := by
  have hne : d' ≠ b := fun e => hd' (e ▸ hb)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hdb h
  rcases n with _ | n
  · refine ⟨0, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    have h1 : f d = d' := h.1
    show skip f b d = d'
    simp [skip, hdb, h1, hne]
  · obtain ⟨hc, h'⟩ := fr_tail h
    by_cases hfb : f d = b
    · rw [hfb] at h'
      rcases n with _ | n
      · refine ⟨0, ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
        have : f b = d' := h'.1
        show skip f b d = d'
        simp [skip, hdb, hfb, this]
      · obtain ⟨he, h''⟩ := fr_tail h'
        have hne2 : f b ≠ b := by
          intro e
          have := h''.1
          rw [e, Function.iterate_fixed e] at this
          exact hne this.symm
        obtain ⟨m, hm⟩ := ih n (by omega) _ hne2 h''
        exact ⟨m + 1, fr_cons (by simp [skip, hdb, hfb]) he hm⟩
    · obtain ⟨m, hm⟩ := ih n (by omega) _ hfb h'
      exact ⟨m + 1, fr_cons (by simp [skip, hdb, hfb]) hc hm⟩

theorem fr_unskip [DecidableEq X] {f : X → X} {B : X → Prop} {b d' : X} (hb : B b)
    (hd' : ¬ B d') : ∀ m d, d ≠ b → FR (skip f b) B d d' m → ∃ n, FR f B d d' n := by
  have hne : d' ≠ b := fun e => hd' (e ▸ hb)
  intro m
  induction m with
  | zero =>
    intro d hdb h
    have h1 : skip f b d = d' := h.1
    simp only [skip, hdb, if_false] at h1
    split_ifs at h1 with hfb
    · exact ⟨1, fr_cons hfb hb ⟨h1, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩
    · exact ⟨0, h1, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro d hdb h
    obtain ⟨hc, h'⟩ := fr_tail h
    have hcb : skip f b d ≠ b := by
      intro e
      have := h'.1
      rw [e, iterate_skip] at this
      exact hne this.symm
    obtain ⟨n, hn⟩ := ih _ hcb h'
    by_cases hfb : f d = b
    · have e : skip f b d = f b := by simp [skip, hdb, hfb]
      rw [e] at hc hn
      exact ⟨n + 2, fr_cons hfb hb (fr_cons rfl hc hn)⟩
    · have e : skip f b d = f d := by simp [skip, hdb, hfb]
      rw [e] at hc hn
      exact ⟨n + 1, fr_cons rfl hc hn⟩

variable [DecidableEq X]

theorem skip_swap_b (N : Equiv.Perm X) {a b : X} (hab : a ≠ b) (h : N a = b) :
    skip (⇑(Equiv.swap a b * N * Equiv.swap a b)) b = skip N b := by
  funext x
  have hNb : N b ≠ b := fun e => hab (N.injective (h.trans e.symm))
  have hinj := N.injective
  simp only [skip, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hxb : x = b
  · simp [hxb]
  by_cases hxa : x = a
  · subst hxa
    by_cases hNba : N b = x <;> simp_all
  · have hNx : N x ≠ b := fun e => hxa (hinj (e.trans h.symm))
    by_cases hNxa : N x = x <;> by_cases hNxa' : N x = a <;> simp_all

theorem skip_swap_a (N : Equiv.Perm X) {a b : X} (hab : a ≠ b) (h : N a = b) :
    skip (⇑(Equiv.swap a b * N * Equiv.swap a b)) a = skip N a := by
  funext x
  have hNb : N b ≠ b := fun e => hab (N.injective (h.trans e.symm))
  have hinj := N.injective
  simp only [skip, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hxa : x = a
  · simp [hxa]
  by_cases hxb : x = b
  · subst hxb
    by_cases hNba : N x = a <;> simp_all
  · have hNx : N x ≠ b := fun e => hxa (hinj (e.trans h.symm))
    by_cases hNxa : N x = x <;> by_cases hNxa' : N x = a <;> simp_all

end P6B

namespace P6B

variable {X : Type*} [DecidableEq X]

/-- Conjugating by the swap of two consecutive elements, one of them skippable, keeps the first
returns. -/
theorem fr_swap (N : Equiv.Perm X) {B : X → Prop} {a b d d' : X} (h : N a = b ∨ N b = a)
    (hB : (B a ∧ d ≠ a) ∨ (B b ∧ d ≠ b)) (hd' : ¬ B d') {n : ℕ} (hfr : FR N B d d' n) :
    ∃ m, FR (⇑(Equiv.swap a b * N * Equiv.swap a b)) B d d' m := by
  by_cases hab : a = b
  · subst hab
    have e : Equiv.swap a a * N * Equiv.swap a a = N := by ext; simp
    rw [e]
    exact ⟨n, hfr⟩
  have key : ∀ a b, a ≠ b → N a = b → ((B a ∧ d ≠ a) ∨ (B b ∧ d ≠ b)) →
      ∃ m, FR (⇑(Equiv.swap a b * N * Equiv.swap a b)) B d d' m := by
    intro a b hab h hB
    rcases hB with ⟨ha, hda⟩ | ⟨hb, hdb⟩
    · obtain ⟨m, hm⟩ := fr_skip ha hd' n d hda hfr
      rw [← skip_swap_a N hab h] at hm
      exact fr_unskip ha hd' m d hda hm
    · obtain ⟨m, hm⟩ := fr_skip hb hd' n d hdb hfr
      rw [← skip_swap_b N hab h] at hm
      exact fr_unskip hb hd' m d hdb hm
  rcases h with h | h
  · exact key a b hab h hB
  · rw [Equiv.swap_comm]
    exact key b a (Ne.symm hab) h hB.symm

/-- The product of the swaps of a list of pairs. -/
def prodSwaps (l : List (X × X)) : Equiv.Perm X := (l.map fun p => Equiv.swap p.1 p.2).prod

theorem prodSwaps_fix (l : List (X × X)) (x : X) (h : ∀ p ∈ l, x ≠ p.1 ∧ x ≠ p.2) :
    prodSwaps l x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [prodSwaps, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at ih ⊢
    rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq),
      Equiv.swap_apply_of_ne_of_ne (h p List.mem_cons_self).1 (h p List.mem_cons_self).2]

/-- Disjoint pairs. -/
def Disj (p q : X × X) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Conjugating by a product of disjoint swaps of consecutive elements, each with a skippable
element, keeps the first returns. -/
theorem fr_list (N : Equiv.Perm X) {B : X → Prop} {d d' : X} (hd' : ¬ B d') :
    ∀ l : List (X × X), (∀ p ∈ l, N p.1 = p.2 ∨ N p.2 = p.1) →
      (∀ p ∈ l, (B p.1 ∧ d ≠ p.1) ∨ (B p.2 ∧ d ≠ p.2)) → l.Pairwise Disj →
      ∀ n, FR N B d d' n → ∃ m, FR (⇑(prodSwaps l * N * (prodSwaps l)⁻¹)) B d d' m := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ n h
    exact ⟨n, by simpa [prodSwaps] using h⟩
  | cons p l ih =>
    intro hadj hB hdisj n h
    rw [List.pairwise_cons] at hdisj
    obtain ⟨m, hm⟩ := ih (fun q hq => hadj q (List.mem_cons_of_mem _ hq))
      (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hdisj.2 n h
    have hfix : ∀ x, (x = p.1 ∨ x = p.2) → prodSwaps l x = x := by
      intro x hx
      refine prodSwaps_fix l x fun q hq => ?_
      have := hdisj.1 q hq
      rcases hx with rfl | rfl
      · exact ⟨this.1, this.2.1⟩
      · exact ⟨this.2.2.1, this.2.2.2⟩
    have hfix' : ∀ x, (x = p.1 ∨ x = p.2) → (prodSwaps l)⁻¹ x = x := by
      intro x hx
      rw [Equiv.Perm.inv_eq_iff_eq, hfix x hx]
    set N₁ := prodSwaps l * N * (prodSwaps l)⁻¹
    have hadj₁ : N₁ p.1 = p.2 ∨ N₁ p.2 = p.1 := by
      simp only [N₁, Equiv.Perm.mul_apply, hfix' p.1 (Or.inl rfl), hfix' p.2 (Or.inr rfl)]
      rcases hadj p List.mem_cons_self with e | e
      · left; rw [e, hfix _ (Or.inr rfl)]
      · right; rw [e, hfix _ (Or.inl rfl)]
    have e : prodSwaps (p :: l) * N * (prodSwaps (p :: l))⁻¹ =
        Equiv.swap p.1 p.2 * N₁ * Equiv.swap p.1 p.2 := by
      simp only [N₁, prodSwaps, List.map_cons, List.prod_cons, mul_inv_rev, Equiv.swap_inv,
        mul_assoc]
    rw [e]
    exact fr_swap N₁ hadj₁ (hB p List.mem_cons_self) hd' hm

end P6B

namespace P6B

open LinkCode.Triangle

theorem loc_inj {M : LinkCode} (t : M.Triangle) : Function.Injective t.loc := fun a b h => by
  have := congrArg t.unloc h
  rwa [t.unloc_loc, t.unloc_loc, Option.some.injEq] at this

/-- The slot pairs in local coordinates. -/
def slotPairsF : List ((Fin 3 × ZMod 4) × (Fin 3 × ZMod 4)) :=
  [((0, 2), (1, 0)), ((1, 2), (0, 0)), ((1, 1), (2, 0)), ((2, 2), (1, 3)), ((2, 1), (0, 1)),
    ((0, 3), (2, 3))]

/-- The slot pairs. -/
def slotPairs {M : LinkCode} (t : M.Triangle) : List ((M.C × ZMod 4) × (M.C × ZMod 4)) :=
  slotPairsF.map fun p => (t.loc p.1, t.loc p.2)

theorem slotF_eq : ∀ a, slotF a = prodSwaps slotPairsF a := by decide

theorem prodSwaps_map {X Y : Type*} [DecidableEq X] [DecidableEq Y] (g : X → Y)
    (hg : Function.Injective g) (l : List (X × X)) (x : X) :
    prodSwaps (l.map fun p => (g p.1, g p.2)) (g x) = g (prodSwaps l x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [prodSwaps, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply] at ih ⊢
    rw [ih, hg.swap_apply]

theorem slotPerm_eq {M : LinkCode} (t : M.Triangle) :
    P6.slotPerm t = prodSwaps (slotPairs t) := by
  ext1 d
  show t.slot d = _
  cases h : t.unloc d with
  | none =>
    rw [P6.slot_of_none t d h]
    refine (prodSwaps_fix _ d fun p hp => ?_).symm
    simp only [slotPairs, List.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e, t.unloc_loc] at h <;> cases h
  | some a =>
    rw [← t.loc_of_unloc h, P6.slot_loc, slotPairs, prodSwaps_map _ (loc_inj t), slotF_eq]

theorem adj_slot (s : OCode) (t : s.M.Triangle) (a : Fin 3 × ZMod 4) :
    s.next (t.loc a) = t.loc (slotF a) ∨ s.next (t.loc (slotF a)) = t.loc a := by
  have hn : ∀ b : Fin 3 × ZMod 4, srcF (b.1, b.2 + 2) = false →
      s.next (t.loc b) = t.loc (αF (b.1, b.2 + 2)) := fun b hb => by
    rw [P6.next_apply, ← P6.loc_add_two, t.α_loc _ hb]
  have key : ∀ a : Fin 3 × ZMod 4, (srcF (a.1, a.2 + 2) = false ∧
      αF (a.1, a.2 + 2) = slotF a) ∨
      (srcF ((slotF a).1, (slotF a).2 + 2) = false ∧
      αF ((slotF a).1, (slotF a).2 + 2) = a) := by decide
  rcases key a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [hn a h1, h2]
  · right; rw [hn _ h1, h2]

theorem slotPairs_adj (s : OCode) (t : s.M.Triangle) :
    ∀ p ∈ slotPairs t, s.next p.1 = p.2 ∨ s.next p.2 = p.1 := by
  have key : ∀ p ∈ slotPairsF, slotF p.1 = p.2 := by
    simp only [slotPairsF, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    decide
  simp only [slotPairs, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  have := adj_slot s t p.1
  rwa [key p hp] at this

set_option maxRecDepth 100000 in
theorem slotPairs_disj {M : LinkCode} (t : M.Triangle) : (slotPairs t).Pairwise Disj := by
  have key : slotPairsF.Pairwise
      (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
    unfold slotPairsF
    decide
  refine List.pairwise_map.2 (key.imp fun h => ?_)
  have hi := loc_inj t
  exact ⟨hi.ne h.1, hi.ne h.2.1, hi.ne h.2.2.1, hi.ne h.2.2.2⟩

theorem slotPairs_ne {M : LinkCode} (t : M.Triangle) : ∀ p ∈ slotPairs t, p.1 ≠ p.2 := by
  have key : ∀ p ∈ slotPairsF, p.1 ≠ p.2 := by
    simp only [slotPairsF, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    decide
  simp only [slotPairs, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact (loc_inj t).ne (key p hp)

theorem next_r3_conj (s : OCode) (t : s.M.Triangle) :
    (P6.r3Code s t).next = prodSwaps (slotPairs t) * s.next * (prodSwaps (slotPairs t))⁻¹ := by
  rw [← slotPerm_eq]
  ext1 d
  exact P6.next_r3 s t d

/-- The third Reidemeister move keeps the first returns of the strand successor. -/
theorem fr_r3 (s : OCode) (t : s.M.Triangle) {B : s.Leg → Prop} {d d' : s.Leg} (hd' : ¬ B d')
    (hB : ∀ p ∈ slotPairs t, (B p.1 ∧ d ≠ p.1) ∨ (B p.2 ∧ d ≠ p.2)) {n : ℕ}
    (h : FR s.next B d d' n) : ∃ m, FR (P6.r3Code s t).next B d d' m := by
  rw [next_r3_conj]
  exact fr_list s.next hd' _ (slotPairs_adj s t) hB (slotPairs_disj t) n h

end P6B

namespace P6B

set_option linter.unusedSimpArgs false in
/-- The top crossings meet every slot pair; a leg there off the top strand is an under leg. -/
theorem pairs_top (s : OCode) (t : s.M.Triangle) (ht : t.Layered) :
    ∀ p ∈ slotPairs t, (p.1.1 ∈ P6.topS s t ∧ p.2.1 ∈ P6.topS s t) ∨
      (p.1.1 ∈ P6.topS s t ∧ p.1.2.val % 2 = 0) ∨
      (p.2.1 ∈ P6.topS s t ∧ p.2.2.val % 2 = 0) := by
  have lay : ∀ p q r : ZMod 4, ¬ ((q.val % 2 = 1 ∧ r.val % 2 = 1 ∧ p.val % 2 = 0) ∨
      (q.val % 2 = 0 ∧ r.val % 2 = 0 ∧ p.val % 2 = 1)) →
      ¬ (p.val % 2 = 1 ∧ q.val % 2 = 1) → ¬ (q.val % 2 = 0 ∧ r.val % 2 = 1) →
      p.val % 2 = 0 ∧ r.val % 2 = 0 := by decide
  have odd : ∀ a : ZMod 4, a.val % 2 = 1 → (a + 1).val % 2 = 0 ∧ (a + 3).val % 2 = 0 := by
    decide
  have even : ∀ a : ZMod 4, a.val % 2 = 0 → (a + 2).val % 2 = 0 := by decide
  have hxy := t.hxy
  have hyz := t.hyz
  have hzx := t.hzx
  have l0 := fun k => (P6.loc_eq t k).1
  have l1 := fun k => (P6.loc_eq t k).2.1
  have l2 := fun k => (P6.loc_eq t k).2.2
  simp only [slotPairs, slotPairsF, List.map_cons, List.map_nil, List.mem_cons,
    or_false, List.not_mem_nil]
  by_cases ha : t.p.val % 2 = 1 ∧ t.q.val % 2 = 1
  · have h1 := odd _ ha.1
    have h2 := odd _ ha.2
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [l0, l1, l2, P6.topS, ha, hxy, hxy.symm, hyz, hyz.symm, hzx, hzx.symm, h1, h2]
  by_cases hb : t.q.val % 2 = 0 ∧ t.r.val % 2 = 1
  · have h1 := even _ hb.1
    have h2 := odd _ hb.2
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [l0, l1, l2, P6.topS, ha, hb, hxy, hxy.symm, hyz, hyz.symm, hzx, hzx.symm, h1, h2]
  · obtain ⟨hp, hr⟩ := lay _ _ _ ht ha hb
    have h1 := even _ hp
    have h2 := even _ hr
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [l0, l1, l2, P6.topS, ha, hb, hxy, hxy.symm, hyz, hyz.symm, hzx, hzx.symm, h1, h2,
        hp, hr]

theorem hB_of (s : OCode) (t : s.M.Triangle) (ht : t.Layered) (d : s.Leg)
    (hd : d.1 ∈ P6.topS s t → d.2.val % 2 = 1) :
    ∀ p ∈ slotPairs t, (p.1.1 ∈ P6.topS s t ∧ d ≠ p.1) ∨ (p.2.1 ∈ P6.topS s t ∧ d ≠ p.2) := by
  intro p hp
  rcases pairs_top s t ht p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases e : d = p.1
    · right; exact ⟨h2, by rw [e]; exact slotPairs_ne t p hp⟩
    · left; exact ⟨h1, e⟩
  · left
    refine ⟨h1, fun e => ?_⟩
    have := hd (e ▸ h1)
    rw [e] at this
    omega
  · right
    refine ⟨h1, fun e => ?_⟩
    have := hd (e ▸ h1)
    rw [e] at this
    omega

end P6B

namespace P6B

theorem mark_some_emb (c : OCode) (A : c.Arc) (j : ℕ) (hj : j ≤ 4 * c.card) (hL : A.len ≤ j)
    (hj1 : (A.pass j).1 ∉ A.cross) (hmin : ∀ i, A.len ≤ i → i < j → (A.pass i).1 ∈ A.cross) :
    A.mark.map (P6.emb c A.cross) = some (A.pass j) := by
  have hf : (List.range (4 * c.card + 1)).find?
      (fun j => decide (A.len ≤ j ∧ (A.pass j).1 ∉ A.cross)) = some j := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [hL, hj1], List.mem_range.2 (by omega), fun i hi => ?_⟩
    by_cases hLi : A.len ≤ i
    · simp [hmin i hLi hi]
    · simp [hLi]
  unfold OCode.Arc.mark
  rw [hf]
  simp only [dif_neg hj1, Option.map_some]
  rfl

theorem mark_none_emb (c : OCode) (A : c.Arc)
    (h : ∀ j, A.len ≤ j → (A.pass j).1 ∈ A.cross) : A.mark.map (P6.emb c A.cross) = none := by
  have hf : (List.range (4 * c.card + 1)).find?
      (fun j => decide (A.len ≤ j ∧ (A.pass j).1 ∉ A.cross)) = none :=
    List.find?_eq_none.2 fun j _ => by
      by_cases hL : A.len ≤ j
      · simp [h j hL]
      · simp [hL]
  unfold OCode.Arc.mark
  rw [hf]
  rfl

theorem fr_bound (c : OCode) {B : c.Leg → Prop} {a d' : c.Leg} {n : ℕ}
    (h : FR c.next B a d' n) (ha : B a) (hd' : ¬ B d') : n + 1 ≤ 4 * c.card := by
  have hp := P6.period_le c a
  have hper := P6.pow_period c a
  by_contra hlt
  set m := Function.minimalPeriod c.next a
  have h1 : (c.next ^ (n + 1)) a = d' := by rw [Equiv.Perm.coe_pow]; exact h.1
  have hpos := P6.period_pos c a
  have h2 : (c.next ^ (n + 1 - m)) a = d' := by
    rw [← h1, ← hper, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hper]
  rcases Nat.eq_zero_or_pos (n + 1 - m) with h0 | h0
  · rw [h0, pow_zero] at h2
    exact hd' (h2 ▸ ha)
  · have := h.2 (n - m) (by omega)
    rw [← Equiv.Perm.coe_pow, show n - m + 1 = n + 1 - m by omega, h2] at this
    exact hd' this

section orbits

variable {X : Type*} [Finite X]

omit [Finite X] in
theorem orb_eq (W N : Equiv.Perm X) (B : X → Prop) (h : ∀ x, B x → W x = N x) (d : X)
    (hd : ∀ k : ℕ, B ((W ^ k) d)) (k : ℕ) : (W ^ k) d = (N ^ k) d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
      h _ (hd k), ih]

theorem allB_iff (W : Equiv.Perm X) (B : X → Prop) (d : X) :
    (∀ e, W.SameCycle d e → B e) ↔ ∀ k : ℕ, B ((W ^ k) d) :=
  ⟨fun h k => h _ ⟨k, by rw [zpow_natCast]⟩, fun h e he => by
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    exact h k⟩

theorem sameCycle_of_allB (W N : Equiv.Perm X) (B : X → Prop) (h : ∀ x, B x → W x = N x)
    (d e : X) (hd : ∀ k : ℕ, B ((W ^ k) d)) : W.SameCycle d e ↔ N.SameCycle d e := by
  have hk := orb_eq W N B h d hd
  constructor
  · intro he
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, hk]⟩
  · intro he
    obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
    exact ⟨k, by rw [zpow_natCast, hk]⟩

theorem allB_congr (W N : Equiv.Perm X) (B : X → Prop) (h : ∀ x, B x → W x = N x) (d : X) :
    (∀ e, W.SameCycle d e → B e) ↔ (∀ e, N.SameCycle d e → B e) := by
  rw [allB_iff, allB_iff]
  constructor
  · intro hd k
    rw [← orb_eq W N B h d hd k]
    exact hd k
  · intro hd k
    rw [← orb_eq N W B (fun x hx => (h x hx).symm) d hd k]
    exact hd k

end orbits

/-- The loops of an erasure are the strand cycles inside the erased crossings. -/
theorem loopOrbits_next (c : OCode) (S : Finset c.M.C) :
    c.M.loopOrbits S (fun d => (d.1, d.2 + 2)) =
      ((Finset.univ.filter fun d : c.Leg => ∀ e, c.next.SameCycle d e → e.1 ∈ S).image
        fun d => Finset.univ.filter fun e => c.next.SameCycle d e).card := by
  unfold LinkCode.loopOrbits
  have hWN : ∀ x : c.Leg, x.1 ∈ S → c.M.walk S (fun d => (d.1, d.2 + 2)) x = c.next x :=
    fun x hx => by
      rw [LinkCode.walk_apply, LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_erase _ _) _ hx]
      rfl
  rw [Finset.filter_congr (fun d _ => allB_congr _ _ (fun x : c.Leg => x.1 ∈ S) hWN d)]
  congr 1
  refine Finset.image_congr fun d hd => ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hd
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact sameCycle_of_allB _ _ (fun x : c.Leg => x.1 ∈ S) hWN d e
    ((allB_iff _ _ d).1 ((allB_congr _ _ (fun x : c.Leg => x.1 ∈ S) hWN d).2 hd))

theorem count_congr {X : Type*} [Fintype X] [DecidableEq X] (N₁ N₂ : Equiv.Perm X)
    (P : X → Prop) [DecidablePred P] (h : ∀ d e, N₁.SameCycle d e ↔ N₂.SameCycle d e) :
    ((Finset.univ.filter fun d => ∀ e, N₁.SameCycle d e → P e).image
      fun d => Finset.univ.filter fun e => N₁.SameCycle d e).card =
    ((Finset.univ.filter fun d => ∀ e, N₂.SameCycle d e → P e).image
      fun d => Finset.univ.filter fun e => N₂.SameCycle d e).card := by
  simp only [h]

theorem loopOrbits_r3 (s : OCode) (t : s.M.Triangle) (S : Finset s.M.C) :
    (P6.r3Code s t).M.loopOrbits S (fun d => (d.1, d.2 + 2)) =
      s.M.loopOrbits S (fun d => (d.1, d.2 + 2)) := by
  rw [loopOrbits_next (P6.r3Code s t) S, loopOrbits_next s S]
  exact count_congr (X := s.Leg) _ _ (fun e => e.1 ∈ S) (P6.sameCycle_r3 s t)

end P6B

namespace P6B

theorem fr_of_erase (c : OCode) (S : Finset c.M.C) (e : (c.erase S).Leg) :
    ∃ n, FR c.next (fun x => x.1 ∈ S) (P6.emb c S e) (P6.emb c S ((c.erase S).next e)) n := by
  obtain ⟨n, hn, hk⟩ := P6.erase_next c S e
  exact ⟨n, by rw [← Equiv.Perm.coe_pow]; exact hn.symm, fun k hk' => by
    rw [← Equiv.Perm.coe_pow]; exact hk k hk'⟩

/-- Erasing the top crossings: the strand successor is the same before and after the move. -/
theorem erase_next_r3 (s : OCode) (t : s.M.Triangle) (ht : t.Layered) (S : Finset s.M.C)
    (hS : S = P6.topS s t) (e : (s.erase S).Leg) :
    P6.emb (P6.r3Code s t) S (((P6.r3Code s t).erase S).next e) =
      P6.emb s S ((s.erase S).next e) := by
  obtain ⟨n, h1⟩ := fr_of_erase s S e
  obtain ⟨n', h2⟩ := fr_of_erase (P6.r3Code s t) S e
  subst hS
  obtain ⟨m, hm⟩ := fr_r3 s t ((s.erase _).next e).1.2 (hB_of s t ht _ fun h => absurd h e.1.2) h1
  exact fr_unique h2 hm (((P6.r3Code s t).erase _).next e).1.2 ((s.erase _).next e).1.2

theorem alpha_next (c : OCode) (d : c.Leg) : c.M.α d = c.next (d.1, d.2 + 2) := by
  rw [P6.next_apply]
  simp only [add_assoc]
  rw [show (2 + 2 : ZMod 4) = 0 by decide, add_zero]

/-- Erasing the top crossings before and after the move gives the same code. -/
theorem eraseIso_r3 (s : OCode) (t : s.M.Triangle) (ht : t.Layered) (S S' : Finset s.M.C)
    (hS : S = P6.topS s t) (hSS : S' = S) :
    ∃ i : OIso (s.erase S).o ((P6.r3Code s t).erase S').o,
      ∀ c, (i.e c).1 = c.1 ∧ i.r c = 0 := by
  subst hSS
  refine ⟨OIso.ofLegEquiv (Equiv.refl _) (fun d => ?_) (fun _ _ => rfl) (fun _ => Or.inl rfl)
    ?_ (fun _ => rfl), fun _ => ⟨rfl, rfl⟩⟩
  · exact (alpha_next ((P6.r3Code s t).erase S') d).trans ((P6.emb_inj _ _
      (erase_next_r3 s t ht S' hS (d.1, d.2 + 2))).trans (alpha_next (s.erase S') d).symm)
  · show s.M.free + s.M.loopOrbits S' _ / 2 =
      s.M.free + (P6.r3Code s t).M.loopOrbits S' _ / 2
    rw [loopOrbits_r3]

theorem overIn_odd (c : OCode) (x : c.M.C) : (c.overIn x).2.val % 2 = 1 := by
  unfold OCode.overIn
  split_ifs
  · exact (by decide : (3 : ZMod 4).val % 2 = 1)
  · exact (by decide : (1 : ZMod 4).val % 2 = 1)

theorem topS_two (s : OCode) (t : s.M.Triangle) :
    ∃ c₁ c₂, c₁ ≠ c₂ ∧ P6.topS s t = {c₁, c₂} := by
  unfold P6.topS
  split_ifs
  · exact ⟨_, _, t.hxy, rfl⟩
  · exact ⟨_, _, t.hyz, rfl⟩
  · exact ⟨_, _, t.hzx, rfl⟩

theorem ne_of_pair (s : OCode) (t : s.M.Triangle) {u v : s.M.C}
    (h : ({u, v} : Finset s.M.C) = P6.topS s t) : u ≠ v := by
  obtain ⟨c₁, c₂, hc, hT⟩ := topS_two s t
  rintro rfl
  have h1 : c₁ ∈ ({u, u} : Finset s.M.C) := by rw [h, hT]; simp
  have h2 : c₂ ∈ ({u, u} : Finset s.M.C) := by rw [h, hT]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at h1 h2
  exact hc (h1.trans h2.symm)

/-- The marks of the two-pass top arcs before and after the move agree. -/
theorem mark_r3 (s : OCode) (t : s.M.Triangle) (ht : t.Layered) (u v u' v' : s.M.C)
    (huv : ({u, v} : Finset s.M.C) = P6.topS s t)
    (huv' : ({u', v'} : Finset s.M.C) = P6.topS s t)
    (h : s.next (s.overIn u) = s.overIn v)
    (h' : (P6.r3Code s t).next ((P6.r3Code s t).overIn u') = (P6.r3Code s t).overIn v') :
    (P6.overArc2 s u).mark.map (P6.emb s (P6.overArc2 s u).cross) =
      (P6.overArc2 (P6.r3Code s t) u').mark.map
        (P6.emb (P6.r3Code s t) (P6.overArc2 (P6.r3Code s t) u').cross) := by
  have hA := (P6.overArc2_cross s u v h).trans huv
  have hA' := (P6.overArc2_cross (P6.r3Code s t) u' v' h').trans huv'
  have hne' := ne_of_pair s t huv'
  have hmem : ∀ c, (c = u ∨ c = v) → c ∈ P6.topS s t := fun c hc => by
    rw [← huv]; rcases hc with rfl | rfl <;> simp
  have ha : (s.overIn u).1 ∈ P6.topS s t := by rw [P6.overIn_fst]; exact hmem u (Or.inl rfl)
  have hb : (s.overIn v).1 ∈ P6.topS s t := by rw [P6.overIn_fst]; exact hmem v (Or.inr rfl)
  have hu' : u' = u ∨ u' = v := by
    have : u' ∈ ({u, v} : Finset s.M.C) := by rw [huv, ← huv']; simp
    simpa using this
  have hv' : v' = u ∨ v' = v := by
    have : v' ∈ ({u, v} : Finset s.M.C) := by rw [huv, ← huv']; simp
    simpa using this
  have hv'T : (s.overIn v').1 ∈ P6.topS s t := by
    rw [P6.overIn_fst]; exact hmem v' hv'
  have ha' : u' = u ∨ (u' = v ∧ (P6.r3Code s t).next (s.overIn v) = s.overIn u) := by
    rcases hu' with rfl | rfl
    · exact Or.inl rfl
    · rcases hv' with rfl | rfl
      · exact Or.inr ⟨rfl, h'⟩
      · exact absurd rfl hne'
  have hsc : s.next.SameCycle (s.overIn u) (s.overIn u') := by
    rcases ha' with rfl | ⟨rfl, _⟩
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1, by rw [zpow_one]; exact h⟩
  have ha'T : (s.overIn u').1 ∈ P6.topS s t := by
    rcases ha' with rfl | ⟨rfl, _⟩
    · exact ha
    · exact hb
  by_cases hex : ∃ j, ((s.next ^ j) (s.overIn u)).1 ∉ P6.topS s t
  · obtain ⟨j, hj, hmin⟩ : ∃ j, ((s.next ^ j) (s.overIn u)).1 ∉ P6.topS s t ∧
        ∀ i < j, ((s.next ^ i) (s.overIn u)).1 ∈ P6.topS s t :=
      ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
    have hj0 : j ≠ 0 := by rintro rfl; exact hj ha
    have hj1 : j ≠ 1 := by rintro rfl; rw [pow_one] at hj; exact hj (h ▸ hb)
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have hfr : FR s.next (fun x => x.1 ∈ P6.topS s t) (s.overIn u)
        ((s.next ^ (n + 1)) (s.overIn u)) n :=
      ⟨by rw [← Equiv.Perm.coe_pow], fun k hk => by
        rw [← Equiv.Perm.coe_pow]; exact hmin (k + 1) (by omega)⟩
    have mA := mark_some_emb s (P6.overArc2 s u) (n + 1) (fr_bound s hfr ha hj)
      (show 2 ≤ n + 1 by omega) (by rw [hA]; exact hj)
      (fun i _ hi => by rw [hA]; exact hmin i hi)
    obtain ⟨m, hm⟩ := fr_r3 s t hj (hB_of s t ht _ fun _ => overIn_odd s u) hfr
    obtain ⟨m', hm'⟩ : ∃ m', FR (P6.r3Code s t).next (fun x => x.1 ∈ P6.topS s t)
        (s.overIn u') ((s.next ^ (n + 1)) (s.overIn u)) m' := by
      rcases ha' with rfl | ⟨rfl, hb'⟩
      · exact ⟨m, hm⟩
      · exact ⟨m + 1, fr_cons hb' ha hm⟩
    have hm0 : m' ≠ 0 := by
      rintro rfl
      have e : (P6.r3Code s t).next (s.overIn u') = _ := hm'.1
      exact hj (by rw [← h'.symm.trans e]; exact hv'T)
    have hpass : (P6.overArc2 (P6.r3Code s t) u').pass (m' + 1) =
        (s.next ^ (n + 1)) (s.overIn u) := by
      show ((P6.r3Code s t).next ^ (m' + 1)) (s.overIn u') = _
      rw [Equiv.Perm.coe_pow]; exact hm'.1
    have mA' := mark_some_emb (P6.r3Code s t) (P6.overArc2 (P6.r3Code s t) u') (m' + 1)
      (fr_bound (P6.r3Code s t) hm' ha'T hj) (show 2 ≤ m' + 1 by omega)
      (by rw [hA', hpass]; exact hj)
      (fun i hi1 hi2 => by
        rw [hA']
        have hi1' : 2 ≤ i := hi1
        have := hm'.2 (i - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i), ← Equiv.Perm.coe_pow] at this
        exact this)
    rw [mA, mA', hpass]
    rfl
  · push Not at hex
    refine (mark_none_emb s _ (fun j _ => by rw [hA]; exact hex j)).trans
      (mark_none_emb (P6.r3Code s t) _ (fun j _ => ?_)).symm
    rw [hA']
    have h1 : (P6.r3Code s t).next.SameCycle (s.overIn u')
        (((P6.r3Code s t).next ^ j) (s.overIn u')) := ⟨j, by rw [zpow_natCast]⟩
    obtain ⟨k, hk⟩ := (hsc.trans ((P6.sameCycle_r3 s t _ _).1 h1)).exists_nat_pow_eq
    show (((P6.r3Code s t).next ^ j) (s.overIn u')).1 ∈ _
    rw [← hk]
    exact hex k

end P6B

namespace P6

/-- Erasing the top strand commutes with the third Reidemeister move, marks included. -/
theorem r3_arcRel (s : OCode) (t : s.M.Triangle) (ht : t.Layered) (hs : s.M.Planar)
    (u v u' v' : s.M.C)
    (huv : ({u, v} : Finset s.M.C) = topS s t) (huv' : ({u', v'} : Finset s.M.C) = topS s t)
    (h : s.next (s.overIn u) = s.overIn v)
    (h' : (r3Code s t).next ((r3Code s t).overIn u') = (r3Code s t).overIn v') :
    s.ArcRel (r3Code s t) (overArc2 s u) (overArc2 (r3Code s t) u') := by
  have hA := (overArc2_cross s u v h).trans huv
  have hA' := (overArc2_cross (r3Code s t) u' v' h').trans huv'
  obtain ⟨i, hi⟩ := P6B.eraseIso_r3 s t ht _ _ hA (hA'.trans hA.symm)
  refine ⟨i, ?_⟩
  have hinj : Function.Injective (emb (r3Code s t) (overArc2 (r3Code s t) u').cross) :=
    fun x y hxy => emb_inj _ _ hxy
  apply Option.map_injective hinj
  rw [Option.map_map, ← P6B.mark_r3 s t ht u v u' v' huv huv' h h']
  congr 1
  funext d
  simp only [Function.comp, emb, (hi d.1).1, (hi d.1).2, add_zero]
  rfl

end P6

namespace P6

variable {P}

theorem r3_case (s : OCode) (t : s.M.Triangle) (x₁ y₁ : s.M.C) (i j i' j' : ZMod 4)
    (hne : x₁ ≠ y₁) (h : s.M.α (x₁, i) = (y₁, j)) (hi : i.val % 2 = 1) (hj : j.val % 2 = 1)
    (h' : (LinkCode.r3 t).α (y₁, i') = (x₁, j')) (hi' : i'.val % 2 = 1)
    (hj' : j'.val % 2 = 1) (hT : topS s t = {x₁, y₁}) :
    ∃ u v u' v' : s.M.C, u ≠ v ∧ u' ≠ v' ∧ ({u, v} : Finset s.M.C) = topS s t ∧
      ({u', v'} : Finset s.M.C) = topS s t ∧ s.next (s.overIn u) = s.overIn v ∧
      (r3Code s t).next ((r3Code s t).overIn u') = (r3Code s t).overIn v' := by
  obtain ⟨u, v, huv, hp, hn⟩ := pair_of_edge s _ _ _ _ hne h hi hj
  obtain ⟨u', v', huv', hp', hn'⟩ := pair_of_edge (r3Code s t) _ _ _ _ hne.symm h' hi' hj'
  refine ⟨u, v, u', v', huv, huv', hp.trans hT.symm, ?_, hn, hn'⟩
  rw [hT, Finset.pair_comm]
  exact hp'

/-- The top strand of a layered triangle is a top arc before and after the move. -/
theorem r3_top (s : OCode) (t : s.M.Triangle) (ht : t.Layered) :
    ∃ u v u' v' : s.M.C, u ≠ v ∧ u' ≠ v' ∧ ({u, v} : Finset s.M.C) = topS s t ∧
      ({u', v'} : Finset s.M.C) = topS s t ∧ s.next (s.overIn u) = s.overIn v ∧
      (r3Code s t).next ((r3Code s t).overIn u') = (r3Code s t).overIn v' := by
  have lay : ∀ p q r : ZMod 4, ¬ ((q.val % 2 = 1 ∧ r.val % 2 = 1 ∧ p.val % 2 = 0) ∨
      (q.val % 2 = 0 ∧ r.val % 2 = 0 ∧ p.val % 2 = 1)) →
      ¬ (p.val % 2 = 1 ∧ q.val % 2 = 1) → ¬ (q.val % 2 = 0 ∧ r.val % 2 = 1) →
      p.val % 2 = 0 ∧ r.val % 2 = 0 := by decide
  have par : ∀ a : ZMod 4, (a.val % 2 = 1 → (a + 2).val % 2 = 1) ∧
      (a.val % 2 = 0 → (a + 1).val % 2 = 1 ∧ (a - 1).val % 2 = 1 ∧ (a + 3).val % 2 = 1) := by
    decide
  have l0 := fun k => (loc_eq t k).1
  have l1 := fun k => (loc_eq t k).2.1
  have l2 := fun k => (loc_eq t k).2.2
  by_cases ha : t.p.val % 2 = 1 ∧ t.q.val % 2 = 1
  · have e' := r3α_loc t (1, 2) rfl
    rw [l1, show LinkCode.Triangle.innerF (1, 2) = (0, 2) by decide, l0] at e'
    exact r3_case s t _ _ _ _ _ _ t.hxy t.hp ha.1 ha.2 e' ((par _).1 ha.2) ((par _).1 ha.1)
      (by simp [topS, ha])
  by_cases hb : t.q.val % 2 = 0 ∧ t.r.val % 2 = 1
  · have e' := r3α_loc t (2, 2) rfl
    rw [l2, show LinkCode.Triangle.innerF (2, 2) = (1, 1) by decide, l1] at e'
    exact r3_case s t _ _ _ _ _ _ t.hyz t.hq ((par _).2 hb.1).2.1 hb.2 e' ((par _).1 hb.2)
      ((par _).2 hb.1).1 (by simp [topS, hb])
  · obtain ⟨hp, hr⟩ := lay _ _ _ ht ha hb
    have e' := r3α_loc t (0, 3) rfl
    rw [l0, show LinkCode.Triangle.innerF (0, 3) = (2, 1) by decide, l2] at e'
    exact r3_case s t _ _ _ _ _ _ t.hzx t.hr ((par _).2 hr).2.1 ((par _).2 hp).1 e'
      ((par _).2 hp).2.2 ((par _).2 hr).1 (by simp [topS, ha, hb])

end P6

/-- Oriented isomorphism invariance. -/
theorem value_oiso (ih : ∀ n, P.IH n) (s t : OCode) (hs : s.M.Planar) (ht : t.M.Planar)
    (e : OIso s.o t.o) : P.value s = P.value t :=
  P.value_oiso_lt (ih (s.card + 1)) s t (Nat.lt_succ_self _) hs ht e

/-- A curl contributes `a ^ ε`. -/
theorem value_curl (ih : ∀ n, P.IH n) (s : OCode) (x : s.M.C) (k : ZMod 4)
    (hs : s.M.Planar) (he : (s.erase {x}).M.Planar) (hx : s.M.α (x, k) = (x, k + 1)) :
    P.value s = ((P.a ^ (s.sign x : ℤ) : Rˣ) : R) * P.value (s.erase {x}) := by
  have hc := P6.overArc_cross s x
  have key := P6.norm_erase_top ih s _ (P6.overArc_top s x) hs (by rw [hc]; exact he)
  rw [hc] at key
  rw [P6.value_of_norm s _ key, P6.sw_erase s {x}, Finset.filter_singleton,
    if_pos (P6.self_curl s x k hx), Finset.sum_singleton, add_sub_cancel_right]

/-- A bigon can be erased. -/
theorem value_bigon (ih : ∀ n, P.IH n) (s : OCode) (x y : s.M.C) (k l : ZMod 4)
    (hs : s.M.Planar) (he : (s.erase {x, y}).M.Planar) (hxy : x ≠ y)
    (h₁ : s.M.α (x, k) = (y, l)) (h₂ : s.M.α (x, k + 1) = (y, l - 1))
    (hkl : (k - l).val % 2 = 0) : P.value s = P.value (s.erase {x, y}) := by
  have par : ∀ k l : ZMod 4, (k - l).val % 2 = 0 →
      (k.val % 2 = 0 → l.val % 2 = 0 ∧ (k + 1).val % 2 = 1 ∧ (l - 1).val % 2 = 1) ∧
      (k.val % 2 = 1 → l.val % 2 = 1 ∧ (k + 1).val % 2 = 0 ∧ (l - 1).val % 2 = 0) := by
    decide
  have e1 := P6.sameCycle_edge s x y k l h₁
  have e2 := P6.sameCycle_edge s x y (k + 1) (l - 1) h₂
  obtain ⟨u, v, huv, hpair, hnext⟩ : ∃ u v : s.M.C, u ≠ v ∧
      ({u, v} : Finset s.M.C) = {x, y} ∧ s.next (s.overIn u) = s.overIn v := by
    have hov : ∀ i j : ZMod 4, s.M.α (x, i) = (y, j) → i.val % 2 = 1 → j.val % 2 = 1 →
        ∃ u v : s.M.C, u ≠ v ∧ ({u, v} : Finset s.M.C) = {x, y} ∧
          s.next (s.overIn u) = s.overIn v := by
      intro i j h hi hj
      rcases P6.next_edge s x y i j h with h' | h'
      · rw [P6.incAt_odd s x i hi, P6.incAt_odd s y j hj] at h'
        exact ⟨x, y, hxy, rfl, h'⟩
      · rw [P6.incAt_odd s x i hi, P6.incAt_odd s y j hj] at h'
        exact ⟨y, x, hxy.symm, Finset.pair_comm _ _, h'⟩
    rcases P6.parity k with hk | hk
    · obtain ⟨_, h1, h2⟩ := (par k l hkl).1 hk
      exact hov _ _ h₂ h1 h2
    · exact hov _ _ h₁ hk ((par k l hkl).2 hk).1
  have hc := P6.overArc2_cross s u v hnext
  rw [hpair] at hc
  have key := P6.norm_erase_top ih s _ (P6.overArc2_top s u v huv hnext) hs
    (by rw [hc]; exact he)
  rw [hc] at key
  have hself : s.Self x ↔ s.Self y := by
    unfold OCode.Self
    rcases P6.parity k with hk | hk
    · obtain ⟨hl, h1, h2⟩ := (par k l hkl).1 hk
      rw [P6.incAt_even s x k hk, P6.incAt_even s y l hl] at e1
      rw [P6.incAt_odd s x _ h1, P6.incAt_odd s y _ h2] at e2
      exact ⟨fun h => (e1.symm.trans h).trans e2, fun h => (e1.trans h).trans e2.symm⟩
    · obtain ⟨hl, h1, h2⟩ := (par k l hkl).2 hk
      rw [P6.incAt_odd s x k hk, P6.incAt_odd s y l hl] at e1
      rw [P6.incAt_even s x _ h1, P6.incAt_even s y _ h2] at e2
      exact ⟨fun h => (e2.symm.trans h).trans e1, fun h => (e2.trans h).trans e1.symm⟩
  have hsign : (s.sign y : ℤ) = - (s.sign x : ℤ) := by
    rw [P6.sign_eq_sgnF, P6.sign_eq_sgnF]
    refine P6.sgnF_bigon _ _ _ _ k l hkl ?_ ?_
    · rw [← P6.out_crossF, ← P6.out_crossF, ← h₁, s.o.edge]
    · rw [← P6.out_crossF, ← P6.out_crossF, ← h₂, s.o.edge]
  have hsum : ∑ c ∈ ({x, y} : Finset s.M.C).filter s.Self, (s.sign c : ℤ) = 0 := by
    by_cases hX : s.Self x
    · rw [Finset.filter_true_of_mem (fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hX
        · rw [Finset.mem_singleton.1 hc]; exact hself.1 hX),
        Finset.sum_pair hxy, hsign, add_neg_cancel]
    · rw [Finset.filter_false_of_mem (fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hX
        · rw [Finset.mem_singleton.1 hc]; exact fun h => hX (hself.2 h)),
        Finset.sum_empty]
  rw [P6.value_of_norm s _ key, P6.sw_erase s {x, y}, hsum, zero_add, sub_self, zpow_zero,
    Units.val_one, one_mul]

/-- The third Reidemeister move on a layered triangle. -/
theorem value_r3 (ih : ∀ n, P.IH n) (s : OCode) (t : s.M.Triangle) (ht : t.Layered)
    (hs : s.M.Planar) (hr : (LinkCode.r3 t).Planar) :
    P.value s = P.value ⟨LinkCode.r3 t, s.o.r3 t⟩ := by
  obtain ⟨u, v, u', v', huv, huv', hT, hT', hn, hn'⟩ := P6.r3_top s t ht
  have key := (ih (s.card + 1)).top s (P6.r3Code s t) (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) hs hr _ _ (P6.overArc2_top s u v huv hn)
    (P6.overArc2_top (P6.r3Code s t) u' v' huv' hn')
    (P6.r3_arcRel s t ht hs u v u' v' hT hT' hn hn')
  rw [P6.value_of_norm _ _ key, P6.sw_r3 s t, sub_self, zpow_zero, Units.val_one, one_mul]

end Params

end Khovanov.Code
