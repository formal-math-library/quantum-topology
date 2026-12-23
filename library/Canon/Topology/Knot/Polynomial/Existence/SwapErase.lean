import Canon.Topology.Knot.Polynomial.Existence.SwapTerms

namespace Khovanov.Code.Params
open OCode LinkCode

variable {R : Type*} [CommRing R] (P : Params R)

namespace U1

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

end U1

namespace U1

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

end U1

namespace U1

variable {P}

/-- A top arc can be erased, up to the normalisation. -/
theorem norm_erase_top {n : ℕ} (ih : P.IH n) (s : OCode) (hlt : s.card < n) (A : s.Arc)
    (hA : A.IsTop) (hs : s.M.Planar) (he : (s.erase A.cross).M.Planar) :
    P.norm s = P.norm (s.erase A.cross) := by
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := closed_of_mark_none s A hA hm
    have := ih.ctop s hlt hs U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (s.erase A.cross).card < n := by
      show Fintype.card (s.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hlt
    let A' : (s.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (mem_cross _ A' c).1 hc; exact absurd hj (Nat.not_lt_zero _)
    refine ih.top s _ hlt hN' hs he A A' hA
      ⟨⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun c hc => absurd hc (hA'c c)⟩
      ⟨eraseNil _ A'.cross hA'c, ?_⟩
    · obtain ⟨j, hj⟩ := mark_some s A d hm
      show s.o.out (d.1.1, d.2) = false
      rw [hj]; exact (inc_pow s A.start j).2 hA.1.1
    · rw [hm, mark_len_zero _ A' rfl (hA'c _)]
      simp only [eraseNil, OIso.ofLegEquiv, Iso.ofLegEquiv, Option.map_some, A']
      exact congrArg some (Prod.ext rfl (add_zero d.2))

theorem pass_period (s : OCode) (A : s.Arc) (p : ℕ) :
    A.pass (p + Function.minimalPeriod s.next A.start) = A.pass p := by
  show (s.next ^ (p + _)) A.start = (s.next ^ p) A.start
  rw [pow_add, Equiv.Perm.mul_apply, pow_period]

theorem pass_add (s : OCode) (A : s.Arc) (k l : ℕ) :
    (s.next ^ k) (A.pass l) = A.pass (k + l) := by
  show (s.next ^ k) ((s.next ^ l) A.start) = (s.next ^ (k + l)) A.start
  rw [pow_add, Equiv.Perm.mul_apply]

/-- A bottom arc whose mark is `none` extends to a closed bottom arc with the same crossings,
started just after the arc. -/
theorem closed_of_mark_none_bot (s : OCode) (A : s.Arc) (hA : A.IsBottom) (h : A.mark = none) :
    ∃ U : s.Arc, U.IsBottom ∧ U.Closed ∧ U.cross = A.cross := by
  set m := Function.minimalPeriod s.next A.start with hm
  have hlen : A.len ≤ m := by
    by_contra hlt
    have := hA.1.2 m (by omega) 0 (by omega) (by
      show (s.next ^ m) A.start = (s.next ^ 0) A.start
      rw [pow_period, pow_zero]; rfl)
    exact absurd this (period_pos s A.start).ne'
  have hmpos := period_pos s A.start
  let U : s.Arc := ⟨A.pass A.len, m⟩
  have hU : ∀ k, U.pass k = A.pass (k + A.len) := fun k => pass_add s A k A.len
  have hper : ∀ p, A.pass (p + m) = A.pass p := pass_period s A
  have hcross : U.cross = A.cross := by
    ext c
    rw [mem_cross, mem_cross]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < m := hk
      rw [hU]
      by_cases hkl : k + A.len < m
      · exact (mem_cross s A _).1 (mark_none s A h _ (le_trans hkl.le (period_le s _))
          (by omega))
      · refine ⟨k + A.len - m, by omega, ?_⟩
        rw [← hper (k + A.len - m), Nat.sub_add_cancel (by omega)]
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j + m - A.len, show _ < m by omega, ?_⟩
      rw [hU, Nat.sub_add_cancel (by omega), hper]
  refine ⟨U, ⟨⟨(inc_pow s A.start _).2 hA.1.1, fun i hi j hj hij => ?_⟩, fun c hc => ?_⟩,
    ?_, hcross⟩
  · rw [hU, hU] at hij
    have e : A.pass (m - A.len + (i + A.len)) = A.pass (m - A.len + (j + A.len)) := by
      rw [← pass_add, hij, pass_add]
    rw [show m - A.len + (i + A.len) = i + m by omega,
      show m - A.len + (j + A.len) = j + m by omega, hper, hper] at e
    exact pow_inj s A.start hi hj e
  · rw [hcross] at hc
    obtain ⟨j, hj, hpj, hlt⟩ := hA.2 c hc
    refine ⟨j + m - A.len, show _ < m by omega, ?_, fun i hi hpi => ?_⟩
    · rw [hU, Nat.sub_add_cancel (by omega), hper, hpj]
    · have hi' : i < m := hi
      rw [hU] at hpi
      by_cases hp : i + A.len < m
      · omega
      · have := hlt (i + A.len - m) (by omega) (by
          rw [← hpi, ← hper (i + A.len - m), Nat.sub_add_cancel (by omega)])
        omega
  · show (s.next ^ m) (A.pass A.len) = A.pass A.len
    rw [pass_add, ← hper A.len, add_comm]

/-- A bottom arc can be erased, up to the normalisation. -/
theorem norm_erase_bot {n : ℕ} (ih : P.IH n) (s : OCode) (hlt : s.card < n) (A : s.Arc)
    (hA : A.IsBottom) (hs : s.M.Planar) (he : (s.erase A.cross).M.Planar) :
    P.norm s = P.norm (s.erase A.cross) := by
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := closed_of_mark_none_bot s A hA hm
    have := ih.cbot s hlt hs U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (s.erase A.cross).card < n := by
      show Fintype.card (s.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hlt
    let A' : (s.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (mem_cross _ A' c).1 hc; exact absurd hj (Nat.not_lt_zero _)
    refine ih.bot s _ hlt hN' hs he A A' hA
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

end U1

namespace U1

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

end U1

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace U1.Sm
open OCode

variable (s : OCode) (x : s.M.C)

/-- The flag of the oriented smoothing at `x`.

This namespace defines its own copies of `sb`, `tauF`, `tau`, `sig`, `emb` and `lift`, and
of their lemmas, instead of re-using those of `U0` in the imported module. The duplication
is internal to proofs and changes no statement. -/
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

/-- The incoming legs at `x` are its two passes. -/
theorem inc_at (d : s.Leg) (h : s.Inc d) (hd : d.1 = x) : d = s.underIn x ∨ d = s.overIn x := by
  rcases inc_cases s d h with h' | h' <;> rw [hd] at h' <;> simp [h']

/-- An arc avoiding `x`, as an arc of the smoothing at `x`. -/
def liftArc (B : s.Arc) (h : B.start.1 ≠ x) : (s.smooth x).Arc := ⟨lift s x B.start h, B.len⟩

theorem liftArc_pass (B : s.Arc) (h : B.start.1 ≠ x) :
    ∀ j, (∀ i ≤ j, (B.pass i).1 ≠ x) → emb s x ((liftArc s x B h).pass j) = B.pass j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := liftArc_pass B h j (fun i hi => hj i (by omega))
    have e : (liftArc s x B h).pass j = lift s x (B.pass j) (hj j (by omega)) :=
      emb_inj s x (by rw [ih]; rfl)
    have hn : sig s x (B.pass j) = B.pass (j + 1) := by
      rw [sig_ne s x _ (hj j (by omega))]
      show s.next ((s.next ^ j) B.start) = (s.next ^ (j + 1)) B.start
      rw [pow_succ', Equiv.Perm.mul_apply]
    have h' : (sig s x (B.pass j)).1 ≠ x := by rw [hn]; exact hj (j + 1) le_rfl
    show emb s x (((s.smooth x).next ^ (j + 1)) (liftArc s x B h).start) = _
    rw [pow_succ', Equiv.Perm.mul_apply]
    change emb s x ((s.smooth x).next ((liftArc s x B h).pass j)) = _
    rw [e, next_lift s x _ _ h', emb_lift, hn]

variable {s x}

theorem pass_ne (B : s.Arc) (hx : x ∉ B.cross) (j : ℕ) (hj : j < B.len) : (B.pass j).1 ≠ x :=
  fun h => hx ((U1.mem_cross s B x).2 ⟨j, hj, h⟩)

theorem start_ne (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) : B.start.1 ≠ x :=
  pass_ne B hx 0 hlen

theorem liftArc_pass_lt (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) (j : ℕ)
    (hj : j < B.len) : emb s x ((liftArc s x B (start_ne B hx hlen)).pass j) = B.pass j :=
  liftArc_pass s x B _ j fun i hi => pass_ne B hx i (by omega)

theorem mem_liftArc_cross (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len)
    (c : (s.smooth x).M.C) : c ∈ (liftArc s x B (start_ne B hx hlen)).cross ↔ c.1 ∈ B.cross := by
  rw [U1.mem_cross, U1.mem_cross]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [← liftArc_pass_lt B hx hlen j hj]; rfl⟩
  · rintro ⟨j, hj, hc⟩
    refine ⟨j, hj, Subtype.ext ?_⟩
    rw [← hc, ← liftArc_pass_lt B hx hlen j hj]; rfl

theorem liftArc_ok (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.OK) :
    (liftArc s x B (start_ne B hx hlen)).OK :=
  ⟨hB.1, fun i hi j hj hij => hB.2 i hi j hj (by
    rw [← liftArc_pass_lt B hx hlen i hi, ← liftArc_pass_lt B hx hlen j hj, hij])⟩

theorem liftArc_top (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.IsTop) :
    (liftArc s x B (start_ne B hx hlen)).IsTop := by
  refine ⟨liftArc_ok B hx hlen hB.1, fun c hc => ?_⟩
  obtain ⟨i, hi, hpi, hlt⟩ := hB.2 c.1 ((mem_liftArc_cross B hx hlen c).1 hc)
  refine ⟨i, hi, emb_inj s x (by rw [liftArc_pass_lt B hx hlen i hi, emb_overIn, hpi]),
    fun j hj hpj => hlt j hj ?_⟩
  rw [← liftArc_pass_lt B hx hlen j hj, hpj, emb_underIn]

theorem liftArc_bot (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.IsBottom) :
    (liftArc s x B (start_ne B hx hlen)).IsBottom := by
  refine ⟨liftArc_ok B hx hlen hB.1, fun c hc => ?_⟩
  obtain ⟨j, hj, hpj, hlt⟩ := hB.2 c.1 ((mem_liftArc_cross B hx hlen c).1 hc)
  refine ⟨j, hj, emb_inj s x (by rw [liftArc_pass_lt B hx hlen j hj, emb_underIn, hpj]),
    fun i hi hpi => hlt i hi ?_⟩
  rw [← liftArc_pass_lt B hx hlen i hi, hpi, emb_overIn]

/-- Every pass of a closed arc lies at one of its crossings. -/
theorem closed_mem (B : s.Arc) (hC : B.Closed) (hlen : 0 < B.len) :
    ∀ k, (B.pass k).1 ∈ B.cross := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < B.len
    · exact (U1.mem_cross s B _).2 ⟨k, hk, rfl⟩
    · have e : B.pass k = B.pass (k - B.len) := by
        have := U1.pass_add s B (k - B.len) B.len
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [← this, hC]; rfl
      rw [e]; exact ih _ (by omega)

theorem sig_pow_closed (B : s.Arc) (hC : B.Closed) (hlen : 0 < B.len) (hx : x ∉ B.cross) :
    ∀ k, (sig s x ^ k) B.start = (s.next ^ k) B.start
  | 0 => rfl
  | k + 1 => by
    have hk : ((s.next ^ k) B.start).1 ≠ x := fun h => hx (h ▸ closed_mem B hC hlen k)
    rw [pow_succ', Equiv.Perm.mul_apply, sig_pow_closed B hC hlen hx k,
      sig_ne s x _ hk, pow_succ',
      Equiv.Perm.mul_apply]

theorem sc_closed (B : s.Arc) (hC : B.Closed) (hlen : 0 < B.len) (hx : x ∉ B.cross)
    (q : s.Leg) : (sig s x).SameCycle B.start q ↔ s.next.SameCycle B.start q := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    rw [sig_pow_closed B hC hlen hx]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    rw [← sig_pow_closed B hC hlen hx]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

theorem sc_closed' (B : s.Arc) (hC : B.Closed) (hlen : 0 < B.len) (hx : x ∉ B.cross)
    (p q : s.Leg) (hp : s.next.SameCycle B.start p) :
    (sig s x).SameCycle p q ↔ s.next.SameCycle p q := by
  have hp' := (sc_closed B hC hlen hx p).2 hp
  constructor
  · intro h
    exact hp.symm.trans ((sc_closed B hC hlen hx q).1 (hp'.trans h))
  · intro h
    exact hp'.symm.trans ((sc_closed B hC hlen hx q).2 (hp.trans h))

/-- Off a closed arc avoiding `x`, self-crossings at the arc are unchanged by smoothing `x`. -/
theorem self_closed (B : s.Arc) (hB : B.OK) (hC : B.Closed) (hlen : 0 < B.len)
    (hx : x ∉ B.cross) (c : (s.smooth x).M.C) (hc : c.1 ∈ B.cross) :
    (s.smooth x).Self c ↔ s.Self c.1 := by
  rw [self_smooth]
  unfold OCode.Self
  obtain ⟨j, hj, hjc⟩ := (U1.mem_cross s B _).1 hc
  have hinc : s.Inc (B.pass j) := (U1.inc_pow s B.start j).2 hB.1
  have hsc : s.next.SameCycle B.start (B.pass j) :=
    Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  rcases inc_cases s _ hinc with h | h <;> rw [hjc] at h <;> rw [h] at hsc
  · exact sc_closed' B hC hlen hx _ _ hsc
  · rw [Equiv.Perm.sameCycle_comm, sc_closed' B hC hlen hx _ _ hsc,
      Equiv.Perm.sameCycle_comm]

/-- In a code with two strand cycles, two passes on different cycles meet every cycle. -/
theorem two_cycles (h2 : s.ncycles = 2) (u o v : s.Leg) (hu : s.Inc u) (ho : s.Inc o)
    (hv : s.Inc v) (huo : ¬ s.next.SameCycle u o) :
    s.next.SameCycle u v ∨ s.next.SameCycle o v := by
  by_contra hcon
  push Not at hcon
  have key : ∀ a b : s.Leg, (Finset.univ.filter fun e => s.next.SameCycle a e) =
      (Finset.univ.filter fun e => s.next.SameCycle b e) → s.next.SameCycle a b := by
    intro a b hab
    have : b ∈ Finset.univ.filter fun e => s.next.SameCycle b e := by
      simp [Equiv.Perm.SameCycle.refl]
    rw [← hab] at this
    simpa using this
  have h3 : 2 < s.ncycles := by
    unfold OCode.ncycles
    rw [Finset.two_lt_card]
    refine ⟨_, Finset.mem_image_of_mem _ (by simpa using hu), _,
      Finset.mem_image_of_mem _ (by simpa using ho), _,
      Finset.mem_image_of_mem _ (by simpa using hv), fun h => huo (key _ _ h),
      fun h => hcon.1 (key _ _ h), fun h => hcon.2 (key _ _ h)⟩
  omega

/-- Smoothing a crossing between the two strand cycles leaves one cycle: every crossing
becomes a self-crossing. -/
theorem self_merge (h2 : s.ncycles = 2) (hx : ¬ s.Self x) (c : (s.smooth x).M.C) :
    (s.smooth x).Self c := by
  set u := s.underIn x
  set o := s.overIn x
  have hu : s.Inc u := P5B.inc_underIn s x
  have ho : s.Inc o := P5B.inc_overIn s x
  obtain ⟨tu, tov, -, -⟩ := tau_local s x
  have su : sig s x u = s.next o := by
    show s.next (tau s x u) = _; rw [tu]
  have so : sig s x o = s.next u := by
    show s.next (tau s x o) = _; rw [tov]
  have hux : ¬ s.next.SameCycle u o := hx
  have step : ∀ w, s.Inc w → w ≠ u → w ≠ o → sig s x w = s.next w := fun w hw h1 h2 =>
    sig_ne s x w fun h => by rcases inc_at s x w hw h with h' | h' <;> contradiction
  have S1 : ∀ j, 1 ≤ j → (sig s x).SameCycle u ((s.next ^ j) o) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => rw [pow_one, ← su]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    | succ j _ ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hw : (s.next ^ j) o = o
      · rw [hw, ← su]; exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
      · have hwu : (s.next ^ j) o ≠ u := fun h => hux (by
          rw [← h]; exact (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)).symm)
        rw [← step _ ((U1.inc_pow s o j).2 ho) hwu hw]
        exact Equiv.Perm.sameCycle_apply_right.2 ih
  have S0 : (sig s x).SameCycle u o := by
    have := S1 (orderOf s.next) (orderOf_pos _)
    rwa [pow_orderOf_eq_one] at this
  have S2 : ∀ j, (sig s x).SameCycle u ((s.next ^ j) u) := by
    intro j
    induction j with
    | zero => exact .refl _ _
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hw : (s.next ^ j) u = u
      · rw [hw, ← so]; exact Equiv.Perm.sameCycle_apply_right.2 S0
      · have hwo : (s.next ^ j) u ≠ o := fun h => hux (by
          rw [← h]; exact Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))
        rw [← step _ ((U1.inc_pow s u j).2 hu) hw hwo]
        exact Equiv.Perm.sameCycle_apply_right.2 ih
  have all : ∀ v, s.Inc v → (sig s x).SameCycle u v := by
    intro v hv
    rcases two_cycles h2 u o v hu ho hv hux with h | h
    · obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
      exact S2 j
    · obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact S0
      · exact S1 j hj
  rw [self_smooth]
  exact (all _ (P5B.inc_underIn s _)).symm.trans (all _ (P5B.inc_overIn s _))

end U1.Sm

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open LinkCode

namespace U1.Sw
open OCode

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

/-- The arc of the switched code with the same start and length. -/
def swArc (x : s.M.C) (B : s.Arc) : (s.switch x).Arc := ⟨B.start, B.len⟩

theorem swArc_pass (B : s.Arc) (h0 : B.start.1 ≠ x) (j : ℕ) :
    (swArc x B).pass j = s.M.turn x 1 (B.pass j) := by
  have := P5B.pow_nextSw s x j B.start
  rw [P5B.σ_apply, P5B.σ_apply, turn_off 1 _ h0] at this
  exact this

variable {B : s.Arc}

theorem swArc_pass_ne (h0 : B.start.1 ≠ x) (j : ℕ) (hj : (B.pass j).1 ≠ x) :
    (swArc x B).pass j = B.pass j := by
  rw [swArc_pass B h0, turn_off 1 _ hj]

theorem swArc_closed (h0 : B.start.1 ≠ x) : (swArc x B).Closed ↔ B.Closed := by
  unfold Arc.Closed
  rw [swArc_pass B h0]
  show s.M.turn x 1 (B.pass B.len) = B.start ↔ _
  conv_lhs => rw [← turn_off 1 B.start h0]
  exact (s.M.turnEquiv x 1).injective.eq_iff

theorem swArc_cross (hx : x ∉ B.cross) (hlen : 0 < B.len) : (swArc x B).cross = B.cross := by
  ext c
  refine (U1.mem_cross _ _ c).trans (Iff.trans ?_ (U1.mem_cross s B c).symm)
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [swArc_pass_ne (Sm.start_ne B hx hlen) j (Sm.pass_ne B hx j hj)]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [swArc_pass_ne (Sm.start_ne B hx hlen) j (Sm.pass_ne B hx j hj)]⟩

theorem overIn_sw (c : s.M.C) (h : c ≠ x) : (s.switch x).overIn c = s.overIn c := by
  rw [P5B.overIn_switch, if_neg h, P5B.σ_apply, turn_off 1 _ (by rw [U1.overIn_fst]; exact h)]

theorem underIn_sw (c : s.M.C) (h : c ≠ x) : (s.switch x).underIn c = s.underIn c := by
  rw [P5B.underIn_switch, if_neg h, P5B.σ_apply,
    turn_off 1 _ (by rw [U1.underIn_fst]; exact h)]

theorem swArc_ok (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.OK) : (swArc x B).OK := by
  have h0 := Sm.start_ne B hx hlen
  refine ⟨?_, fun i hi j hj hij => hB.2 i hi j hj ?_⟩
  · have := (P5B.inc_switch s x B.start).2 hB.1
    rwa [P5B.σ_apply, turn_off 1 _ h0] at this
  · rwa [swArc_pass_ne h0 i (Sm.pass_ne B hx i hi),
      swArc_pass_ne h0 j (Sm.pass_ne B hx j hj)] at hij

theorem mem_ne (hx : x ∉ B.cross) {c : s.M.C} (hc : c ∈ B.cross) : c ≠ x :=
  fun h => hx (h ▸ hc)

theorem swArc_top (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.IsTop) :
    (swArc x B).IsTop := by
  have h0 := Sm.start_ne B hx hlen
  refine ⟨swArc_ok hx hlen hB.1, fun c hc => ?_⟩
  rw [swArc_cross hx hlen] at hc
  obtain ⟨i, hi, hpi, hlt⟩ := hB.2 c hc
  refine ⟨i, hi, ?_, fun j hj hpj => hlt j hj ?_⟩
  · rw [swArc_pass_ne h0 i (Sm.pass_ne B hx i hi),
      overIn_sw (s := s) (x := x) c (mem_ne hx hc), hpi]
  · rwa [swArc_pass_ne h0 j (Sm.pass_ne B hx j hj),
      underIn_sw (s := s) (x := x) c (mem_ne hx hc)] at hpj

theorem swArc_bot (hx : x ∉ B.cross) (hlen : 0 < B.len) (hB : B.IsBottom) :
    (swArc x B).IsBottom := by
  have h0 := Sm.start_ne B hx hlen
  refine ⟨swArc_ok hx hlen hB.1, fun c hc => ?_⟩
  rw [swArc_cross hx hlen] at hc
  obtain ⟨j, hj, hpj, hlt⟩ := hB.2 c hc
  refine ⟨j, hj, ?_, fun i hi hpi => hlt i hi ?_⟩
  · rw [swArc_pass_ne h0 j (Sm.pass_ne B hx j hj),
      underIn_sw (s := s) (x := x) c (mem_ne hx hc), hpj]
  · rwa [swArc_pass_ne h0 i (Sm.pass_ne B hx i hi),
      overIn_sw (s := s) (x := x) c (mem_ne hx hc)] at hpi

end U1.Sw

end Khovanov.Code.Params

namespace Khovanov.Code.Params
open OCode LinkCode P5B

variable {R : Type*} [CommRing R] (P : Params R)

namespace U1

/-- Smoothing a crossing off `S` commutes with erasing `S`, up to oriented isomorphism. -/
theorem smooth_erase_oiso (s : OCode) (S : Finset s.M.C) (x : s.M.C) (hx : x ∉ S)
    (S' : Finset (s.smooth x).M.C) (hS' : ∀ c, c ∈ S' ↔ c.1 ∈ S) :
    Nonempty (OIso ((s.smooth x).erase S').o ((s.erase S).smooth ⟨x, hx⟩).o) := by
  have hU : S'.map (Function.Embedding.subtype _) = S := by
    ext c
    constructor
    · intro h
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 h
      exact (hS' c').1 hc'
    · intro hc
      have hcx : c ∉ ({x} : Finset s.M.C) := by
        rw [Finset.mem_singleton]; rintro rfl; exact hx hc
      exact Finset.mem_map.2 ⟨⟨c, hcx⟩, (hS' _).2 hc, rfl⟩
  have := OCode.oiso_smooth_erase s x S'
  subst hU
  exact this

variable {P}

instance (s : OCode) (B : s.Arc) : Decidable B.Closed := by
  unfold Arc.Closed; infer_instance

/-- The exponent in `termSum_erase`. -/
def kval (s : OCode) (B : s.Arc) : ℤ :=
  if B.Closed then ∑ c ∈ B.cross.filter s.Self, (s.sign c : ℤ) else ∑ c ∈ B.cross, (s.sign c : ℤ)

theorem sum_lift {s : OCode} {x : s.M.C} (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len)
    (f : s.M.C → ℤ) :
    ∑ c ∈ (Sm.liftArc s x B (Sm.start_ne B hx hlen)).cross, f c.1 = ∑ c ∈ B.cross, f c := by
  refine Finset.sum_bij (fun c _ => c.1) (fun c hc => (Sm.mem_liftArc_cross B hx hlen c).1 hc)
    (fun a _ b _ h => Subtype.ext h) (fun b hb => ?_) (fun _ _ => rfl)
  have hbx : b ∉ ({x} : Finset s.M.C) := by
    rw [Finset.mem_singleton]; exact Sw.mem_ne hx hb
  exact ⟨⟨b, hbx⟩, (Sm.mem_liftArc_cross B hx hlen _).2 hb, rfl⟩

/-- The self-crossings of the smoothing at the lifted arc give the exponent. -/
theorem sum_self_lift {s : OCode} {x : s.M.C} (B : s.Arc) (hB : B.OK) (hx : x ∉ B.cross)
    (hlen : 0 < B.len) (hk : B.Closed ∨ (s.ncycles = 2 ∧ ¬ s.Self x)) :
    ∑ c ∈ (Sm.liftArc s x B (Sm.start_ne B hx hlen)).cross.filter (s.smooth x).Self,
      ((s.smooth x).sign c : ℤ) = kval s B := by
  unfold kval
  split_ifs with hC
  · rw [Finset.sum_filter, Finset.sum_filter, ← sum_lift B hx hlen]
    refine Finset.sum_congr rfl fun c hc => ?_
    have := Sm.self_closed B hB hC hlen hx c ((Sm.mem_liftArc_cross B hx hlen c).1 hc)
    by_cases h : s.Self c.1
    · rw [if_pos (this.2 h), if_pos h]; rfl
    · rw [if_neg (mt this.1 h), if_neg h]
  · obtain ⟨h2, hxs⟩ := hk.resolve_left hC
    rw [Finset.filter_true_of_mem fun c _ => Sm.self_merge h2 hxs c, ← sum_lift B hx hlen]
    rfl

/-- One term: the smoothing off the arc is the smoothing of the erasure, up to `a ^ kval`. -/
theorem term_eq {n : ℕ} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (x : s.M.C) (hx : x ∉ B.cross)
    (hk : B.Closed ∨ (s.ncycles = 2 ∧ ¬ s.Self x)) :
    P.value (s.smooth x) =
      ((P.a ^ kval s B : Rˣ) : R) * P.value ((s.erase B.cross).smooth ⟨x, hx⟩) := by
  have h0 := Sm.start_ne B hx hlen
  set B' := Sm.liftArc s x B h0 with hB'
  have hcard : (s.smooth x).card < n := by
    show Fintype.card (s.M.smooth x _).C < n
    rw [LinkCode.card_smooth]
    have : 0 < Fintype.card s.M.C := Fintype.card_pos_iff.2 ⟨x⟩
    unfold OCode.card at hs
    omega
  have htP : (s.smooth x).M.Planar := planar_smooth s x hP
  have hES : ((s.erase B.cross).smooth ⟨x, hx⟩).M.Planar := planar_smooth _ _ hE
  obtain ⟨i⟩ := smooth_erase_oiso s B.cross x hx B'.cross (Sm.mem_liftArc_cross B hx hlen)
  have hTE : ((s.smooth x).erase B'.cross).M.Planar := (OIso.symm i).toIso.planar hES
  have hcardE : ((s.smooth x).erase B'.cross).card < n := by
    show Fintype.card ((s.smooth x).M.erase B'.cross).C < _
    rw [LinkCode.card_erase]; exact lt_of_le_of_lt (Nat.sub_le _ _) hcard
  have hnorm : P.norm (s.smooth x) = P.norm ((s.smooth x).erase B'.cross) := by
    rcases hB with h | h
    · exact norm_erase_top ih _ hcard B' (Sm.liftArc_top B hx hlen h) htP hTE
    · exact norm_erase_bot ih _ hcard B' (Sm.liftArc_bot B hx hlen h) htP hTE
  rw [value_of_norm _ _ hnorm, value_oiso_lt P ih _ _ hcardE hTE hES i]
  have hsw := sw_erase (s.smooth x) B'.cross
  have hsum := sum_self_lift B (hB.elim (·.1) (·.1)) hx hlen hk
  rw [← hB'] at hsum
  congr 3
  omega

theorem termSum_congr {T T' : OCode} (h : T = T') (k : ℕ) (X : List T.M.C) (X' : List T'.M.C)
    (hX : HEq X X') : termSum P k T X = termSum P k T' X' := by
  subst h
  cases hX
  rfl

theorem kval_switch {s : OCode} {x : s.M.C} (B : s.Arc) (hx : x ∉ B.cross) (hlen : 0 < B.len) :
    kval (s.switch x) (Sw.swArc x B) = kval s B := by
  have h0 := Sm.start_ne B hx hlen
  have hc := Sw.swArc_cross hx hlen
  unfold kval
  by_cases hC : B.Closed
  · rw [if_pos ((Sw.swArc_closed h0).2 hC), if_pos hC, hc]
    refine (Finset.sum_filter (s.switch x).Self _).trans
      ((Finset.sum_congr rfl fun c hc' => ?_).trans (Finset.sum_filter s.Self _).symm)
    by_cases h : s.Self c
    · rw [if_pos ((self_switch s x c).2 h), if_pos h, sign_switch_ne s x c (Sw.mem_ne hx hc')]
    · rw [if_neg ((self_switch s x c).not.2 h), if_neg h]
  · rw [if_neg (mt (Sw.swArc_closed h0).1 hC), if_neg hC, hc]
    exact Finset.sum_congr rfl fun c hc' => by rw [sign_switch_ne s x c (Sw.mem_ne hx hc')]

theorem termSum_erase_gen {n : ℕ} (ih : P.IH n) : ∀ (m : ℕ) (s : OCode) (S : Finset s.M.C)
    (B : s.Arc) (X : List {c // c ∉ S}), X.length = m → s.card ≤ n → s.M.Planar →
    (B.IsTop ∨ B.IsBottom) → 0 < B.len → B.cross = S → (s.erase S).M.Planar →
    (B.Closed ∨ (s.ncycles = 2 ∧ ∀ x ∈ X, ¬ s.Self x.1)) →
    termSum P m s (X.map Subtype.val) = ((P.a ^ kval s B : Rˣ) : R) * termSum P m (s.erase S) X
  | 0, s, S, B, X, hm, _, _, _, _, _, _, _ => by
    rw [List.length_eq_zero_iff.1 hm]
    simp [termSum]
  | m + 1, s, S, B, [], hm, _, _, _, _, _, _, _ => by simp at hm
  | m + 1, s, S, B, x :: X, hm, hs, hP, hB, hlen, hS, hE, hk => by
    subst hS
    have hx : x.1 ∉ B.cross := x.2
    have hm' : X.length = m := by simpa using hm
    have hkx : B.Closed ∨ (s.ncycles = 2 ∧ ¬ s.Self x.1) :=
      hk.imp_right fun h => ⟨h.1, h.2 x (by simp)⟩
    have ih' := termSum_erase_gen ih m (s.switch x.1) B.cross (Sw.swArc x.1 B) X hm' hs
      (planar_switch s x.1 hP)
      (hB.imp (Sw.swArc_top hx hlen) (Sw.swArc_bot hx hlen)) hlen (Sw.swArc_cross hx hlen)
      (by rw [Sw.switch_erase B.cross hx]; exact planar_switch _ _ hE)
      (hk.imp (Sw.swArc_closed (Sm.start_ne B hx hlen)).2 fun h =>
        ⟨(ncycles_switch s x.1).trans h.1, fun y hy => (self_switch s x.1 y.1).not.2
          (h.2 y (List.mem_cons_of_mem _ hy))⟩)
    rw [kval_switch B hx hlen] at ih'
    have e1 : termSum P (m + 1) s ((x :: X).map Subtype.val) =
        (s.sign x.1 : ℤ) * P.z * P.value (s.smooth x.1) +
          termSum P m (s.switch x.1) (X.map Subtype.val) := rfl
    have e2 : termSum P (m + 1) (s.erase B.cross) (x :: X) =
        ((s.erase B.cross).sign x : ℤ) * P.z * P.value ((s.erase B.cross).smooth x) +
          termSum P m ((s.erase B.cross).switch x) X := rfl
    have e3 : termSum P m ((s.switch x.1).erase B.cross) X =
        termSum P m ((s.erase B.cross).switch x) X :=
      termSum_congr (Sw.switch_erase B.cross hx) m X X HEq.rfl
    have e4 : (s.erase B.cross).sign x = s.sign x.1 := rfl
    have e5 := term_eq ih s hs hP B hB hlen hE x.1 hx hkx
    refine e1.trans (Eq.trans ?_ (congrArg (fun r => ((P.a ^ kval s B : Rˣ) : R) * r) e2).symm)
    have ih'' : termSum P m (s.switch x.1) (X.map Subtype.val) =
        ((P.a ^ kval s B : Rˣ) : R) * termSum P m ((s.switch x.1).erase B.cross) X := ih'
    rw [ih'', e3, e4, e5]
    ring

end U1

set_option linter.unusedVariables false in
/-- The terms along crossings off a top or bottom arc are those of its erasure, up to a
power of `a`. -/
theorem termSum_erase {n} (ih : P.IH n) (s : OCode) (hs : s.card ≤ n) (hP : s.M.Planar)
    (B : s.Arc) (hB : B.IsTop ∨ B.IsBottom) (hlen : 0 < B.len)
    (hE : (s.erase B.cross).M.Planar) (X : List {c // c ∉ B.cross}) (hX : X.Nodup)
    (hk : (B.Closed) ∨ (s.ncycles = 2 ∧ ∀ x ∈ X, ¬ s.Self x.1)) :
    ∃ k : ℤ, termSum P X.length s (X.map Subtype.val) =
      ((P.a ^ k : Rˣ) : R) * termSum P X.length (s.erase B.cross) X := by
  exact ⟨U1.kval s B, U1.termSum_erase_gen ih X.length s B.cross B X rfl hs hP hB hlen rfl hE hk⟩

end Khovanov.Code.Params
