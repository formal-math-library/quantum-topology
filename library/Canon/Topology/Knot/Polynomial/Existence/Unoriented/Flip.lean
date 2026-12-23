import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Move

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace CompFlip

/-- Reversal is symmetric. -/
theorem reversed_symm {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (h : M.Reversed o o' d) : M.Reversed o' o d := fun e => by
  rw [h e]; cases o.out e <;> cases decide (M.OnComp d e) <;> rfl

/-- The strand successor of a switched code is conjugate by the turn. -/
theorem strand_switch (M : LinkCode) (c : M.C) :
    (M.switch c).strand =
      (M.turnEquiv c 1 * M.strand * (M.turnEquiv c 1)⁻¹ : Equiv.Perm (M.C × ZMod 4)) := by
  ext1 ⟨x, i⟩
  show M.turn c 1 (M.α (M.turn c (-1) (x, i + 2))) =
    M.turn c 1 (M.α ((M.turn c (-1) (x, i)).1, (M.turn c (-1) (x, i)).2 + 2))
  by_cases h : x = c <;> simp [LinkCode.turn_eq, h, add_right_comm]

theorem sameCycle_switch (M : LinkCode) (c : M.C) (d e : M.C × ZMod 4) :
    (M.switch c).strand.SameCycle (M.turn c 1 d) (M.turn c 1 e) ↔ M.strand.SameCycle d e := by
  have h := Equiv.Perm.sameCycle_conj (g := M.turnEquiv c 1) (f := M.strand)
    (x := M.turn c 1 d) (y := M.turn c 1 e)
  rw [show (M.turnEquiv c 1)⁻¹ (M.turn c 1 d) = d from M.turn_neg_turn c 1 d,
    show (M.turnEquiv c 1)⁻¹ (M.turn c 1 e) = e from M.turn_neg_turn c 1 e] at h
  rw [strand_switch]
  exact h

theorem turn_add_two (M : LinkCode) (c : M.C) (d : M.C × ZMod 4) :
    M.turn c 1 (d.1, d.2 + 2) = ((M.turn c 1 d).1, (M.turn c 1 d).2 + 2) := by
  by_cases h : d.1 = c <;> simp [LinkCode.turn_eq, h, add_right_comm]

theorem onComp_switch (M : LinkCode) (c : M.C) (d e : M.C × ZMod 4) :
    (M.switch c).OnComp (M.turn c 1 d) (M.turn c 1 e) ↔ M.OnComp d e := by
  have h2 := sameCycle_switch M c (d.1, d.2 + 2) e
  rw [turn_add_two] at h2
  exact or_congr (sameCycle_switch M c d e) h2

/-- Reversal is carried along a crossing change. -/
theorem reversed_switch {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (h : M.Reversed o o' d) (c : M.C) :
    (M.switch c).Reversed (o.switch c) (o'.switch c) (M.turn c 1 d) := fun e => by
  obtain ⟨e, rfl⟩ : ∃ e₀ : M.C × ZMod 4, M.turn c 1 e₀ = e := ⟨_, M.turn_turn_neg c 1 e⟩
  show o'.out (M.turn c (-1) (M.turn c 1 e)) = xor (o.out (M.turn c (-1) (M.turn c 1 e))) _
  rw [M.turn_neg_turn, h]
  exact congrArg _ (decide_eq_decide.2 (onComp_switch M c d e).symm)

/-- Off self-crossings, badness compares the positions of the two components in the base. -/
theorem bad_iff_idx (t : OCode) (b : t.Starts) (hb : t.Valid b) (c : t.M.C) (hc : ¬ t.Self c) :
    t.Bad b c ↔ b.findIdx (fun e => decide (t.next.SameCycle e (t.underIn c))) <
      b.findIdx (fun e => decide (t.next.SameCycle e (t.overIn c))) := by
  have h1 := hb.2.2 _ (Params.O1.inc_underIn t c)
  have h2 := hb.2.2 _ (Params.P4B.inc_overIn t c)
  unfold OCode.Bad
  rw [Params.O1.rank_lt_iff t b _ _ h1 h2]
  refine ⟨fun h => h.resolve_right fun ⟨he, _⟩ => hc ?_, Or.inl⟩
  have s1 := Params.O1.start_same t b _ (t.underIn c) h1
  have s2 := Params.O1.start_same t b _ (t.underIn c) h2
  rw [← he] at s2
  exact s1.symm.trans s2

section Flip
variable {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4)

/-- The opposite leg at the same crossing. -/
def opp2 (x : M.C × ZMod 4) : M.C × ZMod 4 := (x.1, x.2 + 2)

omit d in
theorem opp2_opp2 (x : M.C × ZMod 4) : opp2 (opp2 x) = x :=
  Prod.ext rfl (by simp [opp2, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl])

omit d in
include o in
theorem sc_opp2 (x y : M.C × ZMod 4) :
    M.strand.SameCycle (opp2 x) (opp2 y) ↔ M.strand.SameCycle x y :=
  Params.O1.sameCycle_shift2 ⟨M, o⟩ x y

omit o in
theorem onComp_of_sc {x y : M.C × ZMod 4} (h : M.OnComp d x)
    (hxy : M.strand.SameCycle x y) : M.OnComp d y :=
  h.imp (fun h' => h'.trans hxy) (fun h' => h'.trans hxy)

include o in
theorem onComp_opp2 (x : M.C × ZMod 4) : M.OnComp d (opp2 x) ↔ M.OnComp d x := by
  have h1 := sc_opp2 o d (opp2 x)
  rw [opp2_opp2] at h1
  have h2 := sc_opp2 o d x
  change M.strand.SameCycle d (opp2 x) ∨ M.strand.SameCycle (opp2 d) (opp2 x) ↔
    M.strand.SameCycle d x ∨ M.strand.SameCycle (opp2 d) x
  rw [← h1, h2, or_comm]

omit o in
/-- A leg, replaced by the opposite leg when it lies on the component of `d`. -/
def flipLeg (x : M.C × ZMod 4) : M.C × ZMod 4 := if M.OnComp d x then opp2 x else x

omit o in
theorem flipLeg_of_not {x : M.C × ZMod 4} (h : ¬ M.OnComp d x) : flipLeg d x = x := if_neg h

include o in
theorem flipLeg_flipLeg (x : M.C × ZMod 4) : flipLeg d (flipLeg d x) = x := by
  unfold flipLeg
  by_cases h : M.OnComp d x
  · rw [if_pos h, if_pos ((onComp_opp2 o d x).2 h), opp2_opp2]
  · rw [if_neg h, if_neg h]

include o in
theorem sc_flipLeg (x y : M.C × ZMod 4) :
    M.strand.SameCycle (flipLeg d x) (flipLeg d y) ↔ M.strand.SameCycle x y := by
  unfold flipLeg
  by_cases hx : M.OnComp d x <;> by_cases hy : M.OnComp d y <;>
    simp only [hx, hy, if_true, if_false, iff_self]
  · exact sc_opp2 o x y
  · exact iff_of_false (fun h => hy (onComp_of_sc d ((onComp_opp2 o d x).2 hx) h))
      (fun h => hy (onComp_of_sc d hx h))
  · exact iff_of_false (fun h => hx (onComp_of_sc d ((onComp_opp2 o d y).2 hy) h.symm))
      (fun h => hx (onComp_of_sc d hy h.symm))

variable {o d} {o' : M.Orientation} (hr : M.Reversed o o' d)
include hr

theorem out_flipLeg (x : M.C × ZMod 4) : o'.out (flipLeg d x) = o.out x := by
  obtain ⟨c, i⟩ := x
  unfold flipLeg
  by_cases hx : M.OnComp d (c, i)
  · rw [if_pos hx, hr, decide_eq_true ((onComp_opp2 o d _).2 hx)]
    rw [show opp2 (c, i) = (c, i + 2) from rfl, o.opp]
    cases o.out (c, i) <;> rfl
  · rw [if_neg hx, hr, decide_eq_false hx]
    cases o.out (c, i) <;> rfl

theorem underIn_flip (c : M.C) :
    (⟨M, o'⟩ : OCode).underIn c = flipLeg d ((⟨M, o⟩ : OCode).underIn c) := by
  unfold OCode.underIn
  by_cases h0 : M.OnComp d (c, 0)
  · have h2 : M.OnComp d (c, 2) := (onComp_opp2 o d (c, 0)).2 h0
    have ho : o'.out (c, 0) = !o.out (c, 0) := by
      rw [hr, decide_eq_true h0]; cases o.out (c, 0) <;> rfl
    cases hc : o.out (c, 0)
    · simp [ho, hc, flipLeg, h0, opp2]
    · simp [ho, hc, flipLeg, h2, opp2]; rfl
  · have h2 : ¬ M.OnComp d (c, 2) := fun h => h0 ((onComp_opp2 o d (c, 2)).2 h)
    have ho : o'.out (c, 0) = o.out (c, 0) := by
      rw [hr, decide_eq_false h0]; cases o.out (c, 0) <;> rfl
    cases hc : o.out (c, 0) <;> simp [ho, hc, flipLeg, h0, h2]

theorem overIn_flip (c : M.C) :
    (⟨M, o'⟩ : OCode).overIn c = flipLeg d ((⟨M, o⟩ : OCode).overIn c) := by
  unfold OCode.overIn
  by_cases h1 : M.OnComp d (c, 1)
  · have h3 : M.OnComp d (c, 3) := (onComp_opp2 o d (c, 1)).2 h1
    have ho : o'.out (c, 1) = !o.out (c, 1) := by
      rw [hr, decide_eq_true h1]; cases o.out (c, 1) <;> rfl
    cases hc : o.out (c, 1)
    · simp [ho, hc, flipLeg, h1, opp2]; rfl
    · simp [ho, hc, flipLeg, h3, opp2]; rfl
  · have h3 : ¬ M.OnComp d (c, 3) := fun h => h1 ((onComp_opp2 o d (c, 3)).2 h)
    have ho : o'.out (c, 1) = o.out (c, 1) := by
      rw [hr, decide_eq_false h1]; cases o.out (c, 1) <;> rfl
    cases hc : o.out (c, 1) <;> simp [ho, hc, flipLeg, h1, h3]

theorem self_flip (c : M.C) : (⟨M, o'⟩ : OCode).Self c ↔ (⟨M, o⟩ : OCode).Self c := by
  unfold OCode.Self
  rw [underIn_flip hr, overIn_flip hr]
  exact sc_flipLeg o d _ _

/-- The base with the start of the reversed component replaced by its opposite leg is valid. -/
theorem valid_flip (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b) :
    (⟨M, o'⟩ : OCode).Valid (b.map (flipLeg d)) := by
  refine ⟨fun x hx => ?_, List.pairwise_map.2 (hb.2.1.imp fun h h' =>
    h ((sc_flipLeg o d _ _).1 h')), fun y hy => ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    show o'.out (flipLeg d e) = false
    rw [out_flipLeg hr]
    exact hb.1 e he
  · have hi : (⟨M, o⟩ : OCode).Inc (flipLeg d y) := by
      show o.out _ = false
      rw [← out_flipLeg hr, flipLeg_flipLeg o d]
      exact hy
    obtain ⟨e, he, hs⟩ := hb.2.2 _ hi
    refine ⟨flipLeg d e, List.mem_map_of_mem he, ?_⟩
    have := (sc_flipLeg o d e (flipLeg d y)).2 hs
    rwa [flipLeg_flipLeg o d] at this

omit hr in
theorem idx_flip (b : List (M.C × ZMod 4)) (y : M.C × ZMod 4) :
    (b.map (flipLeg d)).findIdx
        (fun e => decide ((⟨M, o'⟩ : OCode).next.SameCycle e (flipLeg d y))) =
      b.findIdx (fun e => decide ((⟨M, o⟩ : OCode).next.SameCycle e y)) := by
  rw [List.findIdx_map]
  congr 1
  funext e
  exact decide_eq_decide.2 (sc_flipLeg o d e y)

omit hr in
/-- Legs off the reversed component keep their rank. -/
theorem rank_flip_off (b : (⟨M, o⟩ : OCode).Starts) (y : M.C × ZMod 4)
    (hy : ∃ e ∈ b, (⟨M, o⟩ : OCode).next.SameCycle e y) (hyo : ¬ M.OnComp d y) :
    (⟨M, o'⟩ : OCode).rank (b.map (flipLeg d)) y = (⟨M, o⟩ : OCode).rank b y := by
  have hi := idx_flip (o := o) (o' := o') (d := d) b y
  rw [flipLeg_of_not d hyo] at hi
  have hs := Params.O1.start_same _ b y y hy
  have hg := List.getD_map b y
    (n := b.findIdx (fun e => decide ((⟨M, o⟩ : OCode).next.SameCycle e y))) (flipLeg d)
  rw [flipLeg_of_not d hyo, flipLeg_of_not d (fun h => hyo (onComp_of_sc d h hs))] at hg
  unfold OCode.rank
  simp only
  rw [hi, hg]
  rfl

/-- Without self-crossings on the reversed component, the reversed base stays descending. -/
theorem desc_flip (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b)
    (hdesc : (⟨M, o⟩ : OCode).Desc b)
    (hns : ∀ c, (⟨M, o⟩ : OCode).Self c → ¬ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)) :
    (⟨M, o'⟩ : OCode).Desc (b.map (flipLeg d)) := by
  intro c hbad
  by_cases hs : (⟨M, o⟩ : OCode).Self c
  · have hu := hns c hs
    have hv : ¬ M.OnComp d ((⟨M, o⟩ : OCode).overIn c) := fun h =>
      hu (onComp_of_sc d h hs.symm)
    apply hdesc c
    have h1 := hb.2.2 _ (Params.O1.inc_underIn (⟨M, o⟩ : OCode) c)
    have h2 := hb.2.2 _ (Params.P4B.inc_overIn (⟨M, o⟩ : OCode) c)
    unfold OCode.Bad at hbad ⊢
    rwa [underIn_flip hr, overIn_flip hr, flipLeg_of_not d hu, flipLeg_of_not d hv,
      rank_flip_off (o' := o') b _ h1 hu, rank_flip_off (o' := o') b _ h2 hv] at hbad
  · have hs' : ¬ (⟨M, o'⟩ : OCode).Self c := fun h => hs ((self_flip hr c).1 h)
    rw [bad_iff_idx _ _ (valid_flip hr b hb) c hs', underIn_flip hr, overIn_flip hr,
      idx_flip (o := o) (o' := o') (d := d), idx_flip (o := o) (o' := o') (d := d)] at hbad
    exact hdesc c ((bad_iff_idx _ b hb c hs).2 hbad)

/-- Reversal keeps the stacked value. -/
theorem stacked_flip (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b) :
    P.stacked ⟨M, o⟩ = P.stacked ⟨M, o'⟩ := by
  unfold KParams.stacked OCode.ncomp
  rw [sw_eq_swU, sw_eq_swU, Params.U2.ncycles_valid _ b hb,
    Params.U2.ncycles_valid _ _ (valid_flip hr b hb), List.length_map]

/-- The flip property for a descending base without self-crossings on the component. -/
theorem flip_desc_noSelf (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b)
    (hdesc : (⟨M, o⟩ : OCode).Desc b)
    (hns : ∀ c, (⟨M, o⟩ : OCode).Self c → ¬ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)) :
    (⟨M, o'⟩ : OCode).Valid (b.map (flipLeg d)) ∧
      P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o'⟩ (b.map (flipLeg d)) :=
  ⟨valid_flip hr b hb, by
    rw [valueAt_desc P _ b hdesc, valueAt_desc P _ _ (desc_flip hr b hb hdesc hns),
      stacked_flip P hr b hb]⟩

end Flip

theorem strand_opp2 (M : LinkCode) (x : M.C × ZMod 4) :
    M.strand (opp2 x) = opp2 (M.strand⁻¹ x) := by
  have h : M.strand⁻¹ x = opp2 (M.α x) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    show x = M.α (opp2 (opp2 (M.α x)))
    rw [opp2_opp2, M.α_α]
  rw [h, opp2_opp2]
  show M.α (opp2 (opp2 x)) = M.α x
  rw [opp2_opp2]

theorem strand_pow_opp2 (M : LinkCode) (k : ℕ) (x : M.C × ZMod 4) :
    (M.strand ^ k) (opp2 x) = opp2 ((M.strand⁻¹ ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, strand_opp2, pow_succ', Equiv.Perm.mul_apply]

theorem period_opp2 (M : LinkCode) (x : M.C × ZMod 4) :
    Function.minimalPeriod M.strand (opp2 x) = Function.minimalPeriod M.strand x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  rw [strand_pow_opp2, inv_pow]
  constructor
  · intro h
    have := congrArg opp2 h
    rw [opp2_opp2, opp2_opp2, Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm
  · intro h
    exact congrArg opp2 (Equiv.Perm.inv_eq_iff_eq.2 h.symm)

theorem pow_back (M : LinkCode) (e : M.C × ZMod 4) (k : ℕ)
    (hk : k ≤ Function.minimalPeriod M.strand e) :
    (M.strand⁻¹ ^ (Function.minimalPeriod M.strand e - k)) e = (M.strand ^ k) e := by
  rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.mul_apply, ← pow_add,
    Nat.sub_add_cancel hk, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod.symm

/-- The rank of a reversed pass on the reversed component. -/
theorem rank_flip_on {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b) (j : ℕ)
    (hj : j < b.length) (hC : M.OnComp d b[j]) (k : ℕ)
    (hk : k < Function.minimalPeriod M.strand b[j]) :
    (⟨M, o'⟩ : OCode).rank (b.map (flipLeg d)) (opp2 ((M.strand ^ k) b[j])) =
      j * (4 * M.card + 1) + (Function.minimalPeriod M.strand b[j] - k) %
        Function.minimalPeriod M.strand b[j] := by
  have hb' := valid_flip hr b hb
  have hj' : j < (b.map (flipLeg d)).length := by simpa using hj
  have he : (b.map (flipLeg d))[j] = opp2 b[j] := by
    rw [List.getElem_map]; exact if_pos hC
  set m := Function.minimalPeriod M.strand b[j] with hm
  have key : opp2 ((M.strand ^ k) b[j]) =
      ((⟨M, o'⟩ : OCode).next ^ ((m - k) % m)) (b.map (flipLeg d))[j] := by
    rw [he]
    show _ = (M.strand ^ ((m - k) % m)) (opp2 b[j])
    rw [strand_pow_opp2]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [Nat.sub_zero, Nat.mod_self, pow_zero, pow_zero]
    · rw [Nat.mod_eq_of_lt (by omega), pow_back M _ k hk.le]
  rw [key]
  refine Params.U2.rank_pow _ _ hb' j hj' _ ?_
  rw [he]
  show _ < Function.minimalPeriod M.strand (opp2 b[j])
  rw [period_opp2]
  exact Nat.mod_lt _ (by omega)

theorem underIn_ne_overIn (s : OCode) (c : s.M.C) : s.underIn c ≠ s.overIn c := by
  unfold OCode.underIn OCode.overIn
  split_ifs <;> intro h <;> simp only [Prod.mk.injEq] at h <;> exact absurd h.2 (by decide)

/-- For a descending base, a self-crossing of the reversed component is bad for the reversed
base iff its over pass is not the start. -/
theorem bad_flip_self {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b)
    (hdesc : (⟨M, o⟩ : OCode).Desc b) (j : ℕ) (hj : j < b.length) (hC : M.OnComp d b[j])
    (c : M.C) (ku kv : ℕ) (hku : ku < Function.minimalPeriod M.strand b[j])
    (hkv : kv < Function.minimalPeriod M.strand b[j])
    (hu : (⟨M, o⟩ : OCode).underIn c = (M.strand ^ ku) b[j])
    (hv : (⟨M, o⟩ : OCode).overIn c = (M.strand ^ kv) b[j]) :
    (⟨M, o'⟩ : OCode).Bad (b.map (flipLeg d)) c ↔ kv ≠ 0 := by
  set m := Function.minimalPeriod M.strand b[j] with hm
  have rk : ∀ k, k < m →
      (⟨M, o⟩ : OCode).rank b ((M.strand ^ k) b[j]) = j * (4 * M.card + 1) + k :=
    fun k hk => Params.U2.rank_pow _ b hb j hj k hk
  have hne : ku ≠ kv := fun h => underIn_ne_overIn (⟨M, o⟩ : OCode) c
    (hu.trans (by rw [h]; exact hv.symm))
  have hlt : kv < ku := by
    have := hdesc c
    unfold OCode.Bad at this
    rw [hu, hv, rk ku hku, rk kv hkv] at this
    omega
  have onC : ∀ k, flipLeg d ((M.strand ^ k) b[j]) = opp2 ((M.strand ^ k) b[j]) := fun k =>
    if_pos (onComp_of_sc d hC (Params.U2.sc_pow ⟨M, o⟩ b[j] k))
  unfold OCode.Bad
  rw [underIn_flip hr, overIn_flip hr, hu, hv, onC, onC, rank_flip_on hr b hb j hj hC ku hku,
    rank_flip_on hr b hb j hj hC kv hkv, ← hm, Nat.mod_eq_of_lt (show m - ku < m by omega)]
  rcases Nat.eq_zero_or_pos kv with h0 | h0
  · subst h0
    rw [Nat.sub_zero, Nat.mod_self]
    constructor <;> intro h <;> omega
  · rw [Nat.mod_eq_of_lt (show m - kv < m by omega)]
    constructor <;> intro h <;> omega

theorem flipLeg_switch (M : LinkCode) (c : M.C) (d x : M.C × ZMod 4) :
    M.turn c 1 (flipLeg d x) = flipLeg (M := M.switch c) (M.turn c 1 d) (M.turn c 1 x) := by
  unfold flipLeg
  by_cases h : M.OnComp d x
  · rw [if_pos h]
    exact (turn_add_two M c x).trans (if_pos ((onComp_switch M c d x).2 h)).symm
  · rw [if_neg h]
    exact (if_neg (mt (onComp_switch M c d x).1 h)).symm

theorem bswitch_flip (M : LinkCode) (o o' : M.Orientation) (d : M.C × ZMod 4) (c : M.C)
    (b : List (M.C × ZMod 4)) :
    (⟨M, o'⟩ : OCode).bswitch (b.map (flipLeg d)) c =
      ((⟨M, o⟩ : OCode).bswitch b c).map (flipLeg (M := M.switch c) (M.turn c 1 d)) := by
  unfold OCode.bswitch
  induction b with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (flipLeg_switch M c d x) ih

/-- The flip property with the reversed base, for descending bases at level `n`. -/
def DescFlip (n : ℕ) : Prop := ∀ M : LinkCode, M.card = n → M.Planar →
  ∀ (o o' : M.Orientation) d, M.Reversed o o' d → ∀ b, (⟨M, o⟩ : OCode).Valid b →
    (⟨M, o⟩ : OCode).Desc b → P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o'⟩ (b.map (flipLeg d))

/-- The switch rule reduces the flip property to descending bases. -/
theorem flip_of_desc {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hd : DescFlip P n) : ∀ (k : ℕ) (M : LinkCode), M.card = n → M.Planar →
    ∀ (o o' : M.Orientation) d, M.Reversed o o' d → ∀ b, (⟨M, o⟩ : OCode).Valid b →
    Params.P1.nbad ⟨M, o⟩ b ≤ k →
    P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o'⟩ (b.map (flipLeg d)) := by
  intro k
  induction k with
  | zero =>
    intro M hM hP o o' d hr b hb hk
    exact hd M hM hP o o' d hr b hb (Params.P1.nbad_zero _ b (by omega))
  | succ k ih =>
    intro M hM hP o o' d hr b hb hk
    by_cases hdesc : (⟨M, o⟩ : OCode).Desc b
    · exact hd M hM hP o o' d hr b hb hdesc
    obtain ⟨g, hg⟩ : ∃ g, (⟨M, o⟩ : OCode).Bad b g := by simpa [OCode.Desc] using hdesc
    have hlt : Params.P1.nbad (⟨M.switch g, o.switch g⟩ : OCode) _ < _ :=
      Params.P1.nbad_switch_lt (⟨M, o⟩ : OCode) g b hg
    have he := ih (M.switch g) hM (planar_switch M g hP) (o.switch g) (o'.switch g)
      (M.turn g 1 d) (reversed_switch hr g) _ (Params.valid_bswitch _ b g hb) (by omega)
    rw [hsw ⟨M, o⟩ hM hP b hb g, hsw ⟨M, o'⟩ hM hP _ (valid_flip hr b hb) g]
    exact congrArg (fun x => P.κ * x + _)
      (he.trans (congrArg (P.valueAt _) (bswitch_flip M o o' d g b).symm))

end CompFlip

section

/-- The self-crossing case of a reversal: for a descending base with a self-crossing on the
reversed component, the reversed base gives the stacked value. -/
def SelfDescFlip (n : ℕ) : Prop := ∀ M : LinkCode, M.card = n → M.Planar →
  ∀ (o o' : M.Orientation) d, M.Reversed o o' d → ∀ b, (⟨M, o⟩ : OCode).Valid b →
    (⟨M, o⟩ : OCode).Desc b →
    (∃ c, (⟨M, o⟩ : OCode).Self c ∧ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)) →
    P.valueAt ⟨M, o'⟩ (b.map (CompFlip.flipLeg d)) = P.stacked ⟨M, o⟩

end

/-- The flip property for descending bases, given the self-crossing case. -/
theorem CompFlip.descFlip_of_self {n : ℕ} (h : P.SelfDescFlip n) : CompFlip.DescFlip P n := by
  intro M hM hP o o' d hr b hb hdesc
  by_cases hs : ∃ c, (⟨M, o⟩ : OCode).Self c ∧ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)
  · rw [valueAt_desc P _ b hdesc, h M hM hP o o' d hr b hb hdesc hs]
  · exact (CompFlip.flip_desc_noSelf P hr b hb hdesc fun c h1 h2 => hs ⟨c, h1, h2⟩).2

/-- Reversing a component does not change the value, given the self-crossing case. -/
theorem flip_step_of_self {n : ℕ} (_ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (_hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hself : P.SelfDescFlip n) (M : LinkCode)
    (hM : M.card = n) : P.FlipAt M := fun hP o o' d hr b hb =>
  ⟨_, CompFlip.valid_flip hr b hb,
    CompFlip.flip_of_desc P hsw (CompFlip.descFlip_of_self P hself) _ M hM hP o o' d hr b hb le_rfl⟩

end KParams

end Khovanov.Code

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace CompFlip

/-- The flip equation at a base: the base and its reversed base give the same value. -/
def FlipEq (M : LinkCode) (o o' : M.Orientation) (d : M.C × ZMod 4)
    (b : (⟨M, o⟩ : OCode).Starts) : Prop :=
  P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o'⟩ (b.map (flipLeg d))

variable {P}

/-- The flip equation passes back through a switch. -/
theorem flipEq_switch {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) {M : LinkCode}
    (hM : M.card = n) (hP : M.Planar) {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) {b : (⟨M, o⟩ : OCode).Starts} (hb : (⟨M, o⟩ : OCode).Valid b)
    (c : M.C) (h : FlipEq P (M.switch c) (o.switch c) (o'.switch c) (M.turn c 1 d)
      ((⟨M, o⟩ : OCode).bswitch b c)) : FlipEq P M o o' d b := by
  unfold FlipEq at h ⊢
  rw [hsw ⟨M, o⟩ hM hP b hb c, hsw ⟨M, o'⟩ hM hP _ (valid_flip hr b hb) c]
  exact congrArg (fun x => P.κ * x + _)
    (h.trans (congrArg (P.valueAt _) (bswitch_flip M o o' d c b).symm))

/-- The flip equation holds when both bases are descending. -/
theorem flipEq_desc_desc {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) {b : (⟨M, o⟩ : OCode).Starts} (hb : (⟨M, o⟩ : OCode).Valid b)
    (h₁ : (⟨M, o⟩ : OCode).Desc b) (h₂ : (⟨M, o'⟩ : OCode).Desc (b.map (flipLeg d))) :
    FlipEq P M o o' d b := by
  unfold FlipEq
  rw [valueAt_desc P _ b h₁, valueAt_desc P _ _ h₂, stacked_flip P hr b hb]

/-- Moving a start one pass forward keeps the flip equation. -/
theorem flipEq_move {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) {M : LinkCode}
    (hM : M.card = n) (hP : M.Planar) {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) {b : (⟨M, o⟩ : OCode).Starts} (hb : (⟨M, o⟩ : OCode).Valid b)
    (j : ℕ) (hj : j < b.length) :
    FlipEq P M o o' d (b.set j ((⟨M, o⟩ : OCode).next b[j])) ↔ FlipEq P M o o' d b := by
  have hb₂ := Params.U2.valid_set _ b hb j hj
  have ho : P.valueAt ⟨M, o⟩ b = P.valueAt ⟨M, o⟩ (b.set j ((⟨M, o⟩ : OCode).next b[j])) :=
    hmv ⟨M, o⟩ hM hP b hb j hj
  have ho' : P.valueAt ⟨M, o'⟩ (b.map (flipLeg d)) =
      P.valueAt ⟨M, o'⟩ ((b.set j ((⟨M, o⟩ : OCode).next b[j])).map (flipLeg d)) := by
    by_cases hC : M.OnComp d b[j]
    · have hC' : M.OnComp d ((⟨M, o⟩ : OCode).next b[j]) :=
        onComp_of_sc d hC (Equiv.Perm.SameCycle.refl _ _).apply_right
      have key : (⟨M, o'⟩ : OCode).next (flipLeg d ((⟨M, o⟩ : OCode).next b[j])) =
          flipLeg d b[j] := by
        show M.strand _ = _
        rw [show flipLeg d ((⟨M, o⟩ : OCode).next b[j]) = opp2 ((⟨M, o⟩ : OCode).next b[j])
          from if_pos hC', strand_opp2]
        show opp2 (M.strand⁻¹ (M.strand b[j])) = _
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        exact (if_pos hC).symm
      have hj' : j < ((b.set j ((⟨M, o⟩ : OCode).next b[j])).map (flipLeg d)).length := by
        simpa using hj
      have h := hmv ⟨M, o'⟩ hM hP _ (valid_flip hr _ hb₂) j hj'
      refine (h.trans (congrArg (P.valueAt _) ?_)).symm
      simp only [List.getElem_map, List.getElem_set_self]
      rw [key, ← List.map_set, List.set_set, List.set_getElem_self]
    · have hC' : ¬ M.OnComp d ((⟨M, o⟩ : OCode).next b[j]) := fun h =>
        hC (onComp_of_sc d h (Equiv.Perm.SameCycle.refl _ _).apply_right.symm)
      have hj' : j < (b.map (flipLeg d)).length := by simpa using hj
      refine (hmv ⟨M, o'⟩ hM hP _ (valid_flip hr _ hb) j hj').trans (congrArg (P.valueAt _) ?_)
      simp only [List.getElem_map]
      rw [List.map_set, flipLeg_of_not d hC', flipLeg_of_not d hC]
      rfl
  unfold FlipEq
  rw [ho, ho']

/-- Switching towards a target bad set: the flip equation at every code of a switch-stable
family whose bad set is the target gives it at every member of the family. -/
theorem flipEq_pattern {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (G : ∀ M : LinkCode, M.Orientation → M.C × ZMod 4 → List (M.C × ZMod 4) → Prop)
    (Tg : ∀ M : LinkCode, M.Orientation → M.C × ZMod 4 → List (M.C × ZMod 4) → M.C → Prop)
    (hG : ∀ M o d b c, G M o d b →
      G (M.switch c) (o.switch c) (M.turn c 1 d) ((⟨M, o⟩ : OCode).bswitch b c))
    (hT : ∀ M o d b c x, G M o d b →
      (Tg (M.switch c) (o.switch c) (M.turn c 1 d) ((⟨M, o⟩ : OCode).bswitch b c) x ↔
        Tg M o d b x))
    (hcore : ∀ (M : LinkCode) (o o' : M.Orientation) d b, M.card = n → M.Planar →
      M.Reversed o o' d → (⟨M, o⟩ : OCode).Valid b → G M o d b →
      (∀ c, (⟨M, o⟩ : OCode).Bad b c ↔ Tg M o d b c) → FlipEq P M o o' d b) :
    ∀ (k : ℕ) (M : LinkCode) (o o' : M.Orientation) d b, M.card = n → M.Planar →
      M.Reversed o o' d → (⟨M, o⟩ : OCode).Valid b → G M o d b → ∀ X : Finset M.C,
      X.card ≤ k → (∀ c, ¬ ((⟨M, o⟩ : OCode).Bad b c ↔ Tg M o d b c) → c ∈ X) →
      FlipEq P M o o' d b := by
  intro k
  induction k with
  | zero =>
    intro M o o' d b hM hP hr hb hg X hk hX
    refine hcore M o o' d b hM hP hr hb hg fun c => ?_
    by_contra h
    have := hX c h
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk)] at this
    simp at this
  | succ k ih =>
    intro M o o' d b hM hP hr hb hg X hk hX
    by_cases hall : ∀ c, (⟨M, o⟩ : OCode).Bad b c ↔ Tg M o d b c
    · exact hcore M o o' d b hM hP hr hb hg hall
    push Not at hall
    obtain ⟨c, hc⟩ := hall
    have hmem : c ∈ X := hX c fun h => by tauto
    have hX' : ∀ x : M.C, ¬ ((⟨M.switch c, o.switch c⟩ : OCode).Bad
        ((⟨M, o⟩ : OCode).bswitch b c) x ↔
          Tg (M.switch c) (o.switch c) (M.turn c 1 d) ((⟨M, o⟩ : OCode).bswitch b c) x) →
        x ∈ @Finset.erase M.C M.dec X c := by
      intro x hx
      have hb' : (⟨M.switch c, o.switch c⟩ : OCode).Bad ((⟨M, o⟩ : OCode).bswitch b c) x ↔
          if x = c then ¬ (⟨M, o⟩ : OCode).Bad b c else (⟨M, o⟩ : OCode).Bad b x :=
        Params.P2.bad_switch (⟨M, o⟩ : OCode) b hb c x
      rw [hb', hT M o d b c x hg] at hx
      by_cases hxc : x = c
      · rw [if_pos hxc] at hx
        rw [hxc] at hx
        exact absurd (by tauto) hx
      · rw [if_neg hxc] at hx
        exact Finset.mem_erase.2 ⟨hxc, hX x hx⟩
    have hcard : (@Finset.erase M.C M.dec X c).card ≤ k := by
      rw [Finset.card_erase_of_mem hmem]; omega
    exact flipEq_switch hsw hM hP hr hb c (ih _ _ _ _ _ hM (planar_switch M c hP)
      (reversed_switch hr c) (Params.valid_bswitch _ b c hb) (hG M o d b c hg) _ hcard hX')

/-- The crossing `c` is passed at offset `t` of the strand cycle of the leg `e`. -/
def PassAt (M : LinkCode) (e : M.C × ZMod 4) (c : M.C) (t : ℕ) : Prop :=
  t < Function.minimalPeriod M.strand e ∧ ((M.strand ^ t) e).1 = c

/-- Lobe data at the leg `e`: its crossing is passed again at offset `k`, and no crossing is
passed twice strictly between the offsets `0` and `k`. -/
def Lobe (M : LinkCode) (e : M.C × ZMod 4) (k : ℕ) : Prop :=
  0 < k ∧ PassAt M e e.1 k ∧
    ∀ c t t', PassAt M e c t → PassAt M e c t' → 0 < t → t < t' → ¬ t' < k

/-- The bad set of the lobe state: the crossings passed twice after the offset `k`. -/
def LobeBad (M : LinkCode) (e : M.C × ZMod 4) (k : ℕ) (c : M.C) : Prop :=
  ∃ t t', k < t ∧ t < t' ∧ PassAt M e c t ∧ PassAt M e c t'

theorem turn_fst (M : LinkCode) (c : M.C) (x : M.C × ZMod 4) : (M.turn c 1 x).1 = x.1 := by
  by_cases h : x.1 = c <;> simp [LinkCode.turn_eq, h]

theorem strand_switch_pow (M : LinkCode) (c : M.C) (t : ℕ) (e : M.C × ZMod 4) :
    ((M.switch c).strand ^ t) (M.turn c 1 e) = M.turn c 1 ((M.strand ^ t) e) := by
  rw [strand_switch]
  refine (congrArg (fun f : Equiv.Perm (M.C × ZMod 4) => f (M.turn c 1 e)) conj_pow).trans ?_
  show M.turn c 1 ((M.strand ^ t) ((M.turnEquiv c 1)⁻¹ (M.turn c 1 e))) = _
  rw [show (M.turnEquiv c 1)⁻¹ (M.turn c 1 e) = e from M.turn_neg_turn c 1 e]

theorem period_switch (M : LinkCode) (c : M.C) (e : M.C × ZMod 4) :
    Function.minimalPeriod (M.switch c).strand (M.turn c 1 e) =
      Function.minimalPeriod M.strand e := by
  have key : ∀ t, ((M.switch c).strand ^ t) (M.turn c 1 e) = M.turn c 1 e ↔
      (M.strand ^ t) e = e := fun t => by
    rw [strand_switch_pow]
    constructor
    · intro h
      have := congrArg (M.turn c (-1)) h
      rwa [M.turn_neg_turn, M.turn_neg_turn] at this
    · intro h; rw [h]
  refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun t => ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  exact key t

theorem passAt_switch (M : LinkCode) (c : M.C) (e : M.C × ZMod 4) (x : M.C) (t : ℕ) :
    PassAt (M.switch c) (M.turn c 1 e) x t ↔ PassAt M e x t :=
  and_congr (iff_of_eq (congrArg (t < ·) (period_switch M c e)))
    (iff_of_eq (by rw [strand_switch_pow, turn_fst]; rfl))

theorem lobe_switch (M : LinkCode) (c : M.C) (e : M.C × ZMod 4) (k : ℕ) :
    Lobe (M.switch c) (M.turn c 1 e) k ↔ Lobe M e k := by
  have h1 : PassAt (M.switch c) (M.turn c 1 e) (M.turn c 1 e).1 k ↔ PassAt M e e.1 k :=
    (passAt_switch M c e _ k).trans (by rw [turn_fst])
  unfold Lobe
  constructor
  · rintro ⟨h0, hk, h2⟩
    exact ⟨h0, h1.1 hk, fun x t t' ht ht' => h2 x t t' ((passAt_switch M c e x t).2 ht)
      ((passAt_switch M c e x t').2 ht')⟩
  · rintro ⟨h0, hk, h2⟩
    exact ⟨h0, h1.2 hk, fun x t t' ht ht' => h2 x t t' ((passAt_switch M c e x t).1 ht)
      ((passAt_switch M c e x t').1 ht')⟩

theorem lobeBad_switch (M : LinkCode) (c : M.C) (e : M.C × ZMod 4) (k : ℕ) (x : M.C) :
    LobeBad (M.switch c) (M.turn c 1 e) k x ↔ LobeBad M e k x := by
  unfold LobeBad
  simp only [passAt_switch]

/-- Moving a start several passes forward keeps validity. -/
theorem valid_set_pow (s : OCode) (j : ℕ) :
    ∀ (u : ℕ) (b : s.Starts), s.Valid b → (hj : j < b.length) →
      s.Valid (b.set j ((s.next ^ u) b[j]))
  | 0, b, hb, _ => by simpa using hb
  | u + 1, b, hb, hj => by
    have h := valid_set_pow s j u _ (Params.U2.valid_set s b hb j hj) (by simpa using hj)
    simp only [List.getElem_set_self, List.set_set] at h
    rwa [pow_succ, Equiv.Perm.mul_apply]

/-- Moving a start several passes forward keeps the flip equation. -/
theorem flipEq_move_pow {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) {M : LinkCode}
    (hM : M.card = n) (hP : M.Planar) {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) (j : ℕ) :
    ∀ (u : ℕ) (b : (⟨M, o⟩ : OCode).Starts), (⟨M, o⟩ : OCode).Valid b → (hj : j < b.length) →
      FlipEq P M o o' d (b.set j (((⟨M, o⟩ : OCode).next ^ u) b[j])) → FlipEq P M o o' d b
  | 0, b, _, _, h => by simpa using h
  | u + 1, b, hb, hj, h => by
    refine (flipEq_move hmv hM hP hr hb j hj).1 (flipEq_move_pow hmv hM hP hr j u _
      (Params.U2.valid_set _ b hb j hj) (by simpa using hj) ?_)
    simp only [List.getElem_set_self, List.set_set]
    rwa [pow_succ, Equiv.Perm.mul_apply] at h

theorem strand_periodic (M : LinkCode) (x : M.C × ZMod 4) :
    0 < Function.minimalPeriod M.strand x := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos M.strand) ?_
  show M.strand^[orderOf M.strand] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- Offsets from a later start on the same cycle. -/
theorem passAt_pow (M : LinkCode) (e : M.C × ZMod 4) (u : ℕ) (x : M.C) (t : ℕ) :
    PassAt M ((M.strand ^ u) e) x t ↔
      t < Function.minimalPeriod M.strand e ∧ ((M.strand ^ (t + u)) e).1 = x := by
  unfold PassAt
  rw [pow_add, Equiv.Perm.mul_apply, Equiv.Perm.coe_pow,
    Function.minimalPeriod_apply_iterate
      (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (strand_periodic M e)) u]

end CompFlip

section

/-- Geometric part of `LobeCore`: in the lobe state the base gives the stacked value. -/
def LobeValue (n : ℕ) : Prop := ∀ M : LinkCode, M.card = n → M.Planar →
  ∀ (o : M.Orientation) d b, (⟨M, o⟩ : OCode).Valid b →
    ∀ j (hj : j < b.length), M.OnComp d b[j] → ∀ k, CompFlip.Lobe M b[j] k →
    (∀ c, (⟨M, o⟩ : OCode).Bad b c ↔ CompFlip.LobeBad M b[j] k c) →
    P.valueAt ⟨M, o⟩ b = P.stacked ⟨M, o⟩

end

section

/-- The flip equation in the lobe state, where the start of the reversed component is a pass of
a crossing whose lobe contains no crossing passed twice, and the bad set is the set of
crossings passed twice after the lobe. -/
def LobeCore (n : ℕ) : Prop := ∀ M : LinkCode, M.card = n → M.Planar →
  ∀ (o o' : M.Orientation) d, M.Reversed o o' d → ∀ b, (⟨M, o⟩ : OCode).Valid b →
    ∀ j (hj : j < b.length), M.OnComp d b[j] → ∀ k, CompFlip.Lobe M b[j] k →
    (∀ c, (⟨M, o⟩ : OCode).Bad b c ↔ CompFlip.LobeBad M b[j] k c) → CompFlip.FlipEq P M o o' d b

/-- Combinatorial part of `LobeCore`: in the lobe state, the reversed base started at the last
pass of the lobe is descending. -/
def LobeRevDesc : Prop := ∀ (M : LinkCode) (o o' : M.Orientation) d, M.Reversed o o' d →
  ∀ b, (⟨M, o⟩ : OCode).Valid b → ∀ j (hj : j < b.length), M.OnComp d b[j] →
    ∀ k, CompFlip.Lobe M b[j] k → (∀ c, (⟨M, o⟩ : OCode).Bad b c ↔ CompFlip.LobeBad M b[j] k c) →
    (⟨M, o'⟩ : OCode).Desc
      ((b.set j (((⟨M, o⟩ : OCode).next ^ (k - 1)) b[j])).map (CompFlip.flipLeg d))

end

namespace CompFlip

/-- Moving a start several passes forward keeps the value. -/
theorem valueAt_move_pow {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (s : OCode)
    (hs : s.card = n) (hP : s.M.Planar) (j : ℕ) :
    ∀ (u : ℕ) (b : s.Starts), s.Valid b → (hj : j < b.length) →
      P.valueAt s b = P.valueAt s (b.set j ((s.next ^ u) b[j]))
  | 0, b, _, _ => by simp
  | u + 1, b, hb, hj => by
    rw [hmv s hs hP b hb j hj, valueAt_move_pow hmv s hs hP j u _
      (Params.U2.valid_set s b hb j hj) (by simpa using hj)]
    simp [pow_succ, Equiv.Perm.mul_apply]

/-- The lobe core from its geometric and combinatorial parts. -/
theorem lobeCore_of {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t)
    (hv : LobeValue P n) (hd : LobeRevDesc) : LobeCore P n := by
  intro M hM hP o o' d hr b hb j hj hC k hl hbad
  have hb₂ := valid_set_pow (⟨M, o⟩ : OCode) j (k - 1) b hb hj
  refine flipEq_move_pow hmv hM hP hr j (k - 1) b hb hj ?_
  unfold FlipEq
  rw [← valueAt_move_pow P hmv (⟨M, o⟩ : OCode) hM hP j (k - 1) b hb hj,
    hv M hM hP o d b hb j hj hC k hl hbad,
    valueAt_desc P _ _ (hd M o o' d hr b hb j hj hC k hl hbad), stacked_flip P hr _ hb₂]

end CompFlip

namespace CompFlip

/-- The flip equation at any base whose start on the reversed component has lobe data. -/
theorem flipEq_of_lobe {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hcore : LobeCore P n) (j k : ℕ) {M : LinkCode} (hM : M.card = n) (hP : M.Planar)
    {o o' : M.Orientation} {d : M.C × ZMod 4} (hr : M.Reversed o o' d)
    {b : (⟨M, o⟩ : OCode).Starts} (hb : (⟨M, o⟩ : OCode).Valid b) (hj : j < b.length)
    (hC : M.OnComp d b[j]) (hl : Lobe M b[j] k) : FlipEq P M o o' d b := by
  have hget : ∀ (M : LinkCode) (o : M.Orientation) (b : List (M.C × ZMod 4)) (c : M.C)
      (h : j < b.length) (h' : j < ((⟨M, o⟩ : OCode).bswitch b c).length),
      ((⟨M, o⟩ : OCode).bswitch b c)[j] = M.turn c 1 b[j] := fun M o b c h h' =>
    List.getElem_map ..
  refine flipEq_pattern hsw
    (fun M _ d b => ∃ hj : j < b.length, M.OnComp d b[j] ∧ Lobe M b[j] k)
    (fun M _ _ b x => ∃ hj : j < b.length, LobeBad M b[j] k x)
    (fun M o d b c ⟨hj, hC, hl⟩ => ?_) (fun M o d b c x ⟨hj, _, _⟩ => ?_)
    (fun M o o' d b hM hP hr hb ⟨hj, hC, hl⟩ hbad => hcore M hM hP o o' d hr b hb j hj hC k hl
      fun c => (hbad c).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩)
    (Finset.univ : Finset M.C).card M o o' d b hM hP hr hb ⟨hj, hC, hl⟩ Finset.univ le_rfl
    (fun c _ => Finset.mem_univ c)
  · have hj' : j < ((⟨M, o⟩ : OCode).bswitch b c).length := by
      exact lt_of_lt_of_eq hj (List.length_map ..).symm
    refine ⟨hj', ?_, ?_⟩
    · exact (iff_of_eq (congrArg (fun x => (M.switch c).OnComp (M.turn c 1 d) x)
        (hget M o b c hj hj'))).2 ((onComp_switch M c d b[j]).2 hC)
    · exact (iff_of_eq (congrArg (fun x => Lobe (M.switch c) x k)
        (hget M o b c hj hj'))).2 ((lobe_switch M c b[j] k).2 hl)
  · have hj' : j < ((⟨M, o⟩ : OCode).bswitch b c).length := by
      exact lt_of_lt_of_eq hj (List.length_map ..).symm
    constructor
    · rintro ⟨_, h⟩
      exact ⟨hj, (lobeBad_switch M c b[j] k x).1 ((iff_of_eq (congrArg
        (fun y => LobeBad (M.switch c) y k x) (hget M o b c hj hj'))).1 h)⟩
    · rintro ⟨_, h⟩
      refine ⟨hj', ?_⟩
      exact (iff_of_eq (congrArg (fun y => LobeBad (M.switch c) y k x)
        (hget M o b c hj hj'))).2 ((lobeBad_switch M c b[j] k x).2 h)

/-- A crossing passed twice on the cycle of `b[j]` gives the flip equation: move the start to
the first pass of a crossing with the shortest gap between its passes, then switch. -/
theorem flipEq_of_twice {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hcore : LobeCore P n) {M : LinkCode}
    (hM : M.card = n) (hP : M.Planar) {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) {b : (⟨M, o⟩ : OCode).Starts} (hb : (⟨M, o⟩ : OCode).Valid b)
    (j : ℕ) (hj : j < b.length) (hC : M.OnComp d b[j]) (c : M.C) (t₁ t₂ : ℕ)
    (h₁ : PassAt M b[j] c t₁) (h₂ : PassAt M b[j] c t₂) (h12 : t₁ < t₂) :
    FlipEq P M o o' d b := by
  classical
  have hex : ∃ g, ∃ x u v, PassAt M b[j] x u ∧ PassAt M b[j] x v ∧ u < v ∧ v - u = g :=
    ⟨_, c, t₁, t₂, h₁, h₂, h12, rfl⟩
  obtain ⟨x, u, v, hu, hv, huv, hg⟩ := Nat.find_spec hex
  have hmin : ∀ y t t', PassAt M b[j] y t → PassAt M b[j] y t' → t < t' →
      Nat.find hex ≤ t' - t :=
    fun y t t' ht ht' htt => Nat.find_min' hex ⟨y, t, t', ht, ht', htt, rfl⟩
  have hb₁ := valid_set_pow (⟨M, o⟩ : OCode) j u b hb hj
  have hj₁ : j < (b.set j (((⟨M, o⟩ : OCode).next ^ u) b[j])).length := by simpa using hj
  have he : (b.set j (((⟨M, o⟩ : OCode).next ^ u) b[j]))[j] = (M.strand ^ u) b[j] :=
    List.getElem_set_self ..
  have hvm := hv.1
  refine flipEq_move_pow hmv hM hP hr j u b hb hj
    (flipEq_of_lobe P hsw hcore j (v - u) hM hP hr hb₁ hj₁ ?_ ?_)
  · rw [he]
    exact onComp_of_sc d hC (Params.U2.sc_pow ⟨M, o⟩ b[j] u)
  · rw [he]
    refine ⟨by omega, (passAt_pow M b[j] u _ _).2 ⟨by omega, ?_⟩,
      fun y t t' ht ht' h0 htt hlt => ?_⟩
    · rw [Nat.sub_add_cancel huv.le, hv.2, hu.2]
    · rw [passAt_pow] at ht ht'
      have := hmin y (t + u) (t' + u) ⟨by omega, ht.2⟩ ⟨by omega, ht'.2⟩ (by omega)
      omega

/-- The self-crossing case of a reversal from the lobe core. -/
theorem selfDescFlip_of_lobe {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hcore : LobeCore P n) : P.SelfDescFlip n := by
  intro M hM hP o o' d hr b hb hdesc ⟨c, hs, hC⟩
  obtain ⟨e, he, hsc⟩ := hb.2.2 _ (Params.O1.inc_underIn (⟨M, o⟩ : OCode) c)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  obtain ⟨t₁, ht₁, h₁⟩ := Params.U2.exists_lt_period _ _ _ hsc
  obtain ⟨t₂, ht₂, h₂⟩ := Params.U2.exists_lt_period _ _ _ (hsc.trans hs)
  have hne : t₁ ≠ t₂ := fun h => underIn_ne_overIn _ c (h₁.symm.trans (h ▸ h₂))
  have p₁ : PassAt M b[j] c t₁ :=
    ⟨ht₁, (congrArg Prod.fst h₁).trans (Params.U2.underIn_fst _ c)⟩
  have p₂ : PassAt M b[j] c t₂ :=
    ⟨ht₂, (congrArg Prod.fst h₂).trans (Params.U2.overIn_fst _ c)⟩
  have hCj : M.OnComp d b[j] := onComp_of_sc d hC hsc.symm
  have key : FlipEq P M o o' d b := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact flipEq_of_twice P hsw hmv hcore hM hP hr hb j hj hCj c t₁ t₂ p₁ p₂ h
    · exact flipEq_of_twice P hsw hmv hcore hM hP hr hb j hj hCj c t₂ t₁ p₂ p₁ h
  rw [← valueAt_desc P _ b hdesc]
  exact key.symm

end CompFlip

/-- Reversing a component does not change the value, given the lobe core. -/
theorem flip_step_of_lobe {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hcore : P.LobeCore n) (M : LinkCode)
    (hM : M.card = n) : P.FlipAt M :=
  P.flip_step_of_self ih hsw hmv (CompFlip.selfDescFlip_of_lobe P hsw hmv hcore) M hM

/-- Reversing a component does not change the value, given the two parts of the core. -/
theorem flip_step_of_parts {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hv : P.LobeValue n) (hd : LobeRevDesc)
    (M : LinkCode) (hM : M.card = n) : P.FlipAt M :=
  P.flip_step_of_lobe ih hsw hmv (CompFlip.lobeCore_of P hmv hv hd) M hM
end KParams

namespace KParams
namespace CompFlip

theorem findIdx_set {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (j : ℕ) (x : α) (hj : j < l.length), p x = p l[j] →
      (l.set j x).findIdx p = l.findIdx p
  | [], _, _, hj, _ => absurd hj (by simp)
  | a :: l, 0, x, _, h => by
    simp only [List.getElem_cons_zero] at h
    simp only [List.set_cons_zero, List.findIdx_cons, h]
  | a :: l, j + 1, x, hj, h => by
    simp only [List.getElem_cons_succ] at h
    simp only [List.set_cons_succ, List.findIdx_cons]
    rw [findIdx_set p l j x (by simpa using hj) h]

theorem inc_of_sc (s : OCode) {x y : s.Leg} (hx : s.Inc x) (h : s.next.SameCycle x y) :
    s.Inc y := by
  obtain ⟨k, -, hk⟩ := Params.U2.exists_lt_period s x y h
  rw [← hk]
  exact (Params.P4B.inc_pow s x k).2 hx

theorem not_inc_opp2 {M : LinkCode} (o : M.Orientation) {x : M.C × ZMod 4}
    (hx : (⟨M, o⟩ : OCode).Inc x) : ¬ (⟨M, o⟩ : OCode).Inc (opp2 x) := by
  obtain ⟨c, i⟩ := x
  unfold OCode.Inc at hx ⊢
  have hx' : o.out (c, i) = false := hx
  show ¬ o.out (c, i + 2) = false
  rw [o.opp, hx']
  decide

/-- Incoming legs on one component lie on one strand cycle. -/
theorem sc_of_onComp {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4)
    {x y : M.C × ZMod 4} (hx : (⟨M, o⟩ : OCode).Inc x) (hy : (⟨M, o⟩ : OCode).Inc y)
    (h₁ : M.OnComp d x) (h₂ : M.OnComp d y) : M.strand.SameCycle x y := by
  have mixed : ∀ x y : M.C × ZMod 4, (⟨M, o⟩ : OCode).Inc x → (⟨M, o⟩ : OCode).Inc y →
      M.strand.SameCycle d x → M.strand.SameCycle (opp2 d) y → False := fun x y hx hy h1 h2 => by
    have h3 : M.strand.SameCycle (opp2 x) y :=
      ((sc_opp2 o d x).2 h1).symm.trans h2
    exact not_inc_opp2 o hx (inc_of_sc (⟨M, o⟩ : OCode) hy h3.symm)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact h₁.symm.trans h₂
  · exact (mixed x y hx hy h₁ h₂).elim
  · exact (mixed y x hy hx h₂ h₁).elim
  · exact h₁.symm.trans h₂

/-- Away from the cycle of the moved start, ranks do not change. -/
theorem rank_set_off (s : OCode) (b : s.Starts) (j : ℕ) (hj : j < b.length) (x y : s.Leg)
    (hx : s.next.SameCycle b[j] x) (hy : ¬ s.next.SameCycle b[j] y) :
    s.rank (b.set j x) y = s.rank b y := by
  have hi := findIdx_set (fun e => decide (s.next.SameCycle e y)) b j x hj
    (decide_eq_decide.2 ⟨fun h => hx.trans h, fun h => hx.symm.trans h⟩)
  have hne : b.findIdx (fun e => decide (s.next.SameCycle e y)) ≠ j := by
    intro h
    have := List.findIdx_getElem (w := (show b.findIdx (fun e =>
      decide (s.next.SameCycle e y)) < b.length by omega))
    simp only [h, decide_eq_true_eq] at this
    exact hy this
  unfold OCode.rank
  simp only
  rw [hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]

/-- The two passes of a crossing passed twice on the cycle of an incoming leg. -/
theorem pass_cases {M : LinkCode} (o : M.Orientation) {e : M.C × ZMod 4}
    (he : (⟨M, o⟩ : OCode).Inc e) {c : M.C} {t : ℕ} (h : PassAt M e c t) :
    (M.strand ^ t) e = (⟨M, o⟩ : OCode).underIn c ∨
      (M.strand ^ t) e = (⟨M, o⟩ : OCode).overIn c := by
  have hi : (⟨M, o⟩ : OCode).Inc ((M.strand ^ t) e) :=
    (Params.P4B.inc_pow (⟨M, o⟩ : OCode) e t).2 he
  have := Params.O4.inc_cases (⟨M, o⟩ : OCode) _ hi
  rwa [h.2] at this

theorem pow_inj {M : LinkCode} {e : M.C × ZMod 4} {t t' : ℕ}
    (ht : t < Function.minimalPeriod M.strand e) (ht' : t' < Function.minimalPeriod M.strand e)
    (h : (M.strand ^ t) e = (M.strand ^ t') e) : t = t' := by
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod ht ht' h

/-- A crossing passed twice on the cycle of `b[j]` is a self-crossing of its component. -/
theorem self_of_twice {M : LinkCode} (o : M.Orientation) {d e : M.C × ZMod 4}
    (he : (⟨M, o⟩ : OCode).Inc e) (hC : M.OnComp d e) {c : M.C} {t t' : ℕ}
    (h : PassAt M e c t) (h' : PassAt M e c t') (htt : t < t') :
    (⟨M, o⟩ : OCode).Self c ∧ M.OnComp d ((⟨M, o⟩ : OCode).underIn c) := by
  have hne : (M.strand ^ t) e ≠ (M.strand ^ t') e := fun hq =>
    absurd (pow_inj h.1 h'.1 hq) (by omega)
  have s1 : M.strand.SameCycle e ((M.strand ^ t) e) := Params.U2.sc_pow ⟨M, o⟩ e t
  have s2 : M.strand.SameCycle e ((M.strand ^ t') e) := Params.U2.sc_pow ⟨M, o⟩ e t'
  rcases pass_cases o he h with h1 | h1 <;> rcases pass_cases o he h' with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1] at s1; rw [h2] at s2
    exact ⟨s1.symm.trans s2, onComp_of_sc d hC s1⟩
  · rw [h1] at s1; rw [h2] at s2
    exact ⟨s2.symm.trans s1, onComp_of_sc d hC s2⟩
  · exact absurd (h1.trans h2.symm) hne

/-- Reversed ranks on the reversed component, measured from a leg `e` of its cycle when the
start is `u` passes after `e`. -/
theorem rank_flip_from {M : LinkCode} {o o' : M.Orientation} {d : M.C × ZMod 4}
    (hr : M.Reversed o o' d) (b : (⟨M, o⟩ : OCode).Starts) (hb : (⟨M, o⟩ : OCode).Valid b)
    (j : ℕ) (hj : j < b.length) (hC : M.OnComp d b[j]) (e : M.C × ZMod 4) (u : ℕ)
    (hu : u < Function.minimalPeriod M.strand e) (he : b[j] = (M.strand ^ u) e) (t : ℕ)
    (ht : t < Function.minimalPeriod M.strand e) :
    (⟨M, o'⟩ : OCode).rank (b.map (flipLeg d)) (opp2 ((M.strand ^ t) e)) =
      j * (4 * M.card + 1) +
        (if t ≤ u then u - t else Function.minimalPeriod M.strand e + u - t) := by
  set m := Function.minimalPeriod M.strand e with hm
  have hper : Function.minimalPeriod M.strand b[j] = m := by
    rw [he, Equiv.Perm.coe_pow]
    exact Function.minimalPeriod_apply_iterate
      (Function.minimalPeriod_pos_iff_mem_periodicPts.1 (strand_periodic M e)) u
  have hmm : (M.strand ^ m) e = e := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  by_cases htu : u ≤ t
  · have key : (M.strand ^ t) e = (M.strand ^ (t - u)) b[j] := by
      rw [he, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel htu]
    rw [key, rank_flip_on hr b hb j hj hC (t - u) (by omega), hper]
    by_cases h : t = u
    · subst h; simp
    · rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have key : (M.strand ^ t) e = (M.strand ^ (t + m - u)) b[j] := by
      rw [he, ← Equiv.Perm.mul_apply, ← pow_add, show t + m - u + u = t + m by omega, pow_add,
        Equiv.Perm.mul_apply, hmm]
    rw [key, rank_flip_on hr b hb j hj hC (t + m - u) (by omega), hper, if_pos (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The combinatorial part of the lobe core: the reversed base of the lobe state, started at
the last pass of the lobe, is descending. -/
theorem lobeRevDesc : LobeRevDesc := by
  intro M o o' d hr b hb j hj hC k hl hbad c hbad'
  obtain ⟨hk0, ⟨hkm, hke⟩, hinn⟩ := hl
  set e := b[j] with he_def
  have hie : (⟨M, o⟩ : OCode).Inc e := hb.1 e (List.getElem_mem hj)
  have hb₂ := valid_set_pow (⟨M, o⟩ : OCode) j (k - 1) b hb hj
  have hj₂ : j < (b.set j (((⟨M, o⟩ : OCode).next ^ (k - 1)) e)).length := by simpa using hj
  have he₂ : (b.set j (((⟨M, o⟩ : OCode).next ^ (k - 1)) e))[j] = (M.strand ^ (k - 1)) e :=
    List.getElem_set_self ..
  have hsc₂ : M.strand.SameCycle e ((M.strand ^ (k - 1)) e) := Params.U2.sc_pow ⟨M, o⟩ e (k - 1)
  have hC₂ : M.OnComp d (b.set j (((⟨M, o⟩ : OCode).next ^ (k - 1)) e))[j] := by
    rw [he₂]; exact onComp_of_sc d hC hsc₂
  by_cases hcs : (⟨M, o⟩ : OCode).Self c ∧ M.OnComp d ((⟨M, o⟩ : OCode).underIn c)
  · obtain ⟨hself, hCu⟩ := hcs
    have hsu : M.strand.SameCycle e ((⟨M, o⟩ : OCode).underIn c) :=
      sc_of_onComp o d hie (Params.O1.inc_underIn (⟨M, o⟩ : OCode) c) hC hCu
    obtain ⟨p, hp, hpe⟩ := Params.U2.exists_lt_period (⟨M, o⟩ : OCode) _ _ hsu
    obtain ⟨q, hq, hqe⟩ := Params.U2.exists_lt_period (⟨M, o⟩ : OCode) _ _ (hsu.trans hself)
    have hpq : p ≠ q := fun h => underIn_ne_overIn (⟨M, o⟩ : OCode) c (hpe.symm.trans (h ▸ hqe))
    have pp : PassAt M e c p :=
      ⟨hp, (congrArg Prod.fst hpe).trans (Params.U2.underIn_fst (⟨M, o⟩ : OCode) c)⟩
    have pq : PassAt M e c q :=
      ⟨hq, (congrArg Prod.fst hqe).trans (Params.U2.overIn_fst (⟨M, o⟩ : OCode) c)⟩
    have only : ∀ t, PassAt M e c t → t = p ∨ t = q := fun t ht => by
      rcases pass_cases o hie ht with h | h
      · exact Or.inl (pow_inj ht.1 hp (h.trans hpe.symm))
      · exact Or.inr (pow_inj ht.1 hq (h.trans hqe.symm))
    have F1 : p < q ↔ (k < p ∧ k < q) := by
      have hB : (⟨M, o⟩ : OCode).Bad b c ↔ p < q := by
        unfold OCode.Bad
        rw [← hpe, ← hqe, Params.U2.rank_pow _ b hb j hj p hp,
          Params.U2.rank_pow _ b hb j hj q hq]
        omega
      rw [← hB, hbad c]
      constructor
      · rintro ⟨t, t', hkt, htt, ht, ht'⟩
        rcases only t ht with rfl | rfl <;> rcases only t' ht' with rfl | rfl <;> omega
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_gt_of_ne hpq with h | h
        · exact ⟨p, q, h1, h, pp, pq⟩
        · exact ⟨q, p, h2, h, pq, pp⟩
    have F2 : ¬ (0 < p ∧ 0 < q ∧ p < k ∧ q < k) := by
      rintro ⟨h1, h1', h2, h2'⟩
      rcases Nat.lt_or_gt_of_ne hpq with h | h
      · exact hinn c p q pp pq (by omega) h (by omega)
      · exact hinn c q p pq pp (by omega) h (by omega)
    have F3 : (p = 0 ∨ q = 0) → (p = k ∨ q = k) := by
      intro h
      have hc : e.1 = c := by
        rcases h with h | h
        · have := pp.2; rwa [h, pow_zero, Equiv.Perm.one_apply] at this
        · have := pq.2; rwa [h, pow_zero, Equiv.Perm.one_apply] at this
      exact (only k ⟨hkm, hke.trans hc⟩).imp Eq.symm Eq.symm
    have F4 : (p = k ∨ q = k) → (p = 0 ∨ q = 0) := by
      intro h
      have hc : e.1 = c := by
        rcases h with h | h
        · have := pp.2; rw [h] at this; exact hke.symm.trans this
        · have := pq.2; rw [h] at this; exact hke.symm.trans this
      exact (only 0 ⟨strand_periodic M e, by rw [pow_zero, Equiv.Perm.one_apply]; exact hc⟩).imp
        Eq.symm Eq.symm
    have hr' := rank_flip_from hr _ hb₂ j hj₂ hC₂ e (k - 1) (by omega) he₂
    have hCo : M.OnComp d ((⟨M, o⟩ : OCode).overIn c) := onComp_of_sc d hCu hself
    have fu : flipLeg d ((⟨M, o⟩ : OCode).underIn c) = opp2 ((M.strand ^ p) e) := by
      rw [show flipLeg d ((⟨M, o⟩ : OCode).underIn c) = opp2 ((⟨M, o⟩ : OCode).underIn c)
        from if_pos hCu]
      exact congrArg opp2 hpe.symm
    have fo : flipLeg d ((⟨M, o⟩ : OCode).overIn c) = opp2 ((M.strand ^ q) e) := by
      rw [show flipLeg d ((⟨M, o⟩ : OCode).overIn c) = opp2 ((⟨M, o⟩ : OCode).overIn c)
        from if_pos hCo]
      exact congrArg opp2 hqe.symm
    unfold OCode.Bad at hbad'
    rw [underIn_flip hr, overIn_flip hr, fu, fo, hr' p hp, hr' q hq] at hbad'
    have hp' : p < Function.minimalPeriod M.strand e := hp
    have hq' : q < Function.minimalPeriod M.strand e := hq
    split_ifs at hbad' <;> omega
  · have hB : (⟨M, o⟩ : OCode).Bad b c := by
      by_cases hself : (⟨M, o⟩ : OCode).Self c
      · have hu : ¬ M.OnComp d ((⟨M, o⟩ : OCode).underIn c) := fun h => hcs ⟨hself, h⟩
        have hv : ¬ M.OnComp d ((⟨M, o⟩ : OCode).overIn c) := fun h =>
          hu (onComp_of_sc d h hself.symm)
        set x₂ := ((⟨M, o⟩ : OCode).next ^ (k - 1)) b[j] with hx₂
        unfold OCode.Bad at hbad' ⊢
        rw [underIn_flip hr, overIn_flip hr, flipLeg_of_not d hu, flipLeg_of_not d hv,
          rank_flip_off (o' := o') _ _ (hb₂.2.2 _ (Params.O1.inc_underIn (⟨M, o⟩ : OCode) c)) hu,
          rank_flip_off (o' := o') _ _ (hb₂.2.2 _ (Params.P4B.inc_overIn (⟨M, o⟩ : OCode) c)) hv,
          rank_set_off _ b j hj x₂ _ hsc₂ (fun h => hu (onComp_of_sc d hC h)),
          rank_set_off _ b j hj x₂ _ hsc₂ (fun h => hv (onComp_of_sc d hC h))] at hbad'
        exact hbad'
      · have hs' : ¬ (⟨M, o'⟩ : OCode).Self c := fun h => hself ((self_flip hr c).1 h)
        rw [bad_iff_idx _ _ (valid_flip hr _ hb₂) c hs', underIn_flip hr, overIn_flip hr,
          idx_flip (o := o) (o' := o') (d := d), idx_flip (o := o) (o' := o') (d := d)] at hbad'
        rw [bad_iff_idx _ b hb c hself]
        have hpy : ∀ y, decide (M.strand.SameCycle ((M.strand ^ (k - 1)) e) y) =
            decide (M.strand.SameCycle b[j] y) := fun y =>
          decide_eq_decide.2 ⟨fun h => hsc₂.trans h, fun h => hsc₂.symm.trans h⟩
        rwa [findIdx_set _ b j _ hj (hpy _), findIdx_set _ b j _ hj (hpy _)] at hbad'
    obtain ⟨t, t', hkt, htt, ht, ht'⟩ := (hbad c).1 hB
    exact hcs (self_of_twice o hie hC ht ht' htt)

end CompFlip
end KParams

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

/-- The lobe core from its geometric part. -/
theorem CompFlip.lobeCore_of_value {n : ℕ} (hmv : ∀ t : OCode, t.card = n → P.MoveAt t)
    (hv : P.LobeValue n) : P.LobeCore n :=
  CompFlip.lobeCore_of P hmv hv CompFlip.lobeRevDesc

/-- The self-crossing case of a reversal from the geometric part of the core. -/
theorem selfDescFlip_of_value {n : ℕ} (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hv : P.LobeValue n) : P.SelfDescFlip n :=
  CompFlip.selfDescFlip_of_lobe P hsw hmv (CompFlip.lobeCore_of_value P hmv hv)

/-- Reversing a component does not change the value, given the geometric part of the core. -/
theorem flip_step_of_value {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (hv : P.LobeValue n) (M : LinkCode)
    (hM : M.card = n) : P.FlipAt M :=
  P.flip_step_of_parts ih hsw hmv hv CompFlip.lobeRevDesc M hM

end KParams

end Khovanov.Code

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace CompFlip

/-- The common induction at the top level: a code with a base and a smaller code that are
descending with equal component counts, or reduce by one switch in parallel to a pair with a
smaller measure, have the same normalised value. -/
theorem head_steps (Q : ℕ → (N : OCode) → N.Starts → OCode → Prop)
    (hstep : ∀ k N b T, Q k N b T →
      (P.valueAt N b = P.stacked N ∧ P.value T.M = P.stacked T ∧ N.ncomp = T.ncomp) ∨
      ∃ (c : N.M.C) (c' : T.M.C), (∃ j < k, Q j (N.switch c) (N.bswitch b c) (T.switch c')) ∧
        P.valueAt N b = P.κ * P.valueAt (N.switch c) (N.bswitch b c) + P.terms P.value N.M c ∧
        P.value T.M = P.κ * P.value (T.switch c').M + P.terms P.value T.M c' ∧
        (N.switch c).sw - N.sw = (T.switch c').sw - T.sw ∧
        ∀ x, ClosedComp.tw P N (N.M.smooth c x) = ClosedComp.tw P T (T.M.smooth c' x))
    (k : ℕ) : ∀ N b T, Q k N b T →
      ((P.a ^ (-N.sw) : Rˣ) : R) * P.valueAt N b = P.norm T.M := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro N b T hQ
  rcases hstep k N b T hQ with ⟨h1, h2, h3⟩ | ⟨c, c', ⟨j, hj, hQ'⟩, h1, h2, hw, hm⟩
  · rw [ClosedComp.norm_oc, h1, h2, stacked, stacked, ← mul_assoc, ← mul_assoc, ClosedComp.zpow_mul,
      ClosedComp.zpow_mul, neg_add_cancel, neg_add_cancel, h3]
  · have e1 := IH j hj _ _ _ hQ'
    have hz : ((P.a ^ ((N.switch c).sw - N.sw) : Rˣ) : R) *
        ((P.a ^ (-(N.switch c).sw) : Rˣ) : R) = ((P.a ^ (-N.sw) : Rˣ) : R) := by
      rw [ClosedComp.zpow_mul]; congr 3; ring
    rw [h1, terms, ClosedComp.norm_step P T c' h2, ClosedComp.tw_switch, ← hw, ← hm false,
      ← hm true,
      ClosedComp.tw_eq, ClosedComp.tw_eq, ← e1]
    linear_combination (-(P.κ * P.valueAt (N.switch c) (N.bswitch b c))) * hz

/-- The skein relation below the level. -/
theorem skein_lt {n : ℕ} (ih : P.IH n) (T : OCode) (hT : T.card < n) (hP : T.M.Planar)
    (c : T.M.C) : P.value T.M = P.κ * P.value (T.switch c).M + P.terms P.value T.M c := by
  obtain ⟨b, hb⟩ := Params.valid_exists T
  rw [← ih.indep T.M hT hP T.o b hb, ih.switch T hT hP b hb c,
    ih.indep (T.switch c).M hT (LinkCode.planar_switch T.M c hP) (T.switch c).o _
      (Params.valid_bswitch T b c hb)]

open Params.P4A in
/-- A closed top component at the head of a base of a code at the level: the value along the
base is the normalised value of the erasure. -/
theorem ctop_head {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (N : OCode) (hN : N.card = n) (hP : N.M.Planar) (U : N.Arc) (hU : U.IsTop)
    (hC : U.Closed) (hpos : 0 < U.len) (b : N.Starts) (hb : N.Valid b)
    (hh : b.head? = some U.start) :
    ((P.a ^ (-N.sw) : Rˣ) : R) * P.valueAt N b = P.norm (N.M.erase U.cross) := by
  let Q : ℕ → (N : OCode) → N.Starts → OCode → Prop := fun k N b T => N.M.Planar ∧
    T.M.Planar ∧ N.card = n ∧ T.card < n ∧ N.Valid b ∧ ∃ U : N.Arc, U.IsTop ∧ U.Closed ∧
      Nonempty (OIso (N.erase U.cross).o T.o) ∧ b.head? = some U.start ∧ nbad N b ≤ k
  have hlt : (N.erase U.cross).card < n := by
    have h1 : (N.erase U.cross).card = N.card - U.cross.card := LinkCode.card_erase _ _
    have h2 : 0 < U.cross.card :=
      Finset.card_pos.2 ⟨U.start.1, (Params.U1.mem_cross N U _).2 ⟨0, hpos, rfl⟩⟩
    have h3 : U.cross.card ≤ N.card := Finset.card_le_univ _
    omega
  refine head_steps P Q ?_ (nbad N b) N b (N.erase U.cross)
    ⟨hP, planar_erase_closed N hP U hU hC, hN, hlt, hb, U, hU, hC, ⟨OIso.refl _⟩, hh, le_rfl⟩
  rintro k N b T ⟨hP, hT, hN, hNT, hb, U, hU, hC, ⟨j⟩, hh, hk⟩
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := desc_transfer_closed N T U hU hC j b hb hh hd
    refine ⟨P.valueAt_desc N b hd, ?_, ?_⟩
    · rw [← ih.indep T.M hNT hT T.o b' hb']; exact P.valueAt_desc T b' hd'
    · rw [← ncomp_erase N U.cross]; exact ncomp_oiso _ _ j
  · right
    obtain ⟨c, hc⟩ := not_forall_not.1 hd
    have hcU : c ∉ U.cross := fun h => not_bad_of_top N U hU b hb hh c h hc
    set c' : T.M.C := j.e ⟨c, hcU⟩ with hc'
    have hsg : N.sign c = T.sign c' := by
      rw [hc', ← sign_erase N U.cross c hcU]
      exact (sign_oiso _ _ j _).symm
    have hself : T.Self c' ↔ N.Self c := by
      rw [← self_erase N U.cross c hcU]
      exact self_oiso _ _ j _
    exact ⟨c, c', ⟨nbad (N.switch c) (N.bswitch b c),
      lt_of_lt_of_le (nbad_switch N b hb c hc) hk, LinkCode.planar_switch N.M c hP,
      LinkCode.planar_switch T.M c' hT, hN, hNT, Params.valid_bswitch N b c hb, aswitch U c,
      isTop_switch N U hU c hcU, closed_switch N U hC c hcU, erase_switch N T U j c hcU,
      head_bswitch N U b hh c, le_rfl⟩,
      hsw N hN hP b hb c, skein_lt P ih T hNT hT c', ClosedComp.sw_switch_eq N T c c' hsg hself,
      fun x => ClosedComp.term_top P ih N T hP hT hN.le U hU hC j c hcU x⟩

open OCode in
open Params.O4 in
/-- A top lobe with no crossing passed twice inside: erasing it removes exactly the sign of its
crossing from the self-writhe. -/
theorem sw_top_lobe (X : OCode) (hP : X.M.Planar) (A : X.Arc)
    (hA : (⟨A.start, A.len + 1⟩ : X.Arc).IsTop) (hw : (A.pass A.len).1 = A.start.1)
    (hpos : 0 < A.len)
    (hin : ∀ i i', 0 < i → i < i' → i' < A.len → (A.pass i).1 ≠ (A.pass i').1) :
    X.sw = (X.sign A.start.1 : ℤ) + (X.erase A.cross).sw := by
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA
  obtain ⟨x, hxdef⟩ : ∃ x, x = A.start.1 := ⟨_, rfl⟩
  rw [← hxdef] at hw ⊢
  have hp0 : A.pass 0 = A.start := rfl
  have hinc' : ∀ i, X.Inc (A.pass i) := fun i => (Params.U1.inc_pow X A.start i).2 hinc
  have hmemP : ∀ c, c ∈ (⟨A.start, A.len + 1⟩ : X.Arc).cross ↔
      ∃ i < A.len + 1, (A.pass i).1 = c := fun c => Params.U1.mem_cross X _ c
  have hmemA : ∀ c, c ∈ A.cross ↔ ∃ i < A.len, (A.pass i).1 = c :=
    fun c => Params.U1.mem_cross X A c
  have hinj' : ∀ i < A.len + 1, ∀ j < A.len + 1, A.pass i = A.pass j → i = j := hinj
  obtain ⟨i0, hi0, hio, hiu⟩ := htop x ((hmemP x).2 ⟨0, by omega, hxdef.symm⟩)
  have hiu' : ∀ j < A.len + 1, A.pass j = X.underIn x → i0 < j := hiu
  have hso : A.start = X.overIn x := by
    rcases inc_cases X A.start hinc with h | h
    · rw [← hxdef] at h
      exact absurd (hiu' 0 (by omega) h) (by omega)
    · rw [← hxdef] at h; exact h
  have hku : A.pass A.len = X.underIn x := by
    rcases inc_cases X (A.pass A.len) (hinc' _) with h | h
    · rw [h, hw]
    · rw [hw] at h
      have := hinj' 0 (by omega) A.len (by omega) (hp0.trans (hso.trans h.symm))
      omega
  have hx : X.Self x := by
    unfold OCode.Self
    rw [← hku, ← hso]
    exact (Params.U2.sc_pow X A.start A.len).symm
  have hwA : ∀ i, w X x i = A.pass i := fun i => by
    show (X.next ^ i) (X.overIn x) = (X.next ^ i) A.start
    rw [hso]
  have hrr : rr X x = A.len := by
    obtain ⟨-, h1, h2⟩ := pos_spec X hx.symm
    rcases lt_trichotomy (rr X x) A.len with h | h | h
    · have := hinj' (rr X x) (by omega) A.len (by omega) (by
        show (X.next ^ rr X x) A.start = A.pass A.len
        rw [hso, hku]; exact h1)
      omega
    · exact h
    · exact absurd (by rw [← hso]; exact hku) (h2 A.len h)
  have hper : (sig X x ^ A.len) (X.underIn x) = X.underIn x := by
    rw [← hrr, sig_pow_u hx _ (rr_pos hx) le_rfl, w_rr hx]
  have hA2 : ∀ i, 1 ≤ i → i ≤ A.len → (sig X x).SameCycle (X.underIn x) (A.pass i) :=
    fun i h1 h2 => ⟨(i : ℤ), by rw [zpow_natCast, sig_pow_u hx i h1 (hrr ▸ h2), hwA]⟩
  have hA1 : ∀ a, (sig X x).SameCycle (X.underIn x) a →
      ∃ i, 1 ≤ i ∧ i ≤ A.len ∧ a = A.pass i := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := cyc_lt (sig X x) hpos hper ha
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact ⟨A.len, hpos, le_rfl, hku.symm⟩
    · exact ⟨m, h0, hm.le, by rw [sig_pow_u hx m h0 (hrr ▸ hm.le), hwA]⟩
  have hunder : ∀ c, c ≠ x → ¬ (sig X x).SameCycle (X.underIn x) (X.underIn c) := by
    intro c hc hs
    obtain ⟨i, h1, h2, he⟩ := hA1 _ hs
    have hci : (A.pass i).1 = c := by rw [← he]; exact underIn_fst X c
    have hik : i ≠ A.len := fun h => hc (by rw [← hci, h, hw])
    obtain ⟨i', -, hio', hiu2⟩ := htop c ((hmemP c).2 ⟨i, by omega, hci⟩)
    have hlt : i' < i := hiu2 i (show i < A.len + 1 by omega) he.symm
    have hci' : (A.pass i').1 = c := by
      rw [show A.pass i' = X.overIn c from hio']; exact overIn_fst X c
    have hi'0 : i' ≠ 0 := fun h => hc (by rw [← hci', h, hp0, hxdef])
    exact hin i' i (by omega) hlt (by omega) (hci'.trans hci.symm)
  have hover : ∀ c, c ≠ x → c ∈ A.cross →
      (sig X x).SameCycle (X.underIn x) (X.overIn c) := by
    intro c hc hcA
    obtain ⟨i, hi, hci⟩ := (hmemA c).1 hcA
    have hi0 : i ≠ 0 := fun h => hc (by rw [← hci, h, hp0, hxdef])
    rcases inc_cases X (A.pass i) (hinc' i) with e | e <;> rw [hci] at e
    · exact absurd (by rw [← e]; exact hA2 i (by omega) (by omega)) (hunder c hc)
    · rw [← e]; exact hA2 i (by omega) (by omega)
  have hself : ∀ c, c ≠ x → c ∈ A.cross →
      (X.Self c ↔ (sig X x).SameCycle (X.overIn x) (X.underIn c)) := by
    intro c hc hcA
    obtain ⟨i, h1, h2, he⟩ := hA1 _ (hover c hc hcA)
    have hvo : X.next.SameCycle (X.overIn x) (X.overIn c) := by
      rw [he, ← hso]; exact Params.U2.sc_pow X A.start i
    constructor
    · intro hs
      rcases halves hx (hvo.trans (Equiv.Perm.SameCycle.symm hs)) with h | h
      · exact absurd h (hunder c hc)
      · exact h
    · intro h
      have := ((sameCycle_sig_iff hx (overIn_inc X x)).1 h).1
      exact this.symm.trans hvo
  have hset : A.cross.filter X.Self = insert x (Finset.univ.filter fun d =>
      d ≠ x ∧ (sig X x).SameCycle (X.underIn x) (X.overIn d) ∧
        (sig X x).SameCycle (X.overIn x) (X.underIn d)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcA, hs⟩
      by_cases hc : c = x
      · exact Or.inl hc
      · exact Or.inr ⟨hc, hover c hc hcA, (hself c hc hcA).1 hs⟩
    · rintro (hcx | ⟨hc, h1, h2⟩)
      · rw [hcx]
        exact ⟨(hmemA _).2 ⟨0, hpos, hxdef.symm⟩, hx⟩
      · obtain ⟨i, hi1, hi2, he⟩ := hA1 _ h1
        have hci : (A.pass i).1 = c := by rw [← he]; exact overIn_fst X c
        have hik : i ≠ A.len := fun h => hc (by rw [← hci, h, hw])
        have hcA : c ∈ A.cross := (hmemA c).2 ⟨i, by omega, hci⟩
        exact ⟨hcA, (hself c hc hcA).2 h2⟩
  have hz := iz_sig X hP x (X.underIn x) (X.overIn x) (not_sameCycle_uv hx)
  have hempty : (Finset.univ.filter fun d => d ≠ x ∧
      (sig X x).SameCycle (X.overIn x) (X.overIn d) ∧
        (sig X x).SameCycle (X.underIn x) (X.underIn d)) = ∅ :=
    Finset.filter_false_of_mem fun d _ h => hunder d h.1 h.2.2
  rw [Params.U1.sw_erase X A.cross, hset, Finset.sum_insert (by simp), hz, hempty,
    Finset.sum_empty, add_zero]

section
open OCode

/-- The ends of a top lobe: it starts at the over pass and ends before the under pass. -/
theorem top_lobe_ends (X : OCode) (A : X.Arc) (hA : (⟨A.start, A.len + 1⟩ : X.Arc).IsTop)
    (hw : (A.pass A.len).1 = A.start.1) (hpos : 0 < A.len) :
    A.start = X.overIn A.start.1 ∧ A.pass A.len = X.underIn A.start.1 := by
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA
  have hinj' : ∀ i < A.len + 1, ∀ j < A.len + 1, A.pass i = A.pass j → i = j := hinj
  obtain ⟨i0, -, -, hiu⟩ :=
    htop A.start.1 ((Params.U1.mem_cross X _ _).2 ⟨0, Nat.succ_pos _, rfl⟩)
  have hiu' : ∀ j < A.len + 1, A.pass j = X.underIn A.start.1 → i0 < j := hiu
  have hso : A.start = X.overIn A.start.1 := by
    rcases Params.O4.inc_cases X A.start hinc with h | h
    · exact absurd (hiu' 0 (by omega) h) (by omega)
    · exact h
  refine ⟨hso, ?_⟩
  rcases Params.O4.inc_cases X (A.pass A.len) ((Params.U1.inc_pow X A.start _).2 hinc) with
    h | h
  · rw [h, hw]
  · rw [hw] at h
    have := hinj' 0 (by omega) A.len (by omega) (hso.trans h.symm)
    omega

/-- A top lobe without its last pass is a top arc. -/
theorem top_prefix (X : OCode) (A : X.Arc) (hA : (⟨A.start, A.len + 1⟩ : X.Arc).IsTop)
    (hw : (A.pass A.len).1 = A.start.1) (hpos : 0 < A.len) : A.IsTop := by
  obtain ⟨hso, -⟩ := top_lobe_ends X A hA hw hpos
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA
  have hinj' : ∀ i < A.len + 1, ∀ j < A.len + 1, A.pass i = A.pass j → i = j := hinj
  refine ⟨⟨hinc, fun i hi j hj h => hinj' i (by omega) j (by omega) h⟩, fun c hc => ?_⟩
  obtain ⟨i, hi, hci⟩ := (Params.U1.mem_cross X A c).1 hc
  obtain ⟨i', hi', hio, hiu⟩ :=
    htop c ((Params.U1.mem_cross X _ c).2 ⟨i, Nat.lt_succ_of_lt hi, hci⟩)
  have hi'' : i' < A.len + 1 := hi'
  have hne : i' ≠ A.len := by
    rintro rfl
    have h1 : A.pass A.len = X.overIn c := hio
    have hc' : c = A.start.1 := by rw [← hw, h1]; exact (Params.O4.overIn_fst X c).symm
    rw [hc', ← hso] at h1
    have := hinj' A.len (by omega) 0 (by omega) h1
    omega
  exact ⟨i', by omega, hio, fun j hj h => hiu j (show j < A.len + 1 by omega) h⟩

/-- Smoothing terms off a top lobe agree after erasing it. -/
theorem lobe_term {n : ℕ} (ih : P.IH n) (N T : OCode) (hP : N.M.Planar) (hT : T.M.Planar)
    (hN : N.card ≤ n) (A : N.Arc) (hA : (⟨A.start, A.len + 1⟩ : N.Arc).IsTop)
    (hw : (A.pass A.len).1 = A.start.1) (hpos : 0 < A.len)
    (hin : ∀ i i', 0 < i → i < i' → i' < A.len → (A.pass i).1 ≠ (A.pass i').1)
    (j : OIso (N.erase A.cross).o T.o) (c : N.M.C) (hc : c ∉ A.cross) (x : Bool) :
    ClosedComp.tw P N (N.M.smooth c x) = ClosedComp.tw P T (T.M.smooth (j.e ⟨c, hc⟩) x) := by
  rw [ClosedComp.tw_eq, ClosedComp.tw_eq]
  have hsm : (N.M.smooth c x).card < n := by
    have h1 := LinkCode.card_smooth N.M c x
    have h0 : 0 < N.card := Fintype.card_pos_iff.2 ⟨c⟩
    change Fintype.card _ < n
    change N.card ≤ n at hN
    unfold OCode.card at h0 hN
    omega
  have hPs : (N.M.smooth c x).Planar := Params.P3.planar_smooth_code _ _ _ hP
  have hPs' : (T.M.smooth (j.e ⟨c, hc⟩) x).Planar := Params.P3.planar_smooth_code _ _ _ hT
  obtain ⟨hso, hku⟩ := top_lobe_ends N A hA hw hpos
  have hAtop := top_prefix N A hA hw hpos
  have hav : ∀ i < A.len, (A.pass i).1 ≠ c := fun i hi h =>
    hc ((Params.U1.mem_cross N A c).2 ⟨i, hi, h⟩)
  have hav' : ∀ i < (⟨A.start, A.len + 1⟩ : N.Arc).len,
      ((⟨A.start, A.len + 1⟩ : N.Arc).pass i).1 ≠ c := fun i hi h => by
    have hi' : i < A.len + 1 := hi
    rcases Nat.lt_or_ge i A.len with h1 | h1
    · exact hav i h1 h
    · have hie : i = A.len := by omega
      rw [hie] at h
      exact hav 0 hpos ((hw.symm.trans h : A.start.1 = c))
  have hpos' : 0 < (⟨A.start, A.len + 1⟩ : N.Arc).len := Nat.succ_pos _
  obtain ⟨o', hout⟩ := ClosedComp.exists_out_false (N.M.smooth c x) (BaseMove.oStart c x A hav hpos)
  let V := BaseMove.oArc c x A hav hpos o'
  have hVtop : V.IsTop := BaseMove.oArc_top c x A hav hpos o' hAtop.1 hout hAtop
  have hVtop' : (⟨V.start, V.len + 1⟩ : (⟨_, o'⟩ : OCode).Arc).IsTop :=
    BaseMove.oArc_top c x ⟨A.start, A.len + 1⟩ hav' hpos' o' hA.1 hout hA
  have hκ : ∀ i, i < A.len + 1 → ClosedComp.κ c x (V.pass i) = A.pass i := fun i hi =>
    BaseMove.oκ_pass c x ⟨A.start, A.len + 1⟩ hav' hpos' o' i hi
  have hmem : ∀ y, y ∈ V.cross ↔ y.1 ∈ A.cross := BaseMove.mem_oArc c x A hav hpos o'
  have hwV : (V.pass V.len).1 = V.start.1 := by
    refine Subtype.ext ?_
    have := congrArg Prod.fst (hκ A.len (by omega))
    exact this.trans hw
  have hinV : ∀ i i', 0 < i → i < i' → i' < V.len → (V.pass i).1 ≠ (V.pass i').1 := by
    intro i i' h0 h1 h2 h
    have h2' : i' < A.len := h2
    have e1 := congrArg Prod.fst (hκ i (by omega))
    have e2 := congrArg Prod.fst (hκ i' (by omega))
    exact hin i i' h0 h1 h2' (e1.symm.trans ((congrArg Subtype.val h).trans e2))
  obtain ⟨ι⟩ := ClosedComp.iso_smooth_erase N.M c x A.cross hc V.cross hmem
  have e : Iso ((N.M.smooth c x).erase V.cross) (T.M.smooth (j.e ⟨c, hc⟩) x) :=
    ι.trans (j.toIso.smooth ⟨c, hc⟩ x)
  have hEP : ((N.M.smooth c x).erase V.cross).Planar := e.symm.planar hPs'
  have hnorm : P.norm (N.M.smooth c x) = P.norm ((N.M.smooth c x).erase V.cross) :=
    BaseMove.norm_erase_topU P ih ⟨_, o'⟩ hsm V hVtop hPs hEP
  have hle : ((N.M.smooth c x).erase V.cross).card < n :=
    lt_of_le_of_lt (Params.P4A.card_erase_le ⟨_, o'⟩ V.cross) hsm
  have hv := P.value_iso_lt ih _ _ hle hEP hPs' e
  unfold norm at hnorm
  rw [← sw_eq_swU _ o', ← sw_eq_swU _ (o'.erase V.cross)] at hnorm
  have e1 := sw_top_lobe ⟨_, o'⟩ hPs V hVtop' hwV hpos hinV
  have e2 := sw_top_lobe N hP A hA hw hpos hin
  have e3 : (N.erase A.cross).sw = T.sw := Params.P4A.sw_oiso _ _ j
  have e4 : (⟨_, o'⟩ : OCode).sign V.start.1 = N.sign A.start.1 := by
    have ha1 : o'.out (V.start.1, 1) = N.o.out (A.start.1, 1) :=
      BaseMove.oagree c x ⟨A.start, A.len + 1⟩ hav' hpos' o' hA.1 hout V.start.1 1 0 hpos' (by
        have h0 : (⟨A.start, A.len + 1⟩ : N.Arc).pass 0 = N.overIn A.start.1 := hso
        rcases ArcCarry.overIn_cases N A.start.1 with e | e <;> rw [e] at h0 <;> [left; right] <;>
          exact h0)
    have ha0 : o'.out (V.start.1, 0) = N.o.out (A.start.1, 0) :=
      BaseMove.oagree c x ⟨A.start, A.len + 1⟩ hav' hpos' o' hA.1 hout V.start.1 0 A.len
        (Nat.lt_succ_self _) (by
        have h0 : (⟨A.start, A.len + 1⟩ : N.Arc).pass A.len = N.underIn A.start.1 := hku
        rcases ArcCarry.underIn_cases N A.start.1 with e | e <;> rw [e] at h0 <;>
          [left; right] <;>
          exact h0)
    have h3' := o'.opp V.start.1 1
    have h3 := N.o.opp A.start.1 1
    rw [show (1 + 2 : ZMod 4) = 3 from rfl] at h3 h3'
    show (if o'.out (V.start.1, if o'.out (V.start.1, 0) then 3 else 1) then (1 : ℤˣ) else -1) =
      (if N.o.out (A.start.1, if N.o.out (A.start.1, 0) then 3 else 1) then 1 else -1)
    rw [ha0]
    by_cases h : N.o.out (A.start.1, 0)
    · rw [if_pos h, h3', h3, ha1]
    · rw [if_neg h, ha1]
  have e4' : (((⟨_, o'⟩ : OCode).sign V.start.1 : ℤˣ) : ℤ) = ((N.sign A.start.1 : ℤˣ) : ℤ) :=
    congrArg _ e4
  have hexp : -T.sw = ((⟨_, o'⟩ : OCode).sw - N.sw) +
      -(⟨_, o'.erase V.cross⟩ : OCode).sw := by
    change _ = _ + -((⟨_, o'⟩ : OCode).erase V.cross).sw
    linarith
  have hexp2 : -N.sw = ((⟨_, o'⟩ : OCode).sw - N.sw) + -(⟨_, o'⟩ : OCode).sw := by ring
  rw [hexp2, hexp, ← ClosedComp.zpow_mul, ← ClosedComp.zpow_mul, mul_assoc, mul_assoc, ← hv]
  exact congrArg _ hnorm

end

section
open OCode

/-- The crossings of a lobe with its last pass are the crossings of the lobe. -/
theorem cross_succ {X : OCode} (A : X.Arc) (hw : (A.pass A.len).1 = A.start.1)
    (hpos : 0 < A.len) : (⟨A.start, A.len + 1⟩ : X.Arc).cross = A.cross := by
  ext c
  rw [Params.U1.mem_cross, Params.U1.mem_cross]
  constructor
  · rintro ⟨i, hi, hci⟩
    have hi' : i < A.len + 1 := hi
    rcases Nat.lt_or_ge i A.len with h | h
    · exact ⟨i, h, hci⟩
    · have : i = A.len := by omega
      subst this
      exact ⟨0, hpos, hw.symm.trans hci⟩
  · rintro ⟨i, hi, hci⟩
    exact ⟨i, Nat.lt_succ_of_lt hi, hci⟩

open Params.P4A in
/-- A lobe at the head of a base of a code at the level, with no crossing passed twice inside
and no bad crossing on it: the value along the base is the normalised value of the erasure. -/
theorem lobe_head {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (N : OCode) (hN : N.card = n) (hP : N.M.Planar) (A : N.Arc) (l : N.Starts)
    (hb : N.Valid (A.start :: l)) (hper : A.len < Function.minimalPeriod N.next A.start)
    (hw : (A.pass A.len).1 = A.start.1) (hpos : 0 < A.len)
    (hin : ∀ i i', 0 < i → i < i' → i' < A.len → (A.pass i).1 ≠ (A.pass i').1)
    (hbad : ∀ c ∈ A.cross, ¬ N.Bad (A.start :: l) c) :
    (N.M.erase A.cross).card < n ∧ (N.M.erase A.cross).Planar ∧
      ((P.a ^ (-N.sw) : Rˣ) : R) * P.valueAt N (A.start :: l) = P.norm (N.M.erase A.cross) := by
  let Q : ℕ → (N : OCode) → N.Starts → OCode → Prop := fun k N b T => N.M.Planar ∧
    T.M.Planar ∧ N.card = n ∧ T.card < n ∧ N.Valid b ∧ ∃ A : N.Arc,
      (⟨A.start, A.len + 1⟩ : N.Arc).IsTop ∧ (A.pass A.len).1 = A.start.1 ∧ 0 < A.len ∧
      (∀ i i', 0 < i → i < i' → i' < A.len → (A.pass i).1 ≠ (A.pass i').1) ∧
      Nonempty (OIso (N.erase A.cross).o T.o) ∧ b.head? = some A.start ∧ nbad N b ≤ k
  have hA : (⟨A.start, A.len + 1⟩ : N.Arc).IsTop :=
    Params.U2.top_of_first N A.start l hb (A.len + 1) hper fun c hc =>
      hbad c (cross_succ A hw hpos ▸ hc)
  have hAtop := top_prefix N A hA hw hpos
  have hne : A.pass A.len ≠ A.start := fun h => by
    have := hA.1.2 A.len (Nat.lt_succ_self _) 0 (Nat.succ_pos _) h
    omega
  have hEP : (N.erase A.cross).M.Planar := Params.P5B.planar_erase_lobe N hP A hAtop.1 hw hne
  have hlt : (N.erase A.cross).card < n := by
    have h1 : (N.erase A.cross).card = N.card - A.cross.card := LinkCode.card_erase _ _
    have h2 : 0 < A.cross.card :=
      Finset.card_pos.2 ⟨A.start.1, (Params.U1.mem_cross N A _).2 ⟨0, hpos, rfl⟩⟩
    have h3 : A.cross.card ≤ N.card := Finset.card_le_univ _
    omega
  refine ⟨hlt, hEP, head_steps P Q ?_ (nbad N (A.start :: l)) N (A.start :: l) (N.erase A.cross)
    ⟨hP, hEP, hN, hlt, hb, A, hA, hw, hpos, hin, ⟨OIso.refl _⟩, rfl, le_rfl⟩⟩
  rintro k N b T ⟨hP, hT, hN, hNT, hb, A, hA, hw, hpos, hin, ⟨j⟩, hh, hk⟩
  have hAtop := top_prefix N A hA hw hpos
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := Params.O1.base_iso N T A.cross j b hb fun c _ => hd c
    refine ⟨P.valueAt_desc N b hd, ?_, ?_⟩
    · rw [← ih.indep T.M hNT hT T.o b' hb']; exact P.valueAt_desc T b' hd'
    · rw [← ncomp_erase N A.cross]; exact ncomp_oiso _ _ j
  · right
    obtain ⟨c, hc⟩ := not_forall_not.1 hd
    have hcA : c ∉ A.cross := fun h => not_bad_of_top N A hAtop b hb hh c h hc
    have hcA' : c ∉ (⟨A.start, A.len + 1⟩ : N.Arc).cross := by
      rw [cross_succ A hw hpos]; exact hcA
    set c' : T.M.C := j.e ⟨c, hcA⟩ with hc'
    have hsg : N.sign c = T.sign c' := by
      rw [hc', ← sign_erase N A.cross c hcA]
      exact (sign_oiso _ _ j _).symm
    have hself : T.Self c' ↔ N.Self c := by
      rw [← self_erase N A.cross c hcA]
      exact self_oiso _ _ j _
    have hps : ∀ i, ((aswitch A c).pass i).1 = (A.pass i).1 := fun i => by
      rw [pass_switch]; exact turn_fst N.M c _
    have hst : (aswitch A c).start.1 = A.start.1 := turn_fst N.M c _
    exact ⟨c, c', ⟨nbad (N.switch c) (N.bswitch b c),
      lt_of_lt_of_le (nbad_switch N b hb c hc) hk, LinkCode.planar_switch N.M c hP,
      LinkCode.planar_switch T.M c' hT, hN, hNT, Params.valid_bswitch N b c hb, aswitch A c,
      isTop_switch N ⟨A.start, A.len + 1⟩ hA c hcA', (hps _).trans (hw.trans hst.symm), hpos,
      fun i i' h0 h1 h2 h => hin i i' h0 h1 h2 ((hps i).symm.trans (h.trans (hps i'))),
      erase_switch N T A j c hcA, head_bswitch N A b hh c, le_rfl⟩,
      hsw N hN hP b hb c, skein_lt P ih T hNT hT c', ClosedComp.sw_switch_eq N T c c' hsg hself,
      fun x => lobe_term P ih N T hP hT hN.le A hA hw hpos hin j c hcA x⟩

/-- An incoming leg at a crossing passed twice on a strand cycle is one of the two passes. -/
theorem twice_cases {M : LinkCode} (o : M.Orientation) {e : M.C × ZMod 4}
    (he : (⟨M, o⟩ : OCode).Inc e) {c : M.C} {t t' : ℕ} (h : PassAt M e c t)
    (h' : PassAt M e c t') (htt : t < t') (a : M.C × ZMod 4) (ha : (⟨M, o⟩ : OCode).Inc a)
    (hac : a.1 = c) : a = (M.strand ^ t) e ∨ a = (M.strand ^ t') e := by
  have hne : (M.strand ^ t) e ≠ (M.strand ^ t') e := fun hq =>
    absurd (pow_inj h.1 h'.1 hq) (by omega)
  have hc := Params.O4.inc_cases (⟨M, o⟩ : OCode) a ha
  rw [hac] at hc
  rcases pass_cases o he h with h1 | h1 <;> rcases pass_cases o he h' with h2 | h2 <;>
    rcases hc with h3 | h3
  · exact absurd (h1.trans h2.symm) hne
  · exact absurd (h1.trans h2.symm) hne
  · exact Or.inl (h3.trans h1.symm)
  · exact Or.inr (h3.trans h2.symm)
  · exact Or.inr (h3.trans h2.symm)
  · exact Or.inl (h3.trans h1.symm)
  · exact absurd (h1.trans h2.symm) hne
  · exact absurd (h1.trans h2.symm) hne

/-- `ClosedComp.flipO` reverses the component of its leg. -/
theorem reversed_flipO {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4) :
    M.Reversed o (ClosedComp.flipO o d) d := fun e => by
  show (if M.OnComp d e then !o.out e else o.out e) = _
  by_cases h : M.OnComp d e
  · rw [if_pos h, decide_eq_true h]; cases o.out e <;> rfl
  · rw [if_neg h, decide_eq_false h]; cases o.out e <;> rfl

/-- The value in the lobe state is the stacked value: the first component of the base (if the
lobe is on a later one) or the lobe is erased by parallel switching, and the erasure is
descending for the reversed orientation. -/
theorem lobeValue {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t) :
    P.LobeValue n := by
  intro M hM hP o d b hb j hj hC k hl hbad
  have hr := reversed_flipO o d
  have hdesc := lobeRevDesc M o (ClosedComp.flipO o d) d hr b hb j hj hC k hl hbad
  have hb₂ := valid_flip hr _ (valid_set_pow (⟨M, o⟩ : OCode) j (k - 1) b hb hj)
  have hnc : (⟨M, ClosedComp.flipO o d⟩ : OCode).ncomp = (⟨M, o⟩ : OCode).ncomp := by
    unfold OCode.ncomp
    rw [Params.U2.ncycles_valid _ b hb, Params.U2.ncycles_valid _ _ hb₂, List.length_map,
      List.length_set]
  have hnormS : ∀ S : Finset M.C, (M.erase S).card < n → (M.erase S).Planar →
      P.norm (M.erase S) = P.δ ^ ((⟨M, o⟩ : OCode).ncomp - 1) := by
    intro S hc hp
    obtain ⟨hv, hd'⟩ := BaseMove.desc_erase (⟨M, ClosedComp.flipO o d⟩ : OCode) S _ hb₂ hdesc
    have := BaseMove.norm_desc P ih ((⟨M, ClosedComp.flipO o d⟩ : OCode).erase S) hc hp _ hv hd'
    rw [Params.O1.ncomp_erase, hnc] at this
    exact this
  suffices H : ∃ S : Finset M.C, (M.erase S).card < n ∧ (M.erase S).Planar ∧
      ((P.a ^ (-(⟨M, o⟩ : OCode).sw) : Rˣ) : R) * P.valueAt ⟨M, o⟩ b = P.norm (M.erase S) by
    obtain ⟨S, hc, hp, hS⟩ := H
    rw [hnormS S hc hp] at hS
    rw [stacked, ← hS, ← mul_assoc, ClosedComp.zpow_mul, add_neg_cancel, zpow_zero, Units.val_one,
      one_mul]
  obtain ⟨e₀, l, rfl⟩ : ∃ e₀ l, b = e₀ :: l := by
    cases b with
    | nil => exact absurd hj (by simp)
    | cons e₀ l => exact ⟨e₀, l, rfl⟩
  have hinc := hb.1 _ (List.getElem_mem hj)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hl' : Lobe M e₀ k := hl
    have hbad' : ∀ c, (⟨M, o⟩ : OCode).Bad (e₀ :: l) c ↔ LobeBad M e₀ k c := hbad
    have hinc' : (⟨M, o⟩ : OCode).Inc e₀ := hinc
    obtain ⟨hk0, ⟨hkm, hke⟩, hinn⟩ := hl'
    let A : (⟨M, o⟩ : OCode).Arc := ⟨e₀, k⟩
    have hres := lobe_head P ih hsw ⟨M, o⟩ hM hP A l hb hkm hke hk0
      (fun i i' h0 h1 h2 h => by
        have h2' : i' < k := h2
        exact hinn _ i i' ⟨by omega, rfl⟩ ⟨by omega, h.symm⟩ h0 h1 h2')
      (fun c hc hB => by
        obtain ⟨t, t', hkt, htt, ht, ht'⟩ := (hbad' c).1 hB
        obtain ⟨i, hi, hci⟩ := (Params.U1.mem_cross _ A c).1 hc
        have hi' : i < k := hi
        rcases twice_cases o hinc' ht ht' htt ((M.strand ^ i) e₀)
          ((Params.U1.inc_pow _ e₀ i).2 hinc') hci with h | h
        · have := pow_inj (show i < _ by omega) ht.1 h; omega
        · have := pow_inj (show i < _ by omega) ht'.1 h; omega)
    exact ⟨A.cross, hres⟩
  · set U : (⟨M, o⟩ : OCode).Arc :=
      ⟨e₀, Function.minimalPeriod (⟨M, o⟩ : OCode).next e₀⟩ with hUdef
    have hpos : 0 < U.len := Params.U1.period_pos _ e₀
    have hC : U.Closed := Params.U1.pow_period _ e₀
    have hmem : (e₀ :: l)[j] ∈ l := by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact List.getElem_mem _
    have hnsc : ¬ M.strand.SameCycle e₀ (e₀ :: l)[j] := List.rel_of_pairwise_cons hb.2.1 hmem
    have hU : U.IsTop := Params.U2.top_of_first _ e₀ l hb _ le_rfl fun c hc hB => by
      obtain ⟨t, t', hkt, htt, ht, ht'⟩ := (hbad c).1 hB
      obtain ⟨i, hi, hci⟩ := (Params.U1.mem_cross _ U c).1 hc
      have hsc0 : M.strand.SameCycle e₀ ((M.strand ^ i) e₀) := Params.U2.sc_pow ⟨M, o⟩ e₀ i
      rcases twice_cases o hinc ht ht' htt ((M.strand ^ i) e₀)
        ((Params.U1.inc_pow _ e₀ i).2 (hb.1 e₀ (List.mem_cons_self ..))) hci with h | h
      · have h2 : M.strand.SameCycle ((M.strand ^ i) e₀) (e₀ :: l)[j] := by
          rw [h]; exact (Params.U2.sc_pow ⟨M, o⟩ _ t).symm
        exact hnsc (hsc0.trans h2)
      · have h2 : M.strand.SameCycle ((M.strand ^ i) e₀) (e₀ :: l)[j] := by
          rw [h]; exact (Params.U2.sc_pow ⟨M, o⟩ _ t').symm
        exact hnsc (hsc0.trans h2)
    have hlt : (M.erase U.cross).card < n := by
      have h1 : (M.erase U.cross).card = M.card - U.cross.card := LinkCode.card_erase _ _
      have h2 : 0 < U.cross.card :=
        Finset.card_pos.2 ⟨e₀.1, (Params.U1.mem_cross _ U _).2 ⟨0, hpos, rfl⟩⟩
      have h3 : U.cross.card ≤ M.card := Finset.card_le_univ _
      omega
    exact ⟨U.cross, hlt, Params.P3.planar_erase_closed U hP hC,
      ctop_head P ih hsw ⟨M, o⟩ hM hP U hU hC hpos _ hb rfl⟩

end

end CompFlip

/-- Reversing a component does not change the value. -/
theorem flip_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hmv : ∀ t : OCode, t.card = n → P.MoveAt t) (M : LinkCode) (hM : M.card = n) :
    P.FlipAt M :=
  P.flip_step_of_value ih hsw hmv (CompFlip.lobeValue P ih hsw) M hM

end KParams
end Khovanov.Code
