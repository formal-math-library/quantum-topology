import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Arc

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace ClosedComp

/-- A value relative to the self-writhe of `s`: `a ^ (swU M - sw s) * norm M`. -/
noncomputable def tw (s : OCode) (M : LinkCode) : R :=
  ((P.a ^ (M.swU - s.sw) : Rˣ) : R) * P.norm M

theorem zpow_mul (x y : ℤ) :
    ((P.a ^ x : Rˣ) : R) * ((P.a ^ y : Rˣ) : R) = ((P.a ^ (x + y) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem value_eq_tw (s : OCode) (M : LinkCode) :
    P.value M = ((P.a ^ s.sw : Rˣ) : R) * tw P s M := by
  unfold tw norm
  rw [← mul_assoc, ← mul_assoc, zpow_mul, zpow_mul]
  ring_nf
  rw [zpow_zero, Units.val_one, one_mul]

theorem norm_oc (s : OCode) : P.norm s.M = ((P.a ^ (-s.sw) : Rˣ) : R) * P.value s.M := by
  unfold norm
  rw [← sw_eq_swU s.M s.o]

/-- One skein step on the normalised value. -/
theorem norm_step (N : OCode) (c : N.M.C)
    (h : P.value N.M = P.κ * P.value (N.switch c).M + P.terms P.value N.M c) :
    P.norm N.M = P.κ * tw P N (N.switch c).M +
      P.z * (tw P N (N.M.smooth c false) - P.κ * tw P N (N.M.smooth c true)) := by
  rw [norm_oc, h, terms, value_eq_tw P N, value_eq_tw P N (N.M.smooth c false),
    value_eq_tw P N (N.M.smooth c true)]
  have e : ((P.a ^ (-N.sw) : Rˣ) : R) * ((P.a ^ N.sw : Rˣ) : R) = 1 := by
    rw [zpow_mul, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (P.κ * tw P N (N.switch c).M +
      P.z * (tw P N (N.M.smooth c false) - P.κ * tw P N (N.M.smooth c true))) * e

theorem tw_switch (N : OCode) (c : N.M.C) :
    tw P N (N.switch c).M =
      ((P.a ^ ((N.switch c).sw - N.sw) : Rˣ) : R) * P.norm (N.switch c).M := by
  unfold tw
  rw [← sw_eq_swU (N.switch c).M (N.switch c).o]

/-- The common induction: pairs that are descending with equal component counts, or that
reduce by one switch in parallel to a pair with a smaller measure, have equal norms. -/
theorem norm_eq_of_steps (Q : ℕ → OCode → OCode → Prop)
    (hstep : ∀ k N N', Q k N N' →
      (P.value N.M = P.stacked N ∧ P.value N'.M = P.stacked N' ∧ N.ncomp = N'.ncomp) ∨
      ∃ (c : N.M.C) (c' : N'.M.C), (∃ j < k, Q j (N.switch c) (N'.switch c')) ∧
        P.value N.M = P.κ * P.value (N.switch c).M + P.terms P.value N.M c ∧
        P.value N'.M = P.κ * P.value (N'.switch c').M + P.terms P.value N'.M c' ∧
        (N.switch c).sw - N.sw = (N'.switch c').sw - N'.sw ∧
        ∀ x, tw P N (N.M.smooth c x) = tw P N' (N'.M.smooth c' x))
    (k : ℕ) : ∀ N N', Q k N N' → P.norm N.M = P.norm N'.M := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro N N' hQ
  rcases hstep k N N' hQ with ⟨h1, h2, h3⟩ | ⟨c, c', ⟨j, hj, hQ'⟩, h1, h2, hw, hm⟩
  · rw [norm_oc, norm_oc, h1, h2, stacked, stacked, ← mul_assoc, ← mul_assoc, zpow_mul,
      zpow_mul, neg_add_cancel, neg_add_cancel, h3]
  · rw [norm_step P N c h1, norm_step P N' c' h2, tw_switch, tw_switch, hw,
      IH j hj _ _ hQ', hm, hm]

section level
variable {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
  (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M)
include ih hind

theorem indep_le (M : LinkCode) (hM : M.card ≤ n) : P.IndepAt M := by
  rcases lt_or_eq_of_le hM with h | h
  · exact ih.indep M h
  · exact hind M h

theorem value_desc (N : OCode) (hN : N.card ≤ n) (hP : N.M.Planar) (b : N.Starts)
    (hb : N.Valid b) (hd : N.Desc b) : P.value N.M = P.stacked N := by
  rw [← indep_le P ih hind N.M hN hP N.o b hb]
  exact P.valueAt_desc N b hd

include hsw in
theorem skein_le (N : OCode) (hN : N.card ≤ n) (hP : N.M.Planar) (c : N.M.C) :
    P.value N.M = P.κ * P.value (N.switch c).M + P.terms P.value N.M c := by
  obtain ⟨b, hb⟩ := Params.valid_exists N
  have hs : P.SwitchAt N := by
    rcases lt_or_eq_of_le hN with h | h
    · exact ih.switch N h
    · exact hsw N h
  rw [← indep_le P ih hind N.M hN hP N.o b hb, hs hP b hb c,
    indep_le P ih hind (N.switch c).M hN (LinkCode.planar_switch N.M c hP) (N.switch c).o _
      (Params.valid_bswitch N b c hb)]

end level

/-- Shift of every leg by two. -/
def sh (M : LinkCode) : Equiv.Perm (M.C × ZMod 4) :=
  Equiv.prodCongrRight fun _ => Equiv.addRight 2

theorem sh_apply (M : LinkCode) (e : M.C × ZMod 4) : sh M e = (e.1, e.2 + 2) := rfl

theorem sh_sh (M : LinkCode) (e : M.C × ZMod 4) : sh M (sh M e) = e := by
  rw [sh_apply, sh_apply, add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]

theorem strand_apply (M : LinkCode) (e : M.C × ZMod 4) : M.strand e = M.α (sh M e) := rfl

theorem strand_sh (M : LinkCode) (e : M.C × ZMod 4) : M.strand (sh M e) = M.α e := by
  rw [strand_apply, sh_sh]

theorem conj_sh (M : LinkCode) : sh M * M.strand * (sh M)⁻¹ = M.strand⁻¹ := by
  ext1 e
  rw [Equiv.Perm.eq_inv_iff_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have h : (sh M)⁻¹ e = sh M e := by rw [Equiv.Perm.inv_eq_iff_eq, sh_sh]
  rw [h, strand_apply, sh_sh, strand_apply, sh_sh, M.α_α]

theorem sameCycle_sh (M : LinkCode) (a b : M.C × ZMod 4) :
    M.strand.SameCycle (sh M a) (sh M b) ↔ M.strand.SameCycle a b := by
  rw [← Equiv.Perm.sameCycle_inv, ← conj_sh, Equiv.Perm.sameCycle_conj,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem onComp_sh (M : LinkCode) (d e : M.C × ZMod 4) : M.OnComp d (sh M e) ↔ M.OnComp d e := by
  unfold OnComp
  have h1 := sameCycle_sh M d e
  have h2 := sameCycle_sh M (sh M d) e
  rw [sh_sh] at h2
  change M.strand.SameCycle d (sh M e) ∨ M.strand.SameCycle (sh M d) (sh M e) ↔
    M.strand.SameCycle d e ∨ M.strand.SameCycle (sh M d) e
  rw [← h2, h1, or_comm]

theorem onComp_α (M : LinkCode) (d e : M.C × ZMod 4) : M.OnComp d (M.α e) ↔ M.OnComp d e := by
  rw [← strand_sh, ← onComp_sh M d e]
  unfold OnComp
  rw [Equiv.Perm.sameCycle_apply_right, Equiv.Perm.sameCycle_apply_right]

/-- The orientation reversed on the component of the leg `d`. -/
def flipO {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4) : M.Orientation where
  out e := if M.OnComp d e then !o.out e else o.out e
  opp c i := by
    have h : M.OnComp d (c, i + 2) ↔ M.OnComp d (c, i) := onComp_sh M d (c, i)
    by_cases h' : M.OnComp d (c, i)
    · rw [if_pos h', if_pos (h.2 h'), o.opp]
    · rw [if_neg h', if_neg (mt h.1 h'), o.opp]
  edge e := by
    have h := onComp_α M d e
    by_cases h' : M.OnComp d e
    · rw [if_pos h', if_pos (h.2 h'), o.edge]
    · rw [if_neg h', if_neg (mt h.1 h'), o.edge]

/-- Every leg is incoming for some orientation. -/
theorem exists_out_false (M : LinkCode) (d : M.C × ZMod 4) :
    ∃ o : M.Orientation, o.out d = false := by
  obtain ⟨o⟩ := orientation_nonempty M
  by_cases h : o.out d = false
  · exact ⟨o, h⟩
  · refine ⟨flipO o d, ?_⟩
    have hd : M.OnComp d d := Or.inl (Equiv.Perm.SameCycle.refl _ _)
    show (if M.OnComp d d then !o.out d else o.out d) = false
    rw [if_pos hd]
    simpa using h

/-- Orientations are constant along strands. -/
theorem out_strand {M : LinkCode} (o : M.Orientation) (e : M.C × ZMod 4) :
    o.out (M.strand e) = o.out e := by
  rw [strand_apply, o.edge, sh_apply, o.opp, Bool.not_not]

theorem out_strand_pow {M : LinkCode} (o : M.Orientation) (e : M.C × ZMod 4) (k : ℕ) :
    o.out ((M.strand ^ k) e) = o.out e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, out_strand, ih]

/-- Smoothing at `c` and erasing `S ∌ c` commute up to isomorphism. -/
theorem iso_smooth_erase (M : LinkCode) (c : M.C) (x : Bool) (S : Finset M.C) (hcS : c ∉ S)
    (S' : Finset (M.smooth c x).C) (hS : ∀ y, y ∈ S' ↔ y.1 ∈ S) :
    Nonempty (Iso ((M.smooth c x).erase S') ((M.erase S).smooth ⟨c, hcS⟩ x)) := by
  have A := M.spliceSplice {c} (fun d => (d.1, smoothConn x d.2)) S' (fun d => (d.1, d.2 + 2))
  have B := M.spliceSplice S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩}
    (fun d => (d.1, smoothConn x d.2))
  have hT1 : ∀ y, y ∈ M.joinSet {c} (fun d => (d.1, smoothConn x d.2)) S' ↔ y = c ∨ y ∈ S :=
    fun y => by
      refine (mem_joinSet_iff M {c} (fun d => (d.1, smoothConn x d.2)) S' y).trans ?_
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl (Finset.mem_singleton.1 h)
        · exact Or.inr ((hS _).1 h')
      · rintro (h | h)
        · exact Or.inl (Finset.mem_singleton.2 h)
        · by_cases hy : y = c
          · exact Or.inl (Finset.mem_singleton.2 hy)
          · exact Or.inr ⟨by simpa using hy, (hS _).2 h⟩
  have hT2 : ∀ y, y ∈ M.joinSet S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩} ↔ y ∈ S ∨ y = c :=
    fun y => mem_joinSet_singleton _ _ _ _ y
  refine ⟨A.trans ((ArcCarry.spliceCongr (fun y => (hT2 y).trans (or_comm.trans (hT1 y).symm))
    (fun d => ?_)).trans B.symm)⟩
  refine (effConn_join _ _ _ _ _ d).trans ((joinConn_local _ _ (fun i => i + 2)
    (M.connOK_erase S) _ (smoothConn x)
    ((M.erase S).connOK_smooth ⟨c, hcS⟩ _) d).trans (Eq.trans ?_
    ((joinConn_local _ _ (smoothConn x) (M.connOK_smooth c _) _
      (fun i => i + 2) ((M.smooth c x).connOK_erase S')
      d).symm.trans (effConn_join _ _ _ _ _ d).symm)))
  by_cases h1 : d.1 = c
  · have h2 : d.1 ∉ S := h1 ▸ hcS
    exact ((if_neg h2).trans (if_pos ((hT2 _).2 (Or.inr h1)))).trans
      (if_pos (Finset.mem_singleton.2 h1)).symm
  · have hc1 : d.1 ∉ ({c} : Finset M.C) := fun h => h1 (Finset.mem_singleton.1 h)
    by_cases h2 : d.1 ∈ S
    · exact (if_pos h2).trans ((if_neg hc1).trans (if_pos ((hT1 _).2 (Or.inr h2)))).symm
    · exact ((if_neg h2).trans (if_neg fun h => ((hT2 _).1 h).elim h2 h1)).trans
        ((if_neg hc1).trans (if_neg fun h => ((hT1 _).1 h).elim h1 h2)).symm

section lifting
open OCode

/-- An incoming leg is the under or the over pass of its crossing. -/
theorem inc_cases (t : OCode) (d : t.Leg) (h : t.o.out d = false) :
    d = t.underIn d.1 ∨ d = t.overIn d.1 := by
  obtain ⟨z, k⟩ := d
  have h2 := t.o.opp z 0
  have h3 := t.o.opp z 1
  rw [zero_add] at h2
  rw [show (1 + 2 : ZMod 4) = 3 by decide] at h3
  unfold OCode.underIn OCode.overIn
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk k with rfl | rfl | rfl | rfl
  · left; simp [h]
  · right; simp [h]
  · left
    have : t.o.out (z, 0) = true := by rw [h] at h2; simpa using h2.symm
    simp [this]
  · right
    have : t.o.out (z, 1) = true := by rw [h] at h3; simpa using h3.symm
    simp [this]

theorem pass_of_sameCycle {t : OCode} (W : t.Arc) (q : t.Leg)
    (h : t.next.SameCycle W.start q) : ∃ j, W.pass j = q := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  exact ⟨i, hi⟩

theorem sameCycle_pass {t : OCode} (W : t.Arc) (i : ℕ) : t.next.SameCycle W.start (W.pass i) :=
  Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- At a self-crossing met by an arc whose passes are incoming, both passes lie on the arc. -/
theorem both_passes {t : OCode} (W : t.Arc) (z : t.M.C) (hz : ∃ i, (W.pass i).1 = z)
    (hinc : ∀ j, t.o.out (W.pass j) = false) (hself : t.Self z) :
    (∃ j, W.pass j = t.underIn z) ∧ ∃ j, W.pass j = t.overIn z := by
  obtain ⟨i, hz⟩ := hz
  have hs := sameCycle_pass W i
  have hself' : t.next.SameCycle (t.underIn z) (t.overIn z) := hself
  rcases inc_cases t _ (hinc i) with h | h <;> rw [hz] at h
  · have hs' : t.next.SameCycle W.start (t.underIn z) := by rw [← h]; exact hs
    exact ⟨⟨i, h⟩, pass_of_sameCycle W _ (hs'.trans hself')⟩
  · have hs' : t.next.SameCycle W.start (t.overIn z) := by rw [← h]; exact hs
    exact ⟨pass_of_sameCycle W _ (hs'.trans hself'.symm), ⟨i, h⟩⟩

theorem self_of_passes {t : OCode} (W : t.Arc) (z : t.M.C) (h1 : ∃ j, W.pass j = t.underIn z)
    (h2 : ∃ j, W.pass j = t.overIn z) : t.Self z := by
  obtain ⟨j1, h1⟩ := h1
  obtain ⟨j2, h2⟩ := h2
  unfold OCode.Self
  rw [← h1, ← h2]
  exact (sameCycle_pass W j1).symm.trans (sameCycle_pass W j2)

theorem out_pass {t : OCode} (W : t.Arc) (h : t.o.out W.start = false) (j : ℕ) :
    t.o.out (W.pass j) = false := by
  show t.o.out ((t.M.strand ^ j) W.start) = false
  rw [out_strand_pow, h]

section lift
variable {N : OCode} (c : N.M.C) (x : Bool)

/-- The underlying leg of a leg of a smoothing. -/
def κ (d : (N.M.smooth c x).C × ZMod 4) : N.Leg := (d.1.1, d.2)

theorem κ_inj {d e : (N.M.smooth c x).C × ZMod 4} (h : κ c x d = κ c x e) : d = e := by
  obtain ⟨⟨y, hy⟩, i⟩ := d
  obtain ⟨⟨z, hz⟩, j⟩ := e
  simp only [κ, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem κ_next (o' : (N.M.smooth c x).Orientation) (d : (N.M.smooth c x).C × ZMod 4)
    (h : (N.next (κ c x d)).1 ≠ c) :
    κ c x ((⟨_, o'⟩ : OCode).next d) = N.next (κ c x d) := by
  have h' : (N.M.α (d.1.1, d.2 + 2)).1 ∉ ({c} : Finset N.M.C) := by
    rw [Finset.mem_singleton]; exact h
  have := splice_α_one N.M {c} _ (d.1, d.2 + 2) h'
  exact congrArg (fun e => κ c x e) this

variable (U : N.Arc) (hC : U.Closed) (hc : c ∉ U.cross) (hpos : 0 < U.len)

/-- The start of the closed arc, as a leg of the smoothing. -/
def liftStart : (N.M.smooth c x).C × ZMod 4 :=
  (⟨U.start.1, fun h => hc (by
    rw [← Finset.mem_singleton.1 h]; exact Params.O2.pass_mem U hC hpos 0)⟩, U.start.2)

/-- The closed arc lifted to the smoothing with orientation `o'`. -/
def liftV (o' : (N.M.smooth c x).Orientation) : (⟨_, o'⟩ : OCode).Arc :=
  ⟨liftStart c x U hC hc hpos, U.len⟩

variable (o' : (N.M.smooth c x).Orientation)

theorem κ_pass (j : ℕ) : κ c x ((liftV c x U hC hc hpos o').pass j) = U.pass j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold Arc.pass at ih ⊢
    rw [pow_succ', Equiv.Perm.mul_apply, κ_next, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
    · rw [ih, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact fun h => hc (h ▸ Params.O2.pass_mem U hC hpos (j + 1))

theorem mem_liftV (y : (N.M.smooth c x).C) :
    y ∈ (liftV c x U hC hc hpos o').cross ↔ y.1 ∈ U.cross := by
  simp only [Arc.cross, Arc.passes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, (congrArg Prod.fst (κ_pass c x U hC hc hpos o' j)).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
    refine ⟨_, ⟨j, hj, rfl⟩, Subtype.ext ?_⟩
    exact (congrArg Prod.fst (κ_pass c x U hC hc hpos o' j)).trans hx

variable (hOK : U.OK) (hout : o'.out (liftStart c x U hC hc hpos) = false)
include hOK hout

/-- The orientation `o'` agrees with the old one on the legs of the arc. -/
theorem agree (y : (N.M.smooth c x).C) (k : ZMod 4) (j : ℕ)
    (h : U.pass j = (y.1, k) ∨ U.pass j = (y.1, k + 2)) : o'.out (y, k) = N.o.out (y.1, k) := by
  have hV := out_pass (liftV c x U hC hc hpos o') hout j
  have hU := out_pass U hOK.1 j
  rcases h with h | h
  · have e : (y, k) = (liftV c x U hC hc hpos o').pass j := κ_inj c x (by
      rw [κ_pass, h]; rfl)
    rw [e, hV, ← h, hU]
  · have e : (y, k + 2) = (liftV c x U hC hc hpos o').pass j := κ_inj c x (by
      rw [κ_pass, h]; rfl)
    have h1 := o'.opp y k
    have h2 := N.o.opp y.1 k
    rw [e, hV] at h1
    rw [← h, hU] at h2
    have a1 : o'.out (y, k) = true := by
      cases hh : o'.out (y, k)
      · rw [hh] at h1; exact absurd h1 (by decide)
      · rfl
    have a2 : N.o.out (y.1, k) = true := by
      cases hh : N.o.out (y.1, k)
      · rw [hh] at h2; exact absurd h2 (by decide)
      · rfl
    rw [a1, a2]

theorem κ_underIn (y : (N.M.smooth c x).C) (j : ℕ) (h : U.pass j = κ c x
    ((⟨_, o'⟩ : OCode).underIn y)) : κ c x ((⟨_, o'⟩ : OCode).underIn y) = N.underIn y.1 := by
  have ha : o'.out (y, 0) = N.o.out (y.1, 0) := by
    refine agree c x U hC hc hpos o' hOK hout y 0 j ?_
    rcases ArcCarry.underIn_cases ⟨_, o'⟩ y with e | e <;> rw [e] at h <;> [left; right] <;>
      exact h
  unfold OCode.underIn
  rw [ha]
  split_ifs <;> rfl

theorem κ_overIn (y : (N.M.smooth c x).C) (j : ℕ) (h : U.pass j = κ c x
    ((⟨_, o'⟩ : OCode).overIn y)) : κ c x ((⟨_, o'⟩ : OCode).overIn y) = N.overIn y.1 := by
  have ha : o'.out (y, 1) = N.o.out (y.1, 1) := by
    refine agree c x U hC hc hpos o' hOK hout y 1 j ?_
    rcases ArcCarry.overIn_cases ⟨_, o'⟩ y with e | e <;> rw [e] at h <;> [left; right] <;> exact h
  unfold OCode.overIn
  rw [ha]
  split_ifs <;> rfl

theorem κ_underIn' (y : (N.M.smooth c x).C) (j : ℕ) (h : U.pass j = N.underIn y.1) :
    κ c x ((⟨_, o'⟩ : OCode).underIn y) = N.underIn y.1 := by
  have ha : o'.out (y, 0) = N.o.out (y.1, 0) := by
    refine agree c x U hC hc hpos o' hOK hout y 0 j ?_
    rcases ArcCarry.underIn_cases N y.1 with e | e <;> rw [e] at h <;> [left; right] <;> exact h
  unfold OCode.underIn
  rw [ha]
  split_ifs <;> rfl

theorem κ_overIn' (y : (N.M.smooth c x).C) (j : ℕ) (h : U.pass j = N.overIn y.1) :
    κ c x ((⟨_, o'⟩ : OCode).overIn y) = N.overIn y.1 := by
  have ha : o'.out (y, 1) = N.o.out (y.1, 1) := by
    refine agree c x U hC hc hpos o' hOK hout y 1 j ?_
    rcases ArcCarry.overIn_cases N y.1 with e | e <;> rw [e] at h <;> [left; right] <;> exact h
  unfold OCode.overIn
  rw [ha]
  split_ifs <;> rfl

theorem liftV_ok : (liftV c x U hC hc hpos o').OK := by
  refine ⟨hout, fun i hi j hj h => hOK.2 i hi j hj ?_⟩
  rw [← κ_pass c x U hC hc hpos o' i, ← κ_pass c x U hC hc hpos o' j, h]

omit hOK hout in
theorem liftV_closed : (liftV c x U hC hc hpos o').Closed := by
  apply κ_inj c x
  rw [κ_pass c x U hC hc hpos o']
  exact hC

theorem liftV_top (hU : U.IsTop) : (liftV c x U hC hc hpos o').IsTop := by
  refine ⟨liftV_ok c x U hC hc hpos o' hOK hout, fun y hy => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := hU.2 y.1 ((mem_liftV c x U hC hc hpos o' y).1 hy)
  refine ⟨i, hi, κ_inj c x ?_, fun j hj h => h2 j hj ?_⟩
  · rw [κ_pass, κ_overIn' c x U hC hc hpos o' hOK hout y i h1]; exact h1
  · have e := κ_pass c x U hC hc hpos o' j
    rw [h] at e
    rw [← κ_underIn c x U hC hc hpos o' hOK hout y j e.symm, e]

theorem liftV_bottom (hU : U.IsBottom) : (liftV c x U hC hc hpos o').IsBottom := by
  refine ⟨liftV_ok c x U hC hc hpos o' hOK hout, fun y hy => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := hU.2 y.1 ((mem_liftV c x U hC hc hpos o' y).1 hy)
  refine ⟨j, hj, κ_inj c x ?_, fun i hi h => h2 i hi ?_⟩
  · rw [κ_pass, κ_underIn' c x U hC hc hpos o' hOK hout y j h1]; exact h1
  · have e := κ_pass c x U hC hc hpos o' i
    rw [h] at e
    rw [← κ_overIn c x U hC hc hpos o' hOK hout y i e.symm, e]

theorem self_liftV (y : (N.M.smooth c x).C) (hy : y ∈ (liftV c x U hC hc hpos o').cross) :
    (⟨_, o'⟩ : OCode).Self y ↔ N.Self y.1 := by
  obtain ⟨i, -, hi⟩ := (Params.P4B.mem_cross (liftV c x U hC hc hpos o') y).1 hy
  constructor
  · intro h
    obtain ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩ :=
      both_passes (liftV c x U hC hc hpos o') y ⟨i, hi⟩ (out_pass _ hout) h
    have e1 := κ_pass c x U hC hc hpos o' j1
    have e2 := κ_pass c x U hC hc hpos o' j2
    rw [h1] at e1
    rw [h2] at e2
    refine self_of_passes U y.1 ⟨j1, ?_⟩ ⟨j2, ?_⟩
    · rw [← e1]; exact κ_underIn c x U hC hc hpos o' hOK hout y j1 e1.symm
    · rw [← e2]; exact κ_overIn c x U hC hc hpos o' hOK hout y j2 e2.symm
  · intro h
    have hi' : (U.pass i).1 = y.1 := by
      rw [← κ_pass c x U hC hc hpos o' i, ← hi]; rfl
    obtain ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩ := both_passes U y.1 ⟨i, hi'⟩ (out_pass U hOK.1) h
    refine self_of_passes (liftV c x U hC hc hpos o') y ⟨j1, κ_inj c x ?_⟩ ⟨j2, κ_inj c x ?_⟩
    · rw [κ_pass, κ_underIn' c x U hC hc hpos o' hOK hout y j1 h1, h1]
    · rw [κ_pass, κ_overIn' c x U hC hc hpos o' hOK hout y j2 h2, h2]

theorem sign_liftV (y : (N.M.smooth c x).C) (hy : y ∈ (liftV c x U hC hc hpos o').cross)
    (hs : N.Self y.1) : (⟨_, o'⟩ : OCode).sign y = N.sign y.1 := by
  obtain ⟨i, -, hi⟩ := (Params.P4B.mem_cross (liftV c x U hC hc hpos o') y).1 hy
  have hi' : (U.pass i).1 = y.1 := by
    rw [← κ_pass c x U hC hc hpos o' i, ← hi]; rfl
  obtain ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩ := both_passes U y.1 ⟨i, hi'⟩ (out_pass U hOK.1) hs
  have a0 : o'.out (y, 0) = N.o.out (y.1, 0) := by
    refine agree c x U hC hc hpos o' hOK hout y 0 j1 ?_
    rcases ArcCarry.underIn_cases N y.1 with e | e <;> rw [e] at h1 <;> [left; right] <;> exact h1
  have a1 : o'.out (y, 1) = N.o.out (y.1, 1) := by
    refine agree c x U hC hc hpos o' hOK hout y 1 j2 ?_
    rcases ArcCarry.overIn_cases N y.1 with e | e <;> rw [e] at h2 <;> [left; right] <;> exact h2
  have a3 : o'.out (y, 3) = N.o.out (y.1, 3) := by
    rw [show (3 : ZMod 4) = 1 + 2 by decide, o'.opp, N.o.opp, a1]
  show (if o'.out (y, if o'.out (y, 0) then 3 else 1) then 1 else -1 : ℤˣ) =
    (if N.o.out (y.1, if N.o.out (y.1, 0) then 3 else 1) then 1 else -1)
  rw [a0]
  cases N.o.out (y.1, 0) <;> simp [a1, a3]

theorem sum_liftV :
    ∑ y ∈ (liftV c x U hC hc hpos o').cross.filter (⟨_, o'⟩ : OCode).Self,
      ((⟨_, o'⟩ : OCode).sign y : ℤ) = ∑ y ∈ U.cross.filter N.Self, (N.sign y : ℤ) := by
  let emb : (N.M.smooth c x).C ↪ N.M.C := ⟨fun y => y.1, fun _ _ h => Subtype.ext h⟩
  have hmap : ((liftV c x U hC hc hpos o').cross.filter (⟨_, o'⟩ : OCode).Self).map emb =
      U.cross.filter N.Self := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
      exact ⟨(mem_liftV c x U hC hc hpos o' y).1 hy,
        (self_liftV c x U hC hc hpos o' hOK hout y hy).1 hs⟩
    · rintro ⟨hz, hs⟩
      have hzc : z ∉ ({c} : Finset N.M.C) := fun h => hc (Finset.mem_singleton.1 h ▸ hz)
      have hy : (⟨z, hzc⟩ : (N.M.smooth c x).C) ∈ (liftV c x U hC hc hpos o').cross :=
        (mem_liftV c x U hC hc hpos o' _).2 hz
      exact ⟨⟨z, hzc⟩, ⟨hy, (self_liftV c x U hC hc hpos o' hOK hout _ hy).2 hs⟩, rfl⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hy, hs⟩ := Finset.mem_filter.1 hy
  rw [sign_liftV c x U hC hc hpos o' hOK hout y hy
    ((self_liftV c x U hC hc hpos o' hOK hout y hy).1 hs)]
  rfl

end lift

/-- A nonempty closed arc off `c` lifts to a closed arc of either smoothing at `c`, for an
orientation that agrees with the old one along the arc; top and bottom arcs stay so, and the
self-crossings of the arc keep their signs. -/
theorem lift_closed (N : OCode) (U : N.Arc) (hOK : U.OK) (hC : U.Closed) (hpos : 0 < U.len)
    (c : N.M.C) (hc : c ∉ U.cross) (x : Bool) :
    ∃ (o' : (N.M.smooth c x).Orientation) (V : (⟨_, o'⟩ : OCode).Arc), V.OK ∧ V.Closed ∧
      (U.IsTop → V.IsTop) ∧ (U.IsBottom → V.IsBottom) ∧ (∀ y, y ∈ V.cross ↔ y.1 ∈ U.cross) ∧
      ∑ y ∈ V.cross.filter (⟨_, o'⟩ : OCode).Self, ((⟨_, o'⟩ : OCode).sign y : ℤ) =
        ∑ y ∈ U.cross.filter N.Self, (N.sign y : ℤ) := by
  obtain ⟨o', hout⟩ := exists_out_false (N.M.smooth c x) (liftStart c x U hC hc hpos)
  exact ⟨o', liftV c x U hC hc hpos o', liftV_ok c x U hC hc hpos o' hOK hout,
    liftV_closed c x U hC hc hpos o', liftV_top c x U hC hc hpos o' hOK hout,
    liftV_bottom c x U hC hc hpos o' hOK hout, mem_liftV c x U hC hc hpos o',
    sum_liftV c x U hC hc hpos o' hOK hout⟩

end lifting

theorem tw_eq (s : OCode) (M : LinkCode) :
    tw P s M = ((P.a ^ (-s.sw) : Rˣ) : R) * P.value M := by
  unfold tw norm
  rw [← mul_assoc, zpow_mul]
  congr 3
  ring

/-- Smoothing terms off a closed top or bottom component agree after erasing it. -/
theorem term_closed {n : ℕ} (ih : P.IH n) (N T : OCode) (hP : N.M.Planar) (hT : T.M.Planar)
    (hN : N.card ≤ n) (U : N.Arc) (hU : U.IsTop ∨ U.IsBottom) (hOK : U.OK) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) (x : Bool) :
    tw P N (N.M.smooth c x) = tw P T (T.M.smooth (j.e ⟨c, hc⟩) x) := by
  rw [tw_eq, tw_eq]
  have hsm : (N.M.smooth c x).card < n := by
    have h1 := LinkCode.card_smooth N.M c x
    have h0 : 0 < N.card := Fintype.card_pos_iff.2 ⟨c⟩
    change Fintype.card _ < n
    change N.card ≤ n at hN
    unfold OCode.card at h0 hN
    omega
  have hPs : (N.M.smooth c x).Planar := Params.P3.planar_smooth_code _ _ _ hP
  have hPs' : (T.M.smooth (j.e ⟨c, hc⟩) x).Planar := Params.P3.planar_smooth_code _ _ _ hT
  rcases Nat.eq_zero_or_pos U.len with h0 | hpos
  · have hS : ∀ y, y ∉ U.cross := Params.O2.cross_nil U h0
    let e := (Params.O2.eraseNil N U.cross hS).trans j
    have he : e.e c = j.e ⟨c, hc⟩ := rfl
    have hv := P.value_iso_lt ih _ _ hsm hPs (he ▸ hPs') (e.toIso.smooth c x)
    rw [he] at hv
    rw [hv, Params.P4A.sw_oiso N T e]
  · obtain ⟨o', V, hVok, hVC, htop, hbot, hmem, hsum⟩ := lift_closed N U hOK hC hpos c hc x
    have hnorm : P.norm (N.M.smooth c x) = P.norm ((N.M.smooth c x).erase V.cross) := by
      rcases hU with h | h
      · exact ih.ctop ⟨_, o'⟩ hsm hPs V (htop h) hVC
      · exact ih.cbot ⟨_, o'⟩ hsm hPs V (hbot h) hVC
    obtain ⟨ι⟩ := iso_smooth_erase N.M c x U.cross hc V.cross hmem
    have hle : ((N.M.smooth c x).erase V.cross).card < n :=
      lt_of_le_of_lt (Params.P4A.card_erase_le ⟨_, o'⟩ V.cross) hsm
    have hv := P.value_iso_lt ih _ _ hle (Params.P3.planar_erase_closed V hPs hVC) hPs'
      (ι.trans (j.toIso.smooth ⟨c, hc⟩ x))
    unfold norm at hnorm
    rw [← sw_eq_swU _ o', ← sw_eq_swU _ (o'.erase V.cross)] at hnorm
    have e1 := Params.U1.sw_erase ⟨_, o'⟩ V.cross
    have e2 := Params.U1.sw_erase N U.cross
    have e3 : (N.erase U.cross).sw = T.sw := Params.P4A.sw_oiso _ _ j
    rw [← hsum] at e2
    have hexp : -T.sw = ((⟨_, o'⟩ : OCode).sw - N.sw) +
        -(⟨_, o'.erase V.cross⟩ : OCode).sw := by
      change _ = _ + -((⟨_, o'⟩ : OCode).erase V.cross).sw
      linarith
    have hexp2 : -N.sw = ((⟨_, o'⟩ : OCode).sw - N.sw) + -(⟨_, o'⟩ : OCode).sw := by ring
    rw [hexp2, hexp, ← zpow_mul, ← zpow_mul, mul_assoc, mul_assoc, ← hv]
    exact congrArg _ hnorm

/-- Smoothing terms off a closed top component agree after erasing it. -/
theorem term_top {n : ℕ} (ih : P.IH n) (N T : OCode) (hP : N.M.Planar) (hT : T.M.Planar)
    (hN : N.card ≤ n) (U : N.Arc) (hU : U.IsTop) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) (x : Bool) :
    tw P N (N.M.smooth c x) = tw P T (T.M.smooth (j.e ⟨c, hc⟩) x) :=
  term_closed P ih N T hP hT hN U (Or.inl hU) hU.1 hC j c hc x

/-- Smoothing terms off a closed bottom component agree after erasing it. -/
theorem term_bot {n : ℕ} (ih : P.IH n) (N T : OCode) (hP : N.M.Planar) (hT : T.M.Planar)
    (hN : N.card ≤ n) (U : N.Arc) (hU : U.IsBottom) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) (x : Bool) :
    tw P N (N.M.smooth c x) = tw P T (T.M.smooth (j.e ⟨c, hc⟩) x) :=
  term_closed P ih N T hP hT hN U (Or.inr hU) hU.1 hC j c hc x

theorem sw_switch_eq (N T : OCode) (c : N.M.C) (c' : T.M.C) (hsg : N.sign c = T.sign c')
    (hself : T.Self c' ↔ N.Self c) : (N.switch c).sw - N.sw = (T.switch c').sw - T.sw := by
  rw [Params.P4A.sw_switch, Params.P4A.sw_switch, ← hsg]
  by_cases h : N.Self c
  · rw [if_pos h, if_pos (hself.2 h)]; ring
  · rw [if_neg h, if_neg (mt hself.1 h)]; ring

end ClosedComp

open Params.P4A in
/-- Closed top components up to level `n`. -/
theorem ctop_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N : OCode) (hN : N.card ≤ n) :
    P.ClosedTopAt N := by
  intro hP U hU hC
  let Q : ℕ → OCode → OCode → Prop := fun k N T => N.M.Planar ∧ T.M.Planar ∧
    N.card ≤ n ∧ T.card ≤ n ∧ ∃ U : N.Arc, U.IsTop ∧ U.Closed ∧
      Nonempty (OIso (N.erase U.cross).o T.o) ∧
      ∃ b, N.Valid b ∧ b.head? = some U.start ∧ nbad N b ≤ k
  obtain ⟨b, hb, hh⟩ := exists_first N U hU.1
  refine ClosedComp.norm_eq_of_steps P Q ?_ (nbad N b) N (N.erase U.cross)
    ⟨hP, planar_erase_closed N hP U hU hC, hN, le_trans (card_erase_le _ _) hN, U, hU, hC,
      ⟨OIso.refl _⟩, b, hb, hh, le_rfl⟩
  rintro k N T ⟨hP, hT, hN, hNT, U, hU, hC, ⟨j⟩, b, hb, hh, hk⟩
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := desc_transfer_closed N T U hU hC j b hb hh hd
    refine ⟨ClosedComp.value_desc P ih hind N hN hP b hb hd,
      ClosedComp.value_desc P ih hind T hNT hT b' hb' hd', ?_⟩
    rw [← ncomp_erase N U.cross]
    exact ncomp_oiso _ _ j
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
      LinkCode.planar_switch T.M c' hT, hN, hNT, aswitch U c, isTop_switch N U hU c hcU,
      closed_switch N U hC c hcU, erase_switch N T U j c hcU,
      N.bswitch b c, Params.valid_bswitch N b c hb, head_bswitch N U b hh c, le_rfl⟩,
      ClosedComp.skein_le P ih hsw hind N hN hP c, ClosedComp.skein_le P ih hsw hind T hNT hT c',
      ClosedComp.sw_switch_eq N T c c' hsg hself,
      fun x => ClosedComp.term_top P ih N T hP hT hN U hU hC j c hcU x⟩

open Params.P4B in
/-- Closed bottom components up to level `n`. -/
theorem cbot_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N : OCode) (hN : N.card ≤ n) :
    P.ClosedBotAt N := by
  intro hP U hU hC
  let Q : ℕ → OCode → OCode → Prop := fun k N T => N.M.Planar ∧ T.M.Planar ∧
    N.card ≤ n ∧ T.card ≤ n ∧ ∃ U : N.Arc, U.IsBottom ∧ U.Closed ∧
      Nonempty (OIso (N.erase U.cross).o T.o) ∧
      ∃ b, N.Valid b ∧ ArcLast U b ∧ nbad U b ≤ k
  obtain ⟨b, hb, hl⟩ := arcLast_exists N U hU.1
  refine ClosedComp.norm_eq_of_steps P Q ?_ (nbad U b) N (N.erase U.cross)
    ⟨hP, planar_erase_closed N hP U hU.1 hC, hN, le_trans (card_erase_le _ _) hN, U, hU, hC,
      ⟨OIso.refl _⟩, b, hb, hl, le_rfl⟩
  rintro k N T ⟨hP, hT, hN, hNT, U, hU, hC, ⟨j⟩, b, hb, hl, hk⟩
  rcases Nat.eq_zero_or_pos (nbad U b) with h0 | hpos
  · left
    obtain ⟨b', hb', hd'⟩ := closed_base N T U hU hC j b hb hl h0
    refine ⟨ClosedComp.value_desc P ih hind N hN hP b hb (desc_of_nbad N U hU b hb hl h0),
      ClosedComp.value_desc P ih hind T hNT hT b' hb' hd', ?_⟩
    rw [← ncomp_erase N U.cross]
    exact ncomp_oiso _ _ j
  · right
    obtain ⟨g, hg, hgb⟩ := exists_bad N U b hpos
    set g' : T.M.C := j.e ⟨g, hg⟩ with hg'
    obtain ⟨hj', hsg, hself⟩ := cbot_switch N T U hU hC j g hg g' hg'
    have hcount := swArc_nbad N g U hg b hgb
    exact ⟨g, g', ⟨nbad (swArc N g U) (N.bswitch b g), by omega,
      LinkCode.planar_switch N.M g hP, LinkCode.planar_switch T.M g' hT, hN, hNT, swArc N g U,
      swArc_bottom N g U hU hg, swArc_closed N g U hC, hj', N.bswitch b g,
      Params.valid_bswitch N b g hb, swArc_last N g U b hl, le_rfl⟩,
      ClosedComp.skein_le P ih hsw hind N hN hP g, ClosedComp.skein_le P ih hsw hind T hNT hT g',
      ClosedComp.sw_switch_eq N T g g' hsg.symm hself,
      fun x => ClosedComp.term_bot P ih N T hP hT hN U hU hC j g hg x⟩

end KParams

end Khovanov.Code
