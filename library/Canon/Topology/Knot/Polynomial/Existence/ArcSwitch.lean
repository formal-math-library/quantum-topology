import Canon.Topology.Knot.Polynomial.Existence.Transfer

namespace Khovanov.Code.Params
open LinkCode OCode

namespace O2

/-- Smoothing at `g ∉ S` and erasing `S` commute, up to oriented isomorphism. -/
theorem smooth_erase_comm (N : OCode) (S : Finset N.M.C) (g : N.M.C) (hg : g ∉ S)
    (S' : Finset (N.smooth g).M.C) (hS : ∀ x, x ∈ S' ↔ x.1 ∈ S) :
    Nonempty (OIso ((N.smooth g).erase S').o ((N.erase S).smooth ⟨g, hg⟩).o) := by
  have hU : S'.map (Function.Embedding.subtype _) = S := by
    ext c
    constructor
    · intro h
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.1 h
      exact (hS c').1 hc'
    · intro hc
      have hcx : c ∉ ({g} : Finset N.M.C) := by
        rw [Finset.mem_singleton]; rintro rfl; exact hg hc
      exact Finset.mem_map.2 ⟨⟨c, hcx⟩, (hS _).2 hc, rfl⟩
  have := OCode.oiso_smooth_erase N g S'
  subst hU
  exact this

end O2

namespace O2

section eswitch
variable (N : OCode) (c : N.M.C) {S : Finset N.M.C} (hc : c ∉ S)
  {S' : Finset N.M.C} (hS : ∀ x, x ∈ S' ↔ x ∈ S)

include hc hS in
theorem effConn_turn (d : N.M.C × ZMod 4) :
    (N.M.switch c).effConn S' (fun d => (d.1, d.2 + 2)) (N.M.turnEquiv c 1 d) =
      N.M.turnEquiv c 1 (N.M.effConn S (fun d => (d.1, d.2 + 2)) d) := by
  have h1 := (N.M.switch c).connOK_erase S'
  have h2 := N.M.connOK_erase S
  obtain ⟨x, i⟩ := d
  by_cases hx : x ∈ S
  · have hxc : x ≠ c := fun h => hc (h ▸ hx)
    have hm : (N.M.turnEquiv c 1 (x, i)).1 ∈ S' := by
      rw [hS]; simpa [turnEquiv, turn_fst] using hx
    rw [LinkCode.effConn_of_mem (N.M.switch c) _ _ h1 _ hm, effConn_of_mem _ _ _ h2 _ hx]
    simp [turnEquiv, turn_eq, hxc]
    rfl
  · have hm : (N.M.turnEquiv c 1 (x, i)).1 ∉ S' := by
      rw [hS]; simpa [turnEquiv, turn_fst] using hx
    rw [LinkCode.effConn_of_not_mem (N.M.switch c) _ _ _ hm, effConn_of_not_mem _ _ _ _ hx]

/-- The identity of legs, from the switched erasure to the erased switch. -/
def castLeg : ((N.erase S).switch ⟨c, hc⟩).Leg ≃ ((N.switch c).erase S').Leg where
  toFun x := (⟨x.1.1, fun h => x.1.2 ((hS _).1 h)⟩, x.2)
  invFun x := (⟨x.1.1, fun h => x.1.2 ((hS _).2 h)⟩, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem turn_sub (x : (N.erase S).Leg) :
    N.M.turn c 1 (((N.erase S).M.turn ⟨c, hc⟩ (-1) x).1.1,
      ((N.erase S).M.turn ⟨c, hc⟩ (-1) x).2) = (x.1.1, x.2) := by
  obtain ⟨⟨x, hx⟩, i⟩ := x
  have e : ∀ a b : (N.erase S).M.C, a = b ↔ (a.1 : N.M.C) = b.1 := fun a b => Subtype.ext_iff
  unfold LinkCode.turn
  split_ifs with h1 h2 h2
  all_goals first
    | exact absurd ((e _ _).1 h1) h2
    | exact absurd ((e _ _).2 rfl) h1
    | exact absurd rfl h1
    | (subst h2; exact absurd rfl h1)
    | simp_all

theorem out_sub (x : (N.erase S).Leg) :
    N.o.out (((N.erase S).M.turn ⟨c, hc⟩ (-1) x).1.1,
      ((N.erase S).M.turn ⟨c, hc⟩ (-1) x).2) =
      N.o.out (N.M.turn c (-1) (x.1.1, x.2)) := by
  obtain ⟨⟨x, hx⟩, i⟩ := x
  have e : ∀ a b : (N.erase S).M.C, a = b ↔ (a.1 : N.M.C) = b.1 := fun a b => Subtype.ext_iff
  unfold LinkCode.turn
  split_ifs with h1 h2 h2
  all_goals first
    | exact absurd ((e _ _).1 h1) h2
    | exact absurd ((e _ _).2 rfl) h1
    | exact absurd rfl h1
    | (subst h2; exact absurd rfl h1)
    | simp_all

include hc hS in
theorem castLeg_eq (x : ((N.erase S).switch ⟨c, hc⟩).Leg) :
    castLeg N c hc hS x = spliceLeg (M := N.M) (M' := N.M.switch c) (Equiv.refl _)
      (N.M.turnEquiv c 1) (N.M.turn_fst c 1)
      (fun y => hS y) _ _ ((N.erase S).M.turn ⟨c, hc⟩ (-1) x) := by
  have := turn_sub N c hc x
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (congrArg Prod.fst this).symm
  · exact (congrArg Prod.snd this).symm

/-- Crossing change and erasure off the changed crossing commute. -/
def eraseSwitch : OIso ((N.erase S).switch ⟨c, hc⟩).o ((N.switch c).erase S').o :=
  OIso.ofLegEquiv (castLeg N c hc hS)
    (fun x => by
      rw [castLeg_eq, castLeg_eq]
      have h := splice_α_conj (M := N.M) (M' := N.M.switch c) (Equiv.refl _)
        (N.M.turnEquiv c 1) (N.M.turn_fst c 1)
        (N.M.switch_α_turn c) (fun y => hS y)
        (effConn_turn N c hc hS) ((N.erase S).M.turn ⟨c, hc⟩ (-1) x)
      refine h.trans ?_
      congr 1
      show _ = (N.erase S).M.turn ⟨c, hc⟩ (-1) ((N.erase S).M.turn ⟨c, hc⟩ 1
        ((N.erase S).M.α ((N.erase S).M.turn ⟨c, hc⟩ (-1) x)))
      exact (turn_neg_turn _ _ _ _).symm)
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (by
      show N.M.free + N.M.loopOrbits S _ / 2 = N.M.free + (N.M.switch c).loopOrbits S' _ / 2
      exact congrArg (fun k => N.M.free + k / 2) (loopOrbits_conj (M := N.M)
        (M' := N.M.switch c) (Equiv.refl _) (N.M.turnEquiv c 1) (N.M.turn_fst c 1)
        (N.M.switch_α_turn c) (fun y => hS y) (effConn_turn N c hc hS)).symm)
    (fun x => (out_sub N c hc x).symm)

theorem eraseSwitch_e (x : ((N.erase S).switch ⟨c, hc⟩).M.C) :
    ((eraseSwitch N c hc hS).e x).1 = x.1 := rfl

theorem eraseSwitch_r (x : ((N.erase S).switch ⟨c, hc⟩).M.C) :
    (eraseSwitch N c hc hS).r x = 0 := rfl

end eswitch

/-- An oriented isomorphism carried along a crossing change. -/
def oisoSwitch {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    OIso (s.switch c).o (t.switch (φ.e c)).o where
  toIso := φ.toIso.switch c
  out_eq c' i := by
    change t.o.out (t.M.turn (φ.e c) (-1) (φ.toIso.leg (c', i))) =
      s.o.out (s.M.turn c (-1) (c', i))
    rw [← Iso.leg_turn]
    exact φ.out_eq _ _

theorem ι_turn (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) (k : ZMod 4)
    (x : (N.erase S).Leg) :
    (((N.erase S).M.turn ⟨c, hc⟩ k x).1.1, ((N.erase S).M.turn ⟨c, hc⟩ k x).2) =
      N.M.turn c k (x.1.1, x.2) := by
  obtain ⟨⟨x, hx⟩, i⟩ := x
  have e : ∀ a b : (N.erase S).M.C, a = b ↔ (a.1 : N.M.C) = b.1 := fun a b => Subtype.ext_iff
  unfold LinkCode.turn
  split_ifs with h1 h2 h2
  all_goals first
    | exact absurd ((e _ _).1 h1) h2
    | exact absurd ((e _ _).2 rfl) h1
    | exact absurd rfl h1
    | (subst h2; exact absurd rfl h1)
    | simp_all

section mark
variable (N : OCode) (A : N.Arc) (c : N.M.C) (hc : c ∉ A.cross)

theorem cross_aswitch : ∀ x, x ∈ (P4A.aswitch A c).cross ↔ x ∈ A.cross :=
  P4A.mem_cross_switch N A c

/-- The mark of a switched arc is the switched mark. -/
theorem mark_aswitch : (P4A.aswitch A c).mark = A.mark.map
    (fun d => castLeg N c hc (cross_aswitch N A c) ((N.erase A.cross).M.turn ⟨c, hc⟩ 1 d)) := by
  have hp : (fun j => decide ((P4A.aswitch A c).len ≤ j ∧
      ((P4A.aswitch A c).pass j).1 ∉ (P4A.aswitch A c).cross)) =
      (fun j => decide (A.len ≤ j ∧ (A.pass j).1 ∉ A.cross)) := by
    funext j
    apply decide_eq_decide.2
    show A.len ≤ j ∧ _ ↔ _
    rw [P4A.pass_switch, turn_fst]
    exact and_congr_right fun _ => not_congr (cross_aswitch N A c _)
  have hcard : (N.switch c).card = N.card := rfl
  unfold Arc.mark
  rw [hp, hcard]
  cases (List.range (4 * N.card + 1)).find? (fun j => decide (A.len ≤ j ∧
      (A.pass j).1 ∉ A.cross)) with
  | none => rfl
  | some j =>
    simp only
    by_cases h : (A.pass j).1 ∈ A.cross
    · have h' : ((P4A.aswitch A c).pass j).1 ∈ (P4A.aswitch A c).cross := by
        rw [cross_aswitch, P4A.pass_switch, turn_fst]; exact h
      rw [dif_pos h, dif_pos h']; rfl
    · have h' : ((P4A.aswitch A c).pass j).1 ∉ (P4A.aswitch A c).cross := by
        rw [cross_aswitch, P4A.pass_switch, turn_fst]; exact h
      rw [dif_neg h, dif_neg h', Option.map_some]
      congr 1
      have := ι_turn N A.cross c hc 1 (⟨(A.pass j).1, h⟩, (A.pass j).2)
      refine Prod.ext (Subtype.ext ?_) ?_
      · show ((P4A.aswitch A c).pass j).1 = ((N.erase A.cross).M.turn ⟨c, hc⟩ 1 _).1.1
        rw [P4A.pass_switch]; exact (congrArg Prod.fst this).symm
      · show ((P4A.aswitch A c).pass j).2 = ((N.erase A.cross).M.turn ⟨c, hc⟩ 1 _).2
        rw [P4A.pass_switch]; exact (congrArg Prod.snd this).symm

end mark

section rel
variable (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
  (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o) (c : N.M.C) (hc : c ∉ A.cross)

/-- The erasure isomorphism carried along a crossing change. -/
def relSwitch : OIso ((N.switch c).erase (P4A.aswitch A c).cross).o
    ((N'.switch (i.e ⟨c, hc⟩).1).erase (P4A.aswitch A' (i.e ⟨c, hc⟩).1).cross).o :=
  ((eraseSwitch N c hc (cross_aswitch N A c)).symm.trans (oisoSwitch i ⟨c, hc⟩)).trans
    (eraseSwitch N' (i.e ⟨c, hc⟩).1 (i.e ⟨c, hc⟩).2 (cross_aswitch N' A' _))

theorem relSwitch_leg (x : ((N.erase A.cross).switch ⟨c, hc⟩).Leg) :
    (relSwitch N N' A A' i c hc).toIso.leg (castLeg N c hc (cross_aswitch N A c) x) =
      castLeg N' (i.e ⟨c, hc⟩).1 (i.e ⟨c, hc⟩).2 (cross_aswitch N' A' _)
        ((oisoSwitch i ⟨c, hc⟩).toIso.leg x) := by
  refine Prod.ext rfl ?_
  show x.2 + (0 + i.r x.1 + 0) = x.2 + i.r x.1
  simp

/-- Arc replacement data pass to a crossing change off the arc. -/
theorem arcRel_switch_core
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark) :
    (N.switch c).ArcRel (N'.switch (i.e ⟨c, hc⟩).1) (P4A.aswitch A c)
      (P4A.aswitch A' (i.e ⟨c, hc⟩).1) := by
  refine ⟨relSwitch N N' A A' i c hc, ?_⟩
  rw [mark_aswitch N A c hc, mark_aswitch N' A' _ (i.e ⟨c, hc⟩).2, ← hi, Option.map_map,
    Option.map_map]
  congr 1
  funext d
  simp only [Function.comp_apply]
  have h1 := relSwitch_leg N N' A A' i c hc ((N.erase A.cross).M.turn ⟨c, hc⟩ 1 d)
  have h2 : (oisoSwitch i ⟨c, hc⟩).toIso.leg ((N.erase A.cross).M.turn ⟨c, hc⟩ 1 d) =
      (N'.erase A'.cross).M.turn (i.e ⟨c, hc⟩) 1 (i.toIso.leg d) :=
    i.toIso.leg_turn _ _ _
  exact h1.trans (congrArg _ h2)

/-- Signs and self-crossings agree at corresponding crossings off the arcs. -/
theorem sign_self_rel (g : N.M.C) (hg : g ∉ A.cross) :
    N'.sign (i.e ⟨g, hg⟩).1 = N.sign g ∧ (N'.Self (i.e ⟨g, hg⟩).1 ↔ N.Self g) := by
  refine ⟨i.sign_eq ⟨g, hg⟩, ?_⟩
  rw [← P4A.self_erase N' A'.cross _ (i.e ⟨g, hg⟩).2, ← P4A.self_erase N A.cross g hg]
  exact P4A.self_oiso _ _ i _

end rel

/-- A code isomorphic to an erasure, carried along a crossing change off the erased set. -/
theorem erase_switch_core (N T : OCode) (A : N.Arc) (j : OIso (N.erase A.cross).o T.o)
    (c : N.M.C) (hc : c ∉ A.cross) :
    Nonempty (OIso ((N.switch c).erase (P4A.aswitch A c).cross).o (T.switch (j.e ⟨c, hc⟩)).o) :=
  ⟨(eraseSwitch N c hc (cross_aswitch N A c)).symm.trans (oisoSwitch j ⟨c, hc⟩)⟩

section lift
variable {N : OCode} (U : N.Arc) (hC : U.Closed) (c : N.M.C) (hc : c ∉ U.cross)

include hC in
theorem pass_sub (j : ℕ) (hj : U.len ≤ j) : U.pass j = U.pass (j - U.len) := by
  unfold Arc.pass
  conv_lhs => rw [show j = (j - U.len) + U.len by omega, pow_add, Equiv.Perm.mul_apply]
  rw [show (N.next ^ U.len) U.start = U.start from hC]

include hC in
theorem pass_mem (hpos : 0 < U.len) (j : ℕ) : (U.pass j).1 ∈ U.cross := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < U.len
    · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩, rfl⟩
    · rw [pass_sub U hC j (by omega)]
      exact ih _ (by omega)

/-- A leg of the code off `c`, as a leg of the smoothing at `c`. -/
def lf (y : N.Leg) (h : y.1 ≠ c) : (N.smooth c).Leg := (⟨y.1, by simpa using h⟩, y.2)

/-- The underlying leg of a leg of a smoothing. -/
def κ (d : (N.smooth c).Leg) : N.Leg := (d.1.1, d.2)

theorem κ_inj {d e : (N.smooth c).Leg} (h : κ c d = κ c e) : d = e := by
  obtain ⟨⟨x, hx⟩, i⟩ := d
  obtain ⟨⟨y, hy⟩, j⟩ := e
  simp only [κ, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem κ_next (d : (N.smooth c).Leg) (h : (N.next (κ c d)).1 ≠ c) :
    κ c ((N.smooth c).next d) = N.next (κ c d) := by
  have h' : (N.M.α (d.1.1, d.2 + 2)).1 ∉ ({c} : Finset N.M.C) := by
    rw [Finset.mem_singleton]; exact h
  have := splice_α_one N.M {c} _ (d.1, d.2 + 2) h'
  exact congrArg (fun e : (N.smooth c).Leg => κ c e) this

/-- The closed arc lifted to the smoothing. -/
def liftArc (hpos : 0 < U.len) : (N.smooth c).Arc :=
  ⟨lf c U.start (fun h => hc (h ▸ pass_mem U hC hpos 0)), U.len⟩

variable (hpos : 0 < U.len)

theorem κ_pass (j : ℕ) : κ c ((liftArc U hC c hc hpos).pass j) = U.pass j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold Arc.pass at ih ⊢
    rw [pow_succ', Equiv.Perm.mul_apply, κ_next, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
    · rw [ih, ← Equiv.Perm.mul_apply, ← pow_succ']
      exact fun h => hc (h ▸ pass_mem U hC hpos (j + 1))

theorem mem_liftArc (x : (N.smooth c).M.C) :
    x ∈ (liftArc U hC c hc hpos).cross ↔ x.1 ∈ U.cross := by
  simp only [Arc.cross, Arc.passes, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, hj, rfl⟩, (congrArg Prod.fst (κ_pass U hC c hc hpos j)).symm⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, hx⟩
    refine ⟨_, ⟨j, hj, rfl⟩, Subtype.ext ?_⟩
    exact (congrArg Prod.fst (κ_pass U hC c hc hpos j)).trans hx

theorem κ_overIn (x : (N.smooth c).M.C) : κ c ((N.smooth c).overIn x) = N.overIn x.1 := by
  have e : (N.smooth c).o.out (x, 1) = N.o.out (x.1, 1) := rfl
  simp only [OCode.overIn, κ, e]
  split_ifs <;> rfl

theorem κ_underIn (x : (N.smooth c).M.C) : κ c ((N.smooth c).underIn x) = N.underIn x.1 := by
  have e : (N.smooth c).o.out (x, 0) = N.o.out (x.1, 0) := rfl
  simp only [OCode.underIn, κ, e]
  split_ifs <;> rfl

theorem liftArc_ok (hU : U.OK) : (liftArc U hC c hc hpos).OK := by
  refine ⟨hU.1, fun i hi j hj h => hU.2 i hi j hj ?_⟩
  rw [← κ_pass U hC c hc hpos i, ← κ_pass U hC c hc hpos j, h]

theorem liftArc_closed : (liftArc U hC c hc hpos).Closed := by
  apply κ_inj
  rw [κ_pass U hC c hc hpos]
  exact hC

theorem liftArc_top (hU : U.IsTop) : (liftArc U hC c hc hpos).IsTop := by
  refine ⟨liftArc_ok U hC c hc hpos hU.1, fun x hx => ?_⟩
  obtain ⟨i, hi, h1, h2⟩ := hU.2 x.1 ((mem_liftArc U hC c hc hpos x).1 hx)
  refine ⟨i, hi, κ_inj c ?_, fun j hj h => h2 j hj ?_⟩
  · rw [κ_pass, κ_overIn]; exact h1
  · rw [← κ_pass U hC c hc hpos j, h, κ_underIn]

theorem liftArc_bottom (hU : U.IsBottom) : (liftArc U hC c hc hpos).IsBottom := by
  refine ⟨liftArc_ok U hC c hc hpos hU.1, fun x hx => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := hU.2 x.1 ((mem_liftArc U hC c hc hpos x).1 hx)
  refine ⟨j, hj, κ_inj c ?_, fun i hi h => h2 i hi ?_⟩
  · rw [κ_pass, κ_underIn]; exact h1
  · rw [← κ_pass U hC c hc hpos i, h, κ_overIn]

end lift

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

/-- Oriented isomorphism of splices from an equivalence of legs. -/
def oisoSplice {M M' : LinkCode} {o : M.Orientation} {o' : M'.Orientation} (e : M.C ≃ M'.C)
    (L : M.C × ZMod 4 ≃ M'.C × ZMod 4)
    (hL : ∀ d, (L d).1 = e d.1) (hα : ∀ d, M'.α (L d) = L (M.α d))
    {S : Finset M.C} {S' : Finset M'.C} (hS : ∀ c, e c ∈ S' ↔ c ∈ S)
    {conn : M.C × ZMod 4 → M.C × ZMod 4} {conn' : M'.C × ZMod 4 → M'.C × ZMod 4}
    (hconn : ∀ d, M'.effConn S' conn' (L d) = L (M.effConn S conn d))
    (hrot : ∀ c i, L (c, i + 1) = ((L (c, i)).1, (L (c, i)).2 + 1))
    (heven : ∀ c ∉ S, (L (c, 0)).2 = 0 ∨ (L (c, 0)).2 = 2) (hfree : M.free = M'.free)
    {h : ∀ d, d.1 ∈ S → o.out (conn d) = !o.out d}
    {h' : ∀ d, d.1 ∈ S' → o'.out (conn' d) = !o'.out d}
    (hout : ∀ d, o'.out (L d) = o.out d) : OIso (o.splice S conn h) (o'.splice S' conn' h') :=
  OIso.ofLegEquiv (spliceLeg e L hL hS conn conn') (splice_α_conj e L hL hα hS hconn)
    (fun c i => Prod.ext (Subtype.ext (by simp [spliceLeg, hrot])) (by simp [spliceLeg, hrot]))
    (fun c => heven c.1 c.2)
    (by simp only [splice]; rw [hfree, loopOrbits_conj e L hL hα hS hconn])
    (fun d => hout (d.1.1, d.2))

theorem smoothConn_add (b : Bool) (i r : ZMod 4) (hr : r = 0 ∨ r = 2) :
    smoothConn b (i + r) = smoothConn b i + r := by
  revert b i r; decide

theorem smooth_out_ok (M : LinkCode) (o : M.Orientation) (c : M.C) (d : M.C × ZMod 4)
    (hc : d.1 ∈ ({c} : Finset M.C)) :
    o.out (d.1, smoothConn (decide (M.sign o c = -1)) d.2) = !o.out d := by
  obtain ⟨c', i⟩ := d
  rw [Finset.mem_singleton] at hc
  subst hc
  have h2 : o.out (c', 2) = !o.out (c', 0) := o.opp c' 0
  have h3 : o.out (c', 3) = !o.out (c', 1) := o.opp c' 1
  set u := o.out (c', 0) with hu
  set v := o.out (c', 1) with hv
  have hF : ∀ j, o.out (c', j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = !crossF u v i := by decide
  exact key u v i

/-- Oriented isomorphisms carry oriented smoothings. -/
theorem smooth_oiso {s t : OCode} (φ : OIso s.o t.o) (c : s.M.C) :
    Nonempty (OIso (s.smooth c).o (t.smooth (φ.e c)).o) := by
  have hS : ∀ c', φ.e c' ∈ ({φ.e c} : Finset t.M.C) ↔ c' ∈ ({c} : Finset s.M.C) := by simp
  have key : ∀ (b b' : Bool), b = b' → ∀ h h', Nonempty (OIso
      (s.o.splice {c} (fun d => (d.1, smoothConn b d.2)) h)
      (t.o.splice {φ.e c} (fun d => (d.1, smoothConn b' d.2)) h')) := by
    rintro b _ rfl h h'
    exact ⟨oisoSplice φ.e φ.toIso.legEquiv (fun _ => rfl) φ.toIso.α_leg hS
      (φ.toIso.effConn_leg hS fun d _ => by
        simp only [Iso.leg, smoothConn_add b d.2 _ (φ.r_even d.1)])
      φ.toIso.leg_rot (fun c _ => φ.toIso.leg_even c) φ.free_eq
      (fun d => φ.out_eq d.1 d.2)⟩
  exact key _ _ (by rw [OIso.sign_eq]) (smooth_out_ok s.M s.o c) (smooth_out_ok t.M t.o (φ.e c))

theorem cross_nil {N : OCode} (U : N.Arc) (h0 : U.len = 0) (x : N.M.C) : x ∉ U.cross := by
  simp [Arc.cross, Arc.passes, h0]

/-- A closed arc off a smoothed crossing: the lifted arc is closed, its erasure is the
smoothing of a code isomorphic to the erasure of the arc; if the arc is empty, the smoothings
are isomorphic. -/
theorem closed_smooth_core (N T : OCode) (U : N.Arc) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) :
    (∃ hpos : 0 < U.len, Nonempty (OIso ((N.smooth c).erase (liftArc U hC c hc hpos).cross).o
      (T.smooth (j.e ⟨c, hc⟩)).o)) ∨
    (U.len = 0 ∧ Nonempty (OIso (N.smooth c).o (T.smooth (j.e ⟨c, hc⟩)).o)) := by
  obtain ⟨k⟩ := smooth_oiso j ⟨c, hc⟩
  rcases Nat.eq_zero_or_pos U.len with h0 | hpos
  · right
    refine ⟨h0, ?_⟩
    obtain ⟨i⟩ := smooth_erase_comm N U.cross c hc ∅ (fun x => by
      simp [cross_nil U h0 x.1])
    exact ⟨((eraseNil _ ∅ (fun _ => Finset.notMem_empty _)).trans i).trans k⟩
  · left
    obtain ⟨i⟩ := smooth_erase_comm N U.cross c hc _ (mem_liftArc U hC c hc hpos)
    exact ⟨hpos, ⟨i.trans k⟩⟩

namespace P4A
open Khovanov.Code.Params.P4A

/-- Arc replacement data pass to crossing changes at corresponding crossings. -/
theorem arcRel_switch (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) :
    (N.switch c).ArcRel (N'.switch (i.e ⟨c, hc⟩).1) (aswitch A c)
      (aswitch A' (i.e ⟨c, hc⟩).1) :=
  arcRel_switch_core N N' A A' i c hc hi

/-- Erasure commutes with crossing changes off the erased set, up to oriented isomorphism. -/
theorem erase_switch (N T : OCode) (A : N.Arc) (j : OIso (N.erase A.cross).o T.o)
    (c : N.M.C) (hc : c ∉ A.cross) :
    Nonempty (OIso ((N.switch c).erase (aswitch A c).cross).o (T.switch (j.e ⟨c, hc⟩)).o) :=
  erase_switch_core N T A j c hc

/-- A closed top component survives a smoothing off it (unless it is an empty arc whose start
is smoothed away), and the erasure commutes with the smoothing. -/
theorem closed_smooth (N T : OCode) (U : N.Arc) (hU : U.IsTop) (hC : U.Closed)
    (j : OIso (N.erase U.cross).o T.o) (c : N.M.C) (hc : c ∉ U.cross) :
    (∃ V : (N.smooth c).Arc, V.IsTop ∧ V.Closed ∧
      Nonempty (OIso ((N.smooth c).erase V.cross).o (T.smooth (j.e ⟨c, hc⟩)).o)) ∨
    Nonempty (OIso (N.smooth c).o (T.smooth (j.e ⟨c, hc⟩)).o) := by
  rcases closed_smooth_core N T U hC j c hc with ⟨hpos, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨_, liftArc_top U hC c hc hpos hU, liftArc_closed U hC c hc hpos, h⟩
  · exact Or.inr h

/-- Erasing a closed top component of a planar code leaves a planar code. -/
theorem planar_erase_closed (N : OCode) (hN : N.M.Planar) (U : N.Arc) (hU : U.IsTop)
    (hC : U.Closed) : (N.erase U.cross).M.Planar :=
  P3.planar_erase_closed U hN hC

end P4A

namespace P4B
open Khovanov.Code.Params.P4B

theorem bot_switch (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsBottom)
    (hA' : A'.IsBottom) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (g : N.M.C) (hg : g ∉ A.cross) (g' : N'.M.C)
    (hg' : g' = (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).1) :
    (N.switch g).ArcRel (N'.switch g') (swArc N g A) (swArc N' g' A') ∧
      N'.sign g' = N.sign g ∧ (N'.Self g' ↔ N.Self g) := by
  subst hg'
  exact ⟨arcRel_switch_core N N' A A' i g hg hi, sign_self_rel N N' A A' i g hg⟩

/-- Erasing a closed component keeps planarity. -/
theorem planar_erase_closed (N : OCode) (hP : N.M.Planar) (U : N.Arc) (hU : U.OK)
    (hc : U.Closed) : (N.erase U.cross).M.Planar :=
  P3.planar_erase_closed U hP hc

theorem cbot_switch (N N'' : OCode) (U : N.Arc) (hU : U.IsBottom) (hc : U.Closed)
    (j : OIso (N.erase U.cross).o N''.o) (g : N.M.C) (hg : g ∉ U.cross) (g'' : N''.M.C)
    (hg'' : g'' = j.e (⟨g, hg⟩ : {c // c ∉ U.cross})) :
    Nonempty (OIso ((N.switch g).erase (swArc N g U).cross).o (N''.switch g'').o) ∧
      N''.sign g'' = N.sign g ∧ (N''.Self g'' ↔ N.Self g) := by
  subst hg''
  refine ⟨erase_switch_core N N'' U j g hg, j.sign_eq ⟨g, hg⟩, ?_⟩
  rw [← Khovanov.Code.Params.P4A.self_erase N U.cross g hg]
  exact Khovanov.Code.Params.P4A.self_oiso _ _ j _

/-- Smoothing a crossing off a closed bottom component, in parallel in a code
oriented-isomorphic to its erasure: the component stays closed and bottom, or it is empty at the
smoothed crossing and the smoothings are oriented-isomorphic. -/
theorem cbot_smooth (N N'' : OCode) (U : N.Arc) (hU : U.IsBottom)
    (hc : U.Closed) (j : OIso (N.erase U.cross).o N''.o) (g : N.M.C) (hg : g ∉ U.cross)
    (g'' : N''.M.C) (hg'' : g'' = j.e (⟨g, hg⟩ : {c // c ∉ U.cross})) :
    (∃ B : (N.smooth g).Arc, B.IsBottom ∧ B.Closed ∧
      Nonempty (OIso ((N.smooth g).erase B.cross).o (N''.smooth g'').o)) ∨
    Nonempty (OIso (N.smooth g).o (N''.smooth g'').o) := by
  subst hg''
  rcases closed_smooth_core N N'' U hc j g hg with ⟨hpos, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨_, liftArc_bottom U hc g hg hpos hU, liftArc_closed U hc g hg hpos, h⟩
  · exact Or.inr h

end P4B

end O2

end Khovanov.Code.Params
