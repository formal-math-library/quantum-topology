import Canon.Topology.Knot.Polynomial.Existence.Switch

namespace Khovanov.Code
open LinkCode

namespace Params
variable {R : Type*} [CommRing R] (P : Params R)
namespace P4A

/-- An arc carried along a crossing change. -/
def aswitch {N : OCode} (A : N.Arc) (c : N.M.C) : (N.switch c).Arc :=
  ⟨N.M.turn c 1 A.start, A.len⟩

/-- The number of bad crossings of a base. -/
def nbad (N : OCode) (b : N.Starts) : ℕ := (Finset.univ.filter (N.Bad b)).card

/-- A well-formed arc starts some valid base. -/
theorem exists_first (N : OCode) (A : N.Arc) (hA : A.OK) :
    ∃ b, N.Valid b ∧ b.head? = some A.start := by
  obtain ⟨b0, h1, h2, h3⟩ := valid_exists N
  refine ⟨A.start :: b0.filter (fun e => ¬ N.next.SameCycle e A.start), ⟨?_, ?_, ?_⟩, rfl⟩
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hA.1
    · exact h1 d (List.mem_of_mem_filter hd)
  · refine List.Pairwise.cons (fun e he h => ?_) (h2.filter _)
    have := (List.mem_filter.1 he).2
    simp only [decide_eq_true_eq] at this
    exact this h.symm
  · intro d hd
    obtain ⟨e, he, hed⟩ := h3 d hd
    by_cases hs : N.next.SameCycle e A.start
    · exact ⟨A.start, List.mem_cons_self, hs.symm.trans hed⟩
    · exact ⟨e, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨he, by simpa using hs⟩), hed⟩

theorem turn_add2 (N : OCode) (c : N.M.C) (k : ZMod 4) (d : N.Leg) :
    N.M.turn c k (d.1, d.2 + 2) = ((N.M.turn c k d).1, (N.M.turn c k d).2 + 2) := by
  simp only [turn_eq]; split_ifs <;> simp [add_right_comm]

theorem next_switch (N : OCode) (c : N.M.C) (d : N.Leg) :
    (N.switch c).next d = N.M.turn c 1 (N.next (N.M.turn c (-1) d)) := by
  change N.M.turn c 1 (N.M.α (N.M.turn c (-1) (d.1, d.2 + 2))) = _
  rw [turn_add2]; rfl

theorem conj_sameCycle {α : Type*} (f g σ : Equiv.Perm α) (h : ∀ d, g d = σ (f (σ.symm d)))
    (x y : α) : g.SameCycle (σ x) (σ y) ↔ f.SameCycle x y := by
  have : g = σ * f * σ⁻¹ := Equiv.ext h
  subst this
  rw [Equiv.Perm.sameCycle_conj]
  simp

theorem conj_pow_apply {α : Type*} (f g σ : Equiv.Perm α) (h : ∀ d, g d = σ (f (σ.symm d)))
    (k : ℕ) (x : α) : (g ^ k) (σ x) = σ ((f ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h, Equiv.symm_apply_apply,
      pow_succ', Equiv.Perm.mul_apply]

theorem sameCycle_switch (N : OCode) (c : N.M.C) (x y : N.Leg) :
    (N.switch c).next.SameCycle (N.M.turn c 1 x) (N.M.turn c 1 y) ↔ N.next.SameCycle x y :=
  conj_sameCycle (α := N.Leg) N.next (N.switch c).next (N.M.turnEquiv c 1) (next_switch N c) x y

theorem pow_switch (N : OCode) (c : N.M.C) (k : ℕ) (d : N.Leg) :
    ((N.switch c).next ^ k) (N.M.turn c 1 d) = N.M.turn c 1 ((N.next ^ k) d) :=
  conj_pow_apply (α := N.Leg) N.next (N.switch c).next (N.M.turnEquiv c 1) (next_switch N c) k d

theorem out_switch (N : OCode) (c : N.M.C) (d : N.Leg) :
    (N.switch c).o.out d = N.o.out (N.M.turn c (-1) d) := rfl

theorem turn_self (N : OCode) (c : N.M.C) (k i : ZMod 4) : N.M.turn c k (c, i) = (c, i + k) := by
  simp [turn_eq]

theorem out_cross (N : OCode) (c : N.M.C) (j : ZMod 4) :
    N.o.out (c, j) = crossF (N.o.out (c, 0)) (N.o.out (c, 1)) j := by
  have h2 : N.o.out (c, 2) = !N.o.out (c, 0) := N.o.opp c 0
  have h3 : N.o.out (c, 3) = !N.o.out (c, 1) := N.o.opp c 1
  fin_cases j
  · rfl
  · rfl
  · exact h2
  · exact h3

theorem underIn_switch_self (N : OCode) (c : N.M.C) :
    (N.switch c).underIn c = N.M.turn c 1 (N.overIn c) := by
  show (if N.o.out (N.M.turn c (-1) (c, 0)) then ((c, 2) : N.Leg) else (c, 0)) =
    N.M.turn c 1 (if N.o.out (c, 1) then (c, 3) else (c, 1))
  rw [turn_self, out_cross N c (0 + -1)]
  cases N.o.out (c, 0) <;> cases N.o.out (c, 1) <;>
    simp (config := {decide := true}) [turn_self]

theorem overIn_switch_self (N : OCode) (c : N.M.C) :
    (N.switch c).overIn c = N.M.turn c 1 (N.underIn c) := by
  show (if N.o.out (N.M.turn c (-1) (c, 1)) then ((c, 3) : N.Leg) else (c, 1)) =
    N.M.turn c 1 (if N.o.out (c, 0) then (c, 2) else (c, 0))
  rw [turn_self, out_cross N c (1 + -1)]
  cases N.o.out (c, 0) <;> cases N.o.out (c, 1) <;>
    simp (config := {decide := true}) [turn_self]

theorem underIn_switch_ne (N : OCode) (c c' : N.M.C) (h : c' ≠ c) :
    (N.switch c).underIn c' = N.M.turn c 1 (N.underIn c') := by
  show (if N.o.out (N.M.turn c (-1) (c', 0)) then ((c', 2) : N.Leg) else (c', 0)) =
    N.M.turn c 1 (if N.o.out (c', 0) then (c', 2) else (c', 0))
  simp only [turn_eq, h, if_false, add_zero]
  split_ifs <;> rfl

theorem overIn_switch_ne (N : OCode) (c c' : N.M.C) (h : c' ≠ c) :
    (N.switch c).overIn c' = N.M.turn c 1 (N.overIn c') := by
  show (if N.o.out (N.M.turn c (-1) (c', 1)) then ((c', 3) : N.Leg) else (c', 1)) =
    N.M.turn c 1 (if N.o.out (c', 1) then (c', 3) else (c', 1))
  simp only [turn_eq, h, if_false, add_zero]
  split_ifs <;> rfl

theorem sign_switch_self (N : OCode) (c : N.M.C) :
    ((N.switch c).sign c : ℤ) = -(N.sign c : ℤ) := by
  unfold OCode.sign LinkCode.sign
  change ((if N.o.out (N.M.turn c (-1) (c, if N.o.out (N.M.turn c (-1) (c, 0)) then 3 else 1))
    then 1 else -1 : ℤˣ) : ℤ) = _
  simp only [turn_self]
  set u := N.o.out (c, 0)
  set v := N.o.out (c, 1)
  have hF : ∀ j, N.o.out (c, j) = crossF u v j := fun j => out_cross N c j
  simp only [hF]
  clear hF
  clear_value u v
  revert u v
  decide

theorem sign_switch_ne (N : OCode) (c c' : N.M.C) (h : c' ≠ c) :
    (N.switch c).sign c' = N.sign c' := by
  unfold OCode.sign LinkCode.sign
  change (if N.o.out (N.M.turn c (-1) (c', if N.o.out (N.M.turn c (-1) (c', 0)) then 3 else 1))
    then 1 else -1) = _
  simp only [turn_eq, h, if_false, add_zero]

theorem self_switch (N : OCode) (c c' : N.M.C) : (N.switch c).Self c' ↔ N.Self c' := by
  unfold OCode.Self
  by_cases h : c' = c
  · subst h
    rw [underIn_switch_self, overIn_switch_self, sameCycle_switch]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rw [underIn_switch_ne N c c' h, overIn_switch_ne N c c' h, sameCycle_switch]

/-- Self-writhe after a crossing change. -/
theorem sw_switch (N : OCode) (c : N.M.C) :
    (N.switch c).sw = N.sw - if N.Self c then 2 * (N.sign c : ℤ) else 0 := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter]
  have h1 : ∀ a : N.M.C, (@ite _ ((N.switch c).Self a) ((N.switch c).instDecidableSelf a)
      ((N.switch c).sign a : ℤ) 0) =
      (if N.Self a then (N.sign a : ℤ) else 0) -
        if a = c then (if N.Self c then 2 * (N.sign c : ℤ) else 0) else 0 := by
    intro a
    have hs := self_switch N c a
    by_cases h : a = c
    · subst h
      by_cases hS : N.Self a
      · rw [if_pos (hs.2 hS), if_pos hS, if_pos rfl, if_pos hS, sign_switch_self]; ring
      · rw [if_neg (mt hs.1 hS), if_neg hS, if_pos rfl, if_neg hS]; ring
    · by_cases hS : N.Self a
      · rw [if_pos (hs.2 hS), if_pos hS, if_neg h, sign_switch_ne N c a h]; ring
      · rw [if_neg (mt hs.1 hS), if_neg hS, if_neg h]; ring
  refine (Finset.sum_congr (s₁ := (Finset.univ : Finset N.M.C)) rfl (fun a _ => h1 a)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem turn_inj (N : OCode) (c : N.M.C) {x y : N.Leg} (h : N.M.turn c 1 x = N.M.turn c 1 y) :
    x = y := by
  have := congrArg (N.M.turn c (-1)) h
  rwa [turn_neg_turn, turn_neg_turn] at this

theorem pass_switch (N : OCode) (A : N.Arc) (c : N.M.C) (j : ℕ) :
    (aswitch A c).pass j = N.M.turn c 1 (A.pass j) :=
  pow_switch N c j A.start

theorem mem_cross_switch (N : OCode) (A : N.Arc) (c x : N.M.C) :
    x ∈ (aswitch A c).cross ↔ x ∈ A.cross := by
  constructor
  · intro hx
    obtain ⟨d, hd, hdx⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_image.2 ⟨A.pass j, Finset.mem_image.2 ⟨j, hj, rfl⟩, by
      rw [← hdx, pass_switch, turn_fst]⟩
  · intro hx
    obtain ⟨d, hd, hdx⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    exact Finset.mem_image.2 ⟨(aswitch A c).pass j, Finset.mem_image.2 ⟨j, hj, rfl⟩, by
      rw [← hdx, pass_switch, turn_fst]⟩

/-- A closed arc stays closed after a crossing change off the arc. -/
theorem closed_switch (N : OCode) (A : N.Arc) (hA : A.Closed) (c : N.M.C) (_hc : c ∉ A.cross) :
    (aswitch A c).Closed := by
  unfold OCode.Arc.Closed at *
  rw [pass_switch]
  show N.M.turn c 1 (A.pass A.len) = N.M.turn c 1 A.start
  rw [hA]

/-- A top arc stays top after a crossing change off the arc. -/
theorem isTop_switch (N : OCode) (A : N.Arc) (hA : A.IsTop) (c : N.M.C) (hc : c ∉ A.cross) :
    (aswitch A c).IsTop := by
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA
  refine ⟨⟨?_, fun i hi j hj h => ?_⟩, fun x hx => ?_⟩
  · change N.o.out (N.M.turn c (-1) (N.M.turn c 1 A.start)) = false
    rw [turn_neg_turn]; exact hinc
  · rw [pass_switch, pass_switch] at h
    exact hinj i hi j hj (turn_inj N c h)
  · have hx' := (mem_cross_switch N A c x).1 hx
    have hxc : x ≠ c := fun h => hc (h ▸ hx')
    obtain ⟨i, hi, hio, hiu⟩ := htop x hx'
    refine ⟨i, hi, ?_, fun j hj h => hiu j hj ?_⟩
    · rw [pass_switch, hio, overIn_switch_ne N c x hxc]
    · rw [pass_switch, underIn_switch_ne N c x hxc] at h
      exact turn_inj N c h

/-- The rank of a pass for a general permutation. -/
def rk {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (K : ℕ) (b : List α)
    (d : α) : ℕ :=
  let i := b.findIdx fun e => decide (f.SameCycle e d)
  i * K + (List.range K).findIdx fun k => (f ^ k) (b.getD i d) = d

theorem rk_conj {α : Type*} [Fintype α] [DecidableEq α] (f g σ : Equiv.Perm α)
    (h : ∀ d, g d = σ (f (σ.symm d))) (K : ℕ) (b : List α) (d : α) :
    rk g K (b.map σ) (σ d) = rk f K b d := by
  unfold rk
  simp only
  rw [List.findIdx_map]
  have h1 : ((fun e => decide (g.SameCycle e (σ d))) ∘ σ) = fun e => decide (f.SameCycle e d) :=
    funext fun e => by simp only [Function.comp, conj_sameCycle f g σ h]
  rw [h1, List.getD_map]
  have h2 : ∀ e : α,
      (fun k => decide ((g ^ k) (σ e) = σ d)) = fun k => decide ((f ^ k) e = d) :=
    fun e => funext fun k => by
      rw [conj_pow_apply f g σ h]
      exact decide_eq_decide.2 ⟨fun h => σ.injective h, fun h => h ▸ rfl⟩
  rw [h2]

theorem rank_switch (N : OCode) (c : N.M.C) (b : N.Starts) (d : N.Leg) :
    (N.switch c).rank (N.bswitch b c) (N.M.turn c 1 d) = N.rank b d :=
  rk_conj N.next (N.switch c).next (N.M.turnEquiv c 1) (next_switch N c) _ b d

theorem bad_switch_ne (N : OCode) (c : N.M.C) (b : N.Starts) (x : N.M.C) (hx : x ≠ c) :
    (N.switch c).Bad (N.bswitch b c) x ↔ N.Bad b x := by
  unfold OCode.Bad
  rw [underIn_switch_ne N c x hx, overIn_switch_ne N c x hx, rank_switch, rank_switch]

theorem bad_switch_self (N : OCode) (c : N.M.C) (b : N.Starts) (h : N.Bad b c) :
    ¬ (N.switch c).Bad (N.bswitch b c) c := by
  unfold OCode.Bad at *
  rw [underIn_switch_self, overIn_switch_self, rank_switch, rank_switch]
  exact not_lt.2 h.le

/-- Switching a bad crossing lowers the bad count. -/
theorem nbad_switch (N : OCode) (b : N.Starts) (_hb : N.Valid b) (c : N.M.C) (hc : N.Bad b c) :
    nbad (N.switch c) (N.bswitch b c) < nbad N b := by
  unfold nbad
  refine lt_of_le_of_lt (Finset.card_le_card (t := (Finset.univ.filter (N.Bad b)).erase c)
    fun x hx => ?_) (Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
  have hx' := ((Finset.mem_filter (p := (N.switch c).Bad (N.bswitch b c))).1 hx).2
  have hxc : x ≠ c := fun h => bad_switch_self N c b hc (h ▸ hx')
  exact Finset.mem_erase.2 ⟨hxc, Finset.mem_filter.2
    ⟨Finset.mem_univ _, (bad_switch_ne N c b x hxc).1 hx'⟩⟩

theorem rank_eq_rk (N : OCode) (b : N.Starts) (d : N.Leg) :
    N.rank b d = rk N.next (4 * N.card + 1) b d := rfl

theorem rk_head_le {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (K : ℕ) (a : α)
    (rest : List α) (i : ℕ) : rk f K (a :: rest) ((f ^ i) a) ≤ i := by
  unfold rk
  simp only
  have h0 : (a :: rest).findIdx (fun e => decide (f.SameCycle e ((f ^ i) a))) = 0 := by
    rw [List.findIdx_cons]
    have : f.SameCycle a ((f ^ i) a) := ⟨i, by simp⟩
    simp [this]
  rw [h0, zero_mul, zero_add]
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  have := List.not_of_lt_findIdx hlt
  simp [List.getElem_range] at this

theorem rk_head_of_lt {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (K : ℕ)
    (a : α) (rest : List α) (d : α) (h : rk f K (a :: rest) d < K) :
    (f ^ rk f K (a :: rest) d) a = d := by
  unfold rk at *
  simp only at *
  set idx := (a :: rest).findIdx (fun e => decide (f.SameCycle e d))
  have hidx : idx = 0 := by
    by_contra h0
    have : K ≤ idx * K := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero h0)
    omega
  rw [hidx] at h ⊢
  simp only [zero_mul, zero_add, List.getD_cons_zero] at h ⊢
  have hl : (List.range K).findIdx (fun k => decide ((f ^ k) a = d)) < (List.range K).length := by
    rw [List.length_range]; exact h
  have := List.findIdx_getElem (w := hl)
  simpa [List.getElem_range] using this

theorem len_le_of_ok (N : OCode) (A : N.Arc) (hA : A.OK) : A.len ≤ 4 * N.card := by
  have h1 : ((Finset.range A.len).image A.pass).card = A.len := by
    rw [Finset.card_image_of_injOn (fun i hi j hj h => hA.2 i (Finset.mem_range.1 hi) j
      (Finset.mem_range.1 hj) h), Finset.card_range]
  have h2 := Finset.card_le_univ ((Finset.range A.len).image A.pass)
  rw [h1, Fintype.card_prod, ZMod.card] at h2
  change A.len ≤ 4 * Fintype.card N.M.C
  omega

/-- A base starting at a top arc sees the crossings of the arc as good. -/
theorem not_bad_of_top (N : OCode) (A : N.Arc) (hA : A.IsTop) (b : N.Starts)
    (hb : N.Valid b) (hh : b.head? = some A.start) (c : N.M.C) (hc : c ∈ A.cross) :
    ¬ N.Bad b c := by
  obtain ⟨i, hi, hio, hiu⟩ := hA.2 c hc
  cases b with
  | nil => simp at hh
  | cons a rest =>
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have hK : i < 4 * N.card + 1 := by have := len_le_of_ok N A hA.1; omega
  intro hbad
  unfold OCode.Bad at hbad
  rw [rank_eq_rk, rank_eq_rk, ← hio] at hbad
  have hle := rk_head_le N.next (4 * N.card + 1) A.start rest i
  have hlt : rk N.next (4 * N.card + 1) (A.start :: rest) (N.underIn c) < 4 * N.card + 1 := by
    unfold OCode.Arc.pass at hbad; omega
  have hp := rk_head_of_lt N.next _ A.start rest _ hlt
  have := hiu _ (by unfold OCode.Arc.pass at hbad; omega) hp
  unfold OCode.Arc.pass at hbad
  omega

theorem next_oiso (s t : OCode) (e : OIso s.o t.o) (d : s.Leg) :
    t.next (e.leg d) = e.leg (s.next d) := by
  change t.M.α ((e.leg d).1, (e.leg d).2 + 2) = e.leg (s.M.α (d.1, d.2 + 2))
  rw [← e.leg_add_two, e.α_leg]

theorem conj_zpow_apply2 {α β : Type*} (f : Equiv.Perm α) (g : Equiv.Perm β) (σ : α ≃ β)
    (h : ∀ d, g d = σ (f (σ.symm d))) (i : ℤ) (x : α) : (g ^ i) (σ x) = σ ((f ^ i) x) := by
  have h1 : ∀ x, g (σ x) = σ (f x) := fun x => by rw [h, Equiv.symm_apply_apply]
  have h2 : ∀ x, g⁻¹ (σ x) = σ (f⁻¹ x) := fun x => by
    apply g.injective
    rw [h1]; simp
  induction i using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h1, ih, zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, h2, ih, zpow_sub_one,
      Equiv.Perm.mul_apply]

theorem conj_sameCycle2 {α β : Type*} (f : Equiv.Perm α) (g : Equiv.Perm β) (σ : α ≃ β)
    (h : ∀ d, g d = σ (f (σ.symm d))) (x y : α) :
    g.SameCycle (σ x) (σ y) ↔ f.SameCycle x y :=
  ⟨fun ⟨i, hi⟩ => ⟨i, σ.injective (by rw [← conj_zpow_apply2 f g σ h, hi])⟩,
    fun ⟨i, hi⟩ => ⟨i, by rw [conj_zpow_apply2 f g σ h, hi]⟩⟩

theorem sameCycle_oiso (s t : OCode) (e : OIso s.o t.o) (x y : s.Leg) :
    t.next.SameCycle (e.leg x) (e.leg y) ↔ s.next.SameCycle x y :=
  conj_sameCycle2 s.next t.next e.legEquiv
    (fun d => by
      obtain ⟨d', rfl⟩ := e.legEquiv.surjective d
      rw [Equiv.symm_apply_apply]
      exact next_oiso s t e d') x y

theorem out_oiso (s t : OCode) (e : OIso s.o t.o) (d : s.Leg) :
    t.o.out (e.leg d) = s.o.out d := e.out_eq d.1 d.2

theorem out_oiso_zero (s t : OCode) (e : OIso s.o t.o) (c : s.M.C) (i : ZMod 4) :
    t.o.out (e.e c, i) = s.o.out (c, i + e.r c) := by
  have := e.out_eq c (i + e.r c)
  rwa [add_assoc, e.r_add_r, add_zero] at this

theorem underIn_oiso (s t : OCode) (e : OIso s.o t.o) (c : s.M.C) :
    t.underIn (e.e c) = e.leg (s.underIn c) := by
  unfold OCode.underIn
  rw [out_oiso_zero]
  rcases e.r_even c with h | h <;> rw [h]
  · simp only [add_zero]; split_ifs <;> simp [Iso.leg, h]
  · rw [s.o.opp c 0]
    cases s.o.out (c, 0) <;> simp [Iso.leg, h] <;> decide

theorem overIn_oiso (s t : OCode) (e : OIso s.o t.o) (c : s.M.C) :
    t.overIn (e.e c) = e.leg (s.overIn c) := by
  unfold OCode.overIn
  rw [out_oiso_zero]
  rcases e.r_even c with h | h <;> rw [h]
  · simp only [add_zero]; split_ifs <;> simp [Iso.leg, h]
  · rw [s.o.opp c 1]
    cases s.o.out (c, 1) <;> simp [Iso.leg, h] <;> decide

/-- Oriented isomorphisms keep self-crossings. -/
theorem self_oiso (s t : OCode) (e : OIso s.o t.o) (c : s.M.C) :
    t.Self (e.e c) ↔ s.Self c := by
  unfold OCode.Self
  rw [underIn_oiso, overIn_oiso, sameCycle_oiso]

/-- Oriented isomorphisms keep the self-writhe. -/
theorem sw_oiso (s t : OCode) (e : OIso s.o t.o) : s.sw = t.sw := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv e.e _ _ fun c => ?_
  have h := self_oiso s t e c
  have hs : t.sign (e.e c) = s.sign c := e.sign_eq c
  rw [hs]
  by_cases hS : s.Self c
  · rw [if_pos hS, if_pos (h.2 hS)]
  · rw [if_neg hS, if_neg (mt h.1 hS)]

theorem ncycles_oiso (s t : OCode) (e : OIso s.o t.o) : s.ncycles = t.ncycles := by
  unfold OCode.ncycles
  set L := e.legEquiv
  have hT : (Finset.univ.filter t.Inc) = (Finset.univ.filter s.Inc).map L.toEmbedding := by
    ext d
    obtain ⟨d', rfl⟩ := L.surjective d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    exact Iff.of_eq (congrArg (· = false) (out_oiso s t e d'))
  have hF : ∀ d : s.Leg, (Finset.univ.filter fun x => t.next.SameCycle (L d) x) =
      (Finset.univ.filter fun x => s.next.SameCycle d x).map L.toEmbedding := by
    intro d
    ext x
    obtain ⟨x', rfl⟩ := L.surjective x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    exact sameCycle_oiso s t e d x'
  rw [hT, Finset.map_eq_image, Finset.image_image]
  have : ((fun d => Finset.univ.filter fun x => t.next.SameCycle d x) ∘ L.toEmbedding) =
      (fun S => S.map L.toEmbedding) ∘
        fun d => Finset.univ.filter fun x => s.next.SameCycle d x :=
    funext hF
  rw [this, ← Finset.image_image, Finset.card_image_of_injective _ (Finset.map_injective _)]

/-- Oriented isomorphisms keep the number of components. -/
theorem ncomp_oiso (s t : OCode) (e : OIso s.o t.o) : s.ncomp = t.ncomp := by
  unfold OCode.ncomp
  rw [ncycles_oiso s t e, e.free_eq]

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

/-- Erasure keeps self-crossings. -/
theorem self_erase (N : OCode) (S : Finset N.M.C) (c : N.M.C) (hc : c ∉ S) :
    (N.erase S).Self ⟨c, hc⟩ ↔ N.Self c := by
  unfold OCode.Self
  rw [← ι_underIn N S c hc, ← ι_overIn N S c hc]
  exact ⟨sameCycle_of_erase N S _ _, sameCycle_to_erase N S _ _⟩

end P4A

end Params

end Khovanov.Code
