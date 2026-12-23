import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.Braid.Closure.ComponentFramingParity
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork

/-!
# Components of a closed braid through the positions at its top

When every position of a braid word is touched, each component of the closed-up diagram runs
through the edges round the axis in the positions of one cycle of the permutation, and its writhe
with itself has the parity of one less than the length of that cycle.

## Main results

* `Canon.RankOneBridge.componentAt_eq_axisComponent`
* `Canon.RankOneBridge.axisComponent_eq_iff`
* `Canon.RankOneBridge.even_selfWrithe_add`
* `Canon.RankOneBridge.exists_isAscending_ofWord`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord MelvinMorton

variable {n : ℕ} {w : BraidWord n}

/-- The position at the top of the strand on which a visit lies. -/
def visitTop (w : BraidWord n) (v : Fin w.length × Bool) : Fin n := topOf w v.1 (visitPos w v)

section Components

variable (hw : ∀ p, IsTouched w p)

/-- The component of the edge round the axis in a position. -/
def axisComponent (p : Fin n) : w.closureDiagram.Component :=
  w.closureDiagram.componentAt (edgeAt hw 0 p)

/-- The edge that crosses a level in a position lies on the strand there, up to going round the
axis. -/
theorem sameCycle_visitTop_edgeAt {k : ℕ} (hk : k ≤ w.length) (p : Fin n) :
    (toPerm (ofWord w)).SameCycle (visitTop w (edgeAt hw k p)) (topOf w k p) := by
  classical
  rw [visitTop, visitPos_edgeAt]
  show (toPerm (ofWord w)).SameCycle (topOf w (crossingFrom hw k p) p) _
  rw [crossingFrom]
  split_ifs with h
  · rw [topOf_eq_of_untouched (Fin.find_spec h).1 (Fin.isLt _).le p
      fun j h₁ h₂ hj => Fin.find_min h h₂ ⟨h₁, hj⟩]
  · rw [topOf_eq_of_untouched (Nat.zero_le _) (Fin.isLt _).le p
        (fun j _ h₂ hj => Fin.find_min (hw p) h₂ hj), topOf_zero,
      ← topOf_eq_of_untouched hk le_rfl p fun j h₁ _ hj => h ⟨j, h₁, hj⟩, topOf_length]
    exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)

/-- The position in which the other visit of a crossing enters is the exchanged one. -/
theorem visitPos_eq_swap (c : Fin w.length) (o : Bool) :
    visitPos w (c, o) = Equiv.swap (left (w.get c).1) (right (w.get c).1)
      (visitPos w (c, !o)) := by
  unfold visitPos
  cases o <;> cases (w.get c).2 <;>
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Below a crossing the strand of a visit is in the position of the other visit. -/
theorem topOf_succ_visitPos (v : Fin w.length × Bool) :
    topOf w (v.1 + 1) (visitPos w (v.1, !v.2)) = visitTop w v := by
  rw [topOf_succ, ← visitPos_eq_swap]
  rfl

/-- The component of the edge that crosses a level in a position. -/
theorem componentAt_edgeAt {k : ℕ} (hk : k ≤ w.length) (p : Fin n) :
    w.closureDiagram.componentAt (edgeAt hw k p) = axisComponent hw (topOf w k p) := by
  induction k generalizing p with
  | zero => rw [topOf_zero]; rfl
  | succ k ih =>
    set c : Fin w.length := ⟨k, hk⟩
    by_cases h : w.Touches c p
    · obtain ⟨o, ho⟩ : ∃ o, visitPos w (c, !o) = p :=
        ⟨!(visitAt w c p).2, by rw [Bool.not_not]; exact visitPos_visitAt w h⟩
      subst ho
      rw [show k + 1 = ((c, o) : Fin w.length × Bool).1 + 1 from rfl, topOf_succ_visitPos,
        show visitTop w (c, o) = topOf w k (visitPos w (c, o)) from rfl, ← ih (by omega),
        show edgeAt hw k (visitPos w (c, o)) = (c, o) from edgeAt_visitPos hw (c, o)]
      exact (congrArg _ (edgeAt_succ hw (c, o))).trans
        (w.closureDiagram.componentAt_nextVisit _)
    · rw [show k + 1 = (c : ℕ) + 1 from rfl, edgeAt, crossingFrom_succ hw h,
        topOf_eq_of_untouched (Nat.le_succ (c : ℕ)) c.isLt p fun j h₁ h₂ hj =>
          h (by rwa [show c = j from Fin.ext (by omega)])]
      exact ih (by omega) p

/-- A visit lies on the component of the edge round the axis at the top of its strand. -/
theorem componentAt_eq_axisComponent (v : Fin w.length × Bool) :
    w.closureDiagram.componentAt v = axisComponent hw (visitTop w v) := by
  rw [visitTop, ← componentAt_edgeAt hw v.1.isLt.le, edgeAt_visitPos]

include hw in
/-- Travelling along the link keeps the cycle of the strand. -/
theorem sameCycle_visitTop_nextVisit (v : Fin w.length × Bool) :
    (toPerm (ofWord w)).SameCycle (visitTop w (w.closureDiagram.nextVisit v)) (visitTop w v) := by
  rw [← topOf_succ_visitPos v, ← edgeAt_succ hw v]
  exact sameCycle_visitTop_edgeAt hw v.1.isLt _

/-- Two edges round the axis are on one component exactly when their positions are in one cycle
of the permutation of the braid. -/
theorem axisComponent_eq_iff {p q : Fin n} :
    axisComponent hw p = axisComponent hw q ↔ (toPerm (ofWord w)).SameCycle p q := by
  have hstep : ∀ p, axisComponent hw (toPerm (ofWord w) p) = axisComponent hw p := fun p => by
    rw [← topOf_length, ← componentAt_edgeAt hw le_rfl]
    refine congrArg (fun c => w.closureDiagram.componentAt (visitAt w c p))
      (crossingFrom_of_none hw fun j hj => absurd j.isLt (not_lt.2 hj))
  constructor
  · intro h
    obtain ⟨m, hm⟩ := w.closureDiagram.exists_iterate_nextVisit h
    have hit : ∀ m, (toPerm (ofWord w)).SameCycle
        (visitTop w (w.closureDiagram.nextVisit^[m] (edgeAt hw 0 p)))
        (visitTop w (edgeAt hw 0 p)) := fun m => by
      induction m with
      | zero => exact .refl _ _
      | succ m ih =>
        erw [Function.iterate_succ_apply']
        exact (sameCycle_visitTop_nextVisit hw _).trans ih
    have hp := sameCycle_visitTop_edgeAt hw (Nat.zero_le w.length) p
    have hq := sameCycle_visitTop_edgeAt hw (Nat.zero_le w.length) q
    rw [topOf_zero] at hp hq
    exact ((hq.symm.trans (hm ▸ hit m)).trans hp).symm
  · intro h
    obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep,
        ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))]

/-- The writhe of a component with itself and the number of its positions at the top differ by an
odd number. -/
theorem even_selfWrithe_add (i : w.closureDiagram.Component)
    (hi : ∃ p, axisComponent hw p = i) :
    Even (w.closureDiagram.selfWrithe i + 1 +
      ((univ.filter fun p => axisComponent hw p = i).card : ℤ)) := by
  classical
  set π := toPerm (ofWord w) with hπ
  set f := axisComponent hw
  set A := univ.filter fun p => f p = i with hA
  have hcomp : ∀ p, f (π p) = f p := fun p =>
    (axisComponent_eq_iff hw).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  have hcycle : ∀ p q, f p = f q → π.SameCycle p q := fun p q => (axisComponent_eq_iff hw).1
  have hlevel : (univ.filter fun p => topOf w w.length p ∈ A) = A := by
    ext p
    simp [hA, topOf_length, ← hπ, hcomp]
  have h1 : koszulSign A π = (-1) ^ (A.card - 1) := by
    rw [koszulSign_eq_sign (fun p => by simp [hA, hcomp]),
      ← Equiv.Perm.sign_eq_sign_of_equiv
        (π.subtypePerm (fun p => by rw [hcomp]) : Equiv.Perm {p // f p ∈ ({i} : Finset _)}) _
        (Equiv.subtypeEquivRight fun p => by simp [hA]) (fun p => rfl),
      sign_subtypePerm_cycles hcomp hcycle]
    simp [hA]
  have h2 := koszulSign_take w A w.length le_rfl
  rw [List.take_length, hlevel, h1, prod_range] at h2
  have hpos : 0 < A.card := card_pos.2 (hi.imp fun p hp => mem_filter.2 ⟨mem_univ _, hp⟩)
  have hfac : ∀ c : Fin w.length,
      (w.closureDiagram.componentAt (c, false) = i ∧
        w.closureDiagram.componentAt (c, true) = i) ↔
      (topOf w c (left (w.get c).1) ∈ A ∧ topOf w c (right (w.get c).1) ∈ A) := fun c => by
    have e : ∀ o, w.closureDiagram.componentAt (c, o) = f (topOf w c (visitPos w (c, o))) :=
      fun o => componentAt_eq_axisComponent hw (c, o)
    erw [e false, e true]
    simp only [hA, mem_filter, mem_univ, true_and]
    unfold visitPos
    cases (w.get c).2
    · simp only [if_true, Bool.true_eq_false, if_false]
      exact and_comm
    · simp only [if_true, Bool.false_eq_true, if_false]
  have hsum : ∀ (S : Finset (Fin w.length)) (a : Fin w.length → ℤ),
      (-1 : ℤˣ) ^ ∑ c ∈ S, a c = ∏ c ∈ S, (-1 : ℤˣ) ^ a c := fun S a => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih => rw [sum_insert hc, prod_insert hc, zpow_add, ih]
  have hs : (-1 : ℤˣ) ^ w.closureDiagram.selfWrithe i = (-1) ^ (A.card - 1) := by
    rw [h2, LinkDiagram.selfWrithe]
    refine (hsum _ _).trans ((prod_filter _ _).trans ?_)
    refine prod_congr rfl fun c _ => ?_
    rw [dif_pos c.isLt]
    refine if_congr (hfac c) ?_ rfl
    show (-1 : ℤˣ) ^ (if (w.get c).2 then (1 : ℤ) else -1) = -1
    cases (w.get c).2 <;> simp
  rcases Int.even_or_odd (w.closureDiagram.selfWrithe i + 1 + (A.card : ℤ)) with h | h
  · exact h
  · have h' := Odd.neg_one_zpow (α := ℤˣ) h
    rw [zpow_add, zpow_add, hs, zpow_natCast, zpow_one, ← pow_succ, Nat.sub_add_cancel hpos,
      ← pow_add, ← two_mul, pow_mul] at h'
    exact absurd h' (by simp)

end Components

/-- Every braid on two or more strands is an ascending word that touches every position. -/
theorem exists_isAscending_ofWord (hn : 2 ≤ n) (β : BraidGroup n) :
    ∃ w : BraidWord n, IsAscending w ∧ (∀ p, IsTouched w p) ∧ ofWord w = β := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  set pad : BraidWord n := (List.finRange (n - 1)).flatMap fun i => [(i, true), (i, false)]
  have hmem : ∀ j : Fin (n - 1), (j, true) ∈ pad := fun j => by simp [pad]
  have hsorted : pad.Pairwise fun y z => (y.1 : ℕ) ≤ z.1 := by
    refine List.pairwise_flatMap.2 ⟨fun i _ => by simp, ?_⟩
    refine (List.pairwise_lt_finRange _).imp fun {i j} h => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl) z (rfl | rfl) <;> exact Fin.le_def.1 h.le
  refine ⟨pad ++ v, fun a x b e => ?_, fun p => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (x.1 : ℕ) with h0 | h0
    · exact Or.inl h0
    refine Or.inr ⟨(⟨x.1 - 1, by omega⟩, true), ?_, by simp only; omega⟩
    rcases List.append_eq_append_iff.1 e with ⟨c, ha, -⟩ | ⟨c, hp, hc⟩
    · exact ha ▸ List.mem_append.2 (Or.inl (hmem _))
    · rcases c with _ | ⟨y, c⟩
      · rw [List.append_nil] at hp
        exact hp ▸ hmem _
      · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hc
        have hm := hmem ⟨x.1 - 1, by omega⟩
        rw [hp, List.mem_append, List.mem_cons] at hm
        rcases hm with hm | hm | hm
        · exact hm
        · simp [Prod.ext_iff, Fin.ext_iff] at hm
          omega
        · rw [hp, List.pairwise_append, List.pairwise_cons] at hsorted
          have := hsorted.2.1.1 _ hm
          simp only at this
          omega
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n - 1), p = left j ∨ p = right j := by
      rcases Nat.lt_or_ge (p : ℕ) (n - 1) with h | h
      · exact ⟨⟨p, h⟩, Or.inl rfl⟩
      · exact ⟨⟨p - 1, by omega⟩, Or.inr (Fin.ext (by simp [right]; omega))⟩
    obtain ⟨c, hc⟩ := List.mem_iff_get.1 (List.mem_append_left v (hmem j))
    refine ⟨c, ?_⟩
    unfold Touches
    rw [hc]
    exact hj
  · have : ofWord pad = 1 := by
      simp only [pad]
      induction List.finRange (n - 1) with
      | nil => rfl
      | cons i l ih => simp [ih]
    rw [ofWord_append, this, one_mul]

end Canon.RankOneBridge

end
