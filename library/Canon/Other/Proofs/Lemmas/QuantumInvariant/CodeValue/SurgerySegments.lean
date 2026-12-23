import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.SurgeryPlaces

/-!
# The segments over the places of a closed braid

Over each place of a closed braid run three segments of the upper circles of the code of surgery:
the two sides of the piece and the component. Going along the strand such a segment changes
exactly at the places where its circle has a crossing.

## Main definitions

* `Canon.BraidSurgery.Slot`: the three segments over a place.
* `Canon.BraidSurgery.segmentAt`: the segment of a slot at a place.

## Main results

* `Canon.BraidSurgery.segmentAt_of_not_isHit`, `Canon.BraidSurgery.segmentAt_flow_of_isHit`,
  `Canon.BraidSurgery.segmentAt_down_flow_of_isHit`
* `Canon.BraidSurgery.mem_upper_segmentAt`
-/

namespace Canon.BraidSurgery

/-- The three segments over a place: the left side of the piece, the component and the right
side, which runs against the strand. -/
inductive Slot
  /-- The left side of the piece, along the strand. -/
  | up
  /-- The component. -/
  | centre
  /-- The right side of the piece, against the strand. -/
  | down
  deriving DecidableEq

variable {n m : ℕ} {v : BraidWord (n + 1)}

/-- Whether the circle of a slot has a crossing at a place. -/
def Slot.IsHit : Slot → Place v → Prop
  | .centre, x => x.2 = underPos v x.1
  | .up, x | .down, x => x.2 = overPos v x.1 ∨ x.2 = underPos v x.1

/-- The role at a place of the crossing below it on the strand. -/
def Slot.inRole : Slot → Place v → Role
  | .centre, _ => .centre
  | .up, x => bif isTunnel v x then .old else .left
  | .down, x => bif isTunnel v x then .old else .right

/-- The role at a place of the crossing above it on the strand. -/
def Slot.outRole : Slot → Place v → Role
  | .centre, _ => .centre
  | .up, x => bif isTunnel v x then .new else .left
  | .down, x => bif isTunnel v x then .new else .right

/-- The upper circle of a slot at a place. -/
noncomputable def slotCircle (c : Fin (n + 1) → Fin m) :
    Slot → Place v → Fin (m + v.length)
  | .centre, x => Fin.castAdd v.length (colourAt v c x)
  | .up, x | .down, x => Fin.natAdd m (pieceAt v x)

open Classical in
variable (v) in
/-- The segment of a slot at a place, named by the crossing where it begins in the direction of
its circle.


strand. -/
noncomputable def segmentAt (c : Fin (n + 1) → Fin m) (s : Slot) (x : Place v) :
    Fin (v.length * 5) :=
  if h : ∃ j, s.IsHit ((flow v)^[j] x) then
    let y := (flow v)^[Nat.find h] x
    bif decide (s = .down) then point v y.1 (s.inRole y)
    else (code v c).nextUpper.symm (point v y.1 (s.inRole y))
  else point v x.1 .centre

variable {c : Fin (n + 1) → Fin m} {s : Slot}

/-- The value of a segment in terms of the next place where its slot is hit. -/
theorem segmentAt_eq {x : Place v} (k : ℕ) (hk : s.IsHit ((flow v)^[k] x))
    (hmin : ∀ i < k, ¬s.IsHit ((flow v)^[i] x)) :
    segmentAt v c s x = bif decide (s = .down) then
        point v ((flow v)^[k] x).1 (s.inRole ((flow v)^[k] x))
      else (code v c).nextUpper.symm (point v ((flow v)^[k] x).1 (s.inRole ((flow v)^[k] x))) := by
  classical
  rw [segmentAt, dif_pos ⟨k, hk⟩]
  simp only
  rw [(Nat.find_eq_iff _).2 ⟨hk, hmin⟩]

variable (hT : EveryStrandOver v)
  (hcyc : ∀ x y : Place v, colourAt v c x = colourAt v c y → (flow v).SameCycle x y)
  (hU : ∀ l, ∃ t, colourAt v c (t, underPos v t) = l)
include hT hcyc hU

/-- Every slot is hit somewhere ahead on the strand. -/
theorem exists_isHit (s : Slot) (x : Place v) : ∃ j, s.IsHit ((flow v)^[j] x) := by
  have hpiece : ∃ j, ((flow v)^[j] x).2 = overPos v ((flow v)^[j] x).1 := by
    obtain ⟨i, hi, he⟩ := exists_placeAfter_eq hT x
    refine ⟨pieceLength v (pieceAt v x) - i, ?_⟩
    have h := isTunnel_placeAfter_pieceLength (pieceAt v x)
    rw [placeAfter,
      show pieceLength v (pieceAt v x) + 1 = (pieceLength v (pieceAt v x) - i) + (i + 1) by omega,
      Function.iterate_add_apply] at h
    rw [placeAfter] at he
    rw [he] at h
    exact isTunnel_iff.1 h
  cases s with
  | centre =>
    obtain ⟨t, ht⟩ := hU (colourAt v c x)
    obtain ⟨j, -, -, he⟩ := (hcyc x _ ht.symm).exists_pow_eq''
    exact ⟨j, by rw [Equiv.Perm.iterate_eq_pow, he]; rfl⟩
  | up => exact hpiece.imp fun _ h => .inl h
  | down => exact hpiece.imp fun _ h => .inl h

/-- A segment goes on where its slot is not hit. -/
theorem segmentAt_of_not_isHit {x : Place v} (hx : ¬s.IsHit x) :
    segmentAt v c s (flow v x) = segmentAt v c s x := by
  classical
  have h := exists_isHit hT hcyc hU s (flow v x)
  rw [segmentAt_eq (Nat.find h) (Nat.find_spec h) fun i hi => Nat.find_min h hi,
    segmentAt_eq (x := x) (Nat.find h + 1) (Nat.find_spec h) fun i hi => ?_,
    Function.iterate_succ_apply]
  cases i with
  | zero => exact hx
  | succ i => exact Nat.find_min h (Nat.succ_lt_succ_iff.1 hi)

omit hT hcyc hU in
/-- The segment of a slot that runs along the strand ends at the place where it is hit. -/
theorem segmentAt_of_isHit {x : Place v} (hx : s.IsHit x) (hs : s ≠ .down) :
    segmentAt v c s x = (code v c).nextUpper.symm (point v x.1 (s.inRole x)) := by
  simp [segmentAt_eq 0 hx (fun _ h => absurd h (Nat.not_lt_zero _)), hs]

omit hT hcyc hU in
/-- The right side begins at the place where it is hit. -/
theorem segmentAt_down_of_isHit {x : Place v} (hx : Slot.down.IsHit x) :
    segmentAt v c .down x = point v x.1 (Slot.down.inRole x) := by
  simp [segmentAt_eq 0 hx (fun _ h => absurd h (Nat.not_lt_zero _))]

variable (hc : BraidWord.topColours c v = c)
include hc

/-- After a place where it is hit, a slot along the strand begins a segment. -/
theorem segmentAt_flow_of_isHit {x : Place v} (hx : s.IsHit x) (hs : s ≠ .down) :
    segmentAt v c s (flow v x) = point v x.1 (s.outRole x) := by
  classical
  have h := exists_isHit hT hcyc hU s (flow v x)
  rw [segmentAt_eq (Nat.find h) (Nat.find_spec h) fun i hi => Nat.find_min h hi]
  simp only [hs, decide_false, cond_false, Equiv.symm_apply_eq]
  cases s with
  | down => exact absurd rfl hs
  | centre =>
    exact (nextUpper_centre hT hc hcyc hx (fun i hi => Nat.find_min h hi)
      (Function.iterate_succ_apply _ _ _) (Nat.find_spec h)).symm
  | up =>
    exact (nextUpper_left hT hc hcyc hx (fun i hi => not_or.1 (Nat.find_min h hi))
      (Function.iterate_succ_apply _ _ _) (Nat.find_spec h)).symm

/-- After a place where it is hit, the right side ends a segment. -/
theorem segmentAt_down_flow_of_isHit {x : Place v} (hx : Slot.down.IsHit x) :
    segmentAt v c .down (flow v x) =
      (code v c).nextUpper.symm (point v x.1 (Slot.down.outRole x)) := by
  classical
  have h := exists_isHit hT hcyc hU .down (flow v x)
  rw [segmentAt_eq (Nat.find h) (Nat.find_spec h) fun i hi => Nat.find_min h hi]
  simp only [decide_true, cond_true, Equiv.eq_symm_apply]
  exact nextUpper_right hT hc hcyc hx (fun i hi => not_or.1 (Nat.find_min h hi))
    (Function.iterate_succ_apply _ _ _) (Nat.find_spec h)

/-- The segment of a slot lies on its circle. -/
theorem mem_upper_segmentAt (s : Slot) (x : Place v) :
    segmentAt v c s x ∈ (code v c).upper (slotCircle c s x) := by
  classical
  have hsimple := isSimple_code hT hc hcyc
  have hpred : ∀ {p i}, p ∈ (code v c).upper i →
      (code v c).nextUpper.symm p ∈ (code v c).upper i := fun {p i} hp => by
    obtain ⟨i', hi', -⟩ := hsimple.existsUnique_upper ((code v c).nextUpper.symm p)
    have hq := List.formPerm_apply_mem_of_mem hi'
    rw [← hsimple.nextUpper_apply hi', Equiv.apply_symm_apply] at hq
    exact (hsimple.existsUnique_upper p).unique hq hp ▸ hi'
  suffices ∀ k x, s.IsHit ((flow v)^[k] x) → (∀ i < k, ¬s.IsHit ((flow v)^[i] x)) →
      point v ((flow v)^[k] x).1 (s.inRole ((flow v)^[k] x)) ∈
        (code v c).upper (slotCircle c s x) by
    have h := exists_isHit hT hcyc hU s x
    rw [segmentAt_eq (Nat.find h) (Nat.find_spec h) fun i hi => Nat.find_min h hi]
    have h' := this _ x (Nat.find_spec h) fun i hi => Nat.find_min h hi
    rcases eq_or_ne s .down with rfl | hs
    · simpa using h'
    · simpa [hs] using hpred h'
  intro k
  induction k with
  | zero =>
    intro x hx _
    refine (mem_upper_iff hT hc hcyc).2 ?_
    rw [Function.iterate_zero_apply] at hx ⊢
    obtain ⟨t, q⟩ := x
    cases s with
    | centre => rw [show q = underPos v t from hx]; rfl
    | up =>
      rcases hx with (hx : q = overPos v t) | (hx : q = underPos v t) <;> subst hx
      · simp [Slot.inRole, isTunnel, circleAt, slotCircle]
      · simp [Slot.inRole, Bool.eq_false_iff.2 (not_isTunnel_underPos t), circleAt, slotCircle]
    | down =>
      rcases hx with (hx : q = overPos v t) | (hx : q = underPos v t) <;> subst hx
      · simp [Slot.inRole, isTunnel, circleAt, slotCircle]
      · simp [Slot.inRole, Bool.eq_false_iff.2 (not_isTunnel_underPos t), circleAt, slotCircle]
  | succ k ih =>
    intro x hx hmin
    have hstep : slotCircle c s (flow v x) = slotCircle c s x := by
      cases s with
      | centre => exact congrArg (Fin.castAdd _) (colourAt_flow hc x)
      | up | down =>
        refine congrArg (Fin.natAdd m) ((pieceAt_flow hT x).trans (if_neg fun h => ?_))
        exact hmin 0 (Nat.succ_pos k) (.inl (isTunnel_iff.1 h))
    have h := ih (flow v x) hx fun i hi => hmin (i + 1) (Nat.succ_lt_succ hi)
    rw [hstep] at h
    exact h

end Canon.BraidSurgery
