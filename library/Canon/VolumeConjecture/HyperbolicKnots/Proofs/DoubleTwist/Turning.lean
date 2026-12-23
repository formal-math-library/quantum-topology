/-
The diagrams of the double twist knots as two bands, and their turning.
-/
import Canon.Lemmas.Checks.Knot.DoubleTwistSymmetry
import Canon.Lemmas.ColoredJones.Tail.StateTurning

/-!
# The turning of a double twist diagram

The diagram of `J(k, l)` has a horizontal band of crossings and a vertical band on top of it.  A
chart of a link diagram names its crossings in this way and lists its arcs.  From the chart we read
off the faces, and with them a turning of the diagram, which says by how many quarter turns the arcs
turn in the plane, when the face on the left of the vertical band is the outer one.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.Chart`: the crossings and arcs of two bands.
* `KashaevVolumeConjecture.DoubleTwist.Chart.turn`: the quarter turns of the arcs.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_chart`: double twist diagrams have charts.
* `KashaevVolumeConjecture.DoubleTwist.Chart.isTurning_turn`: the quarter turns are a turning.
* `KashaevVolumeConjecture.DoubleTwist.Chart.cycleSum_west`: its outer face.
-/

open Equiv Finset CombinatorialMapB Diagram

namespace KashaevVolumeConjecture.DoubleTwist

/-- The names of the crossings and the arcs of a diagram that consists of a horizontal band of
`n + 1` crossings and a vertical band of `m + 1` crossings on top of it. -/
structure Chart (D : PD) (n m : ℕ) where
  /-- The crossings of the horizontal band, from left to right, and of the vertical band, from
  bottom to top. -/
  crossing : Fin (n + 1) ⊕ Fin (m + 1) ≃ D.Crossing
  /-- The upper arcs of the horizontal band. -/
  upper (i : Fin n) : D.edge (crossing (.inl i.castSucc), 3) = (crossing (.inl i.succ), 0)
  /-- The lower arcs of the horizontal band. -/
  lower (i : Fin n) : D.edge (crossing (.inl i.castSucc), 2) = (crossing (.inl i.succ), 1)
  /-- The left arcs of the vertical band. -/
  left (j : Fin m) : D.edge (crossing (.inr j.castSucc), 0) = (crossing (.inr j.succ), 1)
  /-- The right arcs of the vertical band. -/
  right (j : Fin m) : D.edge (crossing (.inr j.castSucc), 3) = (crossing (.inr j.succ), 2)
  /-- The arc from the upper left end of the horizontal band. -/
  northWest : D.edge (crossing (.inl 0), 0) = (crossing (.inr 0), 1)
  /-- The arc from the upper right end of the horizontal band. -/
  northEast : D.edge (crossing (.inl (Fin.last n)), 3) = (crossing (.inr 0), 2)
  /-- The arc from the lower left end of the horizontal band. -/
  southWest : D.edge (crossing (.inl 0), 1) = (crossing (.inr (Fin.last m)), 0)
  /-- The arc from the lower right end of the horizontal band. -/
  southEast : D.edge (crossing (.inl (Fin.last n)), 2) = (crossing (.inr (Fin.last m)), 3)

/-- The number of crossings of the closure of two bands. -/
theorem numCrossings_bands (p q : Bool) (n m : ℕ) :
    (denominator (Checks.DoubleTwist.bands p q n m)).numCrossings = n + m :=
  (Checks.DoubleTwist.numCrossings_vTwist m).trans (congrArg (· + m)
    ((Checks.DoubleTwist.numCrossings_hTwist n).trans (Nat.zero_add n)))

/-- **The closure of two bands has a chart**, in which the odd strands of the crossings of the two
bands are over or under as the two hands prescribe. -/
theorem exists_chart (p q : Bool) (n m : ℕ) :
    ∃ C : Chart (denominator (Checks.DoubleTwist.bands p q (n + 1) (m + 1))) n m,
      (∀ i, (denominator (Checks.DoubleTwist.bands p q (n + 1) (m + 1))).oddOver
        (C.crossing (.inl i)) = p) ∧
      ∀ j, (denominator (Checks.DoubleTwist.bands p q (n + 1) (m + 1))).oddOver
        (C.crossing (.inr j)) = q := by
  set D := denominator (Checks.DoubleTwist.bands p q (n + 1) (m + 1))
  let e : Fin (n + 1) ⊕ Fin (m + 1) ≃ D.Crossing :=
    finSumFinEquiv.trans (finCongr (numCrossings_bands p q (n + 1) (m + 1)).symm)
  have hl (i : Fin (n + 1)) : (e (.inl i)).val = i := rfl
  have hr (j : Fin (m + 1)) : (e (.inr j)).val = n + 1 + j := rfl
  have key {x y : D.Dart}
      (h : Checks.DoubleTwist.Arc (n + 1) (m + 1) (x.1.val, x.2) (y.1.val, y.2)) :
      D.edge x = y := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (h.meets (p := p) (q := q)).edge_eq
    exact Prod.ext (Fin.ext h1) h2
  have ho (c : D.Crossing) : D.oddOver c = if c.val < n + 1 then p else q :=
    (Checks.DoubleTwist.isOver_bands p q _ _ c 1).trans (by simp)
  refine ⟨⟨e, fun i => key ?_, fun i => key ?_, fun j => key ?_, fun j => key ?_, key ?_, key ?_,
    key ?_, key ?_⟩, fun i => ?_, fun j => ?_⟩
  · exact .upper (Nat.succ_lt_succ i.isLt)
  · exact .lower (Nat.succ_lt_succ i.isLt)
  · exact .left (Nat.succ_lt_succ j.isLt)
  · exact .right (Nat.succ_lt_succ j.isLt)
  · exact .northWest n.succ_pos m.succ_pos
  · exact .northEast n.succ_pos m.succ_pos
  · exact .southWest n.succ_pos m.succ_pos
  · exact .southEast n.succ_pos m.succ_pos
  · exact (ho _).trans (if_pos (hl i ▸ i.isLt))
  · exact (ho _).trans (if_neg (by rw [hr j]; omega))

/-- The cycle sum over a set of points that is a cycle. -/
theorem cycleSum_eq_sum {X : Type*} [Fintype X] [DecidableEq X] {f : Perm X} {x : X} {S : Finset X}
    (hx : x ∈ S) (hS : ∀ y ∈ S, f y ∈ S) (hc : ∀ y ∈ S, f.SameCycle x y) (w : X → ℤ) :
    cycleSum f w x = ∑ y ∈ S, w y := by
  refine sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
  rw [mem_filter]
  refine ⟨fun h => ?_, fun h => ⟨mem_univ y, hc y h⟩⟩
  obtain ⟨k, rfl⟩ := h.2.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact hx
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact hS _ ih

/-- The cycle sum over a chain of points that is closed up by one more point. -/
theorem cycleSum_chain {X : Type*} [Fintype X] [DecidableEq X] {f : Perm X} {k : ℕ}
    {u : Fin (k + 1) → X} {z : X} (hu : ∀ i : Fin k, f (u i.castSucc) = u i.succ)
    (hl : f (u (Fin.last k)) = z) (hz : f z = u 0) (hinj : Function.Injective u)
    (hne : ∀ i, u i ≠ z) (w : X → ℤ) {x : X} (hx : x = z ∨ ∃ i, x = u i) :
    cycleSum f w x = w z + ∑ i, w (u i) := by
  have hz' : ∀ i, f.SameCycle z (u i) := by
    intro i
    induction i using Fin.induction with
    | zero => rw [← hz]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f z)
    | succ i ih => rw [← hu]; exact Perm.sameCycle_apply_right.2 ih
  have hmem : ∀ y, y ∈ insert z (univ.image u) ↔ y = z ∨ ∃ i, y = u i := fun y => by
    simp [eq_comm]
  have hzx : f.SameCycle z x := by
    rcases hx with rfl | ⟨i, rfl⟩
    exacts [Perm.SameCycle.refl f x, hz' i]
  rw [cycleSum_eq_sum ((hmem x).2 hx) (fun y hy => (hmem _).2 ?_) (fun y hy => ?_),
    sum_insert (by simpa using hne), sum_image fun i _ j _ h => hinj h]
  · rcases (hmem y).1 hy with rfl | ⟨i, rfl⟩
    · exact Or.inr ⟨0, hz⟩
    · induction i using Fin.lastCases with
      | last => exact Or.inl hl
      | cast i => exact Or.inr ⟨_, hu i⟩
  · rcases (hmem y).1 hy with rfl | ⟨i, rfl⟩
    exacts [hzx.symm, hzx.symm.trans (hz' i)]

/-- The same for a chain that runs backwards. -/
theorem cycleSum_chain_symm {X : Type*} [Fintype X] [DecidableEq X] {f : Perm X} {k : ℕ}
    {u : Fin (k + 1) → X} {z : X} (hu : ∀ i : Fin k, f (u i.succ) = u i.castSucc)
    (hl : f z = u (Fin.last k)) (hz : f (u 0) = z) (hinj : Function.Injective u)
    (hne : ∀ i, u i ≠ z) (w : X → ℤ) {x : X} (hx : x = z ∨ ∃ i, x = u i) :
    cycleSum f w x = w z + ∑ i, w (u i) := by
  rw [← cycleSum_chain (f := f⁻¹) (fun i => Perm.inv_eq_iff_eq.2 (hu i).symm)
    (Perm.inv_eq_iff_eq.2 hl.symm) (Perm.inv_eq_iff_eq.2 hz.symm) hinj hne w hx]
  refine sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, Perm.sameCycle_inv]

/-- The cycle sum over a cycle of two points. -/
theorem cycleSum_pair {X : Type*} [Fintype X] [DecidableEq X] {f : Perm X} {x y : X}
    (h : f x = y) (h' : f y = x) (hne : x ≠ y) (w : X → ℤ) : cycleSum f w x = w x + w y := by
  rw [cycleSum_eq_sum (S := {x, y}) (mem_insert_self x _), sum_pair hne] <;>
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨Or.inr h, Or.inl h'⟩
  · exact ⟨Perm.SameCycle.refl f x, h ▸ Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl f x)⟩

namespace Chart

variable {D : PD} {n m : ℕ} (C : Chart D n m)

include C in
/-- A property of darts that holds for one end of every arc, and with it for the other end, holds
for all darts. -/
theorem forall_dart {P : D.Dart → Prop} (he : ∀ d, P d → P (D.edge d))
    (hu : ∀ i : Fin n, P (C.crossing (.inl i.castSucc), 3))
    (hw : ∀ i : Fin n, P (C.crossing (.inl i.castSucc), 2))
    (hl : ∀ j : Fin m, P (C.crossing (.inr j.castSucc), 0))
    (hr : ∀ j : Fin m, P (C.crossing (.inr j.castSucc), 3))
    (hnw : P (C.crossing (.inl 0), 0)) (hne : P (C.crossing (.inl (Fin.last n)), 3))
    (hsw : P (C.crossing (.inl 0), 1)) (hse : P (C.crossing (.inl (Fin.last n)), 2)) (d : D.Dart) :
    P d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨x, rfl⟩ := C.crossing.surjective c
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases x with k | k <;> rcases hi with rfl | rfl | rfl | rfl
  · induction k using Fin.cases with
    | zero => exact hnw
    | succ k => exact C.upper k ▸ he _ (hu k)
  · induction k using Fin.cases with
    | zero => exact hsw
    | succ k => exact C.lower k ▸ he _ (hw k)
  · induction k using Fin.lastCases with
    | last => exact hse
    | cast k => exact hw k
  · induction k using Fin.lastCases with
    | last => exact hne
    | cast k => exact hu k
  · induction k using Fin.lastCases with
    | last => exact C.southWest ▸ he _ hsw
    | cast k => exact hl k
  · induction k using Fin.cases with
    | zero => exact C.northWest ▸ he _ hnw
    | succ k => exact C.left k ▸ he _ (hl k)
  · induction k using Fin.cases with
    | zero => exact C.northEast ▸ he _ hne
    | succ k => exact C.right k ▸ he _ (hr k)
  · induction k using Fin.lastCases with
    | last => exact C.southEast ▸ he _ hse
    | cast k => exact hr k

/-- The quarter turns of an arc that starts at an end of a crossing of the two bands. -/
def turnAt (n m : ℕ) : Fin (n + 1) ⊕ Fin (m + 1) → ZMod 4 → ℤ
  | .inl k, i => if i = 0 then if k = 0 then -3 else 1 else if i = 1 then if k = 0 then 3 else -1
      else if i = 2 then 1 else -1
  | .inr k, i => if i = 0 then if k = Fin.last m then -3 else -1
      else if i = 1 then if k = 0 then 3 else 1 else if i = 2 then if k = 0 then 1 else -1
        else if k = Fin.last m then -1 else 1

/-- The quarter turns of the arcs, followed from a dart. -/
def turn (d : D.Dart) : ℤ := turnAt n m (C.crossing.symm d.1) d.2

/-- The quarter turns from a named crossing. -/
theorem turn_crossing (x : Fin (n + 1) ⊕ Fin (m + 1)) (i : ZMod 4) :
    C.turn (C.crossing x, i) = turnAt n m x i := by
  rw [turn, Equiv.symm_apply_apply]

/-- The four darts of a crossing are different. -/
theorem dart_ne : (1 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 0 ∧
    (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide

/-- The two directions of an arc turn oppositely. -/
theorem turn_edge (d : D.Dart) : C.turn (D.edge d) = -C.turn d := by
  have h2 := dart_ne
  refine C.forall_dart (P := fun d => C.turn (D.edge d) = -C.turn d) (fun d h => ?_) (fun i => ?_)
    (fun i => ?_) (fun j => ?_) (fun j => ?_) ?_ ?_ ?_ ?_ d
  · rw [D.edge_edge, h, neg_neg]
  · rw [C.upper, turn_crossing, turn_crossing]
    simp [turnAt, h2]
  · rw [C.lower, turn_crossing, turn_crossing]
    simp [turnAt, h2]
  · rw [C.left, turn_crossing, turn_crossing]
    simp [turnAt, h2, Fin.castSucc_ne_last]
  · rw [C.right, turn_crossing, turn_crossing]
    simp [turnAt, h2, Fin.castSucc_ne_last]
  · rw [C.northWest, turn_crossing, turn_crossing]
    simp [turnAt, h2]
  · rw [C.northEast, turn_crossing, turn_crossing]
    simp [turnAt, h2]
  · rw [C.southWest, turn_crossing, turn_crossing]
    simp [turnAt, h2]
  · rw [C.southEast, turn_crossing, turn_crossing]
    simp [turnAt, h2]

/-- The next dart along a face. -/
theorem face_apply {c c' : D.Crossing} {i i' j : ZMod 4} (h : D.edge (c, i) = (c', i'))
    (hj : i' + 1 = j) : (D.rotPerm * D.edgePerm) (c, i) = (c', j) := by
  rw [← hj]
  exact congrArg D.rot h

/-- The next dart along a face from the other end of an arc. -/
theorem face_apply' {c c' : D.Crossing} {i i' j : ZMod 4} (h : D.edge (c, i) = (c', i'))
    (hj : i + 1 = j) : (D.rotPerm * D.edgePerm) (c', i') = (c, j) :=
  face_apply (by rw [← h, D.edge_edge]) hj

/-- The turning of a step along a face, from a named crossing. -/
theorem stepTurn_crossing (x : Fin (n + 1) ⊕ Fin (m + 1)) (i : ZMod 4) :
    stepTurn D.edgePerm (fun _ => -1) C.turn (C.crossing x, i) = turnAt n m x i - 1 := by
  rw [stepTurn, turn_crossing]
  rfl

/-- Different names give different crossings. -/
theorem crossing_ne {x y : Fin (n + 1) ⊕ Fin (m + 1)} (h : x ≠ y) (i j : ZMod 4) :
    ((C.crossing x, i) : D.Dart) ≠ (C.crossing y, j) := fun e =>
  h (C.crossing.injective (congrArg Prod.fst e))

/-- The darts of one band at one corner are different. -/
theorem injective_inl (i : ZMod 4) :
    Function.Injective fun k => ((C.crossing (.inl k), i) : D.Dart) := fun _ _ h =>
  Sum.inl_injective (C.crossing.injective (congrArg Prod.fst h))

/-- The darts of one band at one corner are different. -/
theorem injective_inr (i : ZMod 4) :
    Function.Injective fun k => ((C.crossing (.inr k), i) : D.Dart) := fun _ _ h =>
  Sum.inr_injective (C.crossing.injective (congrArg Prod.fst h))

/-- The turning of the face between the two bands. -/
theorem cycleSum_north {x : D.Dart}
    (hx : x = (C.crossing (.inr 0), 2) ∨ ∃ k, x = (C.crossing (.inl k), 0)) :
    cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) C.turn) x = -4 := by
  rw [cycleSum_chain_symm (u := fun k => (C.crossing (.inl k), 0))
    (fun i => face_apply' (C.upper i) rfl) (face_apply' C.northEast rfl)
    (face_apply C.northWest rfl) (C.injective_inl 0) (fun i => C.crossing_ne (by simp) _ _) _ hx,
    Fin.sum_univ_succ]
  simp only [stepTurn_crossing]
  simp [turnAt, dart_ne]

/-- The turning of the face below the horizontal band. -/
theorem cycleSum_south {x : D.Dart}
    (hx : x = (C.crossing (.inr (Fin.last m)), 0) ∨ ∃ k, x = (C.crossing (.inl k), 2)) :
    cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) C.turn) x = -4 := by
  rw [cycleSum_chain (u := fun k => (C.crossing (.inl k), 2))
    (fun i => face_apply (C.lower i) rfl) (face_apply (j := 0) C.southEast rfl)
    (face_apply' C.southWest rfl) (C.injective_inl 2) (fun i => C.crossing_ne (by simp) _ _) _ hx]
  simp only [stepTurn_crossing]
  simp [turnAt, dart_ne]

/-- The turning of the outer face, on the left of the vertical band. -/
theorem cycleSum_west {x : D.Dart}
    (hx : x = (C.crossing (.inl 0), 1) ∨ ∃ k, x = (C.crossing (.inr k), 1)) :
    cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) C.turn) x = 4 := by
  rw [cycleSum_chain_symm (u := fun k => (C.crossing (.inr k), 1))
    (fun i => face_apply' (C.left i) rfl) (face_apply C.southWest rfl)
    (face_apply' C.northWest rfl) (C.injective_inr 1) (fun i => C.crossing_ne (by simp) _ _) _ hx,
    Fin.sum_univ_succ]
  simp only [stepTurn_crossing]
  simp [turnAt, dart_ne]

/-- The turning of the face on the right of the vertical band. -/
theorem cycleSum_east {x : D.Dart}
    (hx : x = (C.crossing (.inl (Fin.last n)), 3) ∨ ∃ k, x = (C.crossing (.inr k), 3)) :
    cycleSum (D.rotPerm * D.edgePerm) (stepTurn D.edgePerm (fun _ => -1) C.turn) x = -4 := by
  rw [cycleSum_chain (u := fun k => (C.crossing (.inr k), 3))
    (fun i => face_apply (C.right i) rfl) (face_apply' (j := 3) C.southEast rfl)
    (face_apply C.northEast rfl) (C.injective_inr 3) (fun i => C.crossing_ne (by simp) _ _) _ hx,
    Fin.sum_univ_castSucc]
  simp only [stepTurn_crossing]
  simp [turnAt, dart_ne, Fin.castSucc_ne_last]

/-- **The quarter turns are a turning of the diagram.** -/
theorem isTurning_turn : IsTurning D.rotPerm D.edgePerm (fun _ => -1) C.turn := by
  obtain ⟨τ₀, h₀⟩ := D.exists_isTurning
  refine ⟨⟨h₀.involutive, h₀.ne, h₀.genusZero, h₀.vertex, C.turn_edge⟩, fun x => ?_⟩
  obtain ⟨c, i⟩ := x
  obtain ⟨x, rfl⟩ := C.crossing.surjective c
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases x with k | k <;> rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inr (C.cycleSum_north (Or.inr ⟨k, rfl⟩))
  · induction k using Fin.cases with
    | zero => exact Or.inl (C.cycleSum_west (Or.inl rfl))
    | succ k =>
      refine Or.inr ?_
      rw [cycleSum_pair (face_apply' (j := 3) (C.lower k) rfl) (face_apply (C.upper k) rfl)
        (C.crossing_ne (by simp [Fin.ext_iff]) _ _), stepTurn_crossing, stepTurn_crossing]
      simp [turnAt, dart_ne]
  · exact Or.inr (C.cycleSum_south (Or.inr ⟨k, rfl⟩))
  · induction k using Fin.lastCases with
    | last => exact Or.inr (C.cycleSum_east (Or.inl rfl))
    | cast k =>
      refine Or.inr ?_
      rw [cycleSum_pair (face_apply (j := 1) (C.upper k) rfl) (face_apply' (C.lower k) rfl)
        (C.crossing_ne (by simp [Fin.ext_iff]) _ _), stepTurn_crossing, stepTurn_crossing]
      simp [turnAt, dart_ne]
  · induction k using Fin.lastCases with
    | last => exact Or.inr (C.cycleSum_south (Or.inl rfl))
    | cast k =>
      refine Or.inr ?_
      rw [cycleSum_pair (face_apply (j := 2) (C.left k) rfl) (face_apply' (C.right k) rfl)
        (C.crossing_ne (by simp [Fin.ext_iff]) _ _), stepTurn_crossing, stepTurn_crossing]
      simp [turnAt, dart_ne, Fin.castSucc_ne_last]
  · exact Or.inl (C.cycleSum_west (Or.inr ⟨k, rfl⟩))
  · induction k using Fin.cases with
    | zero => exact Or.inr (C.cycleSum_north (Or.inl rfl))
    | succ k =>
      refine Or.inr ?_
      rw [cycleSum_pair (face_apply' (j := 0) (C.right k) rfl) (face_apply (C.left k) rfl)
        (C.crossing_ne (by simp [Fin.ext_iff]) _ _), stepTurn_crossing, stepTurn_crossing]
      simp [turnAt, dart_ne, Fin.castSucc_ne_last]
  · exact Or.inr (C.cycleSum_east (Or.inr ⟨k, rfl⟩))

end Chart

end KashaevVolumeConjecture.DoubleTwist
