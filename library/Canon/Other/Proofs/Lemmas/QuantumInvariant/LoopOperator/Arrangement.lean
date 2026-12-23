import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring

/-!
# Arrangements along a word of levels

A level and a sign exchange two neighbours in a list and record them, the left one first. Three
sweeps make up the passage of chosen members past a block: they move right past the others and the
block, members of a second block pass left through them, and they return.
-/

namespace Canon.LoopOperator

variable {α β : Type*}

/-- The neighbours at a level, as a list of at most one pair. -/
def pairAt : List α → ℕ → List (α × α)
  | x :: y :: _, 0 => [(x, y)]
  | _ :: l, p + 1 => pairAt l p
  | _, _ => []

/-- The list with the neighbours at a level exchanged. -/
def exchangeAt : List α → ℕ → List α
  | x :: y :: l, 0 => y :: x :: l
  | x :: l, p + 1 => x :: exchangeAt l p
  | l, _ => l

/-- The exchanged pairs along a word, with their signs. -/
def listCrossings : List α → List (ℕ × Bool) → List (α × α × Bool)
  | _, [] => []
  | l, (p, o) :: w =>
    (pairAt l p).map (fun q => (q.1, q.2, o)) ++ listCrossings (exchangeAt l p) w

/-- The list after a word. -/
def listAfter : List α → List (ℕ × Bool) → List α
  | l, [] => l
  | l, (p, _) :: w => listAfter (exchangeAt l p) w

/-- The pair at a level after a prefix. -/
theorem pairAt_append (x y : α) (w : List α) :
    ∀ u : List α, pairAt (u ++ x :: y :: w) u.length = [(x, y)]
  | [] => rfl
  | a :: u => by simp [pairAt, pairAt_append x y w u]

/-- The exchange at a level after a prefix. -/
theorem exchangeAt_append (x y : α) (w : List α) :
    ∀ u : List α, exchangeAt (u ++ x :: y :: w) u.length = u ++ y :: x :: w
  | [] => rfl
  | a :: u => by simp [exchangeAt, exchangeAt_append x y w u]

/-- The pair at a level of an image. -/
theorem pairAt_map (f : α → β) : ∀ (l : List α) (p : ℕ),
    pairAt (l.map f) p = (pairAt l p).map (Prod.map f f)
  | [], _ => by simp [pairAt]
  | [x], 0 => by simp [pairAt]
  | [x], p + 1 => by simp [pairAt]
  | x :: y :: l, 0 => by simp [pairAt]
  | x :: y :: l, p + 1 => by
    show pairAt ((y :: l).map f) p = _
    rw [pairAt_map f (y :: l) p]
    rfl

/-- The exchange at a level of an image. -/
theorem exchangeAt_map (f : α → β) : ∀ (l : List α) (p : ℕ),
    exchangeAt (l.map f) p = (exchangeAt l p).map f
  | [], _ => by simp [exchangeAt]
  | [x], 0 => by simp [exchangeAt]
  | [x], p + 1 => by simp [exchangeAt]
  | x :: y :: l, 0 => by simp [exchangeAt]
  | x :: y :: l, p + 1 => by
    show f x :: exchangeAt ((y :: l).map f) p = _
    rw [exchangeAt_map f (y :: l) p]
    rfl

/-- The exchanged pairs of an image. -/
theorem listCrossings_map (f : α → β) : ∀ (l : List α) (w : List (ℕ × Bool)),
    listCrossings (l.map f) w = (listCrossings l w).map fun q => (f q.1, f q.2.1, q.2.2)
  | _, [] => rfl
  | l, (p, o) :: w => by
    simp [listCrossings, pairAt_map, exchangeAt_map, listCrossings_map f _ w, Function.comp_def]

/-- The exchanged pairs of a concatenation. -/
theorem listCrossings_append : ∀ (l : List α) (v w : List (ℕ × Bool)),
    listCrossings l (v ++ w) = listCrossings l v ++ listCrossings (listAfter l v) w
  | _, [], _ => rfl
  | l, (p, o) :: v, w => by
    simp [listCrossings, listAfter, listCrossings_append _ v w]

/-- The list after a concatenation. -/
theorem listAfter_append : ∀ (l : List α) (v w : List (ℕ × Bool)),
    listAfter l (v ++ w) = listAfter (listAfter l v) w
  | _, [], _ => rfl
  | l, (p, o) :: v, w => by simp [listAfter, listAfter_append _ v w]

/-- The levels of a move to the right by `c` from `p`. -/
def moveRight (p c : ℕ) (o : Bool) : List (ℕ × Bool) :=
  (List.range c).map fun x => (p + x, o)

/-- The levels of a move to the left by `c` from `p`. -/
def moveLeft (p c : ℕ) (o : Bool) : List (ℕ × Bool) :=
  (List.range c).map fun x => (p - 1 - x, o)

/-- A member moves right past a stretch. -/
theorem list_moveRight (o : Bool) (x : α) : ∀ (v u w : List α),
    listCrossings (u ++ x :: (v ++ w)) (moveRight u.length v.length o) =
        v.map (fun y => (x, y, o)) ∧
      listAfter (u ++ x :: (v ++ w)) (moveRight u.length v.length o) = u ++ (v ++ x :: w)
  | [], u, w => by simp [moveRight, listCrossings, listAfter]
  | y :: v, u, w => by
    have h := list_moveRight o x v (u ++ [y]) w
    have e : moveRight u.length (y :: v).length o =
        (u.length, o) :: moveRight (u ++ [y]).length v.length o := by
      simp only [moveRight, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.length_append, List.length_nil]
      congr 1
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at h
    rw [e]
    simp [listCrossings, listAfter, pairAt_append, exchangeAt_append, h]

/-- A member moves left past a stretch. -/
theorem list_moveLeft (o : Bool) (x : α) : ∀ (v u w : List α),
    listCrossings (u ++ v ++ x :: w) (moveLeft (u.length + v.length) v.length o) =
        v.reverse.map (fun y => (y, x, o)) ∧
      listAfter (u ++ v ++ x :: w) (moveLeft (u.length + v.length) v.length o) =
        u ++ x :: (v ++ w) := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro u w; simp [moveLeft, listCrossings, listAfter]
  | append_singleton v y ih =>
    intro u w
    have e : moveLeft (u.length + (v ++ [y]).length) (v ++ [y]).length o =
        ((u ++ v).length, o) :: moveLeft (u.length + v.length) v.length o := by
      simp only [moveLeft, List.length_append, List.length_cons, List.length_nil,
        List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun z _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, and_true]
      omega
    have h := ih u (y :: w)
    have e' : u ++ (v ++ [y]) ++ x :: w = (u ++ v) ++ y :: x :: w := by simp
    rw [e, e']
    simp only [listCrossings, listAfter, pairAt_append, exchangeAt_append, h]
    simp

variable (inS : α → Bool)

/-- The moves of the chosen members of `v` to the right, the last first. -/
def riseWord (b : ℕ) : ℕ → List α → List (ℕ × Bool)
  | _, [] => []
  | p, a :: v => riseWord b (p + 1) v ++
      if inS a then moveRight p ((v.filter fun y => !inS y).length + b) false else []

/-- The moves of the chosen members of `v` back to the left, the first first. -/
def returnWord (b : ℕ) : ℕ → List α → List (ℕ × Bool)
  | _, [] => []
  | p, a :: v => (if inS a then moveLeft (p + ((v.filter fun y => !inS y).length + b))
      ((v.filter fun y => !inS y).length + b) true else []) ++ returnWord b (p + 1) v

/-- The pairs of the rise. -/
def riseCrossings (B : List α) : List α → List (α × α × Bool)
  | [] => []
  | a :: v => riseCrossings B v ++
      if inS a then (v.filter (fun y => !inS y) ++ B).map fun y => (a, y, false) else []

/-- The pairs of the return. -/
def returnCrossings (B : List α) : List α → List (α × α × Bool)
  | [] => []
  | a :: v => (if inS a then
      (v.filter (fun y => !inS y) ++ B).reverse.map fun y => (y, a, true) else []) ++
        returnCrossings B v

/-- The rise of the chosen members past the others and a block. -/
theorem list_riseWord (B R : List α) : ∀ (v pre : List α),
    listCrossings (pre ++ v ++ B ++ R) (riseWord inS B.length pre.length v) =
        riseCrossings inS B v ∧
      listAfter (pre ++ v ++ B ++ R) (riseWord inS B.length pre.length v) =
        pre ++ v.filter (fun y => !inS y) ++ B ++ v.filter inS ++ R
  | [], pre => by simp [riseWord, riseCrossings, listCrossings, listAfter]
  | a :: v, pre => by
    have h := list_riseWord B R v (pre ++ [a])
    simp only [List.append_assoc, List.nil_append, List.cons_append, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at h
    cases ha : inS a
    · simp [riseWord, riseCrossings, ha, h]
    · have hm := list_moveRight false a (v.filter (fun y => !inS y) ++ B) pre (v.filter inS ++ R)
      simp only [List.append_assoc, List.length_append] at hm
      simp [riseWord, riseCrossings, ha, listCrossings_append, listAfter_append, h, hm]

/-- The return of the chosen members. -/
theorem list_returnWord (B R : List α) : ∀ (v pre : List α),
    listCrossings (pre ++ v.filter (fun y => !inS y) ++ B ++ v.filter inS ++ R)
        (returnWord inS B.length pre.length v) = returnCrossings inS B v ∧
      listAfter (pre ++ v.filter (fun y => !inS y) ++ B ++ v.filter inS ++ R)
        (returnWord inS B.length pre.length v) = pre ++ v ++ B ++ R
  | [], pre => by simp [returnWord, returnCrossings, listCrossings, listAfter]
  | a :: v, pre => by
    have h := list_returnWord B R v (pre ++ [a])
    simp only [List.append_assoc, List.nil_append, List.cons_append, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at h
    cases ha : inS a
    · simp [returnWord, returnCrossings, ha, h]
    · have hm := list_moveLeft true a (v.filter (fun y => !inS y) ++ B) pre (v.filter inS ++ R)
      simp only [List.append_assoc, List.length_append] at hm
      simp [returnWord, returnCrossings, ha, listCrossings_append, listAfter_append, h, hm]

/-- The moves of a block, one member after another, left past a stretch of length `c`. -/
def passWord (c : ℕ) : ℕ → ℕ → List (ℕ × Bool)
  | _, 0 => []
  | p, j + 1 => moveLeft p c true ++ passWord c (p + 1) j

/-- A block passes left through a stretch. -/
theorem list_passWord (T R : List α) : ∀ (H pre : List α),
    listCrossings (pre ++ T ++ H ++ R) (passWord T.length (pre.length + T.length) H.length) =
        H.flatMap (fun h => T.reverse.map fun a => (a, h, true)) ∧
      listAfter (pre ++ T ++ H ++ R) (passWord T.length (pre.length + T.length) H.length) =
        pre ++ H ++ T ++ R
  | [], pre => by simp [passWord, listCrossings, listAfter]
  | x :: H, pre => by
    have h := list_passWord T R H (pre ++ [x])
    have hm := list_moveLeft true x T pre (H ++ R)
    simp only [List.append_assoc, List.nil_append, List.cons_append, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at h hm
    simp only [List.length_cons, passWord, listCrossings_append, listAfter_append]
    simp only [List.append_assoc, List.cons_append, hm]
    rw [show pre.length + T.length + 1 = pre.length + 1 + T.length by omega]
    simp [h]

/-- The whole passage of the chosen members of `v` round the block `H`, past `B`. -/
def holeWord (v : List α) (b h : ℕ) : List (ℕ × Bool) :=
  riseWord inS b 0 v ++ passWord (v.filter inS).length (v.length + b) h ++
    returnWord inS (b + h) 0 v

/-- The pairs of a whole passage, which leaves the list as it was. -/
theorem list_holeWord (v B H R : List α) :
    listCrossings (v ++ B ++ H ++ R) (holeWord inS v B.length H.length) =
        riseCrossings inS B v ++
          H.flatMap (fun h => (v.filter inS).reverse.map fun a => (a, h, true)) ++
          returnCrossings inS (B ++ H) v ∧
      listAfter (v ++ B ++ H ++ R) (holeWord inS v B.length H.length) = v ++ B ++ H ++ R := by
  have h1 := list_riseWord inS B (H ++ R) v []
  have h2 := list_passWord (v.filter inS) R H (v.filter (fun y => !inS y) ++ B)
  have h3 := list_returnWord inS (B ++ H) R v []
  have hlen : v.length + B.length =
      (v.filter (fun y => !inS y) ++ B).length + (v.filter inS).length := by
    have := List.length_eq_length_filter_add inS (l := v)
    simp only [List.length_append]
    omega
  simp only [List.nil_append, List.length_nil, List.append_assoc] at h1 h3
  simp only [holeWord, listCrossings_append, listAfter_append, List.append_assoc, hlen]
  rw [h1.1, h1.2]
  simp only [List.append_assoc] at h2
  rw [h2.1, h2.2]
  simp only [List.length_append] at h3
  exact ⟨by rw [h3.1], h3.2⟩

end Canon.LoopOperator
