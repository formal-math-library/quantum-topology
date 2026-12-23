import Canon.Other.Proofs.Knot.Virtual.GaussDiagram
import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.Perm.List

/-!
# Signed Gauss words of knot diagrams

The tabulation of the knots with at most seven crossings works on signed Gauss words: the visits
of the crossings in their order along the knot, and the sign of every crossing.  A word is built
from its shadow, a pairing of the positions together with the sense of every crossing, and from
the choice of the upper strand at every crossing.  The faces of a shadow are counted on natural
numbers, so that the kernel can run through all shadows with a small number of crossings.

* `VolumeConjecture.Expansion.SignedWord`: the words; `gauss` and `diagram` translate them.
* `VolumeConjecture.Expansion.SignedWord.ofShadow`: the word of a shadow and upper strands.
* `VolumeConjecture.Expansion.SignedWord.shadowFaces`: the number of faces of a shadow.
* `VolumeConjecture.Expansion.SignedWord.IsShadowPairing`, `IsBalanced`, `IsLeastPairing`: the
  conditions that cut the list of shadows down.
-/

namespace VolumeConjecture.Expansion

/-- A signed Gauss word: the entry `2 c + 1` is the upper visit of the crossing `c` and the entry
`2 c` the lower one; `signs` tells which crossings are positive. -/
structure SignedWord where
  /-- The visits in their order along the knot. -/
  word : List ℕ
  /-- Whether each crossing is positive. -/
  signs : List Bool
deriving DecidableEq

namespace SignedWord

variable (W : SignedWord)

/-- The number of crossings of a word. -/
abbrev size : ℕ := W.signs.length

/-- Every visit of every crossing occurs exactly once. -/
def Valid : Prop := W.word.Perm (List.range (2 * W.size))

instance : Decidable W.Valid := inferInstanceAs (Decidable (List.Perm _ _))

/-- The visits of a word as pairs of a crossing and the bit of the upper strand. -/
def visits : List (Fin W.size × Bool) :=
  W.word.filterMap fun x => if h : x / 2 < W.size then some (⟨x / 2, h⟩, x % 2 == 1) else none

/-- The Gauss diagram of a word: one circle, which carries the visits in the order of the word. -/
@[reducible] def gauss : Canon.GaussDiagram where
  numArrows := W.size
  numEmptyCircles := if W.size = 0 then 1 else 0
  next := W.visits.formPerm
  isPositive a := W.signs[a]

/-- The diagram code of a word, planar or not. -/
def diagram : Canon.LinkDiagram := W.gauss.toLinkDiagram

/-- The number of crossings that are first met before the crossing at the position `k`, the
pairing `p` giving the other position of every crossing. -/
def chordIndex (p : List ℕ) (k : ℕ) : ℕ :=
  (List.range (min k (p.getD k 0))).countP fun i => i < p.getD i 0

/-- The word of a shadow with chosen upper strands.  The list `p` gives to every position the
position of the other visit of its crossing, and the crossings are numbered in the order of
their first visits.  The bit `t` of a crossing says whether the sign of the crossing agrees with
its first visit being the upper one, and the bit `o` whether this first visit is the upper one. -/
def ofShadow (p : List ℕ) (t o : List Bool) : SignedWord where
  word := (List.range p.length).map fun k =>
    2 * chordIndex p k +
      if (decide (k < p.getD k 0) == o.getD (chordIndex p k) false) = true then 1 else 0
  signs := List.zipWith (· == ·) t o

/-- The next end counterclockwise at a crossing of a shadow.  At the position `k` the end `2 k`
comes in and the end `2 k + 1` goes out. -/
def shadowTurn (p : List ℕ) (t : List Bool) (x : ℕ) : ℕ :=
  let k := x / 2
  let l := p.getD k 0
  let agree := decide (k < l) == t.getD (chordIndex p k) false
  if (decide (x % 2 = 0) == agree) = true then 2 * l else 2 * l + 1

/-- The arc of a shadow with `m` positions: an outgoing end is joined to the incoming end of the
next position. -/
def shadowArc (m x : ℕ) : ℕ :=
  if x % 2 = 0 then (x + 2 * m - 1) % (2 * m) else (x + 1) % (2 * m)

/-- Along an arc and then one end counterclockwise: a step round a face of a shadow. -/
def faceStep (p : List ℕ) (t : List Bool) (x : ℕ) : ℕ :=
  shadowTurn p t (shadowArc p.length x)

/-- Whether no point smaller than `x` is met in `fuel` steps of `f` from `y` on, stopping at the
first return to `x`. -/
def isLeastOnCycle (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, y => if y < x then false else if y = x then true else isLeastOnCycle f x fuel (f y)

/-- The number of faces of a shadow. -/
def shadowFaces (p : List ℕ) (t : List Bool) : ℕ :=
  (List.range (2 * p.length)).countP fun x =>
    isLeastOnCycle (faceStep p t) x (2 * p.length) (faceStep p t x)

/-- Euler's count: the shadow with `n` crossings lies on the sphere. -/
def IsPlanarShadow (p : List ℕ) (t : List Bool) : Prop :=
  2 * shadowFaces p t = p.length + 4

instance (p : List ℕ) (t : List Bool) : Decidable (IsPlanarShadow p t) := decEq _ _

/-- The signed count of the crossings between the two loops at the crossing met at the positions
`k` and `p k`, with `k` the first of them. -/
def loopSum (p : List ℕ) (t : List Bool) (k : ℕ) : ℤ :=
  (((List.range p.length).filter fun i =>
      decide (k < i ∧ i < p.getD k 0) && decide (p.getD i 0 < k ∨ p.getD k 0 < p.getD i 0)).map
    fun i => if (decide (i < p.getD i 0) == t.getD (chordIndex p i) false) = true then 1
      else -1).sum

/-- At every crossing of a shadow the two loops meet algebraically zero times. -/
def IsBalanced (p : List ℕ) (t : List Bool) : Prop :=
  ∀ k < p.length, k < p.getD k 0 → loopSum p t k = 0

instance (p : List ℕ) (t : List Bool) : Decidable (IsBalanced p t) :=
  inferInstanceAs (Decidable (∀ k < _, _))

/-- A pairing of `2 n` positions which pairs every position with one of the other parity that is
not next to it round the circle. -/
def IsShadowPairing (n : ℕ) (p : List ℕ) : Prop :=
  p.length = 2 * n ∧ ∀ k < 2 * n, p.getD k 0 < 2 * n ∧ p.getD (p.getD k 0) 0 = k ∧
    p.getD k 0 % 2 ≠ k % 2 ∧ (p.getD k 0 + 1) % (2 * n) ≠ k ∧ (k + 1) % (2 * n) ≠ p.getD k 0

/-- A pairing seen from another start, `r` positions later, in the given direction or backwards. -/
def movedPairing (p : List ℕ) (r : ℕ) (backwards : Bool) : List ℕ :=
  let m := p.length
  (List.range m).map fun k =>
    if backwards then (r + m - p.getD ((r + m - k) % m) 0) % m
    else (p.getD ((k + r) % m) 0 + m - r) % m

/-- A pairing that is least, in the lexicographical order, among all its movings. -/
def IsLeastPairing (p : List ℕ) : Prop :=
  ∀ r < p.length, ¬ movedPairing p r false < p ∧ ¬ movedPairing p r true < p

instance (p : List ℕ) : Decidable (IsLeastPairing p) :=
  inferInstanceAs (Decidable (∀ r < _, _))

/-- The least point of the cycle of `x` under `f`, found in at most `fuel` steps. -/
def cycleLeast (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, y, acc => if y = x then acc else cycleLeast f x fuel (f y) (min acc y)

/-- For every end, the least end on the boundary of the same face. -/
def faceLabels (p : List ℕ) (t : List Bool) : List ℕ :=
  (List.range (2 * p.length)).map fun x =>
    cycleLeast (faceStep p t) x (2 * p.length) (faceStep p t x) x

/-- No two arcs of a shadow lie between the same two faces, the labels `L` naming the faces. -/
def primeCheck (L : List ℕ) (m : ℕ) : Bool :=
  (List.range (2 * m)).all fun x => (List.range x).all fun y =>
    !(L.getD x 0 == L.getD y 0 && L.getD (shadowArc m x) 0 == L.getD (shadowArc m y) 0)

/-- A curve in the sphere that meets the shadow in two points has a side without crossings. -/
def IsPrimeShadow (p : List ℕ) (t : List Bool) : Prop :=
  primeCheck (faceLabels p t) p.length = true

instance (p : List ℕ) (t : List Bool) : Decidable (IsPrimeShadow p t) := decEq _ _

/-- The pairing of the positions of a word. -/
def pairing : List ℕ :=
  W.word.map fun x => W.word.idxOf (if x % 2 = 0 then x + 1 else x - 1)

/-- The senses of the crossings of a word, in the order of their first visits. -/
def senses : List Bool :=
  ((List.range W.word.length).filter fun k => k < W.pairing.getD k 0).map fun k =>
    W.signs.getD (W.word.getD k 0 / 2) false == decide (W.word.getD k 0 % 2 = 1)

/-- The word has no crossing, or its shadow lies on the sphere. -/
def IsPlanarWord : Prop := W.Valid ∧ (W.size = 0 ∨ IsPlanarShadow W.pairing W.senses)

/-- The number is passed on as a literal, so that equal terms share their evaluation in the
kernel. -/
def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- The list is passed on with its entries evaluated. -/
def forceList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | a :: l, k => forceNat a fun a => forceList l fun l => k (a :: l)

/-- The truth values are passed on evaluated. -/
def forceBools {α : Type} : List Bool → (List Bool → α) → α
  | [], k => k []
  | true :: l, k => forceBools l fun l => k (true :: l)
  | false :: l, k => forceBools l fun l => k (false :: l)

@[simp]
theorem forceList_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceList l k = k l
  | [], _ => rfl
  | 0 :: l, k => by simp [forceList, forceNat, forceList_eq l]
  | (m + 1) :: l, k => by simp [forceList, forceNat, forceList_eq l]

@[simp]
theorem forceBools_eq {α : Type} : ∀ (l : List Bool) (k : List Bool → α), forceBools l k = k l
  | [], _ => rfl
  | true :: l, k => by simp [forceBools, forceBools_eq l]
  | false :: l, k => by simp [forceBools, forceBools_eq l]

/-- The test of a planar word, on evaluated lists: the kernel runs it many times on equal words. -/
def planarTest : Bool :=
  forceList W.word fun w => forceBools W.signs fun s =>
    let V : SignedWord := ⟨w, s⟩
    decide V.Valid && (decide (V.size = 0) ||
      forceList V.pairing fun p => forceBools V.senses fun t => decide (IsPlanarShadow p t))

/-- The test says that the word is planar. -/
theorem planarTest_iff : W.planarTest = true ↔ W.IsPlanarWord := by
  simp [planarTest, IsPlanarWord]

instance : Decidable W.IsPlanarWord := decidable_of_iff _ W.planarTest_iff

end SignedWord

end VolumeConjecture.Expansion
