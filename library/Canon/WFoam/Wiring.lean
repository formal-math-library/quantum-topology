import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Function.Basic

/-!
# Wiring diagrams

The wiring diagrams that parametrise the operations of a circuit algebra, following
Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, Section 2.4:
the wiring diagrams of Definition 2.9 and, by default, their directed variant described after
Definition 2.10, which parametrises the operations of a directed circuit algebra.
-/

namespace WFoamB

/-- The boundary points of a wiring diagram with the given inputs and output, in one list:
first the points of the output, then the points of the inputs in order. An input or an
output is given by the directions of its ends (`true` for an outgoing end), and the list
records for every point whether a wire stops there (`true`) or starts there (`false`). A
wire stops at an outgoing end of the output and at an incoming end of an input. -/
def wireStops (ins : List (List Bool)) (out : List Bool) : List Bool :=
  out ++ ins.flatten.map not

/-- The map `pair` of the positions of the list `w`, which records for every boundary point
whether a wire stops there, is a directed pairing of the points: the other end of the other
end of a wire is the point itself, and every wire joins a point where it starts to a point
where it stops. In particular no point is paired with itself. -/
def IsDirectedPairing (w : List Bool) (pair : Fin w.length → Fin w.length) : Prop :=
  ∀ p, pair (pair p) = p ∧ w[pair p] = !w[p]

instance (w : List Bool) (pair : Fin w.length → Fin w.length) :
    Decidable (IsDirectedPairing w pair) := by
  unfold IsDirectedPairing
  infer_instance

/-- The map `pair` of the positions of the list `w` is a pairing of the boundary points of a
wiring diagram. When `directed` is `false` this says that the other end of the other end of a
wire is the point itself and that no point is paired with itself. When `directed` is `true`
it is a directed pairing for the list `w`, which records for every point whether a wire
stops there. -/
def IsWirePairing : Bool → (w : List Bool) → (Fin w.length → Fin w.length) → Prop
  | true, w, pair => IsDirectedPairing w pair
  | false, _, pair => ∀ p, pair (pair p) = p ∧ pair p ≠ p

instance (directed : Bool) (w : List Bool) (pair : Fin w.length → Fin w.length) :
    Decidable (IsWirePairing directed w pair) := by
  cases directed <;> unfold IsWirePairing <;> infer_instance

/-- A **wiring diagram** with inputs `ins` and output `out`: a pairing of all the boundary
points, that is of the ends of the output and of the ends of all the inputs, together with a
number of closed circles. The inputs and the output are given by the lists of the directions
of their ends (`true` for an outgoing end), and the boundary points are numbered as in
`wireStops`. With `directed` equal to `false` the directions play no role and only the
numbers of the ends matter: any two different points may be joined by a wire. With `directed`
equal to `true`, which it is unless given, every wire joins a point where it starts to a
point where it stops: these are the wiring diagrams of a directed circuit algebra.

See more: bar-natan-dancso-w-knotted-ii p.12
See more: bar-natan-dancso-w-knotted-ii p.13
Convention: directed = false is Definition 2.9: a pairing of the points n ∐ n₁ ∐ ⋯ ∐ n_k (the lengths of out and of the inputs) and a number of circles; directed = true, the default, is the directed version of p.13: true marks an outgoing end, each wire joins a start to a stop; the output is numbered first. -/
structure WiringDiagram (ins : List (List Bool)) (out : List Bool) (directed : Bool := true)
    where
  /-- The other end of the wire at a boundary point. -/
  pair : Fin (wireStops ins out).length → Fin (wireStops ins out).length
  /-- The wires pair the boundary points; in a directed wiring diagram each wire stops at
  exactly one of its ends. -/
  isPairing : IsWirePairing directed (wireStops ins out) pair
  /-- The number of closed circles. -/
  circles : ℕ

namespace WiringDiagram

variable {ins : List (List Bool)} {out : List Bool}

/-- The boundary points at which the wires start, in increasing order; there is one for
each wire. -/
def starts (_D : WiringDiagram ins out) : List (Fin (wireStops ins out).length) :=
  (List.finRange (wireStops ins out).length).filter (fun p => !(wireStops ins out)[p])

/-- The map of the positions `0, …, n - 1` given by the list `l` of partners: the position
`p` is sent to the entry number `p` of `l`, and to itself when `l` has no such entry or the
entry is not a position. -/
def listPair (n : ℕ) (l : List ℕ) (p : Fin n) : Fin n :=
  if h : l.getD p n < n then ⟨l.getD p n, h⟩ else p

/-- The wiring diagram given by the list `l` of the partners of the boundary points (the
entry number `p` is the other end of the wire at the point `p`) and the number `c` of closed
circles. The hypothesis says that the list is a pairing of the boundary points that respects
the directions. -/
def ofList (l : List ℕ) (c : ℕ)
    (h : IsDirectedPairing (wireStops ins out) (listPair (wireStops ins out).length l)) :
    WiringDiagram ins out where
  pair := listPair (wireStops ins out).length l
  isPairing := h
  circles := c

end WiringDiagram

end WFoamB
