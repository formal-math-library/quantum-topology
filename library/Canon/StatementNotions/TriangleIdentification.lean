/-
The identification of chains by planar isotopy in the third Reidemeister move.
-/
import Canon.Diagram.TriangleMove
import Canon.Khovanov.Homology
import Canon.Khovanov.LabelAt

/-!
# Identifying chains in the third Reidemeister move

In a third Reidemeister move a strand of a link diagram `D`, which passes over (or under) two other
strands at the crossings `a` and `b`, slides across the crossing `c` of these two, and the result
is a diagram `D'`, in which the strand passes the other two at the crossings `a'` and `b'`, in the
other order.  Consider the configuration of the move in which the 0-smoothing of `c` leaves a face
with two sides at `a` and `b`.  For two kinds of smoothings the smoothed diagrams are then isotopic
in the plane, by an isotopy that moves nothing outside the disc of the move.  If `c` gets the
1-smoothing, then the strand slides along the two arcs that replace `c`, and its crossings `a`, `b`
go to `a'`, `b'`.  If `a`, `b`, `c` get the smoothings `1`, `0`, `0` and `a'`, `b'`, `c'` the
smoothings `0`, `1`, `0`, then the disc contains three arcs without crossings, which join the same
points of its boundary in both diagrams.  The proofs that Khovanov homology is invariant under the
move identify the chains over these smoothings of `D` with the chains over the corresponding
smoothings of `D'`.

## Main definitions

* `StatementNotions.IsCarriedTo a b c a' b' c' x y z e Ψ S S'`: the isotopy carries the enhanced state
  `S` of `D` to the enhanced state `S'` of `D'`;
* `StatementNotions.triangleIdentification`: the linear map on chains that sends the basis vector of
  `S` to that of `S'`.
-/

namespace StatementNotions

open Diagram KhovanovB

universe u

variable {D D' : PD}

/-- The planar isotopy of the smoothed diagrams carries the enhanced state `S` of `D` to the
enhanced state `S'` of `D'`.  Either `c` and `c'` have the 1-smoothing, and `a'`, `b'` have the
smoothings of `a`, `b`; or `a`, `b`, `c` have the smoothings `1`, `0`, `0` and `a'`, `b'`, `c'` the
smoothings `0`, `1`, `0`.  Every other crossing `k` has the smoothing of `e k`.  For every end `u`
of an arc that is not a side of the triangle with corners `x`, `y`, `z`, the circle of `S'` through
`Ψ u` has the label of the circle of `S` through `u`, and the components without crossings, which
are numbered in the same way in both diagrams, have the same labels. -/
def IsCarriedTo (a b c : D.Crossing) (a' b' c' : D'.Crossing) (x y z : D.Dart)
    (e : D.Crossing ≃ D'.Crossing) (Ψ : D.Dart → D'.Dart) (S : EnhancedState D)
    (S' : EnhancedState D') : Prop :=
  (S.state c = true ∧ S'.state c' = true ∧ S'.state a' = S.state a ∧ S'.state b' = S.state b ∨
      S.state a = true ∧ S.state b = false ∧ S.state c = false ∧
        S'.state a' = false ∧ S'.state b' = true ∧ S'.state c' = false) ∧
    (∀ k, k ∉ ({a, b, c} : Finset D.Crossing) → S'.state (e k) = S.state k) ∧
    (∀ u, u ∉ ({x, y, z} : Finset D.Dart) → D.edge u ∉ ({x, y, z} : Finset D.Dart) →
      S'.labelAt (.inl (Ψ u)) = S.labelAt (.inl u)) ∧
    ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
      S'.labelAt (.inr l') = S.labelAt (.inr l)

instance instDecidableIsCarriedTo (a b c : D.Crossing) (a' b' c' : D'.Crossing) (x y z : D.Dart)
    (e : D.Crossing ≃ D'.Crossing) (Ψ : D.Dart → D'.Dart) (S : EnhancedState D)
    (S' : EnhancedState D') : Decidable (IsCarriedTo a b c a' b' c' x y z e Ψ S S') := by
  unfold IsCarriedTo
  infer_instance

/-- The **identification of chains by planar isotopy** in the third Reidemeister move.  Let the
diagram `D'` be obtained from `D` by a third move at the triangle with corners at the darts `x`,
`y`, `z` (`Diagram.PD.IsOmega3At`), the crossing `k` becoming the crossing `e k` and the end `u` of
an arc the end `Ψ u`; let `x` lie at `b` on the over strand and `y`, `z` at `a` and `c`, in either
order, on the under strands, and let `a'`, `b'`, `c'` be the crossings `e b`, `e a`, `e c` of `D'`.
Then `D` and `D'` with the 1-smoothing at `c` and at `c'` are isotopic, `a` and `b` going to `a'`
and `b'`, and so are `D` with the smoothings `1`, `0`, `0` at `a`, `b`, `c` and `D'` with the
smoothings `0`, `1`, `0` at `a'`, `b'`, `c'`.  The map sends the basis vector of an enhanced state
`S` of `D` over such smoothings to the basis vector of the enhanced state of `D'` to which the
isotopy carries `S`: it has the corresponding smoothings, and its circles have the labels of the
corresponding circles of `S`.  The basis vectors of all other enhanced states are sent to zero.

See more: plamenevskaya-transverse-knots-khovanov p.7
See more: hayden-sundberg-khovanov-homology-exotic p.9
Convention: the identifications over the two kinds of smoothings are taken together as one linear map, which is zero on the other enhanced states; an isotopy is given by what becomes of the crossings and of the ends of the arcs, and labels are compared at the points off the triangle. -/
def triangleIdentification (R : Type u) [CommRing R] {a b c : D.Crossing} {x y z : D.Dart}
    {e : D.Crossing ≃ D'.Crossing} {a' b' c' : D'.Crossing} {r : D.Crossing → ZMod 4}
    {Ψ : D.Dart → D'.Dart} (_hx : x.1 = b) (_hyz : y.1 = a ∧ z.1 = c ∨ y.1 = c ∧ z.1 = a)
    (_hxo : D.isOver x = true) (_hyo : D.isOver y = false) (_hzo : D.isOver z = false)
    (_ha : a' = e b) (_hb : b' = e a) (_hc : c' = e c) (_hmove : D.IsOmega3At D' x y z e r Ψ) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R) :=
  Matrix.vecMulLinear (Matrix.of fun S S' =>
    if IsCarriedTo a b c a' b' c' x y z e Ψ S S' then (1 : R) else 0)

end StatementNotions
