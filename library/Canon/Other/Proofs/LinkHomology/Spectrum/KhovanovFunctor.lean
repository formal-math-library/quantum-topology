import Canon.Other.Proofs.LinkHomology.Khovanov.Homology
import Canon.Other.Proofs.LinkHomology.Spectrum.CubeFunctor
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Khovanov functor to the Burnside category

For an oriented link diagram the Khovanov functor has the generators at the vertices, one span
element for each non-zero entry of the differential along an edge, and on square faces the
bijections of the ladybug matching. As the differential keeps the quantum degree it splits into
one functor for each degree, so it is defined on the generators of any set of quantum degrees.
-/

namespace Canon

namespace LinkHomology

/-- The state of a vertex of the cube: the crossings at which its coordinate is `1`, which get
the `1`-smoothing. -/
def vertexState {n : ℕ} (v : CubeVertex n) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = true

/-- In the state `B`, the two surgery arcs at the crossings `i` and `i'` form a ladybug
configuration: both crossings have the `0`-smoothing, the four ends of the two arcs lie on one
circle, and they alternate around it. Alternation is expressed by surgery along the first arc
putting the ends of the second on different circles.



-/
def IsLadybug (D : UnorientedDiagram) (B : Finset (Fin D.numCrossings))
    (i i' : Fin D.numCrossings) : Prop :=
  i ≠ i' ∧ i ∉ B ∧ i' ∉ B ∧
    D.circleThrough B (i, 2) = D.circleThrough B (i, 0) ∧
    D.circleThrough B (i', 0) = D.circleThrough B (i, 0) ∧
    D.circleThrough B (i', 2) = D.circleThrough B (i, 0) ∧
    D.circleThrough (insert i B) (i', 0) ≠ D.circleThrough (insert i B) (i', 2)

/-- The slots at the crossing `i`, one at each end of its surgery arc, at which begin the segments
of one pair of a ladybug configuration: `0` and `2` for the right pair, reached by turning right at
the circle, `1` and `3` for the left one, chosen by `left`. -/
def ladybugSlots {n : ℕ} (left : Bool) (i : Fin n) : Finset (Fin n × Fin 4) :=
  if left then {(i, 1), (i, 3)} else {(i, 0), (i, 2)}

/-- `F` is the Khovanov functor of the oriented diagram `D` on the quantum degrees in `J`, its
crossings ordered as numbered, built with the ladybug matching of the right pair, or of the left
pair if `left`; for `J = Set.univ`
it is the whole functor `F_Kh(D)`, for `J = {j}` its part `F^j_Kh(D)` of degree `j`:

* the set at a vertex is identified with the generators of that state whose quantum degree is in
  `J`, all of them when `J = Set.univ`;
* along an edge there is exactly one span element over a pair `(x, y)` if `x` occurs in the
  Khovanov differential of `y`, and none otherwise;
* on a square face from `u` down to `w` whose surgery arcs at `i` and `i'` form a ladybug
  configuration, two composable pairs with the same composite pass through generators whose
  labels agree on the two circles through the slots at `i` where the segments of the chosen pair
  begin: slots `0` and `2`, where one turns right on arriving at the circle along the arc at `i`,
  or slots `1` and `3` for the left pair.

On the other faces the bijection is forced by the edges.



-/
def IsKhovanovFunctor (D : LinkDiagram) (J : Set ℤ) (F : BurnsideCubeFunctor D.numCrossings)
    (left : Bool := false) : Prop :=
  ∃ gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
      g.state = vertexState v ∧ g.quantumDegree ∈ J},
    (∀ (u v : CubeVertex D.numCrossings) (h : v < u),
      (vertexState u).card = (vertexState v).card + 1 → ∀ (x : F.obj u) (y : F.obj v),
        Nat.card {a : F.hom _ _ h // F.src a = x ∧ F.tgt a = y} =
          if khovanovDifferential ℤ D (Pi.single (gen v y).1 1) (gen u x).1 ≠ 0 then 1 else 0) ∧
    ∀ (u v v' w : CubeVertex D.numCrossings) (huv : v < u) (hvw : w < v) (huv' : v' < u)
      (hv'w : w < v') (i i' : Fin D.numCrossings),
      vertexState v = insert i (vertexState w) → vertexState v' = insert i' (vertexState w) →
      vertexState u = insert i (insert i' (vertexState w)) →
      IsLadybug D.toUnorientedDiagram (vertexState w) i i' →
      ∀ (p : {q : F.hom _ _ hvw × F.hom _ _ huv // F.src q.1 = F.tgt q.2})
        (q : {q : F.hom _ _ hv'w × F.hom _ _ huv' // F.src q.1 = F.tgt q.2}),
        F.comp huv hvw p = F.comp huv' hv'w q →
        ∀ s ∈ ladybugSlots left i,
          (gen v (F.tgt p.1.2)).1.label (D.circleThrough (gen v (F.tgt p.1.2)).1.state s) =
            (gen v' (F.tgt q.1.2)).1.label (D.circleThrough (gen v' (F.tgt q.1.2)).1.state s)

end LinkHomology

end Canon
