/-
The half Dehn twist of the twice punctured disc as a sequence of mutations.
-/
import Canon.Cluster.CoordinateSequence
import Canon.QuantumGroup.ClusterRealisation.HalfTwist

/-!
# The mutations and the relabelling of the half Dehn twist

The half Dehn twist that carries the left puncture of the twice punctured disc clockwise about
the right one takes the initial triangulation to one that is reached by four flips.  The flips
give a sequence of mutations of the `Z_n`-quiver, and the twist a relabelling of its vertices.

## Main definitions

* `QuantumGroup.ClusterRealisation.halfTwistMutations`: the mutations of the four flips.
* `QuantumGroup.ClusterRealisation.IsHalfTwistPermutation`: the relabelling by the half twist.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

/-- The vertices of the four triangles of the initial triangulation of the twice punctured disc,
with corners in clockwise order: `l x₂ x₁`, `l x₁ x₂`, `r x₂ x₁`, `r x₁ x₂`. -/
def initialTriangle (n : ℕ) : Fin 4 → TriangleVertex (n + 1) → TwiceVertex n :=
  ![fun p => amalgMap n (.inl (discLabel n false p)),
    fun p => amalgMap n (.inl (discLabel n true p)),
    fun p => amalgMap n (.inr (discLabel n false p)),
    fun p => amalgMap n (.inr (discLabel n true p))]

/-- The two middle triangles in the positions for the first flip: `x₁ x₂ l` and `x₂ x₁ r`. -/
def firstPair (n : ℕ) : (TriangleVertex (n + 1) → TwiceVertex n) ×
    (TriangleVertex (n + 1) → TwiceVertex n) :=
  (fun p => initialTriangle n 1 p.fromBCA, fun p => initialTriangle n 2 p.fromBCA)

/-- The two triangles `x₁ l x₂` and `l x₁ r` of the second flip. -/
def secondPair (n : ℕ) : (TriangleVertex (n + 1) → TwiceVertex n) ×
    (TriangleVertex (n + 1) → TwiceVertex n) :=
  (fun p => initialTriangle n 0 p.fromCAB, Flip.upper (firstPair n).1 (firstPair n).2)

/-- The two triangles `x₂ r x₁` and `r x₂ l` of the third flip. -/
def thirdPair (n : ℕ) : (TriangleVertex (n + 1) → TwiceVertex n) ×
    (TriangleVertex (n + 1) → TwiceVertex n) :=
  (fun p => initialTriangle n 3 p.fromCAB, Flip.lower (firstPair n).1 (firstPair n).2)

/-- The two triangles `r l x₂` and `l r x₁` of the fourth flip. -/
def fourthPair (n : ℕ) : (TriangleVertex (n + 1) → TwiceVertex n) ×
    (TriangleVertex (n + 1) → TwiceVertex n) :=
  (Flip.lower (secondPair n).1 (secondPair n).2, Flip.lower (thirdPair n).1 (thirdPair n).2)

/-- The sequence of mutations of the half Dehn twist of the twice punctured disc, as four flips:
first of the arc `x₁ x₂`, then of `l x₁` and of `r x₂`, last of the arc `l r`.

See more: schrader-shapiro-cluster-realization-u p.19; schrader-shapiro-cluster-realization-u p.21
Convention: the two simultaneous flips of the source's figure are done left one first; each flip as `Cluster.Flip.mutations`. -/
def halfTwistMutations (n : ℕ) : List (TwiceVertex n) :=
  Flip.mutations (firstPair n).1 (firstPair n).2 ++
    Flip.mutations (secondPair n).1 (secondPair n).2 ++
    Flip.mutations (thirdPair n).1 (thirdPair n).2 ++
    Flip.mutations (fourthPair n).1 (fourthPair n).2

/-- The triangles after the four flips, in the order and with the corners of the images of the
initial triangles under the half twist, which exchanges `l` and `r`: `r x₂ x₁`, `r x₁ x₂`,
`l x₂ x₁`, `l x₁ x₂`.  The first contains the left boundary arc, the last the right one. -/
def twistedTriangle (n : ℕ) : Fin 4 → TriangleVertex (n + 1) → TwiceVertex n :=
  ![fun p => Flip.upper (secondPair n).1 (secondPair n).2 p.fromCAB,
    fun p => Flip.upper (fourthPair n).1 (fourthPair n).2 p.fromBCA,
    fun p => Flip.lower (fourthPair n).1 (fourthPair n).2 p.fromBCA,
    fun p => Flip.upper (thirdPair n).1 (thirdPair n).2 p.fromCAB]

/-- `σ` is the permutation of the vertices of the `Z_n`-quiver given by the half Dehn twist: it
sends the vertex at each point of each triangle of the initial triangulation to the vertex at the
same point of the image triangle after the four flips.

See more: schrader-shapiro-cluster-realization-u p.19; schrader-shapiro-cluster-realization-u p.20
Convention: the twist carries triangles to triangles and so points to points; this is p.19's frozen-fixing isomorphism of `Z_n` with the quiver after the flips, read off the triangulations as there, not by p.20's cycle rule; at most one qualifies, as triangles cover all vertices. -/
def IsHalfTwistPermutation (n : ℕ) (σ : Equiv.Perm (TwiceVertex n)) : Prop :=
  ∀ t p, σ (initialTriangle n t p) = twistedTriangle n t p

end QuantumGroup.ClusterRealisation
