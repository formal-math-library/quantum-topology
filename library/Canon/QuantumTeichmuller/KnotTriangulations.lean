import Canon.Knot.Basic
import Canon.Manifold.Orientation.LocalSign
import Canon.QuantumTeichmuller.LeveledMoves
import Canon.QuantumTeichmuller.PartitionFunction
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Triangulations of knots and their partition values

An ordered triangulation triangulates a subspace of an oriented 3-manifold when its tetrahedra and
gluings are those of a triangulation by glued tetrahedra of the subspace and its signs agree with
the orientation of the manifold.  For the complement of a knot the vertices are ideal.  In an
H-triangulation the space is the whole manifold and the knot is an edge.

For a closed triangulation the integral defining the partition function may converge only as an
oscillatory one.  Its value is the limit of the integrals damped by Gaussians of the face
variables.

## Main definitions

* `OrderedTriangulation.IsTriangulationOf`: a triangulation of a subspace of an oriented
  3-manifold.
* `OrderedTriangulation.IsOneVertexHTriangulation`: one-vertex H-triangulations of knots.
* `OrderedTriangulation.Shape.IsFullyBalanced`: the angle structures.
* `OrderedTriangulation.IsGaugeInvariant`: gauge-invariant linear functions of the angles.
* `OrderedTriangulation.Shape.HasPartitionValue`: the partition value of a closed triangulation.
-/

noncomputable section

open Filter MeasureTheory TuraevViro
open scoped Manifold Topology

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable (X : OrderedTriangulation)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The ordered triangulation `X` is a **triangulation of** the subspace `S` of the oriented
3-manifold `(M, o)`, by `T` with the bijection `φ` of tetrahedra: the two sides of each face of `T`
are partners in `X`, glued by the map that keeps the order of their vertices, and a tetrahedron has
the sign `1` or `-1` as the order of its vertices agrees with `o` or not.  The latter is tested at
the barycentre: the map that sends three numbers to the point with them as barycentric coordinates
at the vertices `1`, `2`, `3` has there the local sign `sign t`.  The vertices that `T` cuts off may
be all, as in an ideal triangulation of the complement of a knot, or none, as for `S = M`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.12
See more: andersen-kashaev-tqft-quantum-teichmuller p.4
Convention: every face is glued, as on p.12; with no vertex cut off `X` fixes `S` up to homeomorphism; an ideal vertex is cut off, so an ideal triangulation of the complement of a knot is one of a compact complement; orientation is by local degree, the map being just a homeomorphism. -/
def IsTriangulationOf (o : Manifold.Orientation (𝓡 3) M) {S : Set M}
    (T : GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet) : Prop :=
  (∀ f : T.Face,
    X.partner (φ.symm (T.side (f, false)).1, (T.side (f, false)).2) =
        (φ.symm (T.side (f, true)).1, (T.side (f, true)).2) ∧
      ∀ k : Fin 3,
        T.perm f ((T.side (f, false)).2.succAbove k) = (T.side (f, true)).2.succAbove k) ∧
  ∀ t : X.Tet, ∃ g : EuclideanSpace ℝ (Fin 3) → M,
    (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (T.ideal (φ t))),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = (T.homeo (Quot.mk _ ⟨φ t, x⟩) : M)) ∧
    o.HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) (X.sign t : ℤ)

/-- `X` is a **one-vertex H-triangulation** of the pair of the oriented closed 3-manifold `(M, o)`
and the knot `K` in it, with `e` the edge of the knot: it triangulates the whole of `M` with no
vertex cut off and a single vertex, and `K` is the set of points of the edge `e`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.12
Convention: that `M` is compact is no separate hypothesis, as it follows from the finite triangulation; the orientation `o` enters through the signs of the tetrahedra. -/
def IsOneVertexHTriangulation (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1)
    (e : X.Edge) : Prop :=
  ∃ (T : GluedTetrahedra ↥(Set.univ : Set M)) (φ : X.Tet ≃ T.Tet),
    X.IsTriangulationOf o T φ ∧ (∀ t a, ¬ T.ideal t a) ∧ Nat.card T.Vertex = 1 ∧
      {p | ∃ (t : X.Tet) (s : TetEdge) (x : truncatedTetrahedron (T.ideal (φ t))),
        X.edge t s = e ∧ (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧
          (T.homeo (Quot.mk _ ⟨φ t, x⟩) : M) = p} =
        K.carrier

/-- A real linear combination of the dihedral angles is **gauge invariant**: it takes equal values
on the shapes of based gauge equivalent leveled shapes.

See more: andersen-kashaev-tqft-quantum-teichmuller p.12
See more: andersen-kashaev-tqft-quantum-teichmuller p.6
Convention: the equivalence is the based one, on whose classes p.11's invariant depends, so automorphisms of the triangulation need not fix the function; it changes the level too, and a function of the angles alone takes equal values whatever the two levels. -/
def IsGaugeInvariant (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (α β : X.Shape) (ℓ ℓ' : ℝ), α.IsBasedGaugeEquivalent β ℓ ℓ' → l β.angle = l α.angle

variable {X}

/-- A shape is **fully balanced**, an angle structure: every edge is internal and the angles
around it sum to `2π`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.5 -/
def Shape.IsFullyBalanced (α : X.Shape) : Prop :=
  ∀ d : X.Edge, X.IsInternalEdge d ∧ α.weight d = 2 * Real.pi

/-- The **partition value** of a shaped closed triangulation at a parameter of the Teichmüller TQFT,
`0 < re b` with `b + b⁻¹` real, is `z`: the delta factors are
independent, and the integrals of the product of the weights against them, damped by
`exp (-ε ∑ x²)` over the face variables, converge absolutely and tend to `z` as `ε` tends to `0`
from above.

Where the integral of the product of the weights converges absolutely, the partition value is this
integral (`OrderedTriangulation.Shape.hasPartitionValue_iff_eq_integral`).  On every admissible
closed triangulation there is exactly one partition value, the number that the source defines: the
product of the weights, a distribution of all face variables, extends continuously to functions that
do not decay, and is evaluated at `1`
(`OrderedTriangulation.Shape.existsUnique_hasPartitionValue`,
`OrderedTriangulation.Shape.hasPartitionValue_iff_exists_pushforward`).  It is the partition
function (`OrderedTriangulation.Shape.hasPartitionValue_iff`), which is the value at level `0` under
the Teichmüller TQFT (`teichmullerTQFT_functor`).

See more: andersen-kashaev-tqft-quantum-teichmuller p.11
Convention: the distribution `Z_ℏ` of a closed triangulation, a number, is read as this limit, which is the integral where that converges absolutely and gives an oscillatory one its value as a distribution. -/
def Shape.HasPartitionValue (α : X.Shape) (b : ℂ) (z : ℂ) : Prop :=
  X.IsClosed ∧ Function.Surjective X.faceForms ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun x => α.integrand b x * gaussianDamping ε x) X.constraintMeasure) ∧
    Tendsto (fun ε : ℝ => ∫ x, α.integrand b x * gaussianDamping ε x ∂X.constraintMeasure)
      (𝓝[>] 0) (𝓝 z) ∧
    0 < b.re ∧ (b + b⁻¹).im = 0

end OrderedTriangulation

end QuantumTeichmuller

end
