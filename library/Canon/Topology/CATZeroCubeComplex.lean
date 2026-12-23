/-
CAT(0) cube complexes and cubical group actions.
-/
import Canon.Topology.SpecialCubeComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Constructions

/-!
# CAT(0) cube complexes and cubical actions

By Gromov's link condition and the theorem of Cartan and Hadamard, a finite-dimensional cube
complex with its piecewise Euclidean metric is CAT(0) exactly when it is simply connected and
the link of each vertex is a flag simplicial complex. This is the combinatorial form used here.

A group acts on a cube complex when it acts on the space by maps that carry every cube onto a
cube by an isometry of unit cubes. Such an action is proper when it is
`ProperlyDiscontinuousSMul`, free when it is `IsCancelSMul`, and cocompact when the orbit space
`MulAction.orbitRel.Quotient G X` is compact.

## Main definitions

* `CubeComplex.IsCombinatorialMap K L f`: `f` carries each cube of `K` isometrically onto a cube
  of `L`.
* `CubeComplex.IsCATZero K`: the complex is CAT(0).
* `CubeComplex.IsCubicalAction K G`: every element of `G` acts by a combinatorial map.
* `CubeComplex.IsQuotientComplex K G L`: the projection to the orbit space is a combinatorial map
  from `K` to `L`.
-/

universe u v

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X]

/-- A map between spaces with cube complex structures is **combinatorial** when it carries every
cube onto a cube of the same dimension by an isometry of the unit cube: after the characteristic
map of a cube of `K` it is the characteristic map of a cube of `L` after an isometry.

See more: afw-3-manifold-groups p.52
See more: standard textbooks
Convention: the map may identify different cubes, as a covering projection does, but it never lowers the dimension of a cube; continuity is not asked, as it follows from the weak topology of the source complex. -/
def IsCombinatorialMap {Y : Type v} [TopologicalSpace Y] (K : CubeComplex X) (L : CubeComplex Y)
    (f : X → Y) : Prop :=
  ∀ (n : ℕ) (e : K.cell n), ∃ (e' : L.cell n) (σ : CubeIsometry n),
    ∀ x, f (K.map e x) = L.map e' (σ.apply x)

variable (K : CubeComplex X)

/-- The cube complex is **CAT(0)**: it is simply connected and nonpositively curved, so the link
of every vertex is a flag simplicial complex.

See more: brady-mccammond-braids-posets-orthoschemes p.7
See more: brady-mccammond-braids-posets-orthoschemes p.8
See more: afw-3-manifold-groups p.52
Convention: CAT(0) is taken in the combinatorial form that Gromov's link condition and the theorem of Cartan and Hadamard make equivalent to the metric one for finite-dimensional complexes; no metric is carried, and simply connected includes nonempty and path-connected. -/
def IsCATZero : Prop :=
  SimplyConnectedSpace X ∧ K.IsNonpositivelyCurved

/-- An action of a group `G` on the space of `K` is **cubical**, an action on the cube complex,
when each element of `G` acts by a combinatorial map of `K` to itself, that is, by an
automorphism of the complex.

See more: standard textbooks
Convention: an element may preserve a cube and permute or reflect its coordinates, and a nontrivial element may act as the identity; properness, freeness and cocompactness are separate conditions. -/
def IsCubicalAction (G : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, K.IsCombinatorialMap K (g • ·)

/-- `L` is the **quotient cube complex** of `K` by the action of `G`: a cube complex structure on
the orbit space for which the projection is combinatorial, so its cubes are the images of the
cubes of `K`. For a free cubical action there is exactly one up to reindexing and isometries of
the cubes.

See more: standard textbooks
Convention: the quotient is given as a predicate; when a stabiliser folds a cube no structure on the orbit space qualifies, as the cubes are not subdivided. -/
def IsQuotientComplex (G : Type*) [Group G] [MulAction G X]
    (L : CubeComplex (MulAction.orbitRel.Quotient G X)) : Prop :=
  K.IsCombinatorialMap L (Quotient.mk _)

end CubeComplex
