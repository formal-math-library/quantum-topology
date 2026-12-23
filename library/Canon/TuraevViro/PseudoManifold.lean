/-
The Turaev–Viro invariant of a pseudo 3-manifold.
-/
import Canon.TuraevViro.StateSum
import Canon.Topology.PiecewiseLinear.Pachner
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# The Turaev–Viro invariant of a pseudo 3-manifold

A pseudo 3-manifold is a space in which every point has a neighbourhood that is a cone on a closed
surface; the point is singular when no such surface is a 2-sphere.  A triangulation of a pseudo
3-manifold `M` is a gluing of finitely many tetrahedra along pairs of sides whose space is `M`,
with the singular points of `M` among its vertices; the vertices that are not singular are its
inner vertices.  For a level `r ≥ 3` and a root of unity `q` whose square is a primitive `r`-th
root of unity, the Turaev–Viro state sum of a triangulation of `M` is the same for all
triangulations of `M`, and this number is the Turaev–Viro invariant `TV_r(M; q)`.

Both the state sum and the invariant are given here as relations with their value.  For the state
sum this avoids the choice of a square root of `q`, on which the value does not depend.  For the
invariant it avoids the choice of a triangulation: a number is the invariant when the space is a
pseudo 3-manifold that has a triangulation and the state sum of every triangulation is that
number.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsStateSum T r q v`: the number `v` is the Turaev–Viro state sum
  `TV_q(M, T)` of the triangulation `T` of `M`, in which each inner vertex counts with the factor
  `η⁻¹`.
* `TuraevViro.IsInvariant M r q v`: the number `v` is the Turaev–Viro invariant `TV_r(M; q)` of
  the pseudo 3-manifold `M`.

The helpers `TuraevViro.GluedTetrahedra.vertexPoints`, `TuraevViro.GluedTetrahedra.innerVertices`
and `TuraevViro.GluedTetrahedra.IsPseudoTriangulation` give the vertices of a gluing of tetrahedra
as points of its space, those of them that are inner, and say when the gluing is a triangulation
of a pseudo 3-manifold.
-/

namespace TuraevViro

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M]

/-- The vertices of a triangulation `T` of the space `M`, as points of `M`: the images in `M` of
the corners of the tetrahedra of `T` that are not cut off, a corner being the point of a
tetrahedron all of whose barycentric coordinates but one vanish. -/
def vertexPoints (T : GluedTetrahedra M) : Set M :=
  {p | ∃ (t : T.Tet) (a : Fin 4)
    (h : (Pi.single a 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron (T.ideal t)),
      T.homeo (Quot.mk _ ⟨t, ⟨Pi.single a 1, h⟩⟩) = p}

/-- The inner vertices of a triangulation `T` of the space `M`: the vertices of `T` that are not
singular points of `M`, that is, that have a neighbourhood in `M` which is a cone on a 2-sphere
with the vertex at its apex. -/
def innerVertices (T : GluedTetrahedra M) : Set M :=
  {p | p ∈ T.vertexPoints ∧ ¬ IsConeSingularPoint p}

/-- The gluing of tetrahedra `T` with space `M` is a triangulation of `M` in the sense used for
pseudo 3-manifolds: no vertex of `T` is ideal, so that no corner is cut off and `M` is the space
obtained from whole tetrahedra by gluing their sides in pairs; and every singular point of `M` is
a vertex of `T`. -/
def IsPseudoTriangulation (T : GluedTetrahedra M) : Prop :=
  (∀ t a, ¬ T.ideal t a) ∧ ∀ p : M, IsConeSingularPoint p → p ∈ T.vertexPoints

/-- The number `v` is the Turaev–Viro state sum `TV_q(M, T)` of the triangulation `T` of `M` at
the level `r` and at `q`: with `V` the set of inner vertices of `T` and `η` the sum of the
squares of the quantum dimensions of the colours of the level `r`,

`v = η^(-|V|) ∑_c ∏_e |e|_c ∏_Δ |Δ|_c / ∏_f |f|_c`,

the sum over the admissible colourings `c` of the edges of `T` by `0, …, r - 2`.  Here
`|e|_c = (-1)^(c e) [c e + 1]`, `|f|_c` is the trihedral coefficient of the colours of the three
edges of the face `f` and `|Δ|_c` the tetrahedral coefficient of the colours of the six edges of
the tetrahedron `Δ`, the quantum integers being `[n] = (q^n - q^(-n)) / (q - q⁻¹)`.  The
coefficients are functions of a square root `A` of `q` through `A² = q` only, and the equation is
asked for every square root.

See more: chen-yang-volume-conjectures-rt-tv p.6
Convention: the source sums `∏_e |e|_c ∏_Δ |Δ|_c` with `|Δ|_c` the unitary quantum `6j`-symbol over colourings by half-integers `0, 1/2, …, (r - 2)/2`; here the same number is written in the form of Kauffman and Lins, with the colour `2i` for `i` and the tetrahedral coefficients divided by the trihedral coefficients of the faces; the relation is stated for every gluing of tetrahedra, every `r` and every unit `q`, with `1 / 0 = 0`, and ideal vertices are not counted. -/
def IsStateSum (T : GluedTetrahedra M) (r : ℕ) (q : ℂˣ) (v : ℂ) : Prop :=
  ∀ A : ℂˣ, A ^ 2 = q →
    (QuantumGroup.spinGlobalDimension q r)⁻¹ ^ T.innerVertices.ncard *
      ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c = v

end GluedTetrahedra

/-- The number `v` is the Turaev–Viro invariant `TV_r(M; q)` of the pseudo 3-manifold `M` at the
level `r ≥ 3` and at the root of unity `q`, whose square `q²` is a primitive `r`-th root of unity:
`M` has a triangulation, and the Turaev–Viro state sum `TV_q(M, T)` of every triangulation `T` of
`M` is `v`.

A triangulation of `M` is a gluing of finitely many tetrahedra along pairs of their sides, without
ideal vertices, with a homeomorphism from the glued space onto `M` under which every singular
point of `M` is a vertex.  For odd `r` the number `q = exp(2πi/r)` is such a root of unity, and
`TV_r(M)` stands for `TV_r(M; q)` at this `q`.

See more: chen-yang-volume-conjectures-rt-tv p.6
See more: chen-yang-volume-conjectures-rt-tv p.7
Convention: the invariant is given as the relation that holds between `M`, `r`, `q` and its value, so that no triangulation is chosen; it holds for at most one value, and that a pseudo 3-manifold with a triangulation has a value is the invariance theorem of Turaev and Viro. -/
def IsInvariant (M : Type*) [TopologicalSpace M] (r : ℕ) (q : ℂˣ) (v : ℂ) : Prop :=
  IsPseudoThreeManifold M ∧ 3 ≤ r ∧ IsPrimitiveRoot (q ^ 2) r ∧
    (∃ T : GluedTetrahedra M, T.IsPseudoTriangulation) ∧
      ∀ T : GluedTetrahedra M, T.IsPseudoTriangulation → T.IsStateSum r q v

end TuraevViro
