/-
Hamiltonian triangulations of links in 3-manifolds and their colourings by an abelian group.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Manifold.Orientation
import Canon.Topology.OrientationPreserving
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# H-triangulations

A quasi-regular triangulation of a 3-manifold is a triangulation by glued tetrahedra in which
every tetrahedron is embedded. An H-triangulation of the manifold with a link is such a
triangulation in which the link is a union of edges passing twice at every vertex. A colouring by
an abelian group `G` is a 1-cocycle on the oriented edges; it represents a first cohomology class.

## Main definitions

* `TuraevViro.GluedTetrahedra.IsQuasiRegular`: every tetrahedron is embedded.
* `TuraevViro.HTriangulation M L`: an H-triangulation of `(M, L)`.
* `TuraevViro.HTriangulation.Colouring`: the `G`-valued 1-cocycles on the oriented edges.
* `TuraevViro.HTriangulation.Colouring.Represents`: the class of a colouring.
* `TuraevViro.GluedTetrahedra.IsPositiveNumbering`: the numberings of the vertices of the
  tetrahedra that agree with an orientation of the manifold.
-/

open scoped Manifold

namespace TuraevViro

variable {M : Type*} [TopologicalSpace M]

/-- The map of the tetrahedron `t` into the space. -/
def GluedTetrahedra.tetrahedronMap (T : GluedTetrahedra M) (t : T.Tet)
    (x : truncatedTetrahedron (T.ideal t)) : M :=
  T.homeo (Quot.mk _ ⟨t, x⟩)

/-- The set of points of the edge `e`. -/
def GluedTetrahedra.edgeSet (T : GluedTetrahedra M) (e : T.Edge) : Set M :=
  {p | ∃ (t : T.Tet) (s : TetEdge) (x : truncatedTetrahedron (T.ideal t)),
    T.edge t s = e ∧ (∀ a ∉ s.1, (x : Fin 4 → ℝ) a = 0) ∧ T.tetrahedronMap t x = p}

/-- A triangulation of `M` by glued tetrahedra is *quasi-regular* when no vertex is cut off and
every tetrahedron is embedded in `M`. Tetrahedra may then meet along several vertices, edges and
faces, but every edge has two distinct ends. Two tetrahedra then meet in a union of common faces, by
`SpineCalculus.isQuasiRegular_iff_commonFaces`.

See more: gpt-modified-6j-symbols p.25
Convention: the decomposition is given by the gluing of the tetrahedra along their faces, so two tetrahedra always meet in a union of common vertices, edges and faces. -/
def GluedTetrahedra.IsQuasiRegular (T : GluedTetrahedra M) : Prop :=
  (∀ t a, ¬T.ideal t a) ∧ ∀ t, Function.Injective (T.tetrahedronMap t)

variable (M) in
/-- An *H-triangulation* of `(M, L)`: a quasi-regular triangulation of `M` with a set of its
edges such that every vertex lies on exactly two of them and their union is `L`. In a closed
oriented 3-manifold such a set `L` is a tame link, by `SpineCalculus.HTriangulation.isTameLink`.

See more: gpt-modified-6j-symbols p.25
Convention: a link is given by its set of points, which such a set of edges makes a closed one-dimensional submanifold. -/
structure HTriangulation (L : Set M) where
  /-- The triangulation. -/
  tri : GluedTetrahedra M
  /-- It is quasi-regular. -/
  quasiRegular : tri.IsQuasiRegular
  /-- The edges of the link. -/
  linkEdges : Set tri.Edge
  /-- Every vertex lies on exactly two edges of the link. -/
  two_edges : ∀ (t : tri.Tet) (a : Fin 4) (x : truncatedTetrahedron (tri.ideal t)),
    (x : Fin 4 → ℝ) = Pi.single a 1 →
      {e ∈ linkEdges | tri.tetrahedronMap t x ∈ tri.edgeSet e}.ncard = 2
  /-- The link is the union of its edges. -/
  union_edges : ⋃ e ∈ linkEdges, tri.edgeSet e = L

/-- A *`G`-colouring* of an H-triangulation: a `G`-valued 1-cocycle on the oriented edges. The
edge from the vertex `a` to the vertex `b` of a tetrahedron has the value `value t a b`; glued
edges have one value and the values around each face add up to zero.

See more: gpt-modified-6j-symbols p.26
Convention: the cocycle law is asked for any three vertices of a tetrahedron, equal ones too, which gives the value `0` for `a = b` and opposite values on opposite orientations. -/
structure HTriangulation.Colouring {L : Set M} (H : HTriangulation M L) (G : Type*)
    [AddCommGroup G] where
  /-- The value on an oriented edge of a tetrahedron. -/
  value : H.tri.Tet → Fin 4 → Fin 4 → G
  /-- Glued edges have the same value. -/
  value_perm : ∀ f a b, a ≠ (H.tri.side (f, false)).2 → b ≠ (H.tri.side (f, false)).2 →
    value (H.tri.side (f, true)).1 (H.tri.perm f a) (H.tri.perm f b) =
      value (H.tri.side (f, false)).1 a b
  /-- The cocycle condition. -/
  value_add : ∀ t a b c, value t a c = value t a b + value t b c

/-- A colouring *represents* the class `φ ∈ H¹(M; G)`: there is an additive, homotopy invariant
function on the paths of `M` which has the values of `φ` on loops and the values of the colouring on
the straight paths along the edges.  Equivalently, some singular cocycle of the class `φ` has the
values of the colouring on the oriented edges, by
`HTriangulation.Colouring.represents_ofSingular_iff`; in a connected manifold this holds for exactly
one class, `HTriangulation.Colouring.existsUnique_singularClass`.

See more: gpt-modified-6j-symbols p.26
Convention: classes are their values on loops; the class is taken in `H¹(M; G)`, as on the page, which is the same as a class on the complement of the link vanishing on meridians. -/
def HTriangulation.Colouring.Represents {L : Set M} {H : HTriangulation M L} {G : Type*}
    [AddCommGroup G] (Φ : H.Colouring G) (φ : FirstCohomologyClass M G) : Prop :=
  ∃ ψ : ∀ {x y : M}, Path x y → G,
    (∀ {x y : M} (γ γ' : Path x y), γ.Homotopic γ' → ψ γ = ψ γ') ∧
    (∀ {x y z : M} (γ : Path x y) (γ' : Path y z), ψ (γ.trans γ') = ψ γ + ψ γ') ∧
    (∀ {x : M} (γ : Path x x), ψ γ = φ.toFun γ) ∧
    ∀ (t : H.tri.Tet) (a b : Fin 4) {x y : M} (γ : Path x y),
      (∀ s : unitInterval, ∃ p : truncatedTetrahedron (H.tri.ideal t),
        (p : Fin 4 → ℝ) = (1 - (s : ℝ)) • Pi.single a 1 + (s : ℝ) • Pi.single b 1 ∧
          H.tri.tetrahedronMap t p = γ s) →
        ψ γ = Φ.value t a b

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]

/-- The numberings `π t` of the vertices of the tetrahedra are *positive* for the orientation
`o`: with `v₁, …, v₄ = π t 0, …, π t 3` the edges from `v₁` to `v₂, v₃, v₄` form a positive triple.
The barycentric coordinates at `v₂, v₃, v₄` are then read as a map from a neighbourhood of the
barycentre in `ℝ³` to `M`, which in the chart has local degree one with respect to `o`. For
tetrahedra that are smooth at their first vertices this says that these edges form a positive basis
there (`HTriangulation.isPositiveNumbering_iff_edges`).

See more: gpt-modified-6j-symbols p.26
Convention: the tetrahedra need only be topologically embedded, so positivity is the local degree at the barycentre against the standard orientation of `ℝ³`. -/
def GluedTetrahedra.IsPositiveNumbering (o : Manifold.Orientation (𝓡 3) M) (T : GluedTetrahedra M)
    (π : T.Tet → Equiv.Perm (Fin 4)) : Prop :=
  ∀ t : T.Tet, ∃ (g : EuclideanSpace ℝ (Fin 3) → M)
      (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
    (∀ (y : EuclideanSpace ℝ (Fin 3)) (x : truncatedTetrahedron (T.ideal t)),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) (π t i.succ) = y i) → g y = T.tetrahedronMap t x) ∧
    o.toFun (g (WithLp.toLp 2 fun _ => 1 / 4)) =
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).map A).orientation ∧
    IsOrientationPreservingAt
      (fun y => A.symm (extChartAt (𝓡 3) (g (WithLp.toLp 2 fun _ => 1 / 4)) (g y)))
      (WithLp.toLp 2 fun _ => 1 / 4)

end TuraevViro
