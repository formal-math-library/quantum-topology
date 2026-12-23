/-
The boundary maps of the spine dual to a triangulation, with twisted coefficients.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.LinearAlgebra.Pi

/-!
# The dual spine with twisted coefficients

An ideal triangulation of a 3-manifold has a dual spine: a 2-dimensional cell complex with a vertex
in every tetrahedron, an edge through every face and a disc across every edge of the triangulation.
A system of local coefficients on the spine has a fibre over each vertex of the spine and carries it
isomorphically along the edges of the spine, with trivial monodromy around the discs.

The edge of the spine through a face runs from the first side of the face to the second.  The disc
across an edge of the triangulation passes the centres of the tetrahedra around this edge.  At the
centre of a tetrahedron `t` it lies between the two sides of `t` that contain the edge.

## Main definitions

* `Published2.TwistedSpine.edgeChains A`: the chains on the discs, for transports `A`.
* `Published2.TwistedSpine.Coefficients T R V`: the systems of local coefficients on the spine.
* `Published2.TwistedSpine.faceBoundary A`: the boundary map from the edges of the spine, which
  correspond to the faces of `T`, to its vertices.
* `Published2.TwistedSpine.edgeBoundary A`: the boundary map from the discs of the spine, which
  correspond to the edges of `T`, to its edges.
-/

universe u v w

noncomputable section

namespace Published2.TwistedSpine

open TuraevViro

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)]

/-- The **chains on the discs** of the dual spine, for transports `A` through the faces.  Let `b`
and `d` be different vertices of a tetrahedron `t`.  The vector `Y t b d` is the coefficient, in the
fibre over `t`, of the disc between the sides of `t` opposite to `b` and to `d`, with the
orientation in which its boundary enters `t` through the first of these sides and leaves it through
the second. The opposite orientation has the opposite coefficient, and the coefficient is carried by
the transport from each tetrahedron to the next one around the disc.

See more: standard textbooks -/
def edgeChains (A : ∀ f : T.Face, V (T.side (f, false)).1 ≃ₗ[R] V (T.side (f, true)).1) :
    Submodule R (∀ t, Fin 4 → Fin 4 → V t) where
  carrier := {Y | (∀ t b, Y t b b = 0) ∧ (∀ t b d, Y t d b = -Y t b d) ∧
    ∀ f, ∀ b ≠ (T.side (f, false)).2, Y (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f b) =
      A f (Y (T.side (f, false)).1 b (T.side (f, false)).2)}
  zero_mem' := by simp
  add_mem' {Y Z} hY hZ := ⟨fun t b => by simp [hY.1, hZ.1],
    fun t b d => by simp [hY.2.1 t b d, hZ.2.1 t b d, add_comm],
    fun f b hb => by simp [hY.2.2 f b hb, hZ.2.2 f b hb]⟩
  smul_mem' r Y hY := ⟨fun t b => by simp [hY.1], fun t b d => by simp [hY.2.1 t b d],
    fun f b hb => by simp [hY.2.2 f b hb]⟩

variable (T R V) in
/-- A **system of local coefficients on the dual spine** of a triangulation `T`, with fibre `V t`
over the vertex of the spine in the tetrahedron `t`: an isomorphism of the fibres along each edge of
the spine, such that the system is trivial over each disc, that is, each vector of a fibre extends
to a parallel family of vectors around the disc.

See more: standard textbooks -/
structure Coefficients where
  /-- The transport through a face, from its first side to its second. -/
  transport : ∀ f : T.Face, V (T.side (f, false)).1 ≃ₗ[R] V (T.side (f, true)).1
  /-- Each vector of a fibre is the coefficient there of a chain on each disc. -/
  exists_edgeChain : ∀ t b d, b ≠ d → ∀ v : V t, ∃ Y ∈ edgeChains transport, Y t b d = v

variable (A : Coefficients T R V)

open scoped Classical in
/-- The **boundary map from the edges to the vertices** of the dual spine, with local coefficients.
The edge through a face `f`, with coefficient `x` in the fibre over the tetrahedron where it begins,
has as its boundary the end point with the transported coefficient minus the initial point with the
coefficient `x`.

See more: standard textbooks -/
def faceBoundary : (∀ f : T.Face, V (T.side (f, false)).1) →ₗ[R] ∀ t, V t :=
  ∑ f : T.Face, (LinearMap.single R V (T.side (f, true)).1 ∘ₗ (A.transport f).toLinearMap -
    LinearMap.single R V (T.side (f, false)).1) ∘ₗ LinearMap.proj f

/-- The **boundary map from the discs to the edges** of the dual spine, with local coefficients.
The coefficient at the edge through a face `f` is the sum of the coefficients of the three discs
with this edge on their boundary, each with the orientation that induces the one of the edge.

See more: standard textbooks -/
def edgeBoundary : edgeChains A.transport →ₗ[R] ∀ f : T.Face, V (T.side (f, false)).1 where
  toFun Y f := ∑ b, Y.1 (T.side (f, false)).1 b (T.side (f, false)).2
  map_add' Y Z := by
    ext f
    simp [Finset.sum_add_distrib]
  map_smul' r Y := by
    ext f
    simp [Finset.smul_sum]

end Published2.TwistedSpine
