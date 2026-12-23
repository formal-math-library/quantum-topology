/-
Pseudo 3-manifolds, gluings of tetrahedra, their triangulations and moves.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Topology.UnitInterval

/-!
# Pseudo 3-manifolds and gluings of tetrahedra

A pseudo 3-manifold is a space that looks near each point like a cone on a closed connected
surface; the point is singular when that surface cannot be taken to be a 2-sphere. Spaces of
this kind arise by gluing finitely many tetrahedra along their faces in pairs: the triangulation
of the complement of the figure-eight knot by two tetrahedra, for instance, has a single vertex,
whose surface is a torus. A triangulation of a space is such a gluing together with a
homeomorphism from its quotient onto the space, the singular points lying at vertices.

## Main definitions

* `IsConeNeighborhood`, `IsPseudoThreeManifold`, `IsConeSingularPoint`: cone neighbourhoods of a
  point, pseudo 3-manifolds and their singular points.
* `TetrahedralGluing`: a pairing of the faces of a family of tetrahedra, each pair with a
  bijection of the vertex labels; `TetrahedralGluing.Glued`, `TetrahedralGluing.space`,
  `TetrahedralGluing.vertex`: the identifications that it makes, the glued space, and the
  vertices of that space.
* `SingularTriangulation`: a triangulation of a space, a gluing of finitely many tetrahedra with
  a homeomorphism from its glued space that reaches every singular point by a vertex;
  `SingularTriangulation.IsInnerVertex`: the vertices that are not singular.
* `SimplexOrientation`: an orientation of a simplex, a class of orderings of its vertices up to
  even permutations.
* `TetrahedralGluing.IsMove23`, `TetrahedralGluing.IsMove02`, `TetrahedralGluing.IsPachnerMove`:
  the 2–3 move, the triangular 0–2 move or bubble move, and the relation of differing by one of
  them.

## Implementation notes

A tetrahedron is the standard 3-simplex, whose points are the families of four nonnegative
barycentric coordinates of sum `1`; its vertices are labelled `0, 1, 2, 3` and the face opposite
the vertex `a` is the face `a`. An affine homeomorphism between two faces is determined by a
bijection of their vertices, and is stored as a permutation of the four labels that carries the
vertex opposite the one face to the vertex opposite the other.
-/

open Metric Topology
universe u v

/-- The cone over a space `X`: the product of `X` with the unit interval, with all points at
parameter `0` identified to one point, the vertex of the cone, and with the quotient topology. -/
abbrev ClosedCone (X : Type u) : Type u :=
  Quot fun a b : X × unitInterval => a.2 = 0 ∧ b.2 = 0

variable {M : Type u} [TopologicalSpace M]

/-- The set `U` is a cone neighbourhood of the point `p` over the space `X`: it is a
neighbourhood of `p`, open or not, and some homeomorphism from `U` onto the cone over `X` sends
`p` to the vertex of the cone. -/
def IsConeNeighborhood (p : M) (U : Set M) (X : Type v) [TopologicalSpace X] : Prop :=
  ∃ hU : U ∈ 𝓝 p, ∃ e : U ≃ₜ ClosedCone X, ∃ x : X, e ⟨p, mem_of_mem_nhds hU⟩ = Quot.mk _ (x, 0)

/-- The space `M` is a pseudo 3-manifold: each of its points has a cone neighbourhood
(`IsConeNeighborhood`) over a closed connected surface, that is, over a compact connected
Hausdorff space with charts in the plane. The surface may depend on the point. -/
def IsPseudoThreeManifold (M : Type u) [TopologicalSpace M] : Prop :=
  ∀ p : M, ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S),
    CompactSpace S ∧ T2Space S ∧ ConnectedSpace S ∧ ∃ U : Set M, IsConeNeighborhood p U S

/-- The point `p` is a singular point of the space: no neighbourhood of `p` is a cone over the
2-sphere, the unit sphere of `ℝ³`, with `p` at the vertex (`IsConeNeighborhood`). The predicate
makes sense in every space; in a pseudo 3-manifold it picks out the points whose surface cannot
be taken to be a sphere. -/
def IsConeSingularPoint (p : M) : Prop :=
  ¬∃ U : Set M, IsConeNeighborhood p U (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A gluing of tetrahedra indexed by `τ`: the tetrahedra of a triangulation and the
identifications of their faces, the first two of its three data. Each `t : τ` stands for a copy
of the standard tetrahedron with vertices `0, 1, 2, 3`, and the pair `(t, a)` for its face
opposite the vertex `a`. Every face is glued to exactly one other face, its `partner`, by the
affine homeomorphism that the bijection `vertexMap` of the vertex labels induces; the partner is
glued back by the inverse. The quotient is `TetrahedralGluing.space`. A triangulation of a space
(`SingularTriangulation`) consists of such a gluing of finitely many tetrahedra, a homeomorphism
from its quotient onto the space, and the condition on the singular points. -/
structure TetrahedralGluing (τ : Type u) where
  /-- The face to which a face is glued. -/
  partner : τ × Fin 4 → τ × Fin 4
  /-- The bijection of the vertex labels by which a face is glued to its partner. -/
  vertexMap : τ × Fin 4 → Equiv.Perm (Fin 4)
  /-- The partner of the partner of a face is that face. -/
  partner_partner : ∀ f, partner (partner f) = f
  /-- No face is glued to itself. -/
  partner_ne : ∀ f, partner f ≠ f
  /-- The vertex map of a face carries the vertex opposite the face to the vertex opposite its
  partner, and so the three vertices of the face to those of the partner. -/
  vertexMap_self : ∀ f, vertexMap f f.2 = (partner f).2
  /-- The partner of a face is glued back by the inverse bijection. -/
  vertexMap_partner : ∀ f, vertexMap (partner f) = (vertexMap f)⁻¹

namespace TetrahedralGluing

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The identifications made by a gluing, on the disjoint union of the tetrahedra, a point of
which is a tetrahedron with a point of the standard 3-simplex in barycentric coordinates. The
point `x` is glued to `y` when `x` lies on a face `a` of its tetrahedron, `y` lies in the
tetrahedron of the partner face, and the affine map of the face pairing carries `x` to `y`: the
coordinate of `y` at the image of a vertex under the vertex map is the coordinate of `x` at that
vertex. -/
def Glued (x y : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ a : Fin 4, (x.2 : Fin 4 → ℝ) a = 0 ∧ (g.partner (x.1, a)).1 = y.1 ∧
    ∀ c, (y.2 : Fin 4 → ℝ) (g.vertexMap (x.1, a) c) = (x.2 : Fin 4 → ℝ) c

/-- The space of a gluing: the quotient of the disjoint union of the tetrahedra by the
equivalence relation that the identifications `TetrahedralGluing.Glued` generate. -/
abbrev space : Type u := Quot g.Glued

/-- The vertex of the triangulation that the vertex `a` of the tetrahedron `t` gives: its image
in the space of the gluing. -/
def vertex (t : τ) (a : Fin 4) : g.space :=
  Quot.mk _ ⟨t, Pi.single a 1, single_mem_stdSimplex ℝ a⟩

/-- The gluing is ordered: every vertex map is increasing on the three vertices of its face,
for the order `0 < 1 < 2 < 3` of the labels. -/
def IsOrdered : Prop :=
  ∀ f b c, b ≠ f.2 → c ≠ f.2 → b < c → g.vertexMap f b < g.vertexMap f c

/-- Two gluings are isomorphic: a bijection between their tetrahedra together with a
relabelling of the four vertices of each tetrahedron carries the face pairing and the vertex
maps of the first to those of the second.

See more: rst-traversing-three-manifold p.6 -/
def IsIso {τ' : Type v} (L : TetrahedralGluing τ') : Prop :=
  ∃ (e : τ ≃ τ') (π : τ → Equiv.Perm (Fin 4)), ∀ f : τ × Fin 4,
    L.partner (e f.1, π f.1 f.2) = (e (g.partner f).1, π (g.partner f).1 (g.partner f).2) ∧
      L.vertexMap (e f.1, π f.1 f.2) = π (g.partner f).1 * g.vertexMap f * (π f.1)⁻¹

end TetrahedralGluing

/-- A triangulation of the space `M`: a gluing of `n` tetrahedra, a homeomorphism from the
space of the gluing onto `M`, and the condition that every singular point of `M` is the image
of a vertex. -/
structure SingularTriangulation (M : Type u) [TopologicalSpace M] where
  /-- The number of tetrahedra. -/
  n : ℕ
  /-- The tetrahedra and the identifications of their faces. -/
  gluing : TetrahedralGluing (Fin n)
  /-- The homeomorphism from the space of the gluing onto the space. -/
  homeo : gluing.space ≃ₜ M
  /-- Every singular point of the space is the image of a vertex. -/
  isVertex_of_singular : ∀ p : M, IsConeSingularPoint p → ∃ t a, homeo (gluing.vertex t a) = p

/-- The point `p` is an inner vertex of the triangulation `T`: it is the image of a vertex of
`T` and is not a singular point of the space. -/
def SingularTriangulation.IsInnerVertex (T : SingularTriangulation M) (p : M) : Prop :=
  (∃ t a, T.homeo (T.gluing.vertex t a) = p) ∧ ¬IsConeSingularPoint p

/-- The relation on the orderings of a set `V` of `n + 1` vertices, given as bijections from
`Fin (n + 1)`: two orderings are related when the permutation that carries one to the other is
even. -/
def SimplexOrientation.setoid (V : Type u) (n : ℕ) : Setoid (Fin (n + 1) ≃ V) where
  r e e' := Equiv.Perm.sign (e.trans e'.symm) = 1
  iseqv := ⟨fun e => by simp only [Equiv.self_trans_symm, Equiv.Perm.sign_refl], fun {e e'} h => by
      have : e'.trans e.symm = (e.trans e'.symm).symm := by
        ext; simp only [Equiv.trans_apply, Equiv.symm_trans, Equiv.symm_symm]
      rw [this, Equiv.Perm.sign_symm, h],
    fun {e e' e''} h h' => by
      have : e.trans e''.symm = (e.trans e'.symm).trans (e'.trans e''.symm) := by
        ext; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
      rw [this, Equiv.Perm.sign_trans, h, h', mul_one]⟩

/-- An orientation of an `n`-simplex with vertex set `V`: a class of total orderings of its
`n + 1` vertices, two orderings being in one class when they differ by an even permutation. -/
def SimplexOrientation (V : Type u) (n : ℕ) : Type u :=
  Quotient (SimplexOrientation.setoid V n)

namespace TetrahedralGluing

variable {τ : Type u}

/-- Bookkeeping for the 2–3 move on the tetrahedra `inr 0` and `inr 1`, which share their faces
`3`: the face after the move that a face before the move becomes, with the relabelling of its
vertices. In the new tetrahedron `inr k`, for `k = 0, 1, 2`, the label `3` is the vertex `3` of
the old `inr 0`, the label `k` is the vertex `3` of the old `inr 1`, and the two other labels are
the common vertices with these labels. A face of a tetrahedron of `τ` is kept; the face `k` of
the old `inr 0` becomes the face `k` of the new `inr k`, with the same labels; the face `k` of
the old `inr 1` becomes the face `3` of the new `inr k`, with the labels `k` and `3` exchanged.
The value at the two shared faces is not used. -/
def move23Face : (τ ⊕ Fin 2) × Fin 4 → ((τ ⊕ Fin 3) × Fin 4) × Equiv.Perm (Fin 4)
  | (.inl t, a) => ((.inl t, a), 1)
  | (.inr i, k) => if i = 0 then ((.inr ⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩, k), 1)
      else ((.inr ⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩, 3), Equiv.swap k 3)

/-- The gluing `L` arises from the gluing `K` by a 2–3 move: the tetrahedra `inr 0` and `inr 1`
of `K` are glued along their faces `3` by the identity of the labels; they are replaced by the
three tetrahedra `inr 0`, `inr 1`, `inr 2` of `L` around a new edge, the face `l` of `inr k`
being glued to the face `k` of `inr l` by the exchange of the labels `k` and `l`; and all other
face pairings of `K` are kept, read through `TetrahedralGluing.move23Face`. -/
def IsMove23 (K : TetrahedralGluing (τ ⊕ Fin 2)) (L : TetrahedralGluing (τ ⊕ Fin 3)) : Prop :=
  K.partner (.inr 0, 3) = (.inr 1, 3) ∧ K.vertexMap (.inr 0, 3) = 1 ∧
    (∀ k l : Fin 3, k ≠ l → L.partner (.inr k, l.castSucc) = (.inr l, k.castSucc) ∧
      L.vertexMap (.inr k, l.castSucc) = Equiv.swap k.castSucc l.castSucc) ∧
    ∀ f : (τ ⊕ Fin 2) × Fin 4, (f.1.isRight → f.2 ≠ 3) →
      L.partner (move23Face f).1 = (move23Face (K.partner f)).1 ∧
        L.vertexMap (move23Face f).1 =
          (move23Face (K.partner f)).2 * K.vertexMap f * (move23Face f).2⁻¹

/-- The gluing `L` arises from the gluing `K` by a triangular 0–2 move, or bubble move, at a face
`f₀` of `K`: two new tetrahedra `inr 0` and `inr 1`, glued to each other along three of their faces
by the identity of the labels, are inserted between `f₀` and its partner. The fourth face `j` of
`inr 0` is glued to `f₀` and the fourth face of `inr 1` to the partner of `f₀`, compatibly with the
old identification of the two; all other face pairings of `K` are kept. The move adds one vertex,
the vertex `j` of the new tetrahedra.

Chen and Yang call this move the Pachner move 0–2. It is not the quadrilateral 0–2 move, which is
often simply called the 0–2 move: that one opens two faces with a common edge and adds no vertex.
The library has it as `TuraevViro.GluedTetrahedra.ZeroTwoMove`. -/
def IsMove02 (K : TetrahedralGluing τ) (L : TetrahedralGluing (τ ⊕ Fin 2)) : Prop :=
  ∃ (f₀ : τ × Fin 4) (j : Fin 4),
    (∀ k, k ≠ j → L.partner (.inr 0, k) = (.inr 1, k) ∧ L.vertexMap (.inr 0, k) = 1) ∧
    L.partner (.inl f₀.1, f₀.2) = (.inr 0, j) ∧
    L.partner (.inl (K.partner f₀).1, (K.partner f₀).2) = (.inr 1, j) ∧
    L.vertexMap (.inl (K.partner f₀).1, (K.partner f₀).2) =
      L.vertexMap (.inl f₀.1, f₀.2) * (K.vertexMap f₀)⁻¹ ∧
    ∀ f, f ≠ f₀ → f ≠ K.partner f₀ →
      L.partner (.inl f.1, f.2) = (.inl (K.partner f).1, (K.partner f).2) ∧
        L.vertexMap (.inl f.1, f.2) = K.vertexMap f

/-- A bubble move of ordered gluings: a triangular 0–2 move (`TetrahedralGluing.IsMove02`) between
two ordered gluings (`TetrahedralGluing.IsOrdered`). -/
def IsBubbleMove (K : TetrahedralGluing τ) (L : TetrahedralGluing (τ ⊕ Fin 2)) : Prop :=
  K.IsOrdered ∧ L.IsOrdered ∧ IsMove02 K L

/-- The gluings `K` and `L` differ by one move: up to isomorphism of gluings
(`TetrahedralGluing.IsIso`), one of them arises from the other by a triangular 0–2 move
(`TetrahedralGluing.IsMove02`) or by a 2–3 move (`TetrahedralGluing.IsMove23`). These are the two
moves by which Chen and Yang relate the triangulations of a pseudo 3-manifold. The quadrilateral
0–2 move is not among them, nor is the 1–4 move of Pachner's theorem. -/
def IsPachnerMove {σ σ' : Type u} (K : TetrahedralGluing σ) (L : TetrahedralGluing σ') : Prop :=
  ∃ τ : Type u,
    (∃ (K₀ : TetrahedralGluing τ) (L₀ : TetrahedralGluing (τ ⊕ Fin 2)), IsMove02 K₀ L₀ ∧
      (K.IsIso K₀ ∧ L.IsIso L₀ ∨ K.IsIso L₀ ∧ L.IsIso K₀)) ∨
    ∃ (K₀ : TetrahedralGluing (τ ⊕ Fin 2)) (L₀ : TetrahedralGluing (τ ⊕ Fin 3)), IsMove23 K₀ L₀ ∧
      (K.IsIso K₀ ∧ L.IsIso L₀ ∨ K.IsIso L₀ ∧ L.IsIso K₀)

end TetrahedralGluing
