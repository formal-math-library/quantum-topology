/-
The bistellar moves on gluings of tetrahedra.
-/
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The bistellar moves on gluings of tetrahedra

A triangulation of a 3-manifold is changed by four moves.  The 2–3 move replaces two tetrahedra with
a common face by three tetrahedra with a common edge, the 1–4 move replaces a tetrahedron by the
cones over its faces from a new vertex; the 3–2 and 4–1 moves are their inverses.  The 2–3 move is
`TetrahedralGluing.IsTwoThreeMove`.

## Main definitions

* `Published2.GluingMoves.IsOneFourMove`: the 1–4 move.
* `Published2.GluingMoves.IsBistellarMove`: one of the four moves.
* `Published2.GluingMoves.IsBistellarEquivalent`: a finite sequence of moves joins two gluings.
* `Published2.GluingMoves.IsTwoThreeEquivalent`: the same with the 2–3 and 3–2 moves alone.
-/

namespace Published2.GluingMoves

universe u

/-- The face after the 1–4 move at the tetrahedron `inr ()` that a face before the move becomes: the
face `k` of this tetrahedron becomes the face `k` of the new tetrahedron `inr k`, with the same
vertices, and the faces of the other tetrahedra are kept. -/
def outerFace {τ : Type u} : (τ ⊕ Unit) × Fin 4 → (τ ⊕ Fin 4) × Fin 4
  | (.inl t, a) => (.inl t, a)
  | (.inr _, k) => (.inr k, k)

/-- The gluing `L` arises from the gluing `K` by the 1–4 move at the tetrahedron `inr ()`.  The new
tetrahedron `inr k` is the cone over the face `k` of the old one: the new vertex has the label `k`
in it and the three others keep their labels.  So the face `l` of `inr k` is glued to the face `k`
of `inr l` by the exchange of `k` and `l`, for `k ≠ l`, and all other faces are glued as before. -/
def IsStarring {τ : Type u} (K : TetrahedralGluing (τ ⊕ Unit))
    (L : TetrahedralGluing (τ ⊕ Fin 4)) : Prop :=
  (∀ k l : Fin 4, k ≠ l →
    L.partner (.inr k, l) = (.inr l, k) ∧ L.vertexMap (.inr k, l) = Equiv.swap k l) ∧
  ∀ f, L.partner (outerFace f) = outerFace (K.partner f) ∧ L.vertexMap (outerFace f) = K.vertexMap f

variable {σ σ' : Type u} (K : TetrahedralGluing σ) (L : TetrahedralGluing σ')

/-- The gluing `L` arises from the gluing `K` by a **1–4 move**, up to combinatorial isomorphism of
both: a vertex is put inside a tetrahedron, which is replaced by the four cones over its faces from
this vertex, and all other gluings are kept.

See more: rst-traversing-three-manifold p.7
See more: rst-traversing-three-manifold p.13
Convention: the four faces of the tetrahedron may be glued to each other; any family of tetrahedra, finite in the source. -/
def IsOneFourMove : Prop :=
  ∃ (τ : Type u) (K₀ : TetrahedralGluing (τ ⊕ Unit)) (L₀ : TetrahedralGluing (τ ⊕ Fin 4)),
    IsStarring K₀ L₀ ∧ K.IsIso K₀ ∧ L.IsIso L₀

/-- The gluings `K` and `L` differ by one **bistellar move**: one of them arises from the other by a
1–4 move or by a 2–3 move, so that the move from `K` to `L` is a 1–4, 4–1, 2–3 or 3–2 move.

See more: rst-traversing-three-manifold p.7
Convention: gluings are taken up to combinatorial isomorphism. -/
def IsBistellarMove : Prop :=
  IsOneFourMove K L ∨ IsOneFourMove L K ∨ K.IsTwoThreeMove L ∨ L.IsTwoThreeMove K

/-- The gluings `K` and `L` are **connected under 1–4, 2–3, 3–2 and 4–1 moves**: a finite sequence
of these moves and of combinatorial isomorphisms leads from `K` to `L`.

See more: rst-traversing-three-manifold p.8
Convention: combinatorial isomorphisms are allowed besides the moves, where the source moves triangulations of one fixed space up to isotopy. -/
def IsBistellarEquivalent : Prop :=
  Relation.ReflTransGen (fun P Q : Σ σ : Type u, TetrahedralGluing σ =>
    P.2.IsIso Q.2 ∨ IsBistellarMove P.2 Q.2) ⟨σ, K⟩ ⟨σ', L⟩

/-- The gluings `K` and `L` are **connected under 2–3 and 3–2 moves**: a finite sequence of these
moves and of combinatorial isomorphisms leads from `K` to `L`.

See more: rst-traversing-three-manifold p.8
Convention: combinatorial isomorphisms are allowed besides the moves, where the source moves triangulations of one fixed space up to isotopy. -/
def IsTwoThreeEquivalent : Prop :=
  Relation.ReflTransGen (fun P Q : Σ σ : Type u, TetrahedralGluing σ =>
    P.2.IsIso Q.2 ∨ P.2.IsTwoThreeMove Q.2 ∨ Q.2.IsTwoThreeMove P.2) ⟨σ, K⟩ ⟨σ', L⟩

end Published2.GluingMoves
