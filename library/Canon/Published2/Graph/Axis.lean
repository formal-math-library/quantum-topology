import Canon.Published2.Graph.Action

/-!
# The axis of a hyperbolic automorphism of a tree

## Main definition

* `Published2.Graph.IsAxis Γ g ℓ a`: the edge path `a`, infinite in both directions, is an axis of
  `g` in the graph `Γ`, and `ℓ` is the translation length.
-/

namespace Published2.Graph

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L]

/-- An **axis** of an element `g` of a group that acts on the tree `Γ`: an edge path
`…, a₋₁, a₀, a₁, …`, infinite in both directions and without backtracking, which `g` moves along
itself by a positive number `ℓ` of edges, the **translation length**.  The elements with an axis are
the hyperbolic ones, which fix no vertex and invert no edge.

See more: standard notion (Forester, Deformation and rigidity of simplicial group actions on trees,
arXiv:math/0107008, Definition 2.4; Culler and Shalen, Volumes of hyperbolic Haken manifolds, I;
Bays, Geometrische Gruppentheorie I)
Convention: the axis is a parametrised path, with the direction in which `g` moves it. -/
structure IsAxis (Γ : LinkGraph V L) (g : G) (ℓ : ℕ) (a : ℤ → L) : Prop
    extends IsTree Γ, IsAction G Γ where
  source_succ (n : ℤ) : Γ.source (a (n + 1)) = Γ.target (a n)
  succ_ne_reverse (n : ℤ) : a (n + 1) ≠ Γ.reverse (a n)
  length_pos : 0 < ℓ
  smul_eq (n : ℤ) : g • a n = a (n + ℓ)

end Published2.Graph
