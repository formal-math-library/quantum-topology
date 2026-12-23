import Canon.Topology.PathTransport

/-!
# Glued path transports

A flat bundle on a bordism that is cut into two pieces is glued from its restrictions to the
pieces.  For path transports, the flat bundles with a chosen point in every fibre, the restrictions
have to agree on the seam, and then the glued path transport is unique.

## Main definitions

* `Published3.IsGluedTransport`: a path transport is glued from two path transports on pieces.
-/

namespace Published3

universe u v

variable {W₁ W₂ X : Type u} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace X]
  {G : Type v} [Group G]

/-- The path transport `ρ` on the space `X` is **glued** from the path transports `ρ₁` and `ρ₂` on
the pieces `W₁` and `W₂`, whose inclusions in `X` are `j₁` and `j₂`: a path of a piece has the same
group element in `X` as in the piece.  In a gluing of two bordisms there is exactly one such `ρ` if
`ρ₁` and `ρ₂` agree on the seam, and otherwise none.

See more: standard textbooks
Convention: being glued is a relation; `j₁` and `j₂` are any continuous maps of spaces, for the inclusions of two bordisms in their gluing. -/
def IsGluedTransport (j₁ : C(W₁, X)) (j₂ : C(W₂, X)) (ρ₁ : PathTransport W₁ G)
    (ρ₂ : PathTransport W₂ G) (ρ : PathTransport X G) : Prop :=
  (∀ (x y : W₁) (γ : Path x y), ρ.toFun (γ.map j₁.continuous) = ρ₁.toFun γ) ∧
    ∀ (x y : W₂) (γ : Path x y), ρ.toFun (γ.map j₂.continuous) = ρ₂.toFun γ

end Published3
