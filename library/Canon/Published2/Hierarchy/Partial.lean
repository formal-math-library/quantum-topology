/-
Partial hierarchies of 3-manifolds.
-/
import Canon.Manifold3.CutAlong
import Canon.Manifold3.TopologicalHaken

/-!
# Partial hierarchies

A 3-manifold is cut along an incompressible surface, the result along another one, and so on.  Any
finite number of steps is a partial hierarchy.  It is a hierarchy when only balls are left.

## Main definition

* `Published2.Hierarchy.IsPartialHierarchy X S`: the manifolds `X 0, …, X n` and the surfaces
  `S 0, …, S (n - 1)` form a partial hierarchy.
-/

open Set

namespace Published2.Hierarchy

/-- The subsets `X 0, …, X n` and `S 0, …, S (n - 1)` of the space `M` form a **partial hierarchy**
of `M`: the space is a compact orientable 3-manifold, `X 0` is all of it, each `S i` is a compact,
orientable, incompressible surface properly embedded in `X i`, and `X (i + 1)` is the manifold
`X i` cut along `S i`.

The surfaces are those of `Manifold3.IsHierarchy`, the hierarchies being the partial ones that end
with balls.

See more: lackenby-algorithms-3-manifold-theory p.27
Convention: the cut manifold is `X i` without an open product neighbourhood of `S i`, so that all steps are subsets of `M`; the count starts at `0`. -/
def IsPartialHierarchy {M : Type*} [TopologicalSpace M] {n : ℕ} (X : Fin (n + 1) → Set M)
    (S : Fin n → Set M) : Prop :=
  (CompactSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
      Nonempty (TopManifold.Orientation 3 M)) ∧
    X 0 = univ ∧
    ∀ i : Fin n, S i ⊆ X i.castSucc ∧ X i.succ ⊆ X i.castSucc ∧ IsCompact (S i) ∧
      Manifold3.IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S i : Set (X i.castSucc)) ∧
      Manifold3.IsCutAlong (Subtype.val ⁻¹' S i : Set (X i.castSucc)) (Subtype.val ⁻¹' X i.succ)

end Published2.Hierarchy
