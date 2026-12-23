/-
Splittings of 3-manifolds along tori.
-/
import Canon.Published3.Manifold3.TorusEnds

/-!
# Splittings of 3-manifolds along tori

A finite system of disjoint embedded tori splits an oriented 3-manifold into pieces.  Here a piece
is taken with open ends: it reaches across each of its tori along a collar.  So an end of a piece is
either an end of the manifold or one side of a torus of the system, and the two sides of a torus are
identified so that the coordinates along the collar are opposite.

## Main definition

* `Published3.TorusEndedManifold.TorusSplitting M σ Q`: the splittings of `M` along tori indexed by
  `σ` into the pieces `Q b`.
-/

namespace Published3.TorusEndedManifold

open scoped Manifold ContDiff

universe u v w x y

/-- An end of one of the manifolds `Q b`, as a thickened torus in their disjoint union. -/
def unionEnd {β : Type x} {ι : β → Type w} (Q : ∀ b, TorusEndedManifold.{u} (ι b)) (e : Σ b, ι b)
    (p : (Circle × Circle) × ℝ) : Σ b, (Q b).carrier :=
  ⟨e.1, (Q e.1).torusEnd e.2 p⟩

/-- A **splitting of the 3-manifold `M` along tori**, indexed by `σ`, into the pieces `Q b`.

The pieces are mapped into `M`, which they cover, and keep their orientations.  Every end of a piece
is an end of `M` or a side of a torus.  The two sides of a torus are one thickened torus `T² × ℝ` in
`M`, with opposite real coordinates, and the torus is `T² × 0`.  Apart from this no two points of
the pieces coincide in `M`, so a piece is embedded unless it lies on both sides of a torus.

See more: turaev-surgery-formula-torsions-sw p.5
See more: hrrw-l-spaces-taut p.6
Convention: any number of pieces; a piece is the compact one of the sources with an open collar attached to its boundary, and the regular neighbourhoods of the tori are parametrised from both sides. -/
structure TorusSplitting {κ : Type v} {β : Type x} {ι : β → Type w} (M : TorusEndedManifold.{u} κ)
    (σ : Type y) (Q : ∀ b, TorusEndedManifold.{u} (ι b)) where
  /-- The ends of the pieces: the two sides of each torus, and the ends of `M`. -/
  side : (σ × Bool) ⊕ κ ≃ Σ b, ι b
  /-- The parametrisation of a torus from its second side, in terms of that from the first. -/
  gluing : σ → (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle)
  /-- The embedding of the pieces. -/
  incl : (Σ b, (Q b).carrier) → M.carrier
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph_incl (b : β) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun z => incl ⟨b, z⟩
  /-- It preserves the orientation. -/
  preserves_incl (b : β) : (Q b).orientation.Preserves M.orientation fun z => incl ⟨b, z⟩
  /-- The pieces cover `M`. -/
  surjective_incl : Function.Surjective incl
  /-- The ends of `M`. -/
  incl_end (k : κ) (p : (Circle × Circle) × ℝ) :
    incl (unionEnd Q (side (.inr k)) p) = M.torusEnd k p
  /-- Two points of the pieces coincide in `M` exactly when they correspond to each other on the two
  sides of a torus. -/
  incl_eq_incl_iff (x y : Σ b, (Q b).carrier) : incl x = incl y ↔ x = y ∨ ∃ s q t,
    s(x, y) = s(unionEnd Q (side (.inl (s, false))) (q, t),
      unionEnd Q (side (.inl (s, true))) (gluing s q, -t))

end Published3.TorusEndedManifold
