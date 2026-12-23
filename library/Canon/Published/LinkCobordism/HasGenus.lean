/-
The genus of a cobordism between two links of Euclidean 3-space.
-/
import Canon.Knot.Cobordism
import Canon.Surface.Basic

/-!
# Link cobordisms of genus `g`

A cobordism of genus `g` between two links of `ℝ³` is a connected compact oriented surface of genus
`g`, properly embedded in the slab `ℝ³ × [0, 1]`, whose boundary consists of the one link at the
height `0` and of the other at the height `1`.  The surface itself is a `Knot.LinkCobordism`; this
file says when it is connected of a given genus.

## Main definitions

* `Published.LinkCobordism.HasGenus S g`: the link cobordism `S` is connected of genus `g`.
-/

namespace Published.LinkCobordism

open scoped Manifold

/-- The link cobordism `S` from `L₀` to `L₁` is a connected **cobordism of genus `g`**: its surface
in `ℝ³ × [0, 1]` is a connected orientable surface of genus `g` whose boundary circles are the
components of `L₀` at the height `0` and those of `L₁` at the height `1`, so that there are
`n₀ + n₁` of them.

See more: khovanov-link-homology-frobenius p.8
Convention: the source has two knots; here both ends are links with any number of components, also none. A disconnected cobordism has no genus. -/
def HasGenus {n₀ n₁ : ℕ}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (S : Knot.LinkCobordism L₀ L₁) (g : ℕ) : Prop :=
  Surface.IsOfType S.surface g (n₀ + n₁) 0

end Published.LinkCobordism
