/-
Oriented 3-manifolds with torus ends.
-/
import Canon.Manifold.OrientedManifold
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Oriented 3-manifolds with torus ends

The interior of a compact oriented 3-manifold whose boundary components are tori is an oriented
3-manifold which is compact up to finitely many ends, each of them a torus times a half-line.  This
file defines such manifolds, with a parametrisation of every end.

## Main definitions

* `Published3.TorusEndedManifold ι`: oriented 3-manifolds with torus ends indexed by `ι`.
* `Published3.TorusEndedManifold.ofClosed`: a closed oriented 3-manifold, without ends.
-/

namespace Published3

open Set
open scoped Manifold ContDiff

universe u v

/-- An oriented 3-manifold with torus ends, one for each element of the finite type `ι`: a smooth
oriented 3-manifold, not assumed to be connected, with an open embedding `torusEnd i` of the
thickened torus `T² × ℝ` for every `i`.  The images of these embeddings are disjoint, the closed
half `T² × [0, ∞)` of each of them is a closed subset of the manifold, so that it runs off to
infinity, and what remains of the manifold without the open halves `T² × (0, ∞)` is compact.

See more: thurston-gt3m-notes p.114
Convention: the manifold is oriented and carries no metric; the torus is the product of two unit circles, and each end comes with a smooth parametrisation, extended over a collar from `T² × [0, ∞)` to `T² × ℝ`, which may reverse the orientation. -/
structure TorusEndedManifold (ι : Type v) extends Manifold.OrientedManifold.{u} (𝓡 3) where
  /-- There are finitely many ends. -/
  finite_ends : Finite ι
  /-- The ends with their collars; the real coordinate grows towards infinity. -/
  torusEnd (i : ι) : (Circle × Circle) × ℝ → carrier
  /-- Distinct points of the thickened tori are distinct points of the manifold. -/
  injective_torusEnd (i j : ι) (p q : (Circle × Circle) × ℝ) :
    torusEnd i p = torusEnd j q → i = j ∧ p = q
  /-- The parametrisations are smooth, as are their inverses. -/
  isLocalDiffeomorph_torusEnd (i : ι) :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (torusEnd i)
  /-- The closed half of an end is a closed subset. -/
  isClosed_image_torusEnd (i : ι) : IsClosed (torusEnd i '' {p | 0 ≤ p.2})
  /-- The manifold is compact outside the open halves of its ends. -/
  isCompact_compl : IsCompact (⋃ i, torusEnd i '' {p | 0 < p.2})ᶜ

/-- A closed oriented 3-manifold, as a manifold without ends. -/
def TorusEndedManifold.ofClosed (N : Manifold.OrientedManifold.{u} (𝓡 3))
    [CompactSpace N.carrier] : TorusEndedManifold.{u} Empty where
  toOrientedManifold := N
  finite_ends := inferInstance
  torusEnd i := i.elim
  injective_torusEnd i := i.elim
  isLocalDiffeomorph_torusEnd i := i.elim
  isClosed_image_torusEnd i := i.elim
  isCompact_compl := by simpa using isCompact_univ

end Published3
