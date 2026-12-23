/-
The slab of a cobordism between two regular levels with given collars.
-/
import Canon.Published2.BordismSlab

/-!
# The slab with given collars

Let `f` be a smooth function on an oriented manifold and `a < b`.  When the part `f⁻¹ [a, b]` is
compact and its two ends have collars, it is a cobordism with these collars, and only one up to
equivalence.

## Main definition

* `Published2.BordismSlab.IsCollaredSlab f a b φ ψ P`: the piece `P` is this cobordism.
-/

open scoped Manifold ContDiff

namespace Published2.BordismSlab

open BordismB Bordism

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) 1 X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {A B : ClosedOrientedManifold m}

/-- The piece `P` is the **cobordism** `f⁻¹ [a, b]` **with the collars** `φ` and `ψ`: it is the slab
between the regular levels `a < b` of `f`, and near its ends its collars are `φ`, which climbs from
the level `a`, and `ψ`, which descends from the level `b`.

See more: juhasz-tqft-via-surgery p.13
See more: kock-frobenius-algebras-2d-tqft-notes p.8
Convention: the sources fix no collars; up to equivalence of cobordisms there is one piece for given collars. -/
structure IsCollaredSlab (f : X → ℝ) (a b : ℝ) (φ : EuclideanHalfSpace 1 × A.carrier → X)
    (ψ : EuclideanHalfSpace 1 × B.carrier → X) (P : OrientedPiece o A B) : Prop where
  isSlab : IsSlab f a b P
  inCollar_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → P.incl (P.inCollar p) = φ p
  outCollar_eq : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → P.incl (P.outCollar p) = ψ p

end Published2.BordismSlab
