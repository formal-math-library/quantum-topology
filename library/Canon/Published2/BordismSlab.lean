/-
The slab of a cobordism between two regular levels of a function.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Published2.Bordism.OrientedPiece

/-!
# The slab between two regular levels

Let `f` be a smooth function on an oriented manifold, for instance a Morse function on an oriented
cobordism.  The part `f⁻¹ [a, b]` between two regular levels `a < b` is a cobordism from the level
set `f = a` to the level set `f = b`.

## Main definitions

* `Published2.BordismSlab.IsSlab f a b P`: the piece `P` is the slab `f⁻¹ [a, b]`.
* `Published2.BordismSlab.IsClimbingCollar`, `Published2.BordismSlab.IsDescendingCollar`: the
  collars of a level set of `f` in the part above it and in the part below it, on which `f` has unit
  speed.
-/

namespace Published2.BordismSlab

open BordismB Bordism
open scoped Manifold ContDiff

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) 1 X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {A B : ClosedOrientedManifold m}

/-- The piece `P` is the **slab** `f⁻¹ [a, b]` between the regular levels `a < b` of the function
`f`: its points are those with `a ≤ f ≤ b`, its incoming end is at the level `a` and its outgoing
end at the level `b`, and near its ends `f` has unit speed along the collars, so that it climbs from
`a` in the first one and descends from `b` in the second one.

See more: juhasz-tqft-via-surgery p.13
See more: kock-frobenius-algebras-2d-tqft-notes p.8
See more: moore-segal-dbranes-ktheory-2d-tft p.69
Convention: the sources have a Morse function on a cobordism; here it is any function on an oriented manifold for which the two levels are regular.  The sources fix no collars. -/
structure IsSlab (f : X → ℝ) (a b : ℝ) (P : OrientedPiece o A B) : Prop where
  /-- The first level is below the second one. -/
  lt : a < b
  isRegularValue_left : Manifold.IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f a
  isRegularValue_right : Manifold.IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f b
  range_incl : Set.range P.incl = f ⁻¹' Set.Icc a b
  apply_inCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (P.incl (P.inCollar p)) = a + p.1.1 0
  apply_outCollar : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (P.incl (P.outCollar p)) = b - p.1.1 0

/-- The map `φ : [0, ∞) × A → X` is a **collar that climbs from the level** `a` of the function `f`,
of width `ε`: restricted to `[0, ε) × A` it is an orientation-preserving diffeomorphism onto the
part `a ≤ f < a + ε`, and there `f (φ (t, y)) = a + t`.

Original citation: Milnor, Lectures on the h-Cobordism Theorem.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Lemma 9.1 (Cylinder
Lemma))
Convention: nothing is asked of the map for `t ≥ ε`; the half-line comes first in the product orientation. -/
structure IsClimbingCollar (o : Manifold.Orientation (𝓡∂ (m + 1)) X) (f : X → ℝ) (a ε : ℝ)
    (φ : EuclideanHalfSpace 1 × A.carrier → X) : Prop where
  /-- The width is positive. -/
  pos : 0 < ε
  contMDiffAt : ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ φ p
  preservesAt : ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε →
    (halfLine.prod A.orientation).PreservesAt o φ p
  injOn : Set.InjOn φ {p | p.1.1 0 < ε}
  image_eq : φ '' {p | p.1.1 0 < ε} = f ⁻¹' Set.Ico a (a + ε)
  apply_eq : ∀ p : EuclideanHalfSpace 1 × A.carrier, p.1.1 0 < ε → f (φ p) = a + p.1.1 0

/-- The map `ψ : [0, ∞) × B → X` is a **collar that descends from the level** `b` of the function
`f`, of width `ε`: it climbs from the level `-b` of the function `-f`, for the opposite orientation.
So restricted to `[0, ε) × B` it is an orientation-reversing diffeomorphism onto the part
`b - ε < f ≤ b`, and there `f (ψ (t, y)) = b - t`.

Original citation: Milnor, Lectures on the h-Cobordism Theorem.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Lemma 9.1 (Cylinder
Lemma)) -/
def IsDescendingCollar (o : Manifold.Orientation (𝓡∂ (m + 1)) X) (f : X → ℝ) (b ε : ℝ)
    (ψ : EuclideanHalfSpace 1 × B.carrier → X) : Prop :=
  IsClimbingCollar (-o) (fun x => -f x) (-b) ε ψ

end Published2.BordismSlab
