/-
Half twists of a surface along an arc between two marked points, as mapping classes.
-/
import Canon.Surface.MarkedMappingClassGroup
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half twists

Let `S` be an oriented smooth surface with a set `P` of marked points, and let `a` be an arc that
joins two marked points and meets no other.  Put a disc around the arc, so that the arc is the
segment from `-1 / 2` to `1 / 2` of the unit disc of the complex plane.  The half twist along `a`
is the mapping class of the diffeomorphism of `S` which turns the circle of radius `r` in this disc
by an angle that rises from `0` near the centre to `2π` near the boundary, and which is the
identity outside the disc.  The two marked points lie on the circle of radius `1 / 2`, which makes
half a turn, so they change places.

## Main definitions

* `Published2.MarkedMod.IsHalfTwist o P a φ`: the mapping class `φ` of `(S, P)` is a half twist
  along the arc `a`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Published2.MarkedMod

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The mapping class `φ` of the oriented surface `S` with marked points `P` is a **half twist**,
or braid twist, along the subset `a` of `S`.

There are an embedding `A` of the complex plane into `S` and a diffeomorphism `T` in the class `φ`
such that:

* `A` is smooth and preserves orientation;
* `A` maps the segment from `-1 / 2` to `1 / 2` onto `a`, and the images of the two ends are the
  only marked points in the image of the closed unit disc: so `a` is an arc between two marked
  points;
* `T (A z) = A (exp (2 π i ρ(|z|)) z)`, where the smooth function `ρ(r) = s(3 r - 1)` is `0` for
  `r ≤ 1 / 3`, is `1 / 2` for `r = 1 / 2` and is `1` for `r ≥ 2 / 3`, and `T` is the identity
  outside the image of `A`.

See more: paris-braid-groups-artin p.10
Convention: the twist is left-handed for the orientation `o`, as in the source: a path that runs into the disc turns to its left. The source turns by the angle `2 π |z|`; here the angle is a smooth function of `|z|`, because mapping classes are classes of diffeomorphisms. -/
def IsHalfTwist [T2Space S] (o : Manifold.Orientation I S) (P a : Set S) (φ : MarkedMod o P) :
    Prop :=
  ∃ (A : ℂ → S) (T : markedDiffeoGroup o P),
    IsEmbedding A ∧ ContMDiff 𝓘(ℝ, ℂ) I ∞ A ∧ PlanarDomain.planeOrientation.Preserves o A ∧
    A '' segment ℝ (-1 / 2) (1 / 2) = a ∧
    A '' Metric.closedBall 0 1 ∩ P = {A (-1 / 2), A (1 / 2)} ∧
    (∀ z, (T : S ≃ₜ S) (A z) =
      A (Circle.exp (2 * Real.pi * Real.smoothTransition (3 * ‖z‖ - 1)) * z)) ∧
    (∀ x, x ∉ range A → (T : S ≃ₜ S) x = x) ∧
    (QuotientGroup.mk T : MarkedMod o P) = φ

end Published2.MarkedMod
