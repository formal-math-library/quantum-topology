/-
Dehn twists about simple closed curves of an oriented surface, as mapping classes.
-/
import Canon.Surface.MappingClassGroup
import Canon.Surface.Torus
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Dehn twists

Let `S` be an oriented smooth surface with a set `P` of marked points, and let `c` be a simple
closed curve in `S` off `P`.  An annular neighbourhood of `c` is the image of the closed annulus
`Circle × [0, 1]` under an orientation-preserving smooth embedding `e` which carries the core
circle `Circle × {1 / 2}` onto `c`.  The Dehn twist about `c` is the mapping class of the
diffeomorphism of `S` which is the identity outside the annular neighbourhood and which, read
through `e`, is the twist of the annulus: the circle at height `t` is rotated by the angle
`2π ρ(t)`, where `ρ` rises smoothly from `0` near the bottom circle to `1` near the top circle.

The annulus `Circle × [0, 1]` carries the product of the counterclockwise orientation of the
circle and the increasing orientation of the segment, in this order.  For this orientation the
twist above is the right-handed one: a path that crosses the annulus turns to its right.

## Main definitions

* `Surface.IsDehnTwist o P c φ`: the mapping class `φ` of `(S, P)` is a right-handed Dehn twist
  about the curve `c`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The mapping class `φ` of the oriented surface `S` with marked points `P` is a
**right-handed Dehn twist** about the subset `c` of `S`.

There are an embedding `e` of the closed annulus `Circle × [0, 1]` into `S`, whose image misses
`P`, and a diffeomorphism `f` in the class `φ`, such that:

* `e` is smooth and preserves orientation, where the annulus has the product of the
  counterclockwise orientation of the circle and the increasing orientation of the segment;
* `e` carries the core circle `Circle × {1 / 2}` onto `c`, so that `c` is a smoothly embedded
  simple closed curve;
* `f` is the identity outside the image of `e`, and on the image it is the twist of the annulus
  read through `e`: `f (e (z, t)) = e (z * exp (2 π i ρ(t)), t)`, where the smooth function `ρ`
  vanishes for `t ≤ 1 / 3` and is `1` for `t ≥ 2 / 3`
  (`Surface.AnnulusTwist.twist 1`).

A path that crosses `c` turns to its right: the twist about `Circle × {w}` of the torus acts on
its first homology by the matrix with rows `(1, 1)` and `(0, 1)`.  That the class is determined
by the curve is not claimed here.

See more: bcgp-non-semisimple-tqft p.46
Convention: right-handed for the orientation `o`: on the torus `Circle × Circle` with the product orientation, the twist about `Circle × {w}` is the class of `(z, w) ↦ (z * w, w)`; the inverse of the left twist of Farb and Margalit; `S` is any Hausdorff oriented manifold, and `P` may be empty. -/
def IsDehnTwist [T2Space S] (o : Manifold.Orientation I S) (P : Set S) (c : Set S)
    (φ : Mod o P) : Prop :=
  ∃ (e : Circle × Icc (0 : ℝ) 1 → S) (f : diffeoGroup o P),
    IsEmbedding e ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e ∧
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o e ∧
    Disjoint (range e) P ∧ e '' {p | (p.2 : ℝ) = 1 / 2} = c ∧
    (∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p)) ∧
    (∀ x, x ∉ range e → (f : S ≃ₜ S) x = x) ∧
    (QuotientGroup.mk f : Mod o P) = φ

end Surface
