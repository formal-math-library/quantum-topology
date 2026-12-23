import Canon.Manifold.Morse
import Canon.Published2.Morse.StableManifold

/-!
# Attaching spheres

Let `X` be a gradient-like field of a Morse function `f`, which increases along `X`, and let a level
set below a critical point `p` be given. The trajectories that tend to `p` come up through this
level in a sphere. Along this sphere the handle of `p` is attached to the part of the manifold below
the level.

## Main definitions

* `Published2.Morse.attachingSphere X h p`: the attaching sphere of `p` in the level `h = 0`;
* `Published2.Morse.attachingSpheres f X h k`: the union of the attaching spheres of all critical
  points of index `k` in the level `h = 0`.
-/

open Manifold
open scoped Manifold

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **attaching sphere** of the zero `p` of the vector field `X` in the level set `h = 0`: the
intersection of this level with the stable manifold of `p`.

See more: juhasz-tqft-via-surgery p.12
Convention: the level is the zero set of any function `h`; in the source it is the lower end of a cobordism of which `p` is the one critical point, and then the set is a sphere. -/
def attachingSphere (X : ∀ x : M, TangentSpace I x) (h : M → ℝ) (p : M) : Set M :=
  {x | h x = 0} ∩ stableManifold X p

/-- The **attaching spheres of the `k`-handles** in the level set `h = 0`: the union of the
attaching spheres of all zeros `p` of the gradient-like field `X` at which the Morse function `f`
has the index `k`. For `k = 2` on a four-manifold these are the circles along which the 2-handles
are attached.

See more: juhasz-tqft-via-surgery p.12
Convention: one set for all zeros of index `k`, the source having one critical point at a time. -/
def attachingSpheres (f : M → ℝ) (X : ∀ x : M, TangentSpace I x) (h : M → ℝ) (k : ℕ) : Set M :=
  ⋃ p ∈ {p | X p = 0 ∧ morseIndexB I f p = k}, attachingSphere X h p

end Published2.Morse
