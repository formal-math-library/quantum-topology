/-
The width of a knot with respect to a height function, and thin position.
-/
import Canon.Knot.Basic
import Canon.Manifold.Morse
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Thin position

A height function on the manifold that contains a knot restricts to a function on the knot.  If the
critical points of the restriction are non-degenerate and lie at different heights, the width of
the knot adds up the numbers of its points at levels chosen between consecutive critical levels.
A knot is in thin position when its width is least in its isotopy class.

## Main definitions

* `Published2.ThinPosition.height`, `Published2.ThinPosition.sphereHeight`: the standard height
  functions on `ℝ³` and on the three-sphere.
* `Published2.ThinPosition.criticalPoints K h`: the critical points of the height `h` on `K`.
* `Published2.ThinPosition.IsGeneric K h`: the knot `K` is in general position with respect to `h`.
* `Published2.ThinPosition.heightWidth K h`: the width `w(K, h)` of `K` with respect to `h`.
* `Published2.ThinPosition.width K h`: the width `w(K)`, the least one in the isotopy class.
* `Published2.ThinPosition.IsThin K h`: the knot `K` is in thin position.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.ThinPosition

/-- The *standard height function* on `ℝ³`: the third coordinate.

See more: scharlemann-thin-position p.4 -/
def height : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
  ⟨fun x => x 2, (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff⟩

/-- The *standard height function* on the three-sphere, the unit sphere of `ℝ⁴`: the last
coordinate.

See more: scharlemann-thin-position p.7 -/
def sphereHeight : C^∞⟮𝓡 3, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1; ℝ⟯ :=
  ⟨fun x => (x : EuclideanSpace ℝ (Fin 4)) 3,
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contMDiff.comp contMDiff_coe_sphere⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The *critical points* of the height `h` on the knot `K`: the points of the knot at which the
derivative of the height along the knot vanishes.

See more: scharlemann-thin-position p.7 -/
def criticalPoints (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) : Set M :=
  {p | ∃ t, K 0 t = p ∧ deriv (fun s => h (K 0 s)) t = 0}

/-- The knot `K` is *in general position* with respect to the height `h`: it misses the critical
points of `h`, the height restricts to a Morse function on it, and no two critical points of this
restriction are at the same height.

See more: scharlemann-thin-position p.7
See more: scharlemann-thin-position p.8
Convention: any smooth function on a manifold can be the height; the source's cases are the standard heights of `ℝ³`, which has no critical points, and of the three-sphere, whose critical points are the two poles. -/
structure IsGeneric (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) : Prop where
  /-- The knot misses the critical points of the height. -/
  not_isCriticalPoint (t : ℝ) : ¬ Manifold.IsCriticalPoint I h (K 0 t)
  /-- The critical points of the height on the knot are non-degenerate. -/
  nondegenerate (t : ℝ) : deriv (fun s => h (K 0 s)) t = 0 →
    deriv (deriv fun s => h (K 0 s)) t ≠ 0
  /-- Different critical points are at different heights. -/
  injOn : Set.InjOn h (criticalPoints K h)

/-- The number `w(t)` of points of the knot `K` at the level `t` of the height `h`.

See more: scharlemann-thin-position p.7 -/
def levelCount (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ) : ℕ :=
  {p ∈ K.carrier | h p = t}.ncard

/-- The *width* `w(K, h)` of the knot `K` with respect to the height `h`.  If `c₀ < c₁ < ⋯ < cₙ` are
the critical values of the height on the knot, and `r₁, …, rₙ` are levels with `cᵢ₋₁ < rᵢ < cᵢ`, it
is the sum of the numbers of points of the knot at the levels `rᵢ`.

See more: scharlemann-thin-position p.7
Convention: for a knot in general position the sum is the same for all choices of the levels, and the infimum over the choices is this sum; a knot whose height has infinitely many critical values gets the width zero. -/
def heightWidth (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) : ℕ :=
  sInf {w | ∃ (n : ℕ) (c : Fin (n + 1) → ℝ) (r : Fin n → ℝ), StrictMono c ∧
    Set.range c = h '' criticalPoints K h ∧ (∀ i, c i.castSucc < r i ∧ r i < c i.succ) ∧
    w = ∑ i, levelCount K h (r i)}

/-- The *width* `w(K)` of the knot `K`: the least width `w(K', h)` of the knots `K'` isotopic to `K`
and in general position with respect to the height `h`.

See more: scharlemann-thin-position p.7
Convention: if no knot isotopic to `K` is in general position, which does not happen for the standard heights, the width is zero. -/
def width (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) : ℕ :=
  sInf {w | ∃ K' : Knot.Link I M 1, K.IsotopicB K' ∧ IsGeneric K' h ∧ w = heightWidth K' h}

/-- The knot `K` is in *thin position* with respect to the height `h`: it is in general position,
and its width with respect to `h` is the least one in its isotopy class, `w(K, h) = w(K)`.

See more: scharlemann-thin-position p.7 -/
def IsThin (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) : Prop :=
  IsGeneric K h ∧ heightWidth K h = width K h

end Published2.ThinPosition
