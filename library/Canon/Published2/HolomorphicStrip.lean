/-
Pseudo-holomorphic strips, on the whole strip and on parts of it.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Pseudo-holomorphic strips

Let `X` be a manifold with a family `J = J_s` of endomorphisms of its tangent spaces and two subsets
`Tα` and `Tβ`.  A holomorphic strip is a map `u` of the strip `[0, 1] × ℝ`, with the coordinates
`(s, t)`, that satisfies `∂u/∂s + J_s ∂u/∂t = 0` and sends the line `s = 1` to `Tα` and the line
`s = 0` to `Tβ`.  The same conditions make sense on a part `U` of the strip: the open strip, half
of the strip, a bounded piece of it.

## Main definitions

* `Published2.HolomorphicStrip.IsStripOn I J Tα Tβ U u`: the map `u` is a holomorphic strip on `U`.
* `Published2.HolomorphicStrip.IsStripBetween I J Tα Tβ x y U u`: moreover `u` tends to `x` for
  `t → -∞` and to `y` for `t → +∞`.
-/

open Filter Topology

open scoped Manifold ContDiff

namespace Published2.HolomorphicStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `u` into the manifold `X` is a *holomorphic strip on `U`*, a part of the strip
`[0, 1] × ℝ`, for a family `J = J_s` of endomorphisms of the tangent spaces of `X` and subsets `Tα`
and `Tβ` of `X`: it is smooth on `U`, it satisfies `∂u/∂s + J_s ∂u/∂t = 0` at every point `(s, t)`
of `U`, and it sends the points of `U` with `s = 1` to `Tα` and those with `s = 0` to `Tβ`.

See more: standard textbooks
Convention: `U` is any set with unique derivatives, and derivatives are taken within it, so they are one-sided at an edge that belongs to `U`; `J` is any family, a path of almost complex structures in the uses; no condition is put on the behaviour for `t → ±∞`. -/
def IsStripOn (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) (Tα Tβ : Set X)
    (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → X) : Prop :=
  UniqueDiffOn ℝ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u U ∧ ∀ p ∈ U,
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u U p ((1, 0) : ℝ × ℝ) +
        J p.1 (u p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u U p ((0, 1) : ℝ × ℝ)) = 0 ∧
      (p.1 = 1 → u p ∈ Tα) ∧ (p.1 = 0 → u p ∈ Tβ)

/-- The map `u` is a *holomorphic strip from `x` to `y` on `U`*, a part of the strip `[0, 1] × ℝ`,
for a family `J = J_s` of endomorphisms of the tangent spaces of the manifold `X`: it is smooth
on `U` and satisfies `∂u/∂s + J_s ∂u/∂t = 0` there, it sends the points of `U` with `s = 1` to `Tα`
and those with `s = 0` to `Tβ`, and `u (s, t)` tends to `x` for `t → -∞` and to `y` for `t → +∞`.

See more: ozsvath-szabo-holomorphic-disks p.20
Convention: the source has `U = [0, 1] × ℝ`, a path `J` of almost complex structures and two tori; `U` is any set with unique derivatives, such as the open strip, where `Tα` and `Tβ` do not enter, and `J`, `Tα`, `Tβ` are any; the limits are uniform in `s` and say nothing at an end `U` does not reach. -/
def IsStripBetween (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) (Tα Tβ : Set X)
    (x y : X) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → X) : Prop :=
  IsStripOn I J Tα Tβ U u ∧ Tendsto u (comap Prod.snd atBot ⊓ 𝓟 U) (𝓝 x) ∧
    Tendsto u (comap Prod.snd atTop ⊓ 𝓟 U) (𝓝 y)

end Published2.HolomorphicStrip
