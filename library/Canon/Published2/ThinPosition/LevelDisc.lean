/-
Upper and lower discs of a knot with respect to a level of a height function.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Level discs

A knot in a three-manifold with a height function can be moved towards a level along a disc whose
boundary consists of an arc of the knot and an arc in the level.  Near its arc in the level such a
disc lies above the level or below it.

The disc comes with a thickening, a diffeomorphism from an open set of `ℂ × ℝ` onto an open set of
the manifold.  It is the image of the half disc `‖z‖ ≤ 1`, `0 ≤ im z` of the plane at height `0`;
the half circle goes to the arc of the knot and the diameter to the arc in the level.

## Main definitions

* `Published2.ThinPosition.IsLevelDisc K h t φ`: a disc between the knot and the level.
* `Published2.ThinPosition.IsUpperDisc K h t φ`: an upper disc.
* `Published2.ThinPosition.IsLowerDisc K h t φ`: a lower disc.
-/

open scoped Manifold ContDiff

namespace Published2.ThinPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The half disc thickened by `φ` is a **level disc** of the knot `K` for the level `t` of the
height `h`: its boundary consists of an arc of the knot, the image of the half circle, and of an arc
in the level, the image of the diameter, and otherwise the disc misses the knot.

See more: scharlemann-thin-position p.8
Convention: this is what upper and lower discs have in common; the disc reaches the knot itself, not only the boundary of a tube about it. -/
def IsLevelDisc (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) I (ℂ × ℝ) M ∞) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im →
    (z, 0) ∈ φ.source ∧ (φ (z, 0) ∈ K.carrier ↔ ‖z‖ = 1) ∧ (z.im = 0 → h (φ (z, 0)) = t)

/-- The half disc thickened by `φ` is an **upper disc** of the knot `K` with respect to the level
`t` of the height `h`, which is transverse to the knot: it is a level disc and transverse to the
level, and near its arc in the level it lies above the level.  The rest of the disc may return to
the level.

See more: scharlemann-thin-position p.8
Convention: any manifold with a smooth height function is allowed, in the source it is the three-sphere with its standard height; the disc reaches the knot itself, not only the boundary of a tube about it. -/
structure IsUpperDisc (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) I (ℂ × ℝ) M ∞) : Prop where
  /-- The knot is transverse to the level. -/
  deriv_ne_zero (s : ℝ) : h (K 0 s) = t → deriv (fun r => h (K 0 r)) s ≠ 0
  /-- The disc is a level disc. -/
  isLevelDisc : IsLevelDisc K h t φ
  /-- The disc is transverse to the level. -/
  transverse (z : ℂ) : ‖z‖ ≤ 1 → 0 ≤ z.im → h (φ (z, 0)) = t →
    fderiv ℝ (fun w : ℂ => h (φ (w, 0))) z ≠ 0
  /-- A strip of the disc along its arc in the level lies above the level. -/
  collar : ∃ ε > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → 0 < z.im → z.im < ε → t < h (φ (z, 0))

/-- The half disc thickened by `φ` is a **lower disc** of the knot `K` with respect to the level `t`
of the height `h`: it is an upper disc once up and down are exchanged.

See more: scharlemann-thin-position p.8
Convention: any manifold with a smooth height function is allowed, in the source it is the three-sphere with its standard height; the disc reaches the knot itself, not only the boundary of a tube about it. -/
def IsLowerDisc (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) I (ℂ × ℝ) M ∞) : Prop :=
  IsUpperDisc K (-h) (-t) φ

end Published2.ThinPosition
