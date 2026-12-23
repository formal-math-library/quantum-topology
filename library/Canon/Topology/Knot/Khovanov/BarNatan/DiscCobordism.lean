import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UnitInterval

/-!
# Tangle diagrams in the disc and the cobordisms between them

The objects and morphisms of Bar-Natan's `Cob⁴(B)`: tangles over the closed unit disc whose
vertical projection is a tangle diagram with ends `B`, and generic smooth surfaces between them
in `D × ℝ × [0, 1]`. The line `ℝ` stands for the interval `(-ε, ε)`.

## Main definitions

* `BarNatan.IsArcChart`, `BarNatan.IsSheetChart`: a smooth curve, or surface, that is the given
  set near one of its points.
* `BarNatan.IsDiscTangle`: a tangle in `D × ℝ` that presents a tangle diagram with ends `B`.
* `BarNatan.DiscTangle`: the tangles that present tangle diagrams with ends `B`, the objects.
* `BarNatan.TangleCobordism`: a generic smooth cobordism between two such tangles.
-/

open Set Metric
open scoped ContDiff

namespace BarNatan

/-- `γ` shows `T` near its point `p` to be a smooth curve over `D` with immersed projection: in
some open set about `p`, the set `T` is the part over `D` of an embedded short piece of `γ`, and
on the rim of `D` the projection of `γ` is transverse to the rim. -/
def IsArcChart (T : Set (ℂ × ℝ)) (p : ℂ × ℝ) (γ : ℝ → ℂ × ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ γ 0 = p ∧ (deriv γ 0).1 ≠ 0 ∧
    (‖p.1‖ = 1 → (starRingEnd ℂ p.1 * (deriv γ 0).1).re ≠ 0) ∧
    ∃ ε > 0, InjOn γ (closedBall 0 ε) ∧ ∃ V, IsOpen V ∧ p ∈ V ∧
      T ∩ V = γ '' closedBall 0 ε ∩ V ∩ {x | ‖x.1‖ ≤ 1}

/-- `f` shows `S` near its point `p` to be a smooth surface in `D × ℝ × [0, 1]`: in some open set
about `p`, the set `S` is the part in the box of an embedded small piece of the immersion `f`,
and on the side of the box that piece is transverse to the side. -/
def IsSheetChart (S : Set ((ℂ × ℝ) × ℝ)) (p : (ℂ × ℝ) × ℝ) (f : ℝ × ℝ → (ℂ × ℝ) × ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ f 0 = p ∧ Function.Injective (fderiv ℝ f 0) ∧
    (‖p.1.1‖ = 1 → ∃ v, (starRingEnd ℂ p.1.1 * (fderiv ℝ f 0 v).1.1).re ≠ 0) ∧
    ∃ ε > 0, InjOn f (closedBall 0 ε) ∧ ∃ V, IsOpen V ∧ p ∈ V ∧
      S ∩ V = f '' closedBall 0 ε ∩ V ∩ {x | ‖x.1.1‖ ≤ 1 ∧ x.2 ∈ Icc 0 1}

/-- `T ⊆ D × ℝ` presents a tangle diagram in the disc with ends `B`: it is a compact smooth
curve over `D` meeting the side in `B × {0}`, its projection is immersed, at most two of its
points lie over one point of the plane, and two such branches cross transversely. Which of them
is over is told by the height. -/
def IsDiscTangle (B : Set ℂ) (T : Set (ℂ × ℝ)) : Prop :=
  IsCompact T ∧ T ⊆ {x | ‖x.1‖ ≤ 1} ∧ {x ∈ T | ‖x.1‖ = 1} = B ×ˢ {0} ∧
    (∀ p ∈ T, ∃ γ, IsArcChart T p γ) ∧
    (∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, p.1 = q.1 → p.1 = r.1 → p = q ∨ p = r ∨ q = r) ∧
    ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p ≠ q → ∀ γ δ, IsArcChart T p γ → IsArcChart T q δ →
      (starRingEnd ℂ (deriv γ 0).1 * (deriv δ 0).1).im ≠ 0

/-- The objects of `Cob⁴(B)`: the tangles over the disc that present tangle diagrams with ends
`B`. -/
abbrev DiscTangle (B : Set ℂ) : Type := {T : Set (ℂ × ℝ) // IsDiscTangle B T}

/-- A generic cobordism between the tangle diagrams in the disc that `T₀` and `T₁` present, both
with ends `B`: a compact smooth surface in `D × ℝ × [0, 1]` that is `T₀` at the bottom and `T₁` at
the top, meets the side in the vertical segments over `B` and, at all but finitely many times, is
cut in a tangle that presents a diagram.

See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.55
See more: bar-natan-tangles-cobordisms p.32
Convention: a diagram is kept as a tangle presenting it, the line ℝ stands for (-ε, ε), the surface is transverse to the side, generic means that all but finitely many levels are diagrams, and the surface is a product near bottom and top. -/
structure TangleCobordism (B : Set ℂ) (T₀ T₁ : DiscTangle B) where
  /-- The surface. -/
  carrier : Set ((ℂ × ℝ) × ℝ)
  isCompact : IsCompact carrier
  smooth : ∀ p ∈ carrier, ∃ f, IsSheetChart carrier p f
  side : {p ∈ carrier | ‖p.1.1‖ = 1} = {p | p.1.1 ∈ B ∧ p.1.2 = 0 ∧ p.2 ∈ Icc 0 1}
  collar : ∃ ε > (0 : ℝ), ∀ t, (t ∈ Icc 0 ε → {x | (x, t) ∈ carrier} = T₀.1) ∧
    (t ∈ Icc (1 - ε) 1 → {x | (x, t) ∈ carrier} = T₁.1)
  generic : {t ∈ Icc (0 : ℝ) 1 | ¬ IsDiscTangle B {x | (x, t) ∈ carrier}}.Finite

end BarNatan
