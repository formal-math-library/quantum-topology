/-
Straight segments of half-translation structures, in particular horizontal and vertical ones.
-/
import Canon.Published2.HalfTranslation.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Straight segments

Away from the cone points the horizontal and the vertical lines of the natural charts of a
half-translation structure fit together to two foliations.  The transverse measure of the vertical
one is the length along the horizontal leaves, and the other way round.

## Main definitions

* `Published2.HalfTranslation.FlatStructure.IsNaturalParameter F D f`: the map `f` on `D ⊆ ℂ` is a
  natural parameter of `F`.
* `Published2.HalfTranslation.FlatStructure.IsStraight F u I γ`: the curve `γ` on `I` is a straight
  segment of `F` in the direction `u`.
* `Published2.HalfTranslation.FlatStructure.IsHorizontal F I γ`: the curve `γ` on `I` is a
  horizontal segment of `F`.
* `Published2.HalfTranslation.FlatStructure.IsVertical F I γ`: the curve `γ` on `I` is a vertical
  segment of `F`.
-/

open scoped Topology

namespace Published2.HalfTranslation.FlatStructure

variable {X : Type*} [TopologicalSpace X] (F : FlatStructure X)

/-- The map `f`, from the part `D` of the plane to the surface `X`, is a *natural parameter* of the
half-translation structure `F` on `X`: near every point of `D` it is `z ↦ ± z + c` in a natural
chart.

See more: masur-minsky-geometry-complex-curves p.8
See more: bmw-thurston-s-theorem p.15
Convention: as a map from the plane to the surface, on any subset D of the plane. -/
def IsNaturalParameter (D : Set ℂ) (f : ℂ → X) : Prop :=
  ∀ z ∈ D, ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝[D] z, f w ∈ e.source ∧ e (f w) = ((σ : ℤ) : ℂ) * w + c

/-- The curve `γ` on the interval `I` is a *straight segment* of the half-translation structure `F`
in the direction `u`, parametrised by length: near every point of `I` it is `s ↦ ± s u + c` in a
natural chart. In particular it contains no cone point.

See more: masur-minsky-geometry-complex-curves p.27
Convention: the direction, a complex number of modulus one, is determined up to the sign; I may be any set of reals, and is an interval in the applications. -/
def IsStraight (u : Circle) (I : Set ℝ) (γ : ℝ → X) : Prop :=
  ∀ t ∈ I, ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ s in 𝓝[I] t, γ s ∈ e.source ∧ e (γ s) = ((σ : ℤ) : ℂ) * (s * u) + c

/-- The curve `γ` on the interval `I` is a *horizontal segment* of the half-translation structure
`F`, a piece of a leaf of the horizontal foliation, parametrised by length: near every point of `I`
it is `s ↦ ± s + c` in a natural chart.

See more: masur-minsky-geometry-complex-curves p.8
Convention: I may be any set of reals, and is an interval in the applications. -/
def IsHorizontal (I : Set ℝ) (γ : ℝ → X) : Prop :=
  ∀ t ∈ I, ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ s in 𝓝[I] t, γ s ∈ e.source ∧ e (γ s) = ((σ : ℤ) : ℂ) * s + c

/-- The curve `γ` on the interval `I` is a *vertical segment* of the half-translation structure `F`,
a piece of a leaf of the vertical foliation, parametrised by length: near every point of `I` it is
`s ↦ ± s i + c` in a natural chart.

See more: masur-minsky-geometry-complex-curves p.8
Convention: I may be any set of reals, and is an interval in the applications. -/
def IsVertical (I : Set ℝ) (γ : ℝ → X) : Prop :=
  ∀ t ∈ I, ∃ e ∈ F.charts, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ s in 𝓝[I] t, γ s ∈ e.source ∧ e (γ s) = ((σ : ℤ) : ℂ) * (s * Complex.I) + c

end Published2.HalfTranslation.FlatStructure
