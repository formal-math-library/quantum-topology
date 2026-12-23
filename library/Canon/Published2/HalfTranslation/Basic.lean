/-
Half-translation structures on surfaces, the flat structures of quadratic differentials.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Half-translation structures

Away from its zeros a holomorphic quadratic differential on a surface is `dζ²` in natural
coordinates `ζ`, two of which differ by `ζ ↦ ± ζ + c`.  They make the surface a flat surface with
cone points: at a zero of order `p - 2` the natural coordinates are the branches of `h ^ (p / 2)`
for a coordinate `h` centred there, the cone angle is `p π`, and `p` prongs of the horizontal
foliation meet, and as many of the vertical one.

On a closed surface with marked points this is a transverse pair of measured foliations,
`Surface.TransverseMeasuredFoliations`.  Here the surface is arbitrary and the cone points need not
be finite in number, as on the universal covering of a closed surface.

## Main definitions

* `Published2.HalfTranslation.HasProngs A j q p`: the natural charts `A` have `p` prongs at `q`.
* `Published2.HalfTranslation.FlatStructure X`: a half-translation structure on the surface `X`.
* `Published2.HalfTranslation.FlatStructure.IsStretch F φ c`: in natural charts `φ` is
  `(x, y) ↦ (c x, c⁻¹ y)`; with `c = 1` it is an automorphism.
-/

open Filter
open scoped Topology

namespace Published2.HalfTranslation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The natural charts `A` of a flat structure on the surface `X` have `p` prongs at the point `q`
of `Y`.  Here `j : X → Y` is the identity of `X`, or a map to a surface `Y` in which the punctures
of `X` are filled in, and the condition is that for a coordinate `h` of `Y` centred at `q` every
natural chart near `q` is, up to a constant, a branch of `h ^ (p / 2)`.  The flat cone at `q` then
has the angle `p π`.

See more: bmw-thurston-s-theorem p.3
See more: masur-minsky-geometry-complex-curves p.31 -/
def HasProngs (A : Set (OpenPartialHomeomorph X ℂ)) (j : X → Y) (q : Y) (p : ℕ) : Prop :=
  ∃ h : OpenPartialHomeomorph Y ℂ, q ∈ h.source ∧ h q = 0 ∧
    ∀ e ∈ A, ∀ x ∈ e.source, j x ∈ h.source →
      ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (j w) ^ p

variable (X) in
/-- A *half-translation structure* on the surface `X`, the flat structure of a holomorphic quadratic
differential: a set of cone points without accumulation point, and an atlas of the rest by natural
charts into `ℂ`, any two of which differ near each common point by `z ↦ ± z + c`.  At each cone
point the number of prongs is at least three, so the cone angle is an integer multiple of `π` and
at least `3 π`.

See more: masur-minsky-geometry-complex-curves p.8
See more: bmw-thurston-s-theorem p.36
Convention: the natural charts form an atlas that need not be maximal; the surface need not be compact, and the cone points may be infinite in number. -/
structure FlatStructure where
  /-- The surface is Hausdorff. -/
  t2Space : T2Space X
  /-- The cone points, which are the zeros of the quadratic differential. -/
  singular : Set X
  /-- The natural charts. -/
  charts : Set (OpenPartialHomeomorph X ℂ)
  eventually_notMem_singular : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ singular
  exists_chart : ∀ x ∉ singular, ∃ e ∈ charts, x ∈ e.source
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c
  prongs : ∀ q ∈ singular, ∃ p, 3 ≤ p ∧ HasProngs charts id q p

/-- The homeomorphism `φ` stretches the half-translation structure `F` by `c` along the horizontal
leaves and by `c⁻¹` along the vertical ones: it permutes the cone points, and in natural charts it
is `(x, y) ↦ ± (c x, c⁻¹ y)` up to a constant.  With `c = 1` this says that `φ` is an automorphism
of the half-translation structure.

See more: bmw-thurston-s-theorem p.15
Convention: orientation preserving, so both coordinates have the same sign; the stretch factor c is any real number and meant to be positive. -/
def FlatStructure.IsStretch (F : FlatStructure X) (φ : X ≃ₜ X) (c : ℝ) : Prop :=
  φ '' F.singular = F.singular ∧ ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ w in 𝓝 x,
      e' (φ w) = ((σ : ℤ) : ℂ) * ⟨c * (e w).re, c⁻¹ * (e w).im⟩ + b

end Published2.HalfTranslation
