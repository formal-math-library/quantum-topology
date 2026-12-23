/-
Transverse pairs of measured foliations on punctured surfaces, and pseudo-Anosov
homeomorphisms defined by them.
-/
import Canon.Surface.Punctured
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Transverse measured foliations

Near a regular point a transverse pair of measured foliations has natural coordinates `(x, y)`:
the leaves of the first are horizontal with transverse measure `|dy|` and those of the second are
vertical with transverse measure `|dx|`.  Two such coordinates with the same orientation differ
by `z ↦ ± z + c`.  At a singularity with `p` prongs the natural coordinates are the branches of
`h ^ (p / 2)` for a coordinate `h` centred at it.

A marked surface `Σ = (Sbar, P)` is given by the inclusion `ι : S → Sbar` of the punctured surface
`S = Sbar ∖ P`, so `P` is the finite set of points that `ι` misses, as in
`Surface.IsPuncturedSurface`.  Foliations make sense on surfaces that need not be compact, which
gives the local models in the plane; pseudo-Anosov homeomorphisms are those of closed surfaces
with marked points.

## Main definitions

* `Surface.TransverseMeasuredFoliations ι`: a transverse pair of measured foliations.
* `Surface.TransverseMeasuredFoliations.IsStretchedBy F φ c`: the map `φ` multiplies the two
  transverse measures by `c` and `c⁻¹`.
* `Surface.IsPseudoAnosovMap ι φ`: the homeomorphism `φ` is pseudo-Anosov.
-/

open Complex Filter
open scoped Topology

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- A transverse pair of measured foliations on a marked surface `(Sbar, P)`: `Sbar` is a surface
(Hausdorff, with coordinates in `ℂ` at each point, by the fields below), `ι : S → Sbar` an open
embedding and the finite set `P` of marked points what it misses.  The pair is given by its natural coordinates:
finitely many singular points of `S`, and an atlas of the rest by charts into `ℂ` any two of
which differ near each common point by `z ↦ ± z + c`; the horizontal and vertical lines are the
leaves and `|d Im|`, `|d Re|` their transverse measures.  Every singular point has some number
`p ≥ 3` of prongs and every marked point some number `p ≥ 1`: there is a coordinate `h` centred
at the point in which every natural coordinate `e` nearby satisfies `(e - a) ^ 2 = h ^ p` for a
constant `a`.

See more: bmw-thurston-s-theorem p.15
See more: bmw-thurston-s-theorem p.3
Convention: P is (range ι)ᶜ; Sbar need not be compact, a generalisation; the pair is its natural atlas, not necessarily maximal, oriented so the changes are z ↦ ±z + c; p prongs means (e − a)² = hᵖ, with p ≥ 3 at singular points outside P and any p ≥ 1 at points of P. -/
structure TransverseMeasuredFoliations (ι : S → Sbar) where
  /-- The surface with the marked points is Hausdorff. -/
  t2Space : T2Space Sbar
  /-- The punctured surface is an open part of the surface with the marked points. -/
  isOpenEmbedding : Topology.IsOpenEmbedding ι
  /-- There are finitely many marked points. -/
  finite_punctures : (Set.range ι)ᶜ.Finite
  /-- The singular points inside the surface. -/
  singular : Set S
  /-- The natural coordinates. -/
  charts : Set (OpenPartialHomeomorph S ℂ)
  finite_singular : singular.Finite
  disjoint_singular : ∀ e ∈ charts, Disjoint e.source singular
  exists_chart : ∀ x ∉ singular, ∃ e ∈ charts, x ∈ e.source
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c
  prongs : ∀ q : Sbar, q ∈ ι '' singular ∪ (Set.range ι)ᶜ →
    ∃ (p : ℕ) (h : OpenPartialHomeomorph Sbar ℂ), 1 ≤ p ∧ (q ∈ ι '' singular → 3 ≤ p) ∧
      q ∈ h.source ∧ h q = 0 ∧ ∀ e ∈ charts, ∀ x ∈ e.source, ι x ∈ h.source →
        ∃ a : ℂ, ∀ᶠ w in 𝓝 x, (e w - a) ^ 2 = h (ι w) ^ p

/-- The homeomorphism `φ` preserves the singular set and both foliations of the pair `F`,
multiplying one transverse measure by `c` and the other by `c⁻¹`: in natural coordinates it is
`(x, y) ↦ (± c x + a, ± c⁻¹ y + b)`. -/
def TransverseMeasuredFoliations.IsStretchedBy {ι : S → Sbar}
    (F : TransverseMeasuredFoliations ι) (φ : S ≃ₜ S) (c : ℝ) : Prop :=
  φ '' F.singular = F.singular ∧
    ∀ e ∈ F.charts, ∀ e' ∈ F.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
      ∃ (σ τ : ℤˣ) (a b : ℝ), ∀ᶠ w in 𝓝 x,
        (e' (φ w)).re = (σ : ℤ) * c * (e w).re + a ∧
          (e' (φ w)).im = (τ : ℤ) * c⁻¹ * (e w).im + b

/-- The homeomorphism `φ` of the marked surface `Σ = (Sbar, P)` is a pseudo-Anosov
homeomorphism: `ι : S → Sbar` presents `S` as the closed surface `Sbar` less the finite set `P`,
and for some stretch factor `c > 1` and some transverse pair of measured foliations on `Σ` the
map `φ` multiplies the transverse measure of one by `c` and that of the other by `c⁻¹`.

See more: bmw-thurston-s-theorem p.3
Convention: a homeomorphism of Σ is given by its restriction φ to S = Sbar ∖ P, which may permute the punctures; which foliation is called stable does not matter, the condition being symmetric; on the torus this includes the linear Anosov maps; surfaces are connected and orientable. -/
def IsPseudoAnosovMap (ι : S → Sbar) (φ : S ≃ₜ S) : Prop :=
  (∃ g n : ℕ, IsPuncturedSurface ι g n) ∧
    ∃ (c : ℝ) (F : TransverseMeasuredFoliations ι), 1 < c ∧ F.IsStretchedBy φ c

end Surface
