/-
Links framed by normal vector fields, and their ribbons.
-/
import Canon.Export.Skein.NormalField
import Canon.Knot.Basic
import Canon.Skein.FramedLink

/-!
# Links framed by normal vector fields

A framed link is given either by disjoint embedded circles with a nowhere tangent vector field or
by disjoint embedded annuli.  The annuli are narrow ribbons along the circles, in the direction
of the field.  This file has the first description, for links in any Hausdorff smooth manifold,
and the relation between the two.

## Main definitions

* `Published2.FramedLinks.IsNormalFraming K ν`: the fields `ν i` along the components frame the
  link `K`.
* `Published2.FramedLinks.IsRibbonOf L ν`: the framed link `L`, made of annuli, is a ribbon of the
  link framed by `ν`.
-/

open scoped Manifold ContDiff

namespace Published2.FramedLinks

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  [IsManifold I ∞ M]

/-- The vector fields `ν i` along the components of the link `K` make it a **framed link**: the
components are disjoint smoothly embedded circles, run through with period `2π`, and each `ν i` is
a smooth periodic field of tangent vectors of `M` along the `i`-th of them that is nowhere tangent
to it.  In particular the field vanishes nowhere.

See more: le-roots-of-unity p.1
Convention: normal means nowhere tangent, no metric being given; the circles are parametrised and numbered; the manifold is any Hausdorff smooth manifold, the source's case being an oriented 3-manifold; no component is allowed. -/
def IsNormalFraming (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M) : Prop :=
  ∀ i, Function.Periodic (ν i) (2 * Real.pi) ∧ Export.IsNormalField I (K i) (ν i)

/-- The framed link `L`, a union of annuli, is a **ribbon** of the link framed by the fields
`ν i`: it is swept out by bands `b i` whose centre lines `s ↦ b i (s, 0)` run once along the
circles of the link and which leave them in the direction of the field, the velocity of
`t ↦ b i (s, t)` at `t = 0` being the vector of the field.

See more: cdm-vassiliev-book p.33
Convention: the ribbon extends to both sides of the link; its width is not fixed; any Hausdorff smooth manifold and any number of components, the source's case being a knot in `ℝ³`. -/
def IsRibbonOf (L : FramedLink I M) (ν : Fin n → ℝ → TangentBundle I M) : Prop :=
  ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    ∀ i s, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(s, 0), (0, 1)⟩ = ν i (2 * Real.pi * s)

end Published2.FramedLinks
