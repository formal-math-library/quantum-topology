/-
Isotopies of coloured ribbon graphs in a thickened surface, after Turaev, Quantum invariants of
knots and 3-manifolds, Section I.2.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.RibbonGraph.Isotopy

/-!
# Isotopies of ribbon graphs in a thickened surface

An isotopy of ribbon graphs moves a ribbon graph in `U × [0, 1]`, where `U` is an oriented surface,
and keeps it a ribbon graph: at every time its annuli, bands and coupons are those of the first
graph, with their directions, their colours and their attachments, and its ends on the bottom and
the top stay where they are. The ribbons may slide along the bases of the coupons, but they do not
pass each other.

The graphs are the coloured ribbon diagrams `RibbonGraphB.SurfaceDiagram` over `U`. An isotopy is
given by the curves and the framings of the ribbons and by the squares of the coupons, which depend
smoothly on the time and the parameter together.

## Main definitions

* `Published5.IsRibbonIsotopy`: a family of ribbon diagrams over a surface is an isotopy.
* `Published5.RibbonIsotopyStep`: an isotopy leads from one ribbon diagram to another.
* `Published5.RibbonIsotopic`: two ribbon diagrams over a surface are isotopic.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace RibbonGraphB
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Published5

open FurtherNotions FurtherNotions.CouponTurn FurtherNotions.RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The coloured ribbon diagrams `D t`, for the times `t ∈ [0, 1]`, all with the bottom `A` and the
top `B`, form **an isotopy of coloured ribbon graphs** in the thickened surface `U × [0, 1]`: there
are one coloured ribbon graph `Γ` and curves `γ`, framings `ν` and squares `κ` for its ribbons and
coupons, smooth in the time and the parameter together, such that `D t` is `Γ` placed by the
curves, framings and squares of the time `t`.

So the splitting into annuli, bands and coupons, the directions and the colours do not change, and
the free ends of the bands stay where they are. The numbers and the parameters of the ribbons and
coupons are carried along. -/
def IsRibbonIsotopy (D : unitInterval → SurfaceDiagram U A B) : Prop :=
  ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C) (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
    (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ),
    (∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (γ r) (Icc 0 1 ×ˢ univ) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun p => (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun p => (ν r p).2.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (κ c) (Icc 0 1 ×ˢ univ)) ∧
    ∀ t : unitInterval, (D t).data =
      ⟨Γ, x, fun r s => γ r (t, s), fun r s => ν r (t, s), fun c q => κ c (t, q)⟩

/-- An isotopy of coloured ribbon graphs in the thickened surface `U × [0, 1]` leads from the
diagram `S` to the diagram `S'`. -/
def RibbonIsotopyStep (S S' : SurfaceDiagram U A B) : Prop :=
  ∃ D : unitInterval → SurfaceDiagram U A B, IsRibbonIsotopy D ∧ D 0 = S ∧ D 1 = S'

/-- Two coloured ribbon diagrams over the surface `U`, with the same bottom and the same top, are
**isotopic**: isotopies in succession lead from the one to the other. A ribbon graph is a surface,
so the numbers and the parameters of its ribbons and coupons do not count.

See more: bbc-spin-modular-categories p.12
See more: bbc-spin-modular-categories p.11
See more: cooke-excision-skein-categories p.5
Convention: the source's strip `ℝ² × [0, 1]` is the case of the plane, here `U` is an open subset of an oriented surface; annuli and bands are given by their framed cores, coupons by squares that point upwards, and the isotopy is smooth in these; a coupon is taken with all parameters that keep its two bases, each from left to right; an isotopy may move the whole graph, not only a part in a 3-ball. -/
def RibbonIsotopic (S S' : SurfaceDiagram U A B) : Prop :=
  Relation.EqvGen (fun T T' : SurfaceDiagram U A B =>
    forgetParameters T.figure = forgetParameters T'.figure ∨ RibbonIsotopyStep T T') S S'

end Published5

end
