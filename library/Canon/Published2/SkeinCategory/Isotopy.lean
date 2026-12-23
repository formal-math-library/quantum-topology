/-
Isotopies of coloured ribbon graphs in a thickened surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data

/-!
# Isotopies of coloured ribbon graphs in a thickened surface

An isotopy of coloured ribbon graphs moves a coloured ribbon graph in the thickened surface, with
fixed ends, and keeps its splitting into ribbons, annuli and coupons, the directions and colours.

## Main definitions

* `Published2.SkeinCategory.IsIsotopy`: a family of diagrams is an isotopy.
* `Published2.SkeinCategory.Isotopic`: an isotopy leads from one diagram to another.
-/

open CategoryTheory FurtherNotions.RibbonGraphB.SurfaceDiagram RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace Published2.SkeinCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The coloured ribbon diagrams `E t` over the surface `U`, from `X` to `Y`, form an **isotopy** of
coloured ribbon graphs for the times `t ∈ [0, 1]`: they are diagrams of one coloured ribbon graph,
and the points and the framings of its ribbons and the points of its coupons are smooth functions of
the time and the parameter.

The ends stay at the framed points of `X` and `Y`, and the splitting into ribbons, annuli and
coupons, the attachments, the directions and the colours do not change. A ribbon may slide along the
base of a coupon to which it is attached.

See more: bbc-spin-modular-categories p.11
Convention: the isotopy moves the graph smoothly, without moving the space around it; the values of `E` at times outside `[0, 1]` do not matter. -/
def IsIsotopy (E : ℝ → SurfaceDiagram U X Y) : Prop :=
  ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C) (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
    (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ),
    (∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (γ r z).1) (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z => (γ r z).2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ r, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun z => (⟨(γ r z).1, ((ν r z).1, (ν r z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
        (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z => (ν r z).2.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (κ c z).1) (Icc 0 1 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z => (κ c z).2) (Icc 0 1 ×ˢ univ)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, data (E t) = dataAt x γ ν κ t

/-- Two coloured ribbon diagrams `F` and `F'` over the surface `U`, from `X` to `Y`, are
**isotopic** in one step: there is an isotopy of coloured ribbon graphs which is `F` at the time `0`
and `F'` at the time `1`.

See more: bbc-spin-modular-categories p.11
Convention: the numbering of the ribbons and coupons and their parametrisations belong to a diagram, so a renumbering is not a step. -/
def Isotopic (F F' : SurfaceDiagram U X Y) : Prop :=
  ∃ E : ℝ → SurfaceDiagram U X Y, IsIsotopy E ∧ E 0 = F ∧ E 1 = F'

end Published2.SkeinCategory
