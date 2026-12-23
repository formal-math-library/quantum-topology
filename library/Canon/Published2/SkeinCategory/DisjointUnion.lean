/-
Disjoint unions of objects and of diagrams of the skein category of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Union

/-!
# Disjoint unions in the skein category

Two finite sets of framed, coloured and directed points of a surface that have no point in common
form one object of its skein category, and two coloured ribbon diagrams without a common point form
one diagram between these unions.

## Main definitions

* `Published2.SkeinCategory.objectUnion`: the disjoint union of two objects.
* `Published2.SkeinCategory.disjointUnion`: the disjoint union of two diagrams.

## Main statements

* `Published2.SkeinCategory.proj_ne_of_disjoint`: the ends of two diagrams without a common point
  lie over different points of the surface.
-/

open CategoryTheory TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace Published2.SkeinCategory

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

/-- The **disjoint union** `X ⊔ Y` of two objects of the skein category of the surface `U`: the
framed, coloured and directed points of `X` and those of `Y`, when no point of the surface belongs
to both.

See more: cooke-excision-skein-categories p.10 -/
def objectUnion (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (h : ∀ a ∈ X.pts, ∀ b ∈ Y.pts, a.1.proj ≠ b.1.proj) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C :=
  X.union Y h

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {X Y X' Y' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Two diagrams without a common point end over different points of the surface, at the bottom and
at the top. -/
theorem proj_ne_of_disjoint {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U X' Y'}
    (h : Disjoint F.support G.support) (top : Bool) :
    ∀ a ∈ (if top then Y else X).pts, ∀ b ∈ (if top then Y' else X').pts,
      a.1.proj ≠ b.1.proj := by
  intro a ha b hb e
  obtain ⟨r, -, hr⟩ := F.boundary_covered top a ha
  obtain ⟨r', -, hr'⟩ := G.boundary_covered top b hb
  have hl : ∀ e : Bool, level e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    cases e <;> simp [level]
  refine Set.disjoint_left.1 h (F.strand_mem_support r.1 (hl r.2)) ?_
  rw [hr, e, ← hr']
  exact G.strand_mem_support r'.1 (hl r'.2)

/-- The **disjoint union** `F ⊔ G` of two coloured ribbon diagrams over the surface `U` that have no
point of `M × [0, 1]` in common: the diagram formed by the ribbons and the coupons of both, from the
disjoint union of the bottoms to the disjoint union of the tops.

See more: cooke-excision-skein-categories p.10 -/
def disjointUnion (F : SurfaceDiagram U X Y) (G : SurfaceDiagram U X' Y')
    (h : Disjoint F.support G.support) :
    SurfaceDiagram U (objectUnion X X' (proj_ne_of_disjoint h false))
      (objectUnion Y Y' (proj_ne_of_disjoint h true)) :=
  F.union G h rfl rfl

end Published2.SkeinCategory
