/-
Tests for the disjoint unions of objects and of diagrams of the skein category.
-/
import Canon.Published2.SkeinCategory.DisjointUnion
import Canon.Published2.SkeinCategory.IdentityDiagram

/-!
# Tests for disjoint unions in the skein category

The points of a disjoint union of two diagrams, its ribbons with their directions, framings and
colours, and its coupons are those of the two diagrams. The disjoint union of two identity diagrams
is an identity diagram, and the disjoint union of two stacks is the stack of the disjoint unions.
-/

namespace Published2.SkeinCategory.DisjointUnionSanity

open CategoryTheory TopologicalSpace RibbonGraphB Set
open scoped ContDiff Manifold

universe v u

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

/-- Value. The points of the disjoint union of two objects are the points of both. -/
theorem pts_objectUnion (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
    (h : ∀ a ∈ X.pts, ∀ b ∈ Y.pts, a.1.proj ≠ b.1.proj) :
    (objectUnion X Y h).pts = X.pts ∪ Y.pts :=
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {X Y Z X' Y' Z' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Value. The disjoint union of two diagrams has the coupons of both. -/
theorem coupons_disjointUnion (F : SurfaceDiagram U X Y) (G : SurfaceDiagram U X' Y')
    (h : Disjoint F.support G.support) :
    (disjointUnion F G h).graph.coupons = F.graph.coupons + G.graph.coupons :=
  rfl

/-- Property. A coloured point with its tangent and framing vectors is on the disjoint union of two
diagrams when it is on one of them. -/
theorem figure_disjointUnion (F : SurfaceDiagram U X Y) (G : SurfaceDiagram U X' Y')
    (h : Disjoint F.support G.support) :
    (disjointUnion F G h).figure = F.figure ⊔ G.figure :=
  F.figure_union G h rfl rfl

/-- Property. The set of points of the disjoint union of two diagrams is the union of their sets of
points. -/
theorem support_disjointUnion (F : SurfaceDiagram U X Y) (G : SurfaceDiagram U X' Y')
    (h : Disjoint F.support G.support) :
    (disjointUnion F G h).support = F.support ∪ G.support :=
  F.support_union G h rfl rfl

/-- Example. The disjoint union of the identity diagrams of two objects without a common point is an
identity diagram. -/
theorem isIdentityDiagram_disjointUnion {F : SurfaceDiagram U X X} {G : SurfaceDiagram U Y Y}
    (hF : IsIdentityDiagram F) (hG : IsIdentityDiagram G) (h : Disjoint F.support G.support) :
    IsIdentityDiagram (disjointUnion F G h) := by
  refine (figure_disjointUnion F G h).trans ((congrArg₂ _ hF hG).trans (Prod.ext ?_ ?_))
  · ext z
    constructor
    · rintro (⟨a, ha, hz⟩ | ⟨a, ha, hz⟩)
      · exact ⟨a, Or.inl ha, hz⟩
      · exact ⟨a, Or.inr ha, hz⟩
    · rintro ⟨a, ha | ha, hz⟩
      · exact Or.inl ⟨a, ha, hz⟩
      · exact Or.inr ⟨a, ha, hz⟩
  · exact union_empty _

/-- Property. The disjoint union of two stacks of diagrams is the stack of their disjoint unions. -/
theorem isStack_disjointUnion {F₁ : SurfaceDiagram U X Y} {F₂ : SurfaceDiagram U Y Z}
    {F : SurfaceDiagram U X Z} {G₁ : SurfaceDiagram U X' Y'} {G₂ : SurfaceDiagram U Y' Z'}
    {G : SurfaceDiagram U X' Z'} (hF : F₁.IsStack F₂ F) (hG : G₁.IsStack G₂ G)
    (h₁ : Disjoint F₁.support G₁.support) (h₂ : Disjoint F₂.support G₂.support)
    (h : Disjoint F.support G.support) :
    (disjointUnion F₁ G₁ h₁).IsStack (disjointUnion F₂ G₂ h₂) (disjointUnion F G h) := by
  simp only [SurfaceDiagram.IsStack, figure_disjointUnion, Prod.fst_sup, Prod.snd_sup, hF.1, hF.2,
    hG.1, hG.2, SurfaceFigure.mapSpace, sup_eq_union, image_union]
  exact ⟨union_union_union_comm _ _ _ _, union_union_union_comm _ _ _ _⟩

end Published2.SkeinCategory.DisjointUnionSanity
