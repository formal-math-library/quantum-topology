import Canon.RibbonGraph.InManifold
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Change of colours of ribbon graphs along a monoidal functor

A monoidal functor `F` between monoidal categories with duals carries colourings by the first to
colourings by the second: a ribbon coloured `X` gets the colour `F X`, and a coupon coloured `f`
the morphism `F f`, read through the canonical comparisons of `F` with tensor products and duals.
For a ribbon functor this is the map which induces the map of skein modules.

## Main definitions

* `StandardForms.SkeinBaseChange.dualComparison F X`: the comparison `F (Xᘁ) ≅ (F X)ᘁ`.
* `StandardForms.SkeinBaseChange.mapColouring F col`: the colouring with its colours moved by `F`.
* `StandardForms.SkeinBaseChange.IsRecolouring F T T'`: `T'` is the graph `T` recoloured by `F`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe v u v' u'

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The canonical comparison of the image of a dual with the dual of the image: both are duals
of `F X`, and this is the one isomorphism compatible with the two evaluations. -/
def dualComparison (X : C) : F.obj Xᘁ ≅ (F.obj X)ᘁ :=
  rightDualIso (Functor.Monoidal.mapExactPairing F X Xᘁ) HasRightDual.exact

/-- The comparison for what one base of a ribbon contributes to a coupon: the identity where
the ribbon points upwards, the comparison of duals otherwise. -/
def legComparison (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool)
    (b : Fin Γ.ribbons × Bool) :
    F.obj (Γ.legColour col below b) ≅ Γ.legColour (fun r => F.obj (col r)) below b :=
  if h : Γ.upward b below = true then
    eqToIso (by rw [legColour, legColour, if_pos h, if_pos h])
  else eqToIso (by rw [legColour, if_neg h]) ≪≫ dualComparison F (col b.1) ≪≫
    eqToIso (by rw [legColour, if_neg h])

/-- The comparison for the bases of ribbons along a base of a coupon. -/
def legsComparison (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (below : Bool) :
    ∀ l : List (Fin Γ.ribbons × Bool), F.obj (tensorList (l.map (Γ.legColour col below))) ≅
      tensorList (l.map (Γ.legColour (fun r => F.obj (col r)) below))
  | [] => (Functor.Monoidal.εIso F).symm
  | [b] => legComparison F Γ col below b
  | b :: b' :: l => (Functor.Monoidal.μIso F _ _).symm ≪≫
      (legComparison F Γ col below b ⊗ᵢ legsComparison Γ col below (b' :: l))

/-- The colouring with ribbons coloured by the images of their colours and coupons by the images
of their colours, conjugated by the comparisons of `F`. -/
def mapColouring {Γ : RibbonGraphB} (col : Γ.Colouring C) : Γ.Colouring D where
  ribbon r := F.obj (col.ribbon r)
  coupon c := (legsComparison F Γ col.ribbon (!false) (Γ.legs c false)).inv ≫
    F.map (col.coupon c) ≫ (legsComparison F Γ col.ribbon (!true) (Γ.legs c true)).hom

/-- A closed diagram recoloured by `F`: the same curves, framings and squares. -/
def mapDiagram (d : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    Diagram (Boundary.empty : Boundary D) Boundary.empty :=
  { d with
    colouring := mapColouring F d.colouring
    boundary_covered := fun top a ha => by cases top <;> simp [Boundary.empty] at ha
    free_end := fun b hb => by
      obtain ⟨top, a, ha, -⟩ := d.free_end b hb
      cases top <;> simp [Boundary.empty] at ha }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- A drawing recoloured by `F`. -/
def mapDrawing (P : InManifold.Drawing C o) : InManifold.Drawing D o :=
  ⟨(mapDiagram F P.diagram, P.nhd, P.chart), P.2⟩

/-- The ribbon graph `T'` is the ribbon graph `T` **recoloured by the monoidal functor `F`**:
both are empty, or some drawing of `T` draws `T'` after every ribbon colour `X` is replaced by
`F X` and every coupon colour `f` by `F f` composed with the canonical comparisons
`F (V₁ ⊗ ⋯ ⊗ Vₙ) ≅ F V₁ ⊗ ⋯ ⊗ F Vₙ` and `F (Xᘁ) ≅ (F X)ᘁ`.

For a ribbon functor `F` the skein classes of `T'` give the map of skein modules induced by `F`.

See more: standard textbooks
Convention: stated as a relation between graphs, as a graph is its image in the manifold and a drawing is not part of it; the functor is monoidal with invertible comparisons, and nothing is asked of braidings or twists. -/
def IsRecolouring (T : InManifold C o) (T' : InManifold D o) : Prop :=
  (T.carrier = ∅ ∧ T'.carrier = ∅) ∨
    ∃ P : InManifold.Drawing C o, P.graph = T ∧ (mapDrawing F P).graph = T'

end StandardForms.SkeinBaseChange

end
