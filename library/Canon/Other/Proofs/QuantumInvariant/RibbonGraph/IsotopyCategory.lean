import Canon.Other.Proofs.Category.LinearExtension
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.Drawing
import Mathlib.CategoryTheory.Category.Cat

/-!
# The category of isotopy classes of ribbon graphs over a surface

Finite sets of framed coloured points of a surface are the objects and ribbon diagrams up to
isotopy the morphisms, composed by stacking. The category is presented by the diagrams as
generators; formal combinations make it linear.

## Main definitions

* `Canon.SkeinDiagram.Relation`: isotopy, stacking and vertical lines.
* `Canon.RibbonIsotopyCategory`: isotopy classes of ribbon diagrams.
* `Canon.RibbonDiagramCategory`: formal combinations of isotopy classes of ribbon diagrams.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon

universe u v w t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace SkeinDiagram

/-- A diagram as a word of one letter. -/
abbrev pathOf {X Y : SkeinObject V I S} (T : SkeinDiagram X Y) :
    (Paths.of (SkeinObject V I S)).obj X ⟶ (Paths.of (SkeinObject V I S)).obj Y :=
  (Paths.of (SkeinObject V I S)).map (X := X) (Y := Y) T

/-- The relations that present the category of ribbon diagrams on the words of diagrams: isotopic
diagrams are one morphism, a diagram that stacks two others is their composite, and vertical lines
are the identity. -/
def Relation : HomRel (Paths (SkeinObject V I S)) := fun X Y p q =>
  (∃ T T' : SkeinDiagram X Y, T.IsIsotopic T' ∧ p = pathOf T ∧ q = pathOf T') ∨
  (∃ (Z : SkeinObject V I S) (T : SkeinDiagram X Z) (T' : SkeinDiagram Z Y)
    (U : SkeinDiagram X Y), T.IsStack T' U ∧ p = pathOf T ≫ pathOf T' ∧ q = pathOf U) ∨
  ∃ (h : X = Y) (T : SkeinDiagram X X),
    T.IsVerticalLines ∧ p = pathOf T ≫ eqToHom h ∧ q = eqToHom h

namespace Relation

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams are related. -/
theorem isotopy {X Y : SkeinObject V I S} {T T' : SkeinDiagram X Y} (h : T.IsIsotopic T') :
    Relation (pathOf T) (pathOf T') :=
  .inl ⟨T, T', h, rfl, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A composite of two diagrams is related to a stack of them. -/
theorem stack {X Y Z : SkeinObject V I S} {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z}
    {U : SkeinDiagram X Z} (h : T.IsStack T' U) :
    Relation (pathOf T ≫ pathOf T') (pathOf U) :=
  .inr (.inl ⟨Y, T, T', U, h, rfl, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- Vertical lines are related to the identity. -/
theorem identity {X : SkeinObject V I S} {T : SkeinDiagram X X} (h : T.IsVerticalLines) :
    Relation (pathOf T) (𝟙 _) :=
  .inr (.inr ⟨rfl, T, h, (Category.comp_id _).symm, rfl⟩)

omit [FiniteDimensional ℝ E] in
/-- What holds of the three kinds of relation holds of every relation. -/
@[cases_eliminator]
theorem casesOn' {motive : ∀ (A B : Paths (SkeinObject V I S)) (p q : A ⟶ B), Relation p q → Prop}
    {A B : Paths (SkeinObject V I S)} {p q : A ⟶ B} (r : Relation p q)
    (isotopy : ∀ {X Y : SkeinObject V I S} {T T' : SkeinDiagram X Y} (h : T.IsIsotopic T'),
      motive _ _ _ _ (Relation.isotopy h))
    (stack : ∀ {X Y Z : SkeinObject V I S} {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z}
      {U : SkeinDiagram X Z} (h : T.IsStack T' U), motive _ _ _ _ (Relation.stack h))
    (identity : ∀ {X : SkeinObject V I S} {T : SkeinDiagram X X} (h : T.IsVerticalLines),
      motive _ _ _ _ (Relation.identity h)) :
    motive A B p q r := by
  obtain ⟨T, T', h, rfl, rfl⟩ | ⟨Z, T, T', U, h, rfl, rfl⟩ | ⟨e, T, h, hp, rfl⟩ := r
  · exact isotopy h
  · exact stack h
  · subst e
    obtain rfl : p = pathOf T := hp.trans (Category.comp_id _)
    exact identity h

end Relation

end SkeinDiagram

/-- Isotopy classes of coloured ribbon graphs of the surface `S`: an object is a finite set of
framed coloured directed points of `S`, a morphism an isotopy class of ribbon diagrams in
`S × [0, 1]`, and composition is stacking. It is the category whose morphisms span those of
`RibbonDiagramCategory`.


-/
abbrev RibbonIsotopyCategory (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V] (I : ModelWithCorners ℝ E H) (S : Type w) [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] : Type _ :=
  CategoryTheory.Quotient (SkeinDiagram.Relation (I := I) (S := S) (V := V))

namespace RibbonIsotopyCategory

/-- The category structure: words of diagrams modulo the relations, composed by concatenation. -/
instance : Category (RibbonIsotopyCategory V I S) := CategoryTheory.Quotient.category _

/-- A set of points as an object of the category of isotopy classes. -/
def obj (X : SkeinObject V I S) : RibbonIsotopyCategory V I S :=
  (Quotient.functor _).obj ((Paths.of (SkeinObject V I S)).obj X)

/-- The isotopy class of a ribbon diagram. -/
def mk {X Y : SkeinObject V I S} (T : SkeinDiagram X Y) : obj X ⟶ obj Y :=
  (Quotient.functor _).map (SkeinDiagram.pathOf T)

end RibbonIsotopyCategory

/-- The category of coloured ribbon graphs of the surface `S` with coefficients in `k`: an object
is a finite set of framed coloured directed points of `S`, a morphism a formal `k`-linear
combination of isotopy classes of ribbon diagrams in `S × [0, 1]` between such sets, and
composition is stacking, extended bilinearly.


-/
noncomputable abbrev RibbonDiagramCategory (k : Type t) [CommRing k] (V : Type u)
    [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] (I : ModelWithCorners ℝ E H)
    (S : Type w) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] : Cat where
  α := LinearExtension k (RibbonIsotopyCategory V I S)
  str := LinearExtension.category k

namespace RibbonDiagramCategory

/-- The category structure: formal combinations, composed bilinearly. -/
instance (k : Type t) [CommRing k] : Category (RibbonDiagramCategory k V I S) :=
  (RibbonDiagramCategory k V I S).str

/-- A set of points as an object of the category of ribbon graphs.

-/
def obj (k : Type t) [CommRing k] (X : SkeinObject V I S) : RibbonDiagramCategory k V I S :=
  ⟨RibbonIsotopyCategory.obj X⟩

/-- The morphism of a ribbon diagram: its isotopy class with coefficient one.


-/
def mk (k : Type t) [CommRing k] {X Y : SkeinObject V I S} (T : SkeinDiagram X Y) :
    obj k X ⟶ obj k Y :=
  LinearExtension.ofHom (RibbonIsotopyCategory.mk T)

end RibbonDiagramCategory

end Canon

end
