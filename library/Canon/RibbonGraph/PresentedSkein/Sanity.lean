import Canon.RibbonGraph.PresentedSkein
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkein
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinPlane
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinSquare
import Canon.Lemmas.RibbonGraph.Surface.PresentedSkeinValue
import Canon.Lemmas.RibbonDiagram.FigureDiagram

/-!
# Tests for the skein category of a presented ribbon category

* Objects: a single framed point is an object exactly when its colour is a generating colour
  and it is directed upwards; the boundary with no point is an object for every set of
  generating colours, and the only one when there is no generating colour; when every colour
  is generating, the objects are the boundaries directed upwards.
* Diagrams: the vertical ribbon over a framed point is a diagram of the category exactly when
  its colour is generating; being coloured by generating colours is read on the figure of a
  diagram, is kept by isotopies and by stacks, and forces the colours of the two ends to be
  generating; a diagram of vertical ribbons is coloured as its boundary is.
* The relations: isomorphic diagrams give one morphism, the composite of two is each of their
  stacks, vertical ribbons are identities and every object has them, and a linear combination
  of diagrams that vanishes in a cube is zero; the vertical ribbon over a framed point is a
  morphism, the identity of the object with that point, exactly when its colour is generating
  and it is directed upwards, and the diagram with no ribbon is the identity of the object
  with no point.
* The shape of the category: its objects are the boundaries coloured by generating colours and
  directed upwards, so that every point of every object has a generating colour and is
  directed upwards; every morphism is a linear combination of composites of diagrams; a
  morphism of the category of diagrams is zero in it exactly when it is a combination of
  composites of relators; in the category of diagrams, two diagrams that give the same morphism
  have coupons of the same colours.
* Functors: values on diagrams that satisfy the relations of isotopy, stacking and vertical
  ribbons extend to a linear functor on the category of diagrams, and a linear functor on that
  category that sends to zero the combinations vanishing in a cube factors through the skein
  category; two linear functors that agree on diagrams are equal; the skein category of a
  presentation maps to the skein category of all colours, and to that of every larger set of
  generating colours, diagram by diagram.
* Composition by stacking: where every two composable diagrams have a stack, the morphisms
  from an object to an object are the linear combinations of the morphisms of single diagrams;
  over the open square of the plane composable diagrams do have stacks, so that there the
  composite of two diagrams is a diagram and the morphisms are combinations of diagrams.
* The value over the plane: for every set of generating colours a linear map takes the drawing
  of an expression between two rows to its value in the coefficients, and a combination of
  drawings is zero exactly when the combination of their values is zero; so the twisted ribbon
  of a colour is a multiple of the identity exactly when the twist of that colour is.
* Values: over the empty surface the identities are not zero; over the plane the twisted
  ribbon and the crossing of a generating colour are the multiples of the identity that the
  twist and the braiding of the colour are; with coefficients in graded lines over the field
  with two elements, the identities and the diagrams without coupons are not zero over every
  surface, and of two diagrams that give the same morphism either both have a coupon coloured
  by zero or neither has.
-/

namespace RibbonGraphB

namespace PresentedSkeinCat

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped _root_.ContDiff Manifold

universe w v u

/-! ### Objects -/

section Objects

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  {G G' : Set C}

/-- A single framed point is an object exactly when its colour is a generating colour and it
is directed upwards. So a point directed downwards is not an object, whatever its colour, and
neither is a point whose colour is not generating. -/
theorem single_isUpwardIn_iff (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceBoundary.single U ξ hξ hv V d).IsUpwardIn G ↔ V ∈ G ∧ d = true :=
  SurfaceBoundary.isUpwardIn_single_iff ξ hξ hv V d

/-- The boundary with no point is an object, for every set of generating colours. -/
theorem empty_isUpwardIn : (SurfaceBoundary.empty U C).IsUpwardIn G :=
  SurfaceBoundary.isUpwardIn_empty U G

/-- Without generating colours the boundary with no point is the only object. -/
theorem isUpwardIn_empty_set_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    X.IsUpwardIn (∅ : Set C) ↔ X.pts = ∅ :=
  SurfaceBoundary.isUpwardIn_empty_set_iff X

/-- When every colour is generating, the objects are the boundaries all of whose points are
directed upwards. -/
theorem isUpwardIn_univ_iff (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    X.IsUpwardIn (Set.univ : Set C) ↔ ∀ a ∈ X.pts, a.2.2 = true :=
  ⟨fun h a ha => (h a ha).2, fun h a ha => ⟨mem_univ _, h a ha⟩⟩

/-- An object for a set of generating colours is an object for every larger set. -/
theorem isUpwardIn_of_subset (h : G ⊆ G') {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (hX : X.IsUpwardIn G) : X.IsUpwardIn G' :=
  hX.mono h

/-- A boundary is an object exactly when each of its points, taken alone, is an object: the
objects are the finite sets of framed points with generating colours, directed upwards. -/
theorem isUpwardIn_iff_forall_mem (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    X.IsUpwardIn G ↔ ∀ a ∈ X.pts, ∀ (h : a.1.proj ∈ U) (hv : a.1.snd ≠ 0),
      (SurfaceBoundary.single U a.1 h hv a.2.1 a.2.2).IsUpwardIn G := by
  constructor
  · intro hX a ha h hv
    exact (SurfaceBoundary.isUpwardIn_single_iff a.1 h hv a.2.1 a.2.2).2 (hX a ha)
  · intro hX a ha
    exact (SurfaceBoundary.isUpwardIn_single_iff a.1 (X.mem_surface a ha)
      (X.framing_ne_zero a ha) a.2.1 a.2.2).1
      (hX a ha (X.mem_surface a ha) (X.framing_ne_zero a ha))

end Objects

/-! ### Diagrams coloured by generating colours -/

section Diagrams

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M} {G G' : Set C}
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The vertical ribbon over a framed point is a diagram of the category exactly when its
colour is a generating colour: a ribbon of another colour is not allowed. -/
theorem vertical_isColouredIn_iff (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).IsColouredIn G ↔ V ∈ G :=
  SurfaceDiagram.isColouredIn_vertical_iff ξ hξ hv V d

/-- The diagram with no ribbon and no coupon is a diagram of the category, for every set of
generating colours. -/
theorem empty_isColouredIn : (SurfaceDiagram.empty (C := C) U).IsColouredIn G :=
  SurfaceDiagram.isColouredIn_empty U G

/-- Being coloured by generating colours is read on the figure of a diagram: the colour of
every point of every ribbon is generating. The coupons are not constrained. -/
theorem isColouredIn_iff_figure (T : SurfaceDiagram U X Y) :
    T.IsColouredIn G ↔ ∀ z ∈ T.figure.1, z.2.2.2 ∈ G :=
  T.isColouredIn_iff_figure

/-- When every colour is generating, every diagram is a diagram of the category. -/
theorem isColouredIn_univ (T : SurfaceDiagram U X Y) : T.IsColouredIn (Set.univ : Set C) :=
  fun _ => mem_univ _

/-- A diagram coloured by a set of generating colours is coloured by every larger set. -/
theorem isColouredIn_of_subset (h : G ⊆ G') {T : SurfaceDiagram U X Y}
    (hT : T.IsColouredIn G) : T.IsColouredIn G' :=
  hT.mono h

/-- Isomorphic diagrams are coloured by generating colours together: an isotopy keeps the
colours of the ribbons. -/
theorem isColouredIn_iff_of_isomorphic {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    T.IsColouredIn G ↔ T'.IsColouredIn G :=
  h.isColouredIn_iff

/-- A stack of two diagrams coloured by generating colours is coloured by generating
colours. -/
theorem isColouredIn_of_isStack {F : SurfaceDiagram U X Y} {F' : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack F' H) (hF : F.IsColouredIn G)
    (hF' : F'.IsColouredIn G) : H.IsColouredIn G :=
  h.isColouredIn hF hF'

/-- A diagram of vertical ribbons over a boundary is coloured by generating colours exactly
when the colours of the points of the boundary are generating. -/
theorem isColouredIn_iff_of_isVertical {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    E.IsColouredIn G ↔ ∀ a ∈ X.pts, a.2.1 ∈ G :=
  ⟨fun hE _ ha => hE.colour_mem false ha, fun hX => h.isColouredIn hX⟩

/-- The two ends of a diagram coloured by generating colours have generating colours: each
point of its bottom and of its top carries the colour of the ribbon that ends there. -/
theorem boundary_colour_mem {T : SurfaceDiagram U X Y} (h : T.IsColouredIn G) :
    (∀ a ∈ X.pts, a.2.1 ∈ G) ∧ ∀ a ∈ Y.pts, a.2.1 ∈ G :=
  ⟨fun _ ha => h.colour_mem false ha, fun _ ha => h.colour_mem true ha⟩

end Diagrams

/-! ### The skein category of the presentation -/

section Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {U : Opens M} {G : Set C} {X Y Z : PresentedQuiver U G}

/-! ### The relations -/

/-- Isotopy: isomorphic diagrams give the same morphism of the skein category of the
presentation. -/
theorem isomorphic_relation {T T' : X ⟶ Y} (h : T.1.Isomorphic T'.1) :
    homMk k hθ T = homMk k hθ T' :=
  homMk_eq_of_isomorphic k hθ h

/-- Composition is stacking: the composite of the morphisms of two diagrams is the morphism of
each of their stacks, the first diagram below the second. -/
theorem stack_relation {F : X ⟶ Y} {F' : Y ⟶ Z} {H : X ⟶ Z} (h : F.1.IsStack F'.1 H.1) :
    homMk k hθ F ≫ homMk k hθ F' = homMk k hθ H :=
  homMk_comp_homMk k hθ h

/-- Identities are vertical ribbons: a diagram of vertical ribbons over an object gives the
identity of that object. -/
theorem vertical_relation {E : X ⟶ X} (h : E.1.IsVertical) : homMk k hθ E = 𝟙 (obj k hθ X) :=
  homMk_eq_id k hθ h

/-- The local relations: a linear combination of diagrams coloured by generating colours that
vanishes in a cube, the values of the functor of Reshetikhin and Turaev on the parts inside the
cube cancelling, is zero in the skein category of the presentation. -/
theorem cube_relation {n : ℕ} (c : Fin n → k) (T : Fin n → (X ⟶ Y))
    (h : SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).1) :
    ∑ i, c i • homMk k hθ (T i) = 0 :=
  sum_smul_homMk_eq_zero k hθ c T h

/-- Every object has its identity drawn: over every object there is a diagram of vertical
ribbons coloured by generating colours, and its morphism is the identity. -/
theorem exists_isVertical (X : PresentedQuiver U G) :
    ∃ E : X ⟶ X, E.1.IsVertical ∧ homMk k hθ E = 𝟙 (obj k hθ X) := by
  obtain ⟨E, hE⟩ := X.exists_isVertical
  exact ⟨E, hE, homMk_eq_id k hθ hE⟩

/-- Over every oriented surface there are objects and morphisms: the vertical ribbon of a
generating colour over a framed point, directed upwards, is the identity of the object with
that single point. -/
theorem vertical_ribbon_eq_id (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) {V : C} (hV : V ∈ G) :
    ∃ (hX : (SurfaceBoundary.single U ξ hξ hv V true).IsUpwardIn G)
      (hc : (SurfaceDiagram.vertical U ξ hξ hv V true).IsColouredIn G),
      homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩)
          ⟨SurfaceDiagram.vertical U ξ hξ hv V true, hc⟩ = 𝟙 (obj k hθ ⟨_, hX⟩) := by
  have hX := (SurfaceBoundary.isUpwardIn_single_iff (G := G) ξ hξ hv V true).2 ⟨hV, rfl⟩
  have hc := (SurfaceDiagram.isColouredIn_vertical_iff (G := G) ξ hξ hv V true).2 hV
  exact ⟨hX, hc, homMk_eq_id k hθ (X := ⟨_, hX⟩) (E := ⟨_, hc⟩)
    (SurfaceDiagram.isVertical_vertical U ξ hξ hv V true)⟩

/-- Which vertical ribbons are morphisms. The vertical ribbon over a framed point, with the
colour `V` and the direction `d`, is a morphism of the skein category of the presentation, the
identity of the object with that single point, exactly when `V` is a generating colour and `d`
is the direction upwards: a point directed downwards is not an object, whatever its colour,
and neither is a point whose colour is not generating. -/
theorem vertical_ribbon_iff (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (∃ (hX : (SurfaceBoundary.single U ξ hξ hv V d).IsUpwardIn G)
      (hc : (SurfaceDiagram.vertical U ξ hξ hv V d).IsColouredIn G),
      homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩)
          ⟨SurfaceDiagram.vertical U ξ hξ hv V d, hc⟩ = 𝟙 (obj k hθ ⟨_, hX⟩)) ↔
      V ∈ G ∧ d = true := by
  constructor
  · rintro ⟨hX, -, -⟩
    exact (SurfaceBoundary.isUpwardIn_single_iff ξ hξ hv V d).1 hX
  · rintro ⟨hV, rfl⟩
    exact vertical_ribbon_eq_id k hθ ξ hξ hv hV

/-- The diagram with no ribbon and no coupon is a morphism of the skein category of the
presentation, for every set of generating colours: it is the identity of the object with no
point. -/
theorem empty_homMk_eq_id :
    ∃ (hX : (SurfaceBoundary.empty U C).IsUpwardIn G)
      (hc : (SurfaceDiagram.empty (C := C) U).IsColouredIn G),
      homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨SurfaceDiagram.empty U, hc⟩ =
        𝟙 (obj k hθ ⟨_, hX⟩) :=
  ⟨SurfaceBoundary.isUpwardIn_empty U G, SurfaceDiagram.isColouredIn_empty U G,
    homMk_empty_eq_id k hθ _ _⟩

/-! ### Objects and morphisms -/

/-- The objects of the skein category of the presentation are the boundaries over the surface
that are coloured by generating colours and directed upwards. -/
theorem obj_injective_and_surjective :
    Function.Injective (obj k hθ (U := U) (G := G)) ∧
      ∀ P : PresentedSkeinCat k hθ U G, ∃ X : PresentedQuiver U G, obj k hθ X = P :=
  ⟨(obj_bijective k hθ).1, (obj_bijective k hθ).2⟩

/-- The points of the objects: every object of the skein category of the presentation is the
object of a boundary each of whose points has a generating colour and is directed upwards. -/
theorem obj_points (P : PresentedSkeinCat k hθ U G) :
    ∃ X : PresentedQuiver U G, obj k hθ X = P ∧ ∀ a ∈ X.1.pts, a.2.1 ∈ G ∧ a.2.2 = true := by
  obtain ⟨X, rfl⟩ := (obj_bijective k hθ).2 P
  exact ⟨X, rfl, X.2⟩

/-- Every morphism of the skein category of the presentation is a linear combination of
composites of morphisms of diagrams coloured by generating colours: a set of morphisms that
contains the identities and zero and is closed under composing with the morphism of a diagram,
under sums and under multiples contains every morphism. -/
theorem hom_mem_of_closed (S : ∀ P Q : PresentedSkeinCat k hθ U G, Set (P ⟶ Q))
    (hid : ∀ P, 𝟙 P ∈ S P P)
    (hcomp : ∀ (P : PresentedSkeinCat k hθ U G) (B Y : PresentedQuiver U G)
      (g : P ⟶ obj k hθ B) (T : B ⟶ Y), g ∈ S P (obj k hθ B) →
        g ≫ homMk k hθ T ∈ S P (obj k hθ Y))
    (hzero : ∀ P Q, (0 : P ⟶ Q) ∈ S P Q)
    (hadd : ∀ (P Q : PresentedSkeinCat k hθ U G) (f g : P ⟶ Q), f ∈ S P Q → g ∈ S P Q →
      f + g ∈ S P Q)
    (hsmul : ∀ (P Q : PresentedSkeinCat k hθ U G) (a : k) (f : P ⟶ Q), f ∈ S P Q →
      a • f ∈ S P Q)
    {P Q : PresentedSkeinCat k hθ U G} (f : P ⟶ Q) : f ∈ S P Q := by
  induction f using hom_induction with
  | id P => exact hid P
  | comp_homMk g T ih => exact hcomp _ _ _ g T ih
  | zero P Q => exact hzero P Q
  | add f g hf hg => exact hadd _ _ f g hf hg
  | smul a f hf => exact hsmul _ _ a f hf

/-- The skein category of the presentation imposes the local relations on the category of the
diagrams coloured by generating colours, and nothing more: a morphism of that category is zero
in the skein category exactly when it is a linear combination of composites `a ≫ r ≫ b` of a
relator `r`, a linear combination of diagrams coloured by generating colours that vanishes in
a cube, with morphisms `a` and `b`. -/
theorem proj_map_eq_zero_iff_mem_span {P Q : PresentedRibbonCat k U G} (f : P ⟶ Q) :
    (proj k hθ U G).map f = 0 ↔
      f ∈ Submodule.span k {g : P ⟶ Q | ∃ (A B : PresentedQuiver U G) (n : ℕ)
        (c : Fin n → k) (T : Fin n → (A ⟶ B))
        (a : P ⟶ PresentedRibbonCat.of k A) (b : PresentedRibbonCat.of k B ⟶ Q),
          SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).1) ∧
            g = a ≫ (∑ i, c i • PresentedRibbonCat.homOf k (T i)) ≫ b} := by
  rw [proj_map_eq_zero_iff]
  have e : {g : P ⟶ Q | ∃ (A B : PresentedQuiver U G) (n : ℕ)
        (c : Fin n → k) (T : Fin n → (A ⟶ B))
        (a : P ⟶ PresentedRibbonCat.of k A) (b : PresentedRibbonCat.of k B ⟶ Q),
          SurfaceDiagram.IsCubeRelation k θ c (fun i => (T i).1) ∧
            g = a ≫ (∑ i, c i • PresentedRibbonCat.homOf k (T i)) ≫ b} =
      {g | ∃ r ∈ presentedSkeinRelators k θ U G, ∃ (a : P ⟶ PresentedRibbonCat.of k r.1)
        (b : PresentedRibbonCat.of k r.2.1 ⟶ Q), g = a ≫ r.2.2 ≫ b} := by
    ext g
    constructor
    · rintro ⟨A, B, n, c, T, a, b, h, rfl⟩
      exact ⟨⟨A, B, ∑ i, c i • PresentedRibbonCat.homOf k (T i)⟩,
        ⟨A, B, n, c, T, h, rfl⟩, a, b, rfl⟩
    · rintro ⟨r, ⟨A, B, n, c, T, h, rfl⟩, a, b, rfl⟩
      exact ⟨A, B, n, c, T, a, b, h, rfl⟩
  rw [e]
  rfl

/-- Every morphism of the skein category of the presentation between two objects is the class
of a morphism of the category of the diagrams coloured by generating colours; over a non-zero
ring of coefficients the morphism of a diagram is not zero in the latter category. -/
theorem exists_proj_map_eq (f : obj k hθ X ⟶ obj k hθ Y) :
    (∃ g : PresentedRibbonCat.of k X ⟶ PresentedRibbonCat.of k Y, (proj k hθ U G).map g = f) ∧
      ∀ [Nontrivial k] (T : X ⟶ Y), PresentedRibbonCat.homOf k T ≠ 0 :=
  ⟨proj_map_surjective k hθ _ _ f, fun _ => Finsupp.single_ne_zero.2 one_ne_zero⟩

omit [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- Before the local relations are imposed, the diagrams are not identified beyond isotopy,
stacking and vertical ribbons: over a non-zero ring of coefficients, two diagrams that give the
same morphism of the category of the diagrams coloured by generating colours have coupons of
the same colours. -/
theorem ribbon_coupon_colours_eq_of_homOf_eq [Nontrivial k] {T T' : X ⟶ Y}
    (h : PresentedRibbonCat.homOf k T = PresentedRibbonCat.homOf k T') :
    Prod.snd '' T.1.figure.2 = Prod.snd '' T'.1.figure.2 :=
  PresentedRibbonCat.coupon_colours_eq_of_homOf_eq k h

/-! ### Functors -/

omit [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The universal property of the category of the diagrams coloured by generating colours:
values on these diagrams, in a linear category, that satisfy the three relations of isotopy,
stacking and vertical ribbons extend to an additive, linear functor on it. -/
theorem ribbon_exists_functor_map_homOf {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (o : PresentedQuiver U G → 𝒟)
    (c : ∀ {X Y : PresentedQuiver U G}, (X ⟶ Y) → (o X ⟶ o Y))
    (h_iso : ∀ {X Y : PresentedQuiver U G} {T T' : X ⟶ Y}, T.1.Isomorphic T'.1 → c T = c T')
    (h_stack : ∀ {X B Y : PresentedQuiver U G} {F : X ⟶ B} {F' : B ⟶ Y} {H : X ⟶ Y},
      F.1.IsStack F'.1 H.1 → c F ≫ c F' = c H)
    (h_vert : ∀ {X : PresentedQuiver U G} {E : X ⟶ X}, E.1.IsVertical → c E = 𝟙 (o X)) :
    ∃ (F : PresentedRibbonCat k U G ⥤ 𝒟) (_ : F.Additive), F.Linear k ∧
      ∀ {X Y : PresentedQuiver U G} (T : X ⟶ Y),
        Arrow.mk (F.map (PresentedRibbonCat.homOf k T)) = Arrow.mk (c T) :=
  ⟨PresentedRibbonCat.lift k o c h_iso h_stack h_vert,
    PresentedRibbonCat.lift_additive k o c h_iso h_stack h_vert,
    PresentedRibbonCat.lift_linear k o c h_iso h_stack h_vert,
    fun {X Y} T => congrArg (Arrow.mk (X := o X) (Y := o Y))
      (PresentedRibbonCat.lift_map_homOf k o c h_iso h_stack h_vert T)⟩

/-- The universal property of the skein category of the presentation: an additive, linear
functor on the category of the diagrams coloured by generating colours that sends to zero
every linear combination of diagrams vanishing in a cube factors through the skein category,
by an additive, linear functor. -/
theorem exists_functor_proj_comp {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (F₀ : PresentedRibbonCat k U G ⥤ 𝒟) [F₀.Additive] [F₀.Linear k]
    (h : ∀ {X Y : PresentedQuiver U G} {n : ℕ} (a : Fin n → k) (T : Fin n → (X ⟶ Y)),
      SurfaceDiagram.IsCubeRelation k θ a (fun i => (T i).1) →
        ∑ i, a i • F₀.map (PresentedRibbonCat.homOf k (T i)) = 0) :
    ∃ (F : PresentedSkeinCat k hθ U G ⥤ 𝒟) (_ : F.Additive), F.Linear k ∧
      proj k hθ U G ⋙ F = F₀ :=
  ⟨desc k hθ F₀ h, desc_additive k hθ F₀ h, desc_linear k hθ F₀ h, proj_comp_desc k hθ F₀ h⟩

/-- Two additive functors on the skein category of the presentation that commute with
multiples and agree on the morphisms of diagrams agree on all morphisms. -/
theorem functor_map_eq_of_homMk {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (F F' : PresentedSkeinCat k hθ U G ⥤ 𝒟) [F.Additive] [F'.Additive] [F.Linear k]
    [F'.Linear k] (hobj : ∀ P, F.obj P = F'.obj P)
    (hmap : ∀ {X Y : PresentedQuiver U G} (T : X ⟶ Y),
      F.map (homMk k hθ T) = eqToHom (hobj _) ≫ F'.map (homMk k hθ T) ≫ eqToHom (hobj _).symm)
    {P Q : PresentedSkeinCat k hθ U G} (f : P ⟶ Q) :
    F.map f = eqToHom (hobj P) ≫ F'.map f ≫ eqToHom (hobj Q).symm := by
  induction f using hom_induction with
  | id P => simp
  | comp_homMk g T ih =>
    rw [Functor.map_comp, Functor.map_comp, ih, hmap T]
    simp
  | zero P Q => simp
  | add f g hf hg => rw [Functor.map_add, Functor.map_add, hf, hg]; simp
  | smul a f hf => rw [Functor.map_smul, Functor.map_smul, hf]; simp

/-- The skein category of a presentation maps to the skein category of all colours,
`RibbonGraphB.SkeinCat`: there is an additive, linear functor that sends an object to the same
boundary and the morphism of a diagram coloured by generating colours to the morphism of the
same diagram. -/
theorem exists_functor_skeinCat :
    ∃ (F : PresentedSkeinCat k hθ U G ⥤ SkeinCat k θ U) (_ : F.Additive), F.Linear k ∧
      (∀ X : PresentedQuiver U G, F.obj (obj k hθ X) = SkeinCat.obj k θ X.1) ∧
      ∀ {X Y : PresentedQuiver U G} (T : X ⟶ Y),
        Arrow.mk (F.map (homMk k hθ T)) = Arrow.mk (SkeinCat.homMk k θ T.1) :=
  ⟨toSkein k hθ U G, toSkein_additive k hθ U G, toSkein_linear k hθ U G, fun _ => rfl,
    fun {X Y} T => congrArg (Arrow.mk (X := SkeinCat.obj k θ X.1) (Y := SkeinCat.obj k θ Y.1))
      (toSkein_map_homMk k hθ T)⟩

/-- A larger set of generating colours: for `G ⊆ G'` there is an additive, linear functor from
the skein category for `G` to the skein category for `G'` that sends an object to the same
boundary and the morphism of a diagram to the morphism of the same diagram. -/
theorem exists_functor_of_subset {G' : Set C} (h : G ⊆ G') :
    ∃ (F : PresentedSkeinCat k hθ U G ⥤ PresentedSkeinCat k hθ U G') (_ : F.Additive),
      F.Linear k ∧
      ∀ {X Y : PresentedQuiver U G} (T : X ⟶ Y) (hX : X.1.IsUpwardIn G')
        (hY : Y.1.IsUpwardIn G') (hT : T.1.IsColouredIn G'),
        Arrow.mk (F.map (homMk k hθ T)) =
          Arrow.mk (homMk k hθ (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) ⟨T.1, hT⟩) :=
  ⟨ofSubset k hθ h, ofSubset_additive k hθ (U := U) h, ofSubset_linear k hθ (U := U) h,
    fun {X Y} T hX hY _ => congrArg
      (Arrow.mk (X := obj k hθ (⟨X.1, hX⟩ : PresentedQuiver U G'))
        (Y := obj k hθ (⟨Y.1, hY⟩ : PresentedQuiver U G')))
      (ofSubset_map_homMk k hθ h T)⟩

/-! ### Composition by stacking -/

/-- Where every two composable diagrams coloured by generating colours have a stack, the
morphisms from an object to an object are the linear combinations of the morphisms of single
diagrams: a composite of diagrams is the morphism of a stack and an identity is the morphism of
the vertical ribbons, so that formal composites add nothing. -/
theorem hom_mem_span_of_exists_isStack
    (hstack : ∀ {X Y Z : PresentedQuiver U G} (F : X ⟶ Y) (F' : Y ⟶ Z),
      ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1) (f : obj k hθ X ⟶ obj k hθ Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => homMk k hθ T) :=
  mem_span_range_homMk_of_exists_isStack k hθ hstack f

omit [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] in
/-- The same before the local relations are imposed: where every two composable diagrams
coloured by generating colours have a stack, the morphisms of the category of these diagrams,
from an object to an object, are the linear combinations of the classes of single diagrams. -/
theorem ribbon_hom_mem_span_of_exists_isStack
    (hstack : ∀ {X Y Z : PresentedQuiver U G} (F : X ⟶ Y) (F' : Y ⟶ Z),
      ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1)
    (f : PresentedRibbonCat.of k X ⟶ PresentedRibbonCat.of k Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => PresentedRibbonCat.homOf k T) :=
  PresentedRibbonCat.mem_span_range_homOf_of_exists_isStack k hstack f

/-- Over the open square of the plane composing is stacking: every two composable diagrams
coloured by generating colours have a stack, which is coloured by generating colours, and the
composite of their morphisms is the morphism of that stack. -/
theorem square_exists_isStack {G : Set C} {X Y Z : PresentedQuiver (C := C) openSquareOpens G}
    (F : X ⟶ Y) (F' : Y ⟶ Z) :
    ∃ H : X ⟶ Z, F.1.IsStack F'.1 H.1 ∧ homMk k hθ F ≫ homMk k hθ F' = homMk k hθ H :=
  exists_homMk_comp_of_square k hθ F F'

/-- Over the open square of the plane the morphisms from an object to an object are the linear
combinations of the morphisms of single ribbon diagrams coloured by generating colours. -/
theorem square_hom_mem_span {G : Set C} {X Y : PresentedQuiver (C := C) openSquareOpens G}
    (f : obj k hθ X ⟶ obj k hθ Y) :
    f ∈ Submodule.span k (Set.range fun T : X ⟶ Y => homMk k hθ T) :=
  mem_span_range_homMk_of_square k hθ f

/-! ### Values -/

/-- Over a non-zero ring of coefficients the skein category of the empty surface is not zero,
for any set of generating colours: the identity of its object is not the zero morphism. -/
theorem bot_id_ne_zero [Nontrivial k] (P : PresentedSkeinCat k hθ (⊥ : Opens M) G) :
    𝟙 P ≠ 0 :=
  id_ne_zero_of_bot k hθ P

/-- The twist relation over the plane. Let `V` be a generating colour on which the twist `θ` is
the multiple `t` of the identity, and let `A` be the boundary over the square with one point of
colour `V`, directed upwards. Over an open subset of the plane that contains the closed unit
square, every diagram from `A` to `A` that draws the ribbon of colour `V` with one full twist
is a diagram of the category, between the object `A`, and its morphism is `t` times the
identity. Such diagrams exist, by `RibbonDiagramB.isDrawn_twist`. -/
theorem twist_eq_smul_id {U : Opens (ℝ × ℝ)} {G : Set C}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {V : C} (hV : V ∈ G) (t : k)
    (ht : θ.hom.app V = t • 𝟙 V) {A : Boundary C}
    (hA : A = RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))) (E : Diagram A A)
    (hE : E.figure = RibbonDiagramB.figure
      (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))) :
    ∃ (hX : (A.toSurface.inclusion hle).IsUpwardIn G)
      (hc : (E.toSurface.inclusion hle).IsColouredIn G),
      homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨E.toSurface.inclusion hle, hc⟩ =
        t • 𝟙 (obj k hθ ⟨_, hX⟩) := by
  subst hA
  have hX := isUpwardIn_boundary_of hle hV
  have hc := isColouredIn_of_figure_eq_paint hle E hV
    (hE.trans (RibbonDiagramB.paint_figure_twist V V true))
  exact ⟨hX, hc, homMk_twist_eq_smul_id k hθ hU hle V t ht E hE hX hc⟩

/-- The crossing relation over the plane. Let `V` be a generating colour whose braiding with
itself is the multiple `q` of the identity, and let `A` be the boundary over the square with
two points of colour `V`, directed upwards. Over an open subset of the plane that contains the
closed unit square, every diagram from `A` to `A` that draws the crossing of two ribbons of
colour `V` is a diagram of the category, between the object `A`, and its morphism is `q` times
the identity. Such diagrams exist, by `RibbonDiagramB.isDrawn_crossing`. -/
theorem crossing_eq_smul_id {U : Opens (ℝ × ℝ)} {G : Set C}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {V : C} (hV : V ∈ G) (q : k)
    (hq : (β_ V V).hom = q • 𝟙 (V ⊗ V)) {A : Boundary C}
    (hA : A = RibbonDiagramB.boundary
      (FreeMonoidalCategory.of (V, true) ⊗ FreeMonoidalCategory.of (V, true)))
    (E : Diagram A A)
    (hE : E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossing
      (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)))) :
    ∃ (hX : (A.toSurface.inclusion hle).IsUpwardIn G)
      (hc : (E.toSurface.inclusion hle).IsColouredIn G),
      homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨E.toSurface.inclusion hle, hc⟩ =
        q • 𝟙 (obj k hθ ⟨_, hX⟩) := by
  subst hA
  have hX := isUpwardIn_boundary_tensor hle hV hV
  have hc := isColouredIn_of_figure_eq_paint hle E hV
    (hE.trans (RibbonDiagramB.paint_figure_crossing V V true true))
  exact ⟨hX, hc, homMk_crossing_eq_smul_id k hθ hU hle V q hq E hE hX hc⟩

/-! ### Evaluation at the plane -/

/-- The evaluation of the plane in the coefficients: for every set of generating colours and two
rows whose boundaries are objects, a linear map on the morphisms between them takes the morphism
of every drawing of an expression to the value of the expression under the functor of Reshetikhin
and Turaev. So the local relations identify no two drawings of different values. -/
theorem plane_exists_evaluation {G : Set C} {A B : FreeMonoidalCategory (C × Bool)}
    (hA : ((RibbonDiagramB.boundary A).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)
    (hB : ((RibbonDiagramB.boundary B).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G) :
    ∃ L : (obj k hθ ⟨_, hA⟩ ⟶ obj k hθ ⟨_, hB⟩) →ₗ[k]
        (RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj B),
      ∀ (D : RibbonDiagramB C A B)
        (E : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B)),
        E.figure = RibbonDiagramB.figure D →
          ∀ hc : (E.toSurface.inclusion
              (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsColouredIn G,
            L (homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc⟩) =
              RibbonDiagramB.eval θ D :=
  exists_linearMap_eval k hθ hA hB

/-- Over the plane the relations between drawings are those of the coefficients, neither more nor
fewer: a linear combination of drawings coloured by generating colours is zero in the skein
category of the presentation exactly when the same combination of their values is zero. -/
theorem plane_relation_iff {G : Set C} {A B : FreeMonoidalCategory (C × Bool)}
    (hA : ((RibbonDiagramB.boundary A).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)
    (hB : ((RibbonDiagramB.boundary B).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)
    {n : ℕ} (c : Fin n → k) (D : Fin n → RibbonDiagramB C A B)
    (E : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (hc : ∀ i, ((E i).toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsColouredIn G) :
    ∑ i, c i • homMk k hθ (X := ⟨_, hA⟩) (Y := ⟨_, hB⟩) ⟨_, hc i⟩ = 0 ↔
      ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 :=
  sum_smul_homMk_drawing_eq_zero_iff k hθ hA hB c D E hE hc

/-- The twist is not lost: over the plane the ribbon of a generating colour `V` with one full
twist is `t` times the identity exactly when the twist `θ` at `V` is `t` times the identity. -/
theorem plane_twist_eq_smul_id_iff {G : Set C} {V : C} (hV : V ∈ G) (t : k)
    (E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))))
    (hE : E.figure = RibbonDiagramB.figure
      (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))) :
    ∃ (hX : ((RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))).toSurface.inclusion
        (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsUpwardIn G)
      (hc : (E.toSurface.inclusion
        (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsColouredIn G),
      (homMk k hθ (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩) ⟨_, hc⟩ = t • 𝟙 (obj k hθ ⟨_, hX⟩) ↔
        θ.hom.app V = t • 𝟙 V) := by
  have hX := isUpwardIn_boundary_of (G := G) (U := (⊤ : Opens (ℝ × ℝ))) le_top hV
  have hc := isColouredIn_of_figure_eq_paint (U := (⊤ : Opens (ℝ × ℝ))) le_top E hV
    (hE.trans (RibbonDiagramB.paint_figure_twist V V true))
  refine ⟨hX, hc, fun h => ?_,
    fun ht => homMk_twist_eq_smul_id k hθ (U := (⊤ : Opens (ℝ × ℝ))) (fun _ _ => trivial) le_top
      V t ht E hE hX hc⟩
  obtain ⟨L, hL⟩ := exists_linearMap_eval k hθ hX hX
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C) (FreeMonoidalCategory.of (V, true))
  have hvert : (I.toSurface.inclusion
      (le_top : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)))).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion _ ((Diagram.isVertical_toSurface_iff I).2 hI)
  have hcI := hvert.isColouredIn (G := G) fun a ha => (hX a ha).1
  have e := congrArg L h
  rw [hL _ E hE hc, map_smul,
    ← homMk_eq_id k hθ (X := ⟨_, hX⟩) (E := ⟨_, hcI⟩) hvert, hL _ I hI hcI] at e
  exact e

/-! ### Coefficients in graded lines -/

section Lines

open CategoryTheory.SphericalStructureSanity

variable {Γ : Type} [CommGroup Γ] {ϑ : 𝟭 (Ln (ZMod 2) Γ) ≅ 𝟭 (Ln (ZMod 2) Γ)}
  (hϑ : TensorCat.IsRibbon ϑ)
  {W : Opens M} {L : Set (Ln (ZMod 2) Γ)} {A B : PresentedQuiver W L}

/-- The skein category of a presentation is not zero. Let the coefficients be the lines graded
by a commutative group, over the field with two elements, with any twist and any set of
generating colours. Over every open subset of every oriented surface the identity of every
object is not the zero morphism. -/
theorem lines_id_ne_zero (P : PresentedSkeinCat (ZMod 2) hϑ W L) : 𝟙 P ≠ 0 :=
  id_ne_zero_of_lines hϑ P

/-- With coefficients in graded lines over the field with two elements, the morphism given by
a diagram without coupons, coloured by generating colours, is not zero, over every surface. -/
theorem lines_homMk_ne_zero (T : A ⟶ B) (hT : T.1.graph.coupons = 0) :
    homMk (ZMod 2) hϑ T ≠ 0 :=
  homMk_ne_zero_of_coupons hϑ T hT

/-- The morphism of a diagram remembers the colours of its coupons. With coefficients in graded
lines over the field with two elements, of two diagrams that give the same morphism of the
skein category of the presentation, either both have a coupon coloured by a zero morphism or
neither has. -/
theorem lines_zero_coupon_iff_of_homMk_eq {T T' : A ⟶ B}
    (h : homMk (ZMod 2) hϑ T = homMk (ZMod 2) hϑ T') :
    (∃ c, T.1.colouring.coupon c = 0) ↔ ∃ c, T'.1.colouring.coupon c = 0 :=
  exists_coupon_eq_zero_iff_of_homMk_eq hϑ h

/-- The twist relation for graded lines. Over an open subset of the plane that contains the
closed unit square, with coefficients in graded lines over the field with two elements and the
identity as twist, the morphism of every diagram that draws the ribbon of a generating colour
with one full twist is the identity, which is not zero. -/
theorem lines_twist_eq_id {U : Opens (ℝ × ℝ)} (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) {g : Ln (ZMod 2) Γ} (hg : g ∈ L) {A : Boundary (Ln (ZMod 2) Γ)}
    (hA : A = RibbonDiagramB.boundary (FreeMonoidalCategory.of (g, true))) (E : Diagram A A)
    (hE : E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (g, true)))) :
    ∃ (hX : (A.toSurface.inclusion hle).IsUpwardIn L)
      (hc : (E.toSurface.inclusion hle).IsColouredIn L),
      homMk (ZMod 2) (θ := Iso.refl (𝟭 (Ln (ZMod 2) Γ))) isRibbon_refl
          (X := ⟨_, hX⟩) (Y := ⟨_, hX⟩)
          ⟨E.toSurface.inclusion hle, hc⟩ = 𝟙 (obj (ZMod 2) _ ⟨_, hX⟩) ∧
        𝟙 (obj (ZMod 2) (θ := Iso.refl (𝟭 (Ln (ZMod 2) Γ))) isRibbon_refl
          (⟨_, hX⟩ : PresentedQuiver U L)) ≠ 0 := by
  obtain ⟨hX, hc, e⟩ := twist_eq_smul_id (ZMod 2)
    (θ := Iso.refl (𝟭 (Ln (ZMod 2) Γ))) isRibbon_refl hU hle hg 1 (by rw [one_smul]; rfl) hA E hE
  rw [one_smul] at e
  exact ⟨hX, hc, e, id_ne_zero_of_lines _ _⟩

end Lines

end Skein

end PresentedSkeinCat

end RibbonGraphB
