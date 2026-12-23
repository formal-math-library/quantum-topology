import Canon.RibbonGraph.Skein
import Canon.Lemmas.Checks.RibbonGraph.AnnulusLoop
import Canon.Lemmas.Checks.SkeinCategory.Morphisms
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Surface.AnnulusTurn
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.Universal
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.Empty
import Canon.Lemmas.RibbonGraph.Surface.MotionFamily
import Canon.Lemmas.RibbonGraph.Surface.Skein
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.RibbonGraph.Surface.SkeinSquare
import Canon.Lemmas.RibbonGraph.Surface.SkeinWeight
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.Bordered
import Canon.Lemmas.FurtherNotions.BorderedSurface.Disc
import Canon.Lemmas.FurtherNotions.RibbonGraph.CubeIsotopy
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Invariance
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.FigureDiagram
import Canon.Published5.RibbonIsotopy.Sanity
import Canon.RibbonGraph.Isotopy.Sanity

/-!
# Tests for the category of ribbon diagrams and the skein category of an oriented surface

* Isotopy: being isomorphic is an equivalence relation; it is being joined by a finite list of
  diagrams, each carried to the next, or obtained from the next, by one isotopy, a motion of space
  or a smooth family of diagrams; a motion of space is the identity outside a compact set, and
  isotopies keep the colours of ribbons and coupons. Over the open square of the plane diagrams are
  isomorphic exactly when the diagrams over the square are, and over a Hausdorff surface exactly
  when isotopies in the sense of `Published5.RibbonIsotopic` join them, or those of
  `RibbonGraphB.DiagramIn`, which are fixed outside a ball. A coupon pushed aside is isomorphic to
  the coupon in its first place and is another diagram; the parameters of coupons do not matter, so
  a ribbon may slide along the base of its coupon, and it may bend away from the coupon, which no
  motion of space does; a coupon is not isomorphic to the empty diagram, nor the ribbon with a full
  turn of its framing to the vertical ribbon.
* The category of ribbon diagrams: its three relations, with the two halves in which a composite is
  stacked and the vertical ribbon over a framed point; the parameters of coupons do not count, and a
  ribbon may slide along the base of its coupon; its objects are the boundaries and its morphisms
  the linear combinations of composites of diagrams, composed bilinearly; every boundary has a
  diagram of vertical ribbons, and every two composable diagrams have a stack, over every surface,
  so the morphisms are the linear combinations of single diagrams, and over a Hausdorff surface the
  isomorphism classes of diagrams are a basis of them; values on diagrams that satisfy the three
  relations extend to one linear functor; over a non-zero ring the morphisms of diagrams are not
  zero and determine the colours of the coupons; an inclusion of surfaces induces a functor; over
  the open square of the plane it is the category of ribbon diagrams over the square.
* Surfaces with compact boundary, as the closed disc: isotopy classes of diagrams and the category
  of ribbon diagrams are those of the interior.
* The relations between the morphisms of diagrams in the skein category: isomorphic diagrams
  give one morphism, the composite of two is each of their stacks, vertical ribbons are
  identities, and a linear combination of diagrams that vanishes in a cube is zero, which needs
  a ribbon structure; the cube keeps the orientation, and the diagrams cross its boundary only
  through the bottom and the top, by vertical ribbons; the combination of the values in the cube
  is the same for isotopic expressions and for expressions with one drawing in the cube; a
  diagram of the cube that deforms with fixed ends into a drawing gives the morphism of that
  drawing; over every surface, isotopies inside a cube that let ribbons slide along the bases of
  coupons do not change a morphism; over every surface the vertical ribbon over a framed point is
  an identity; a smooth deformation through ribbon diagrams with fixed ends changes nothing, even
  if the ribbons slide along the coupons.
* The shape of the skein category: its objects are the boundaries, every morphism is a linear
  combination of composites of diagrams, and a morphism of the category of ribbon diagrams is
  zero in it exactly when it is a combination of composites of relators; over every surface the
  morphisms are the linear combinations of single diagrams, and over a Hausdorff surface these
  modulo isotopy and the relations in cubes, so that the endomorphisms of the empty boundary are
  the skein algebra.
* Functors: a linear functor out of the category of ribbon diagrams whose values on diagrams
  satisfy the cube relation factors through the skein category, and linear functors out of the
  skein category are determined by their values on objects and diagrams; an inclusion of
  surfaces induces a functor; the category of ribbon diagrams over the square maps onto the
  skein category of the open square of the plane; a disjoint union of surfaces has the tensor
  product of the skein categories.
* Values: over the empty surface the identities are not zero; over the plane, if the braiding of
  a colour with itself is a multiple of the identity, the crossing of two ribbons of that
  colour is that multiple of the identity, and likewise for the twist.
* Values in the cube, for arbitrary coefficients: equal drawings have equal values, so the
  expressions drawn inside a cube may be chosen freely; over the plane the skein
  category is equivalent to the coefficients, a diagram cancels itself,
  coupons compose and add as their colours do, a drawn expression is its value, the unknot is
  the dimension times the empty diagram, a braiding that is a combination of the identity and of
  a turnback gives the skein relations of that combination; the empty diagram and a coupon
  coloured by zero, which differ outside every cube that misses the coupon, satisfy no relation.
* Diagrams that differ outside every cube: over an annulus the ribbon that goes once around the hole
  is no multiple of the vertical ribbon and can satisfy no polynomial equation, while over the plane
  it is the vertical ribbon.
* Coefficients in graded lines over the field with two elements: over every surface the
  identities and the morphisms of the diagrams without coupons are not zero, a single diagram
  without coupons does not vanish in a cube, and over the plane the twisted ribbon is the
  straight one.
* The helpers: embedded cubes, linear combinations vanishing in a cube, stacks and vertical
  ribbons, compared with the notions over the square.
-/

namespace RibbonGraphB

namespace SkeinCat

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions FurtherNotions.CouponTurn
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsDeformationStep)
open scoped _root_.ContDiff Manifold

universe w v u

/-! ### Isotopy of diagrams -/

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Being isomorphic is an equivalence relation on the diagrams over a surface with a given
bottom and a given top. -/
theorem isomorphic_equivalence :
    Equivalence (SurfaceDiagram.Isomorphic (U := U) (A := X) (B := Y)) :=
  Relation.EqvGen.is_equivalence _

/-- One isotopy makes two diagrams isomorphic, whichever of the two it starts from: a motion of
space, or a smooth family of diagrams. -/
theorem isomorphic_of_isIsotopy {S S' : SurfaceDiagram U X Y}
    (h : (∃ H, SurfaceDiagram.IsIsotopy H S S') ∨ IsDeformationStep S S') :
    S.Isomorphic S' ∧ S'.Isomorphic S :=
  ⟨.rel _ _ h, .symm _ _ (.rel _ _ h)⟩

/-- A finite succession of isotopies: two diagrams are isomorphic exactly when a finite list of
diagrams leads from the first to the second, each diagram of the list being carried to the next
by one isotopy or obtained from the next by one isotopy. -/
theorem isomorphic_iff_exists_chain (S S' : SurfaceDiagram U X Y) :
    S.Isomorphic S' ↔ ∃ l : List (SurfaceDiagram U X Y),
      List.IsChain (fun T T' => (T.IsotopicB T' ∨ IsDeformationStep T T') ∨
        T'.IsotopicB T ∨ IsDeformationStep T' T) (S :: l) ∧
        (S :: l).getLast (List.cons_ne_nil _ _) = S' := by
  unfold SurfaceDiagram.Isomorphic
  rw [← Relation.EqvGen.reflTransGen_symmGen]
  exact ⟨List.exists_isChain_cons_of_relationReflTransGen,
    fun ⟨l, h₁, h₂⟩ => List.relationReflTransGen_of_exists_isChain_cons l h₁ h₂⟩

/-- A motion of space determines the ribbon graph it leads to: two diagrams reached from one diagram
by the same motion have the same ribbons, and without coupons they have the same figure. -/
theorem figure_eq_of_isIsotopy {H : ℝ → M × ℝ → M × ℝ} {S S' S'' : SurfaceDiagram U X Y}
    (h : SurfaceDiagram.IsIsotopy H S S') (h' : SurfaceDiagram.IsIsotopy H S S'') :
    S'.figure.1 = S''.figure.1 ∧ (S'.figure.2 = ∅ → S'.figure = S''.figure) :=
  have e := h.2.2.2.2.trans h'.2.2.2.2.symm
  ⟨(congrArg Prod.fst e :), eq_of_forgetParameters_eq e⟩

/-- A motion of space is the identity outside a compact subset of `M × ℝ`, the 3-ball, and there is
room for that ball over the surface: the surface is not empty. -/
theorem isIsotopy_fixed_outside_compact {H : ℝ → M × ℝ → M × ℝ} {S S' : SurfaceDiagram U X Y}
    (h : SurfaceDiagram.IsIsotopy H S S') :
    (∃ K : Set (M × ℝ), IsCompact K ∧ ∀ t, ∀ q ∉ K, H t q = q) ∧ U ≠ ⊥ := by
  obtain ⟨-, -, ⟨K, ⟨e⟩, hK, hfix⟩, -, -⟩ := h
  have hc : CompactSpace K :=
    haveI : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    e.symm.compactSpace
  refine ⟨⟨K, isCompact_iff_compactSpace.2 hc, fun t q hq => hfix t q fun hq' =>
    hq (interior_subset hq')⟩, ?_⟩
  rintro rfl
  obtain ⟨p, hp⟩ : (K : Set (M × ℝ)).Nonempty := by
    have : Nonempty K := ⟨e.symm ⟨0, by simp⟩⟩
    exact Set.nonempty_coe_sort.1 this
  have := (hK hp).1
  simp at this

/-- One motion of space makes two diagrams isomorphic, and it moves nothing outside a compact subset
of `M × ℝ`, its 3-ball, for which there is room over the surface: the surface is not empty. -/
theorem isomorphic_of_isIsotopy_fixed_outside_compact {H : ℝ → M × ℝ → M × ℝ}
    {S S' : SurfaceDiagram U X Y} (h : SurfaceDiagram.IsIsotopy H S S') :
    S.Isomorphic S' ∧ (∃ K : Set (M × ℝ), IsCompact K ∧ ∀ t, ∀ q ∉ K, H t q = q) ∧ U ≠ ⊥ :=
  ⟨(isomorphic_of_isIsotopy (.inl ⟨H, h⟩)).1, isIsotopy_fixed_outside_compact h⟩

/-- Isomorphic diagrams have ribbons of the same colours and coupons of the same colours: an
isotopy keeps the colouring. -/
theorem colours_eq_of_isomorphic {S S' : SurfaceDiagram U X Y} (h : S.Isomorphic S') :
    (fun z => z.2.2.2) '' S.figure.1 = (fun z => z.2.2.2) '' S'.figure.1 ∧
      Prod.snd '' S.figure.2 = Prod.snd '' S'.figure.2 := by
  induction h with
  | rel S S' h =>
    obtain ⟨H, -, -, -, -, h⟩ | ⟨γ, ν, κ, -, -, h0, h1⟩ := h
    · have h1 : S'.figure.1 = (S.figure.mapSpace (H 1)).1 := (congrArg Prod.fst h :)
      rw [h1, ← image_snd_forgetParameters S'.figure, h, image_snd_forgetParameters]
      simp only [SurfaceFigure.mapSpace, image_image]
      exact ⟨trivial, trivial⟩
    · have key (E : SurfaceDiagram U X Y) : (fun z => z.2.2.2) '' E.figure.1 =
          range E.data.2.1.ribbon ∧
            Prod.snd '' E.figure.2 = range fun c => Arrow.mk (E.data.2.1.coupon c) := by
        constructor
        · ext V
          constructor
          · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
            exact ⟨r, rfl⟩
          · rintro ⟨r, rfl⟩
            exact ⟨_, ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
        · exact (range_comp _ _).symm
      rw [(key S).1, (key S).2, (key S').1, (key S').2, h0, h1]
      exact ⟨rfl, rfl⟩
  | refl S => exact ⟨rfl, rfl⟩
  | symm S S' _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans S S' S'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- Diagrams that are isomorphic over an open subset of a surface are isomorphic over every
larger open subset. -/
theorem isomorphic_of_le {V : Opens M} (hUV : U ≤ V) {S S' : SurfaceDiagram U X Y}
    (h : S.Isomorphic S') : (S.inclusion hUV).Isomorphic (S'.inclusion hUV) :=
  h.inclusion hUV

/-- Chains of isomorphisms and of smooth families of diagrams are isomorphisms. -/
theorem eqvGen_isomorphic_iff {S S' : SurfaceDiagram U X Y} :
    Relation.EqvGen (fun T T' => T.Isomorphic T' ∨ IsDeformationStep T T') S S' ↔ S.Isomorphic S' :=
  ⟨fun h => (isomorphic_equivalence (X := X) (Y := Y)).eqvGen_iff.1
    (Relation.EqvGen.mono (fun _ _ h => h.elim id fun h => .rel _ _ (.inr h)) _ _ h),
    fun h => .rel _ _ (.inl h)⟩

/-- Over a Hausdorff surface, two diagrams are isomorphic exactly when isotopies of ribbon graphs
join them, `Published5.RibbonIsotopic`, and exactly when the diagrams of the surface taken whole are
isomorphic, `RibbonGraphB.DiagramIn.Isomorphic`. -/
theorem isomorphic_iff_ribbonIsotopic [T2Space M] (S S' : SurfaceDiagram U X Y) :
    (S.Isomorphic S' ↔ Published5.RibbonIsotopic S S') ∧
      (S.Isomorphic S' ↔ DiagramIn.Isomorphic (S.toIn (S := (U : Set M)) Subset.rfl)
        (S'.toIn Subset.rfl)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩,
    eqvGen_isomorphic_iff.symm.trans ComplementaryLemmas.isomorphic_toIn_iff.symm⟩
  · induction h with
    | rel S S' h =>
      exact h.elim (fun h => h.ribbonIsotopic) fun h =>
        .rel _ _ (.inr (Published5.RibbonIsotopySanity.ribbonIsotopyStep_iff_isDeformationStep.2 h))
    | refl S => exact .refl _
    | symm S S' _ ih => exact .symm _ _ ih
    | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'
  · induction h with
    | rel S S' h =>
      exact h.elim Checks.SkeinCategory.isomorphic_of_forgetParameters_eq fun h =>
        .rel _ _ (.inr (Published5.RibbonIsotopySanity.ribbonIsotopyStep_iff_isDeformationStep.1 h))
    | refl S => exact .refl _
    | symm S S' _ ih => exact .symm _ _ ih
    | trans S S' S'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Over the open square of the plane, two diagrams are isomorphic exactly when the diagrams over
the square are. -/
theorem isomorphic_toSurface_iff {A B : Boundary C} (F F' : Diagram A B) :
    F.toSurface.Isomorphic F'.toSurface ↔ F.Isomorphic F' :=
  eqvGen_isomorphic_iff.symm.trans (Diagram.isomorphic_toSurface_iff F F')

/-- Over the open square of the plane, two diagrams are isomorphic exactly when the diagrams over
the square are, `RibbonGraphB.Diagram.Isomorphic`, that is when isotopies in the sense of
`Published5.RibbonIsotopic` join them. The motions of space are those of the diagrams over the
square, `RibbonGraphB.Diagram.IsIsotopy`. -/
theorem isomorphic_square_iff {A B : Boundary C} (F F' : Diagram A B) :
    (F.toSurface.IsotopicB F'.toSurface ↔ ∃ H, F.IsIsotopy H F') ∧
      (F.toSurface.Isomorphic F'.toSurface ↔ F.Isomorphic F') ∧
      (F.toSurface.Isomorphic F'.toSurface ↔
        Published5.RibbonIsotopic F.toSurface F'.toSurface) :=
  ⟨Diagram.isotopic_toSurface_iff F F', isomorphic_toSurface_iff F F',
    (isomorphic_toSurface_iff F F').trans
      ((IsotopySanity.isomorphic_iff_toSurface _ _).2 F F')⟩

/-- **A ribbon bends away from its coupons.** Over the open square of the plane, take two flat
coupons joined by a straight ribbon that continues both. The diagram is isomorphic to the one in
which the ribbon is the same and the coupons are moved sideways along its ends and bent away from
it. No succession of motions of space leads from the one to the other. -/
theorem isomorphic_dumbbellSlide {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) :
    (Diagram.dumbbell hA hB ε col : Diagram A B).toSurface.Isomorphic
        (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)).toSurface ∧
      ¬ Relation.EqvGen SurfaceDiagram.IsotopicB (Diagram.dumbbell hA hB ε col).toSurface
        (Diagram.dumbbellSlide hA hB ε col (1 / 6) (by norm_num)).toSurface :=
  ⟨(isomorphic_toSurface_iff _ _).2 (Diagram.isomorphic_dumbbellSlide hA hB ε col), fun h =>
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide hA hB ε col
      ((Diagram.isomorphic_toSurface_iff_eqvGen _ _).1 h)⟩

/-- A coupon is its square, not a parametrisation of it. If two diagrams have the same ribbons and
the same coupons with the same colours, a coupon counting as the same when the two squares have the
same points and the same bases, run from left to right, then the diagrams are isomorphic. -/
theorem isomorphic_of_isSameCoupon [T2Space M] {S S' : SurfaceDiagram U X Y}
    (h : S.figure.1 = S'.figure.1)
    (hc : ∀ w ∈ S.figure.2, ∃ w' ∈ S'.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (hc' : ∀ w' ∈ S'.figure.2, ∃ w ∈ S.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    S.Isomorphic S' :=
  Checks.SkeinCategory.isomorphic_of_forgetParameters_eq
    (forgetParameters_eq_iff_isSameCoupon.2 ⟨h, hc, hc'⟩)

/-- A ribbon slides along the base of its coupon. Over the open square of the plane, a motion of
space leads from the diagram of a morphism `f` to the diagram whose coupon is pushed sideways a
little while its two ribbons stay in their places, so that they are attached to other points of the
bases. The two diagrams are isomorphic. -/
theorem exists_isomorphic_slidElementary {V W : C} (f : V ⟶ W) :
    ∃ ε > 0, ∀ (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)), |a - 1 / 4| < ε →
      (Diagram.elementary f).toSurface.IsotopicB (slidElementary f ha).toSurface ∧
        (Diagram.elementary f).toSurface.Isomorphic (slidElementary f ha).toSurface := by
  obtain ⟨ε, hε, h⟩ := IsotopySanity.exists_isIsotopy_slidElementary f
  refine ⟨ε, hε, fun a ha h' => ?_⟩
  have key := (Diagram.isotopic_toSurface_iff _ _).2 (h a ha h')
  exact ⟨key, .rel _ _ (.inl key)⟩

/-- A coupon moved by an isotopy. Over the open square of the plane, a motion of space leads from
the diagram of one coupon without ribbons in its standard place to the diagram of the same coupon
pushed towards the viewer by `a`, with `0 < a ≤ 1 / 10`. The two are isomorphic, and they are
different diagrams: their figures differ. -/
theorem isomorphic_floating_floatingAt {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) (1 / 10))
    (ho : ((1 / 2 + a, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube)
    (ho' : ((1 / 2 + a, 1 / 4 + 1 / 2, 1 / 3 + 1 / 3) : ℝ × ℝ × ℝ) ∈ openCube) :
    (Diagram.floating hA hB f : Diagram A B).toSurface.IsotopicB
        (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f).toSurface ∧
      (Diagram.floating hA hB f : Diagram A B).toSurface.Isomorphic
        (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f).toSurface ∧
      (Diagram.floating hA hB f : Diagram A B).toSurface.figure ≠
        (Diagram.floatingAt hA hB (1 / 2 + a, 1 / 4, 1 / 3) ho ho' f).toSurface.figure := by
  have key := (Diagram.isotopic_toSurface_iff _ _).2
    (IsotopySanity.exists_isIsotopy_floating_floatingAt hA hB f a ⟨ha.1.le, ha.2⟩ ho ho')
  refine ⟨key, .rel _ _ (.inl key), fun h => ?_⟩
  rw [Diagram.figure_toSurface, Diagram.figure_toSurface, Figure.toSurface_injective.eq_iff,
    Diagram.floating_figure, Diagram.floatingAt_figure] at h
  have h1 := congrArg Prod.fst (singleton_eq_singleton_iff.1 (congrArg Prod.snd h))
  have h2 := congrFun h1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  have h3 : (1 / 2 : ℝ) = 1 / 2 + a := congrArg Prod.fst h2
  linarith [ha.1]

/-- A coupon cannot be removed. Over the open square of the plane, the diagram of one coupon
without ribbons is not isomorphic to the diagram with no ribbon and no coupon. -/
theorem not_isomorphic_void_floating {A B : Boundary C} (hA : A.pts = ∅) (hB : B.pts = ∅)
    (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ (Diagram.void hA hB : Diagram A B).toSurface.Isomorphic
      (Diagram.floating hA hB f).toSurface := by
  intro h
  have e := (colours_eq_of_isomorphic h).2
  rw [Diagram.figure_toSurface, Diagram.figure_toSurface, Diagram.void_figure,
    Diagram.floating_figure] at e
  simp [Figure.toSurface] at e

/-- The framing matters. Over the open square of the plane, the vertical ribbon over the centre
of the square whose framing makes one full turn about the ribbon is not isomorphic to the
vertical ribbon with constant framing, although the two have the same points, the same tangent
vectors, the same colour and the same direction. -/
theorem not_isomorphic_fullTwist_vertical (V : C) (d : Bool) :
    ¬ (Diagram.fullTwist V d).toSurface.Isomorphic
      (Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V d).toSurface :=
  fun h => IsotopySanity.not_isomorphic_fullTwist_vertical V d
    ((isomorphic_toSurface_iff _ _).1 h)

end Isotopy

/-! ### The category of ribbon diagrams -/

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (k : Type w) [CommRing k] {U : Opens M}
  {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Diagrams are taken up to isomorphism: isomorphic diagrams give the same morphism of the
category of ribbon diagrams. -/
theorem ribbon_isomorphic_relation {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    T.toHom k = T'.toHom k :=
  SurfaceRibbonCat.toHom_eq_of_isomorphic k h

/-- The parameters of coupons do not count: over a Hausdorff surface two diagrams give the same
morphism if they have the same ribbons and the same coupons with the same colours, a coupon counting
as the same when the two squares have the same points and the same bases, run from left to right. -/
theorem ribbon_toHom_eq_of_isSameCoupon [T2Space M] {S S' : SurfaceDiagram U X Y}
    (h : S.figure.1 = S'.figure.1)
    (hc : ∀ w ∈ S.figure.2, ∃ w' ∈ S'.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1)
    (hc' : ∀ w' ∈ S'.figure.2, ∃ w ∈ S.figure.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) :
    S.toHom k = S'.toHom k :=
  SurfaceRibbonCat.toHom_eq_of_isomorphic k (isomorphic_of_isSameCoupon h hc hc')

/-- Over the open square of the plane, the diagram of a morphism `f` gives the same morphism of the
category of ribbon diagrams when its coupon is pushed sideways a little while its two ribbons stay
in their places, so that they are attached to other points of the bases. -/
theorem ribbon_exists_toHom_eq_slidElementary {V W : C} (f : V ⟶ W) :
    ∃ ε > 0, ∀ (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)), |a - 1 / 4| < ε →
      (Diagram.elementary f).toSurface.toHom k = (slidElementary f ha).toSurface.toHom k := by
  obtain ⟨ε, hε, h⟩ := exists_isomorphic_slidElementary f
  exact ⟨ε, hε, fun a ha h' => SurfaceRibbonCat.toHom_eq_of_isomorphic k (h a ha h').2⟩

/-- Composition is stacking: in the category of ribbon diagrams the composite of the morphisms
of two diagrams is the morphism of each of their stacks, the first diagram below the second. -/
theorem ribbon_stack_relation {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack G H) : F.toHom k ≫ G.toHom k = H.toHom k :=
  SurfaceRibbonCat.toHom_comp_toHom k h

/-- Identities are vertical ribbons: in the category of ribbon diagrams a diagram of vertical
ribbons over a boundary gives the identity of that object. -/
theorem ribbon_vertical_relation {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    E.toHom k = 𝟙 (SurfaceRibbonCat.of k X) :=
  SurfaceRibbonCat.toHom_eq_id k h

/-- Over every oriented surface the category of ribbon diagrams has objects and morphisms: the
diagram of one vertical ribbon over a framed point, of any colour and direction, is the
identity of the object with that single point. -/
theorem ribbon_vertical_ribbon_eq_id (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).toHom k =
      𝟙 (SurfaceRibbonCat.of k (SurfaceBoundary.single U ξ hξ hv V d)) :=
  SurfaceRibbonCat.toHom_vertical k ξ hξ hv V d

/-- The diagram of one vertical ribbon over a framed point, of any colour and direction,
consists of vertical ribbons: its ribbon stays over the point and runs in the direction of the
point. So its morphism is the identity of the object with that single point. -/
theorem ribbon_vertical_isVertical_eq_id (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).IsVertical ∧
      (SurfaceDiagram.vertical U ξ hξ hv V d).toHom k =
        𝟙 (SurfaceRibbonCat.of k (SurfaceBoundary.single U ξ hξ hv V d)) :=
  ⟨SurfaceDiagram.isVertical_vertical U ξ hξ hv V d,
    SurfaceRibbonCat.toHom_vertical k ξ hξ hv V d⟩

/-- Composition is stacking in the two halves: the retraction of the first diagram sends the
heights `0` and `1` to `0` and `1 / 2`, that of the second sends them to `1 / 2` and `1`, both
keep the point of the surface, and the composite of the morphisms of two diagrams is the
morphism of each diagram made of the two retracted ones. -/
theorem ribbon_stack_halves (p : M) :
    (surfaceSqueeze false (p, 0) = (p, 0) ∧ surfaceSqueeze false (p, 1) = (p, 1 / 2) ∧
      surfaceSqueeze true (p, 0) = (p, 1 / 2) ∧ surfaceSqueeze true (p, 1) = (p, 1)) ∧
    ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X B}
      {G : SurfaceDiagram U B Y} {H : SurfaceDiagram U X Y}, F.IsStack G H →
        F.toHom k ≫ G.toHom k = H.toHom k := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => SurfaceRibbonCat.toHom_comp_toHom k h⟩ <;>
    norm_num [surfaceSqueeze, level]

/-- Over every oriented surface the identities of the category of ribbon diagrams are diagrams:
every boundary is the bottom and the top of a diagram of vertical ribbons, one over each of its
points, and the morphism of this diagram is the identity of the boundary. -/
theorem ribbon_exists_isVertical (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ E : SurfaceDiagram U X X, E.IsVertical ∧ E.toHom k = 𝟙 (SurfaceRibbonCat.of k X) := by
  obtain ⟨E, hE⟩ := SurfaceDiagram.exists_isVertical X
  exact ⟨E, hE, SurfaceRibbonCat.toHom_eq_id k hE⟩

/-- Over a surface on which every two composable diagrams have a stack, the morphisms of the
category of ribbon diagrams between two boundaries are the linear combinations of the morphisms
of single diagrams: a sequence of diagrams is the morphism of one diagram, its stack, and the
empty sequence is the morphism of the diagram of vertical ribbons. -/
theorem ribbon_hom_mem_span_of_exists_isStack
    (hs : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
      (G : SurfaceDiagram U B Y), ∃ H, F.IsStack G H)
    (f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => T.toHom k) :=
  SurfaceRibbonCat.mem_span_range_toHom k hs f

/-- The open annulus of the plane between the circles of radii `1` and `2` around the origin:
the surface `C × (0, 1)` for a circle `C`, which is the interior of `C × [0, 1]`. -/
def annulus : Opens (ℝ × ℝ) :=
  ⟨{p | 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4},
    (isOpen_lt (f := fun _ : ℝ × ℝ => (1 : ℝ)) (g := fun p => p.1 ^ 2 + p.2 ^ 2)
      continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (g := fun _ => (4 : ℝ))
        (by fun_prop) continuous_const)⟩

/-- Over every open subset of the plane, the square, a disc and an annulus among them, every
two composable diagrams have a stack, the composite of their morphisms in the category of
ribbon diagrams is the morphism of that one diagram, and so the morphisms between two
boundaries are the linear combinations of the morphisms of single diagrams. -/
theorem ribbon_hom_mem_span_plane {U : Opens (ℝ × ℝ)}
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} :
    (∀ {B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
        (G : SurfaceDiagram U B Y), ∃ H : SurfaceDiagram U X Y,
          F.IsStack G H ∧ F.toHom k ≫ G.toHom k = H.toHom k) ∧
      ∀ f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y,
        f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => T.toHom k) := by
  refine ⟨fun F G => ?_, fun f => ?_⟩
  · obtain ⟨H, hH⟩ := SurfaceDiagram.exists_isStack_of_plane F G
    exact ⟨H, hH, SurfaceRibbonCat.toHom_comp_toHom k hH⟩
  · exact SurfaceRibbonCat.mem_span_range_toHom k
      (fun F G => SurfaceDiagram.exists_isStack_of_plane F G) f

/-- Over the annulus `C × (0, 1)` around a circle `C`, the morphisms of the category of ribbon
diagrams between two boundaries are the linear combinations of the morphisms of single
diagrams. -/
theorem ribbon_hom_mem_span_annulus {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) annulus C}
    (f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram annulus X Y => T.toHom k) :=
  (ribbon_hom_mem_span_plane k).2 f

/-- The objects of the category of ribbon diagrams are the boundaries over the surface: the
finite sets of framed, coloured, directed points. -/
theorem ribbon_of_injective_and_surjective :
    Function.Injective (SurfaceRibbonCat.of k (U := U) (C := C)) ∧
      ∀ P : SurfaceRibbonCat k U C, ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
        SurfaceRibbonCat.of k X = P :=
  ⟨(SurfaceRibbonCat.of_bijective k).1, (SurfaceRibbonCat.of_bijective k).2⟩

/-- Every morphism of the category of ribbon diagrams is a linear combination of composites of
morphisms of diagrams: a set of morphisms that contains the identities and zero and is closed
under composing with the morphism of a diagram, under sums and under multiples contains every
morphism. -/
theorem ribbon_hom_mem_of_closed (S : ∀ P Q : SurfaceRibbonCat k U C, Set (P ⟶ Q))
    (hid : ∀ P, 𝟙 P ∈ S P P)
    (hcomp : ∀ (P : SurfaceRibbonCat k U C) (B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
      (g : P ⟶ SurfaceRibbonCat.of k B) (T : SurfaceDiagram U B Y),
        g ∈ S P (SurfaceRibbonCat.of k B) → g ≫ T.toHom k ∈ S P (SurfaceRibbonCat.of k Y))
    (hzero : ∀ P Q, (0 : P ⟶ Q) ∈ S P Q)
    (hadd : ∀ (P Q : SurfaceRibbonCat k U C) (f g : P ⟶ Q), f ∈ S P Q → g ∈ S P Q →
      f + g ∈ S P Q)
    (hsmul : ∀ (P Q : SurfaceRibbonCat k U C) (a : k) (f : P ⟶ Q), f ∈ S P Q → a • f ∈ S P Q)
    {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) : f ∈ S P Q := by
  induction f using SurfaceRibbonCat.hom_induction with
  | id P => exact hid P
  | comp_toHom g T ih => exact hcomp _ _ _ g T ih
  | zero P Q => exact hzero P Q
  | add f g hf hg => exact hadd _ _ f g hf hg
  | smul a f hf => exact hsmul _ _ a f hf

/-- The composition of the category of ribbon diagrams is bilinear. -/
theorem ribbon_comp_bilinear {P Q R : SurfaceRibbonCat k U C} (a : k) (f f' : P ⟶ Q)
    (g g' : Q ⟶ R) :
    (a • f + f') ≫ g = a • (f ≫ g) + f' ≫ g ∧ f ≫ (a • g + g') = a • (f ≫ g) + f ≫ g' := by
  constructor
  · rw [Preadditive.add_comp, Linear.smul_comp]
  · rw [Preadditive.comp_add, Linear.comp_smul]

/-- The universal property of the category of ribbon diagrams: values on the diagrams, in a
linear category, that are the same on isomorphic diagrams, send stacks to composites and send
vertical ribbons to identities extend to a functor that is additive and commutes with
multiples. -/
theorem ribbon_exists_functor_map_toHom {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (o : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C → 𝒟)
    (c : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}, SurfaceDiagram U X Y → (o X ⟶ o Y))
    (h_iso : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y},
      T.Isomorphic T' → c T = c T')
    (h_stack : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {F : SurfaceDiagram U X B}
      {G : SurfaceDiagram U B Y} {H : SurfaceDiagram U X Y}, F.IsStack G H → c F ≫ c G = c H)
    (h_vert : ∀ {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U X X},
      E.IsVertical → c E = 𝟙 (o X)) :
    ∃ (G : SurfaceRibbonCat k U C ⥤ 𝒟) (_ : G.Additive) (_ : G.Linear k),
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
        Arrow.mk (G.map (T.toHom k)) = Arrow.mk (c T) :=
  ⟨SurfaceRibbonCat.lift k o c h_iso h_stack h_vert, inferInstance, inferInstance,
    fun {X Y} T => congrArg (Arrow.mk (X := o X) (Y := o Y))
      (SurfaceRibbonCat.lift_map_toHom k o c h_iso h_stack h_vert T)⟩

/-- Two additive functors on the category of ribbon diagrams that commute with multiples and
agree on objects and on the morphisms of diagrams agree on all morphisms. -/
theorem ribbon_functor_map_eq_of_toHom {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (G G' : SurfaceRibbonCat k U C ⥤ 𝒟) [G.Additive] [G'.Additive] [G.Linear k] [G'.Linear k]
    (hobj : ∀ P, G.obj P = G'.obj P)
    (hmap : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      G.map (T.toHom k) = eqToHom (hobj _) ≫ G'.map (T.toHom k) ≫ eqToHom (hobj _).symm)
    {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) :
    G.map f = eqToHom (hobj P) ≫ G'.map f ≫ eqToHom (hobj Q).symm := by
  induction f using SurfaceRibbonCat.hom_induction with
  | id P => simp
  | comp_toHom g T ih =>
    rw [Functor.map_comp, Functor.map_comp, ih, hmap T]
    simp
  | zero P Q => simp
  | add f g hf hg => rw [Functor.map_add, Functor.map_add, hf, hg]; simp
  | smul a f hf => rw [Functor.map_smul, Functor.map_smul, hf]; simp

/-- Over a non-zero ring of coefficients, over every surface, the morphism of a diagram is not
zero, and no identity is zero. -/
theorem ribbon_toHom_ne_zero [Nontrivial k] (T : SurfaceDiagram U X Y)
    (P : SurfaceRibbonCat k U C) : T.toHom k ≠ 0 ∧ 𝟙 P ≠ 0 :=
  ⟨Finsupp.single_ne_zero.2 one_ne_zero, Finsupp.single_ne_zero.2 one_ne_zero⟩

/-- Over a non-zero ring of coefficients, over every surface, two diagrams that give the same
morphism of the category of ribbon diagrams have coupons of the same colours: the relations
of the category do not change the colours of the coupons. -/
theorem ribbon_coupon_colours_eq_of_toHom_eq [Nontrivial k] {T T' : SurfaceDiagram U X Y}
    (h : T.toHom k = T'.toHom k) : Prod.snd '' T.figure.2 = Prod.snd '' T'.figure.2 := by
  have h1 : (surfaceSystem U C).homMk T = (surfaceSystem U C).homMk T' :=
    Finsupp.single_left_injective (one_ne_zero (α := k)) h
  have hiso : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {D D' : SurfaceDiagram U A B},
      D.Isomorphic D' → (fun s : Set (Arrow C) => s ∪ Prod.snd '' D.figure.2) =
        fun s => s ∪ Prod.snd '' D'.figure.2 := fun r => by
    rw [(colours_eq_of_isomorphic r).2]
  have hstack : ∀ {A B E : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {D₁ : SurfaceDiagram U A B}
      {D₂ : SurfaceDiagram U B E} {D : SurfaceDiagram U A E}, D₁.IsStack D₂ D →
      ((fun s : Set (Arrow C) => s ∪ Prod.snd '' D₂.figure.2) ∘
        fun s => s ∪ Prod.snd '' D₁.figure.2) = fun s => s ∪ Prod.snd '' D.figure.2 := by
    intro A B E D₁ D₂ D r
    have e : Prod.snd '' D.figure.2 =
        Prod.snd '' D₁.figure.2 ∪ Prod.snd '' D₂.figure.2 := by
      rw [r.2, image_union]
      simp only [SurfaceFigure.mapSpace, image_image]
    funext s
    change (s ∪ Prod.snd '' D₁.figure.2) ∪ Prod.snd '' D₂.figure.2 = s ∪ Prod.snd '' D.figure.2
    rw [e, union_assoc]
  have hunit : ∀ {A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {E : SurfaceDiagram U A A},
      E.IsVertical → (fun s : Set (Arrow C) => s ∪ Prod.snd '' E.figure.2) = id := by
    intro A E r
    have r' : E.figure = A.cylinder := r
    funext s
    change s ∪ Prod.snd '' E.figure.2 = s
    rw [r']
    simp [SurfaceBoundary.cylinder]
  obtain ⟨G, hG⟩ : ∃ G : (surfaceSystem U C).Presented ⥤
      SingleObj (Function.End (Set (Arrow C))),
      ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (D : SurfaceDiagram U A B),
        G.map ((surfaceSystem U C).homMk D) = fun s => s ∪ Prod.snd '' D.figure.2 :=
    ⟨StackSystem.lift (S := surfaceSystem U C) (fun _ => SingleObj.star _)
      (fun D => (fun s : Set (Arrow C) => s ∪ Prod.snd '' D.figure.2)) hiso hstack hunit,
      fun D => StackSystem.lift_map_homMk (S := surfaceSystem U C) _ _ hiso hstack hunit D⟩
  have h2 := congrArg G.map h1
  rw [hG, hG] at h2
  have h3 := congrFun h2 ∅
  simpa using h3

/-- An inclusion of surfaces induces a functor of the categories of ribbon diagrams: for open
subsets `U ≤ V` of one oriented surface there is an additive functor, commuting with multiples,
from the category over `U` to the category over `V` which sends a boundary to the same boundary
and the morphism of a diagram to the morphism of the same diagram, read over `V`. -/
theorem ribbon_exists_inclusion_functor {V : Opens M} (h : U ≤ V) :
    ∃ G : SurfaceRibbonCat k U C ⥤ SurfaceRibbonCat k V C,
      (∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
        Arrow.mk (G.map (T.toHom k)) = Arrow.mk ((T.inclusion h).toHom k)) ∧
      (∀ {P Q : SurfaceRibbonCat k U C} (f g : P ⟶ Q), G.map (f + g) = G.map f + G.map g) ∧
      ∀ {P Q : SurfaceRibbonCat k U C} (a : k) (f : P ⟶ Q), G.map (a • f) = a • G.map f :=
  ⟨SurfaceRibbonCat.lift k (fun A => SurfaceRibbonCat.of k (A.inclusion h))
      (fun D => (D.inclusion h).toHom k)
      (fun r => SurfaceRibbonCat.toHom_eq_of_isomorphic k (r.inclusion h))
      (fun r => SurfaceRibbonCat.toHom_comp_toHom k (r.inclusion h))
      (fun r => SurfaceRibbonCat.toHom_eq_id k (r.inclusion h)),
    fun {X Y} T => congrArg (Arrow.mk (X := SurfaceRibbonCat.of k (X.inclusion h))
      (Y := SurfaceRibbonCat.of k (Y.inclusion h)))
      (SurfaceRibbonCat.lift_map_toHom k (fun A => SurfaceRibbonCat.of k (A.inclusion h))
        (fun D => (D.inclusion h).toHom k)
        (fun r => SurfaceRibbonCat.toHom_eq_of_isomorphic k (r.inclusion h))
        (fun r => SurfaceRibbonCat.toHom_comp_toHom k (r.inclusion h))
        (fun r => SurfaceRibbonCat.toHom_eq_id k (r.inclusion h)) T),
    fun _ _ => Functor.map_add _, fun a f => Functor.map_smul _ a f⟩

/-- Over the open square of the plane, with a non-zero ring of coefficients, two diagrams give
the same morphism of the category of ribbon diagrams exactly when they are isomorphic, and the
morphisms between two objects are the linear combinations of the morphisms of single
diagrams. -/
theorem ribbon_toHom_eq_iff_square [Nontrivial k]
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (openSquareOpens : Opens (ℝ × ℝ)) C}
    (S S' : SurfaceDiagram openSquareOpens A B) :
    (S.toHom k = S'.toHom k ↔ S.Isomorphic S') ∧
      ∀ f : SurfaceRibbonCat.of k A ⟶ SurfaceRibbonCat.of k B,
        f ∈ Submodule.span k (range fun T : SurfaceDiagram openSquareOpens A B => T.toHom k) := by
  have hl : (surfaceSystem openSquareOpens C).Laws :=
    Checks.SkeinCategory.surfaceSystem_laws openSquareOpens C
  refine ⟨⟨fun h => ?_, SurfaceRibbonCat.toHom_eq_of_isomorphic k⟩, fun f => ?_⟩
  · have h1 : (surfaceSystem openSquareOpens C).homMk S =
        (surfaceSystem openSquareOpens C).homMk S' :=
      Finsupp.single_left_injective (one_ne_zero (α := k)) h
    exact (Relation.EqvGen.is_equivalence _).eqvGen_iff.1
      ((StackSystem.homMk_eq_homMk_iff hl S S').1 h1)
  · induction f using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add f g hf hg => exact Submodule.add_mem _ hf hg
    | single p r =>
      obtain ⟨T, rfl⟩ := StackSystem.exists_eq_homMk hl.exists_isStack hl.exists_isUnit p
      have e : (Finsupp.single ((surfaceSystem openSquareOpens C).homMk T) r :
          SurfaceRibbonCat.of k A ⟶ SurfaceRibbonCat.of k B) = r • T.toHom k :=
        (Finsupp.smul_single_one ((surfaceSystem openSquareOpens C).homMk T) r).symm
      rw [e]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨T, rfl⟩)

/-- The category of ribbon diagrams over the open square of the plane is the category of ribbon
diagrams over the square, `RibbonGraphB.RibbonCat`. The boundaries correspond, the maps on morphisms
are linear, bijective and compatible with composition and identities, and the morphism of a diagram
goes to the morphism of the same diagram over the square. -/
theorem ribbon_exists_linearMap_ribbonCat :
    ∃ φ : ∀ A B : RibbonCat k C, (SurfaceRibbonCat.of k (Boundary.toSurface A) ⟶
        SurfaceRibbonCat.of k (Boundary.toSurface B)) →ₗ[k] (A ⟶ B),
      (∀ A B, Function.Bijective (φ A B)) ∧
      (∀ (A B : RibbonCat k C) (F : Diagram A B), φ A B (F.toSurface.toHom k) = F.toHom k) ∧
      (∀ A, φ A A (𝟙 _) = 𝟙 A) ∧
      ∀ (A B D : RibbonCat k C) (f : SurfaceRibbonCat.of k (Boundary.toSurface A) ⟶
        SurfaceRibbonCat.of k (Boundary.toSurface B)) (g : SurfaceRibbonCat.of k
        (Boundary.toSurface B) ⟶ SurfaceRibbonCat.of k (Boundary.toSurface D)),
          φ A D (f ≫ g) = φ A B f ≫ φ B D g := by
  have hinj (A B : Boundary C) : Function.Injective (squareHom k (A := A) (B := B)) := by
    let ψ : RibbonCat.Hom k A B →ₗ[k]
        (SurfaceRibbonCat.of k A.toSurface ⟶ SurfaceRibbonCat.of k B.toSurface) :=
      Finsupp.linearCombination k (Quot.lift (fun F : Diagram A B => F.toSurface.toHom k)
        fun F F' h => SurfaceRibbonCat.toHom_eq_of_isomorphic k
          ((isomorphic_toSurface_iff F F').2 h))
    refine Function.LeftInverse.injective (g := ψ) fun f => ?_
    refine LinearMap.eqOn_span (f := ψ ∘ₗ squareHom k) (g := LinearMap.id) ?_
      ((ribbon_hom_mem_span_plane k).2 f)
    rintro _ ⟨T, rfl⟩
    obtain ⟨F, rfl⟩ := Diagram.surfaceEquiv.surjective T
    exact (congrArg ψ (squareHom_toHom k F)).trans
      ((Finsupp.linearCombination_single k _ _).trans (one_smul k _))
  exact ⟨fun A B => squareHom k (A := A) (B := B),
    fun A B => ⟨hinj A B, RibbonCat.ofSurface_surjective k A B⟩,
    fun _ _ F => squareHom_toHom k F, fun A =>
      let ⟨_, hE⟩ := Boundary.exists_isVertical A
      (congrArg (squareHom k) (SurfaceRibbonCat.toHom_eq_id k
        ((Diagram.isVertical_toSurface_iff _).2 hE)).symm).trans
          ((squareHom_toHom k _).trans (RibbonCat.idHom_eq k hE).symm),
    fun _ _ _ f g => squareHom_comp k f g⟩

/-- Over the open square of the plane, with a non-zero ring of coefficients, the coupon and the
empty diagram give different morphisms, and the ribbon with a full turn of its framing is not
the identity. -/
theorem ribbon_toHom_ne_square [Nontrivial k] {A B : Boundary C} (hA : A.pts = ∅)
    (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) (V : C) (d : Bool) :
    (Diagram.void hA hB : Diagram A B).toSurface.toHom k ≠
        (Diagram.floating hA hB f).toSurface.toHom k ∧
      (Diagram.fullTwist V d).toSurface.toHom k ≠ 𝟙 _ := by
  refine ⟨fun h => not_isomorphic_void_floating hA hB f
    ((ribbon_toHom_eq_iff_square k _ _).1.1 h), fun h => ?_⟩
  have hv := SurfaceRibbonCat.toHom_eq_id k ((Diagram.isVertical_toSurface_iff _).2
    (Diagram.vertical_isVertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) V d))
  exact not_isomorphic_fullTwist_vertical V d
    ((ribbon_toHom_eq_iff_square k _ _).1.1 (h.trans hv.symm))

end Ribbon

/-! ### The skein category -/

section Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C) {U : Opens M} {X Y Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-! ### The relations of the skein category -/

/-- Isotopy: isomorphic diagrams give the same morphism of the skein category. -/
theorem isomorphic_relation {T T' : SurfaceDiagram U X Y} (h : T.Isomorphic T') :
    homMk k θ T = homMk k θ T' :=
  homMk_eq_of_isomorphic k θ h

/-- Composition is stacking: the composite of the morphisms of two diagrams is the morphism of
each of their stacks, the first diagram below the second. -/
theorem stack_relation {F : SurfaceDiagram U X Y} {G : SurfaceDiagram U Y Z}
    {H : SurfaceDiagram U X Z} (h : F.IsStack G H) :
    homMk k θ F ≫ homMk k θ G = homMk k θ H :=
  homMk_comp_homMk k θ h

/-- Identities are vertical ribbons: a diagram of vertical ribbons over a boundary gives the
identity of that object. -/
theorem vertical_relation {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    homMk k θ E = 𝟙 (obj k θ X) :=
  homMk_eq_id k θ h

/-- The skein relation: a linear combination of diagrams that vanishes in a cube is zero in the
skein category. -/
theorem cube_relation {n : ℕ} (c : Fin n → k) (T : Fin n → SurfaceDiagram U X Y)
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : ∑ i, c i • homMk k θ (T i) = 0 :=
  sum_smul_homMk_eq_zero k θ c T h

/-- The relation is one on isotopy classes: a linear combination of diagrams whose diagrams are
isotopic to diagrams that vanish in a cube is a relator of the skein category and is zero in it,
so the tangles inside the cube matter only up to isotopy. -/
theorem cube_relation_up_to_isotopy {n : ℕ} (c : Fin n → k) (T S : Fin n → SurfaceDiagram U X Y)
    (hTS : ∀ i, (T i).Isomorphic (S i)) (h : SurfaceDiagram.IsCubeRelation k θ c S) :
    (⟨X, Y, ∑ i, c i • (T i).toHom k⟩ : Σ X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C,
        (SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y)) ∈ skeinRelators k θ U ∧
      ∑ i, c i • homMk k θ (T i) = 0 := by
  have e : ∀ i, (T i).toHom k = (S i).toHom k := fun i =>
    SurfaceRibbonCat.toHom_eq_of_isomorphic k (hTS i)
  refine ⟨⟨X, Y, n, c, S, h, ?_⟩, ?_⟩
  · simp only [e]
  · rw [← cube_relation k θ c S h]
    exact Finset.sum_congr rfl fun i _ => by rw [isomorphic_relation k θ (hTS i)]

/-- The relations are those of a ribbon category: if a linear combination of diagrams vanishes
in a cube, the twist is a ribbon structure. For an automorphism of the identity functor that is
not one, not even the empty combination vanishes in a cube. -/
theorem isRibbon_of_isCubeRelation {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U X Y}
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : TensorCat.IsRibbon θ :=
  h.1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The combination of the values in a cube does not change when the expressions chosen for
the parts of the diagrams in the cube are replaced by isotopic expressions, those related to
them by the moves of Reshetikhin and Turaev: for a ribbon structure the functor takes the same
value on isotopic expressions. -/
theorem sum_smul_eval_eq_of_isotopicB (hθ : TensorCat.IsRibbon θ) {n : ℕ} (c : Fin n → k)
    {A B : FreeMonoidalCategory (C × Bool)} (D D' : Fin n → RibbonDiagramB C A B)
    (h : ∀ i, RibbonDiagramB.IsotopicB (D i) (D' i)) :
    ∑ i, c i • RibbonDiagramB.eval θ (D i) = ∑ i, c i • RibbonDiagramB.eval θ (D' i) :=
  Finset.sum_congr rfl fun i _ => by rw [RibbonDiagramB.eval_eq_of_isotopic hθ (h i)]

/-- The cube of the relation keeps the orientation: a linear combination of diagrams that
vanishes in a cube does so in an embedded cube at each point of which the differential carries
the three coordinate directions of space, in their order, to a right-handed triple. -/
theorem isCubeRelation_exists_det_pos {n : ℕ} {c : Fin n → k}
    {T : Fin n → SurfaceDiagram U X Y} (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    ∃ ε : ℝ × ℝ × ℝ → M × ℝ, IsSurfaceCube U ε ∧ ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (spaceDeriv ε x (1, 0, 0)) (spaceDeriv ε x (0, 1, 0))
        (spaceDeriv ε x (0, 0, 1)) := by
  obtain ⟨-, ε, -, -, -, hε, -⟩ := h
  exact ⟨ε, hε, fun x hx => (hε.2.2.2 x hx).2.2⟩

/-- The first condition of the relation: the diagrams of a linear combination that vanishes in
a cube cross the boundary of the embedded cube only through its bottom and its top, by ribbons
that are vertical for the cube. A point of a ribbon in the image of the closed cube comes from
the open cube, or from a point of the bottom or of the top face over the open square, where the
tangent vector of the ribbon is the image of a vertical vector; and a coupon that meets the
image of the closed cube lies in the image of the open cube. -/
theorem isCubeRelation_boundary {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U X Y}
    (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    ∃ ε : ℝ × ℝ × ℝ → M × ℝ, IsSurfaceCube U ε ∧
      (∀ i, ∀ z ∈ (T i).figure.1, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ε x = z.1 →
        x ∈ openCube ∨ ((x.1, x.2.1) ∈ openSquare ∧ (x.2.2 = 0 ∨ x.2.2 = 1) ∧
          ∃ t : ℝ, t ≠ 0 ∧ z.2.1 = spaceDeriv ε x (0, 0, t))) ∧
      ∀ i, ∀ w ∈ (T i).figure.2, (range w.1 ∩ ε '' Icc 0 1).Nonempty →
        range w.1 ⊆ ε '' openCube := by
  obtain ⟨-, ε, A, B, D, hε, hin, -, -⟩ := h
  choose E E' hdef hfig hin using hin
  refine ⟨ε, hε, fun i z hz x hx hxz => ?_, fun i w hw hne => ?_⟩
  · have hz' : z ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 := ⟨hz, x, hx, hxz⟩
    rw [hin i] at hz'
    obtain ⟨y, hy, rfl⟩ := hz'
    have hy1 : y.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      rcases (E i).mem_openCube_or_vertical_of_mem_figure hy with h1 | ⟨h1, h2, -⟩
      · exact openCube_subset_Icc h1
      · exact mem_Icc_of_mem_openSquare h1 h2
    obtain rfl : x = y.1 := hε.2.2.1 hx hy1 hxz
    rcases (E i).mem_openCube_or_vertical_of_mem_figure hy with h1 | ⟨h1, h2, t, ht, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, t, ht, congrArg (spaceDeriv ε y.1) h3⟩
  · have hw' : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 := ⟨hw, hne⟩
    rw [hin i] at hw'
    obtain ⟨y, hy, rfl⟩ := hw'
    rintro _ ⟨q, rfl⟩
    exact ⟨y.1 q, (E i).range_subset_openCube_of_mem_figure hy ⟨q, rfl⟩, rfl⟩

/-- Over every oriented surface there are objects and morphisms: the diagram of one vertical
ribbon over a framed point, of any colour and direction, is the identity of the object with
that single point. -/
theorem vertical_ribbon_eq_id (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    homMk k θ (SurfaceDiagram.vertical U ξ hξ hv V d) =
      𝟙 (obj k θ (SurfaceBoundary.single U ξ hξ hv V d)) :=
  homMk_vertical k θ ξ hξ hv V d

/-- A diagram of vertical ribbons composed with itself is itself: the morphism of a diagram of
vertical ribbons is idempotent. -/
theorem vertical_comp_vertical {E : SurfaceDiagram U X X} (h : E.IsVertical) :
    homMk k θ E ≫ homMk k θ E = homMk k θ E :=
  homMk_comp_homMk k θ h.isStack

/-! ### Objects and morphisms of the skein category -/

/-- The objects of the skein category are the boundaries over the surface: the finite sets of
framed, coloured, directed points. -/
theorem obj_injective_and_surjective :
    Function.Injective (obj k θ (U := U) (C := C)) ∧
      ∀ P : SkeinCat k θ U, ∃ X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C, obj k θ X = P :=
  ⟨(obj_bijective k θ).1, (obj_bijective k θ).2⟩

/-- Every morphism of the skein category is a linear combination of composites of morphisms of
diagrams: a set of morphisms that contains the identities and zero and is closed under
composing with the morphism of a diagram, under sums and under multiples contains every
morphism. -/
theorem hom_mem_of_closed (S : ∀ P Q : SkeinCat k θ U, Set (P ⟶ Q))
    (hid : ∀ P, 𝟙 P ∈ S P P)
    (hcomp : ∀ (P : SkeinCat k θ U) (B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C)
      (g : P ⟶ obj k θ B) (T : SurfaceDiagram U B Y), g ∈ S P (obj k θ B) →
        g ≫ homMk k θ T ∈ S P (obj k θ Y))
    (hzero : ∀ P Q, (0 : P ⟶ Q) ∈ S P Q)
    (hadd : ∀ (P Q : SkeinCat k θ U) (f g : P ⟶ Q), f ∈ S P Q → g ∈ S P Q → f + g ∈ S P Q)
    (hsmul : ∀ (P Q : SkeinCat k θ U) (a : k) (f : P ⟶ Q), f ∈ S P Q → a • f ∈ S P Q)
    {P Q : SkeinCat k θ U} (f : P ⟶ Q) : f ∈ S P Q := by
  induction f using hom_induction with
  | id P => exact hid P
  | comp_homMk g T ih => exact hcomp _ _ _ g T ih
  | zero P Q => exact hzero P Q
  | add f g hf hg => exact hadd _ _ f g hf hg
  | smul a f hf => exact hsmul _ _ a f hf

/-- The skein category imposes the cube relation on the category of ribbon diagrams, and
nothing more: a morphism of the category of ribbon diagrams is zero in the skein category
exactly when it is a linear combination of composites `a ≫ r ≫ b` of a relator `r`, a linear
combination of diagrams that vanishes in a cube, with morphisms `a` and `b`. -/
theorem proj_map_eq_zero_iff_mem_span {P Q : SurfaceRibbonCat k U C} (f : P ⟶ Q) :
    (proj k θ U).map f = 0 ↔
      f ∈ Submodule.span k {g : P ⟶ Q | ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (n : ℕ)
        (c : Fin n → k) (T : Fin n → SurfaceDiagram U A B)
        (a : P ⟶ SurfaceRibbonCat.of k A) (b : SurfaceRibbonCat.of k B ⟶ Q),
          SurfaceDiagram.IsCubeRelation k θ c T ∧ g = a ≫ (∑ i, c i • (T i).toHom k) ≫ b} := by
  rw [proj_map_eq_zero_iff]
  have e : {g : P ⟶ Q | ∃ (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (n : ℕ)
        (c : Fin n → k) (T : Fin n → SurfaceDiagram U A B)
        (a : P ⟶ SurfaceRibbonCat.of k A) (b : SurfaceRibbonCat.of k B ⟶ Q),
          SurfaceDiagram.IsCubeRelation k θ c T ∧ g = a ≫ (∑ i, c i • (T i).toHom k) ≫ b} =
      {g | ∃ r ∈ skeinRelators k θ U, ∃ (a : P ⟶ SurfaceRibbonCat.of k r.1)
        (b : SurfaceRibbonCat.of k r.2.1 ⟶ Q), g = a ≫ r.2.2 ≫ b} := by
    ext g
    constructor
    · rintro ⟨A, B, n, c, T, a, b, h, rfl⟩
      exact ⟨⟨A, B, ∑ i, c i • (T i).toHom k⟩, ⟨A, B, n, c, T, h, rfl⟩, a, b, rfl⟩
    · rintro ⟨r, ⟨A, B, n, c, T, h, rfl⟩, a, b, rfl⟩
      exact ⟨A, B, n, c, T, a, b, h, rfl⟩
  rw [e]
  rfl

/-- The functor from the category of ribbon diagrams to the skein category is bijective on
objects, and every morphism of the skein category is the class of a morphism of the category
of ribbon diagrams. -/
theorem exists_proj_map_eq (f : obj k θ X ⟶ obj k θ Y) :
    Function.Bijective (proj k θ U (C := C)).obj ∧
      ∃ g : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y, (proj k θ U).map g = f :=
  ⟨proj_obj_bijective k θ, proj_map_surjective k θ _ _ f⟩

/-- Over a surface on which every two composable diagrams have a stack, the morphisms of the
skein category between two boundaries are the linear combinations of the morphisms of single
diagrams. -/
theorem hom_mem_span_of_exists_isStack
    (hs : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
      (G : SurfaceDiagram U B Y), ∃ H, F.IsStack G H)
    (f : obj k θ X ⟶ obj k θ Y) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => homMk k θ T) := by
  obtain ⟨g, rfl⟩ := proj_map_surjective k θ _ _ f
  refine Submodule.span_induction
    (p := fun g _ => (proj k θ U).map g ∈
      Submodule.span k (range fun T : SurfaceDiagram U X Y => homMk k θ T))
    ?_ ?_ ?_ ?_ (SurfaceRibbonCat.mem_span_range_toHom k hs g)
  · rintro _ ⟨T, rfl⟩
    exact Submodule.subset_span ⟨T, rfl⟩
  · rw [Functor.map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [Functor.map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [Functor.map_smul]
    exact Submodule.smul_mem _ r ha

/-- Over the open square of the plane the morphisms of the skein category between two
boundaries are the linear combinations of the morphisms of single diagrams. -/
theorem hom_mem_span_square
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (openSquareOpens : Opens (ℝ × ℝ)) C}
    (f : obj k θ A ⟶ obj k θ B) :
    f ∈ Submodule.span k
      (range fun T : SurfaceDiagram openSquareOpens A B => homMk k θ T) :=
  hom_mem_span_of_exists_isStack k θ
    (fun F G => ((squareSystem_laws C).of_equiv (squareEquiv C)).exists_isStack F G) f

/-- Over every open subset of the plane, the square, a disc and an annulus among them, the
morphisms of the skein category between two boundaries are the linear combinations of the
morphisms of single diagrams. -/
theorem hom_mem_span_plane {U : Opens (ℝ × ℝ)} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (f : obj k θ A ⟶ obj k θ B) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram U A B => homMk k θ T) :=
  hom_mem_span_of_exists_isStack k θ
    (fun F G => SurfaceDiagram.exists_isStack_of_plane F G) f

/-- Over the annulus `C × (0, 1)` around a circle `C`, the morphisms of the skein category
between two boundaries are the linear combinations of the morphisms of single diagrams. -/
theorem hom_mem_span_annulus {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) annulus C}
    (f : obj k θ A ⟶ obj k θ B) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram annulus A B => homMk k θ T) :=
  hom_mem_span_plane k θ f

/-! ### Functors -/

/-- The universal property of the skein category: a functor out of the category of ribbon
diagrams, additive and commuting with multiples, whose values on the diagrams satisfy the cube
relation is the functor to the skein category followed by a functor out of the skein category
that is additive and commutes with multiples. With the universal property of the category of
ribbon diagrams, values on the diagrams that satisfy the four relations extend to a functor on
the skein category, and two such functors with the same values on objects and on diagrams agree
on all morphisms. -/
theorem exists_functor_proj_comp {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (L : SurfaceRibbonCat k U C ⥤ 𝒟) [L.Additive] [L.Linear k]
    (h_cube : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {n : ℕ} (a : Fin n → k)
      (T : Fin n → SurfaceDiagram U X Y), SurfaceDiagram.IsCubeRelation k θ a T →
        ∑ i, a i • L.map ((T i).toHom k) = 0) :
    ∃ (G : SkeinCat k θ U ⥤ 𝒟) (_ : G.Additive) (_ : G.Linear k), proj k θ U ⋙ G = L :=
  ⟨descend k θ L h_cube, descend_additive k θ L h_cube, descend_linear k θ L h_cube,
    CategoryTheory.Quotient.lift_spec _ _ _⟩

/-- Two additive functors on the skein category that commute with multiples and agree on the
morphisms of diagrams agree on all morphisms. -/
theorem functor_map_eq_of_homMk {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (G G' : SkeinCat k θ U ⥤ 𝒟) [G.Additive] [G'.Additive] [G.Linear k] [G'.Linear k]
    (hobj : ∀ P, G.obj P = G'.obj P)
    (hmap : ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
      G.map (homMk k θ T) = eqToHom (hobj _) ≫ G'.map (homMk k θ T) ≫ eqToHom (hobj _).symm)
    {P Q : SkeinCat k θ U} (f : P ⟶ Q) :
    G.map f = eqToHom (hobj P) ≫ G'.map f ≫ eqToHom (hobj Q).symm := by
  induction f using hom_induction with
  | id P => simp
  | comp_homMk g T ih =>
    rw [Functor.map_comp, Functor.map_comp, ih, hmap T]
    simp
  | zero P Q => simp
  | add f g hf hg => rw [Functor.map_add, Functor.map_add, hf, hg]; simp
  | smul a f hf => rw [Functor.map_smul, Functor.map_smul, hf]; simp

/-- An inclusion of surfaces induces a functor of skein categories: for open subsets `U ≤ V`
of one oriented surface there is an additive functor from the skein category of `U` to that of
`V` which sends a boundary to the same boundary and the morphism of a diagram to the morphism
of the same diagram, read over `V`. -/
theorem exists_inclusion_functor {V : Opens M} (h : U ≤ V) :
    ∃ G : SkeinCat k θ U ⥤ SkeinCat k θ V,
      (∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (T : SurfaceDiagram U X Y),
        Arrow.mk (G.map (homMk k θ T)) = Arrow.mk (homMk k θ (T.inclusion h))) ∧
      (∀ {P Q : SkeinCat k θ U} (f g : P ⟶ Q), G.map (f + g) = G.map f + G.map g) ∧
      ∀ {P Q : SkeinCat k θ U} (a : k) (f : P ⟶ Q), G.map (a • f) = a • G.map f := by
  have hadd := inclusion_additive k θ (C := C) h
  exact ⟨inclusion k θ h,
    fun {X Y} T => congrArg (Arrow.mk (X := obj k θ (X.inclusion h)) (Y := obj k θ (Y.inclusion h)))
      (inclusion_map_homMk k θ h T),
    fun f g => Functor.map_add _, fun a f => inclusion_map_smul k θ h a f⟩

/-- The category of ribbon diagrams over the square, `RibbonGraphB.RibbonCat`, maps onto the
skein category of the open square of the plane: there is a functor that is bijective on
objects, surjective on the morphisms between every two objects, and sends the morphism of a
diagram over the square to the morphism of the same diagram over the open square of the
plane. -/
theorem exists_functor_of_ribbonCat (hθ : TensorCat.IsRibbon θ) :
    ∃ G : RibbonCat k C ⥤ SkeinCat k θ (openSquareOpens : Opens (ℝ × ℝ)),
      Function.Bijective G.obj ∧
      (∀ A B : Boundary C, Function.Surjective (G.map (X := A) (Y := B))) ∧
      ∀ {A B : Boundary C} (F : Diagram A B), Arrow.mk (G.map (X := A) (Y := B) (F.toHom k)) =
        Arrow.mk (homMk k θ F.toSurface) :=
  ⟨ofSquare k hθ, ofSquare_obj_bijective k hθ, ofSquare_map_surjective k hθ,
    fun {A B} F => congrArg (Arrow.mk (X := obj k θ A.toSurface) (Y := obj k θ B.toSurface))
      (ofSquare_map_toHom k hθ F)⟩

/-! ### Values -/

/-- Over a non-zero ring of coefficients the skein category of the empty surface is not zero:
the identity of its object is not the zero morphism. -/
theorem bot_id_ne_zero [Nontrivial k] (P : SkeinCat k θ (⊥ : Opens M)) : 𝟙 P ≠ 0 :=
  id_ne_zero_of_bot k θ P

/-- Over an open subset of the plane that contains the closed unit square, the relations of
the category of coefficients hold between drawings: a linear combination of the morphisms of
diagrams over the square is zero if the diagrams are the drawings of expressions in elementary
graphs whose values under the functor of Reshetikhin and Turaev cancel with the same
coefficients. -/
theorem plane_relation (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) {X Y : Boundary C} {A B : FreeMonoidalCategory (C × Bool)}
    {n : ℕ} (c : Fin n → k) (D : Fin n → RibbonDiagramB C A B) (E : Fin n → Diagram X Y)
    (hE : ∀ i, (E i).figure = RibbonDiagramB.figure (D i))
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∑ i, c i • homMk k θ ((E i).toSurface.inclusion hle) = 0 :=
  sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle c D E hE h

/-- The crossing relation over the plane. Let `V` be a colour whose braiding with itself is the
multiple `q` of the identity, and `X` the row of the colour `V` with the sign `+`. Over an open
subset of the plane that contains the closed unit square, the crossing of two ribbons of colour
`V` is drawn by a diagram, and the morphism of every diagram that draws it is `q` times the
identity. -/
theorem crossing_eq_smul_id (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (V : C) (q : k) (hq : (β_ V V).hom = q • 𝟙 (V ⊗ V))
    {X : FreeMonoidalCategory (C × Bool)} (hX : X = FreeMonoidalCategory.of (V, true)) :
    (∃ E : Diagram (RibbonDiagramB.boundary (X ⊗ X)) (RibbonDiagramB.boundary (X ⊗ X)),
      E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossing X X)) ∧
    ∀ E : Diagram (RibbonDiagramB.boundary (X ⊗ X)) (RibbonDiagramB.boundary (X ⊗ X)),
      E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossing X X) →
      homMk k θ (E.toSurface.inclusion hle) = q • 𝟙 _ := by
  subst hX
  refine ⟨RibbonDiagramB.isDrawn_crossing _ _, fun E hE => ?_⟩
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C)
    (FreeMonoidalCategory.of (V, true) ⊗ FreeMonoidalCategory.of (V, true))
  have hvert : (I.toSurface.inclusion hle).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
  have hrel := sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle ![1, -q]
    ![RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true)),
      RibbonDiagramB.id (FreeMonoidalCategory.of (V, true) ⊗ FreeMonoidalCategory.of (V, true))]
    ![E, I] (fun i => by fin_cases i <;> [exact hE; exact hI])
    (by
      rw [Fin.sum_univ_two]
      change (1 : k) • (β_ V V).hom + (-q) • 𝟙 (V ⊗ V) = 0
      rw [hq, one_smul, neg_smul, add_neg_cancel])
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (1 : k) • homMk k θ (E.toSurface.inclusion hle) +
      (-q) • homMk k θ (I.toSurface.inclusion hle) = 0 := hrel
  rw [homMk_eq_id k θ hvert, one_smul, neg_smul, add_neg_eq_zero] at hrel'
  exact hrel'

/-- The twist relation over the plane. Let `V` be a colour on which the twist `θ` is the
multiple `t` of the identity. Over an open subset of the plane that contains the closed unit
square, the ribbon of colour `V` with one full twist is drawn by a diagram, and the morphism of
every diagram that draws it is `t` times the identity. -/
theorem twist_eq_smul_id (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (V : C) (t : k) (ht : θ.hom.app V = t • 𝟙 V) :
    (∃ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))) ∧
    ∀ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (V, true))),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))) →
      homMk k θ (E.toSurface.inclusion hle) = t • 𝟙 _ := by
  refine ⟨RibbonDiagramB.isDrawn_twist _, fun E hE => ?_⟩
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C) (FreeMonoidalCategory.of (V, true))
  have hvert : (I.toSurface.inclusion hle).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
  have hrel := sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle ![1, -t]
    ![RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)),
      RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))]
    ![E, I] (fun i => by fin_cases i <;> [exact hE; exact hI])
    (by
      have key : ∀ f g : V ⟶ V, f = t • g → (1 : k) • f + (-t) • g = 0 := by
        intro f g h
        rw [h, one_smul, neg_smul, add_neg_cancel]
      rw [Fin.sum_univ_two]
      exact key (θ.hom.app V) (𝟙 V) ht)
  rw [Fin.sum_univ_two] at hrel
  have hrel' : (1 : k) • homMk k θ (E.toSurface.inclusion hle) +
      (-t) • homMk k θ (I.toSurface.inclusion hle) = 0 := hrel
  rw [homMk_eq_id k θ hvert, one_smul, neg_smul, add_neg_eq_zero] at hrel'
  exact hrel'

/-! ### Values in the cube -/

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Equal drawings have equal values: for a ribbon structure, two expressions in elementary
graphs between the same rows that draw the same figure have the same value under the functor
of Reshetikhin and Turaev, in every category of coefficients. -/
theorem eval_eq_of_figure_eq (hθ : TensorCat.IsRibbon θ)
    {A B : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C A B}
    (h : RibbonDiagramB.figure D = RibbonDiagramB.figure D') :
    RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D' :=
  RibbonDiagramB.eval_eq_of_figure_eq hθ.1.app_unit h

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsOrientedAtlas M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- The choice of expressions in the cube is harmless: if the parts of the diagrams inside one
embedded cube are drawn by two families of expressions, possibly between other rows, then the
combination of the values of one family vanishes exactly when that of the other does. -/
theorem sum_smul_eval_eq_zero_iff_of_inside (hθ : TensorCat.IsRibbon θ)
    {ε : ℝ × ℝ × ℝ → M × ℝ} (hε : IsSurfaceCube U ε) {n : ℕ} (c : Fin n → k)
    (T : Fin n → SurfaceFigure M C) {A B A' B' : FreeMonoidalCategory (C × Bool)}
    (D : Fin n → RibbonDiagramB C A B) (D' : Fin n → RibbonDiagramB C A' B')
    (hD : ∀ i, (T i).inside (ε '' Icc 0 1) = (RibbonDiagramB.figure (D i)).push ε)
    (hD' : ∀ i, (T i).inside (ε '' Icc 0 1) = (RibbonDiagramB.figure (D' i)).push ε) :
    ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 ↔
      ∑ i, c i • RibbonDiagramB.eval θ (D' i) = 0 :=
  hε.sum_smul_eval_eq_zero_iff hθ.1.app_unit c D D' fun i => (hD i).symm.trans (hD' i)

/-- Inside the cube only the class under deformations with fixed ends counts: over the plane a
diagram of the cube that deforms into the drawing of an expression gives the morphism of that
drawing, even if its ribbons meet the coupons at other points of their bases or in other
directions. -/
theorem plane_homMk_eq_of_isDeformableTo (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    {A B : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C A B)
    (E E' : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (hdef : E.IsDeformableTo E') (hE' : E'.figure = RibbonDiagramB.figure D) :
    homMk k θ (E.toSurface.inclusion hle) = homMk k θ (E'.toSurface.inclusion hle) := by
  have h := sum_smul_homMk_eq_zero k θ ![1, -1] _
    (Diagram.isCubeRelation_toSurface_of_isDeformableTo k θ hθ hU hle ![1, -1] ![D, D] ![E, E']
      ![E', E'] (fun i => by fin_cases i <;> [exact hdef; exact Relation.EqvGen.refl _])
      (fun i => by fin_cases i <;> exact hE')
      (by
        rw [Fin.sum_univ_two]
        change (1 : k) • RibbonDiagramB.eval θ D + (-1 : k) • RibbonDiagramB.eval θ D = 0
        rw [one_smul, neg_smul, one_smul, add_neg_cancel]))
  rw [Fin.sum_univ_two] at h
  have h' : (1 : k) • homMk k θ (E.toSurface.inclusion hle) +
      (-1 : k) • homMk k θ (E'.toSurface.inclusion hle) = 0 := h
  rw [one_smul, neg_smul, one_smul, add_neg_eq_zero] at h'
  exact h'

/-- Isotopies inside a cube may let ribbons slide. Over every surface, let two diagrams agree away
from an embedded cube, and let their parts in the cube be diagrams of the cube of which the one
deforms into the other through ribbon diagrams with fixed ends: the ribbons may slide along the
bases of the coupons and leave them in other directions, and the coupons may be parametrised
anew. The two diagrams give the same morphism. -/
theorem homMk_eq_of_isDeformableTo (hθ : TensorCat.IsRibbon θ) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (hε : IsSurfaceCube U ε) {A B : FreeMonoidalCategory (C × Bool)}
    {E E' : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B)}
    (hdef : E.IsDeformableTo E') {S S' : SurfaceDiagram U X Y}
    (hS : S.figure.inside (ε '' Icc 0 1) = E.figure.push ε)
    (hS' : S'.figure.inside (ε '' Icc 0 1) = E'.figure.push ε)
    (hout : S.figure.outside (ε '' Icc 0 1) = S'.figure.outside (ε '' Icc 0 1)) :
    homMk k θ S = homMk k θ S' :=
  FurtherNotions.RibbonCube.homMk_eq_of_isDeformableTo k hθ hε hdef hS hS' hout

/-- A ribbon that joins two coupons may be attached at any points of their bases: over the plane,
moving the coupons of two morphisms `f : 𝟙_ C ⟶ V` and `g : V ⟶ 𝟙_ C` sideways along the ends of
the ribbon that joins them does not change the morphism. -/
theorem homMk_dumbbellSlide (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {V : C} (f : 𝟙_ C ⟶ V)
    (g : V ⟶ 𝟙_ C) :
    homMk k θ ((Diagram.dumbbell (A := Boundary.empty) (B := Boundary.empty) rfl rfl true
        (Diagram.dumbbellColouring f g)).toSurface.inclusion hle) =
      homMk k θ ((Diagram.dumbbellSlide rfl rfl true (Diagram.dumbbellColouring f g) (1 / 6)
        (by norm_num)).toSurface.inclusion hle) :=
  (plane_homMk_eq_of_isDeformableTo k θ hθ hU hle (A := FreeMonoidalCategory.unit)
    (B := FreeMonoidalCategory.unit)
    ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (FreeMonoidalCategory.of (V, true)) f).comp
      (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true)) FreeMonoidalCategory.unit g)) _ _
    (Diagram.isDeformableTo_dumbbellSlide rfl rfl true _).symm
    (Diagram.figure_comp_coupon_coupon f g)).symm

omit [MonoidalLinear k C] in
/-- The choice of a deformation is harmless: two expressions into whose drawings one diagram of
the cube deforms with fixed ends have the same value, so the value that the cube relation reads
off a part in the cube depends only on that part. -/
theorem eval_eq_of_isDeformableTo (hθ : TensorCat.IsRibbon θ)
    {A B : FreeMonoidalCategory (C × Bool)} (D D' : RibbonDiagramB C A B)
    (E E₁ E₂ : Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B))
    (h₁ : E.IsDeformableTo E₁) (hE₁ : E₁.figure = RibbonDiagramB.figure D)
    (h₂ : E.IsDeformableTo E₂) (hE₂ : E₂.figure = RibbonDiagramB.figure D') :
    RibbonDiagramB.eval θ D = RibbonDiagramB.eval θ D' := by
  have h := (RibbonDiagramB.hasValue_presentedVal hθ D E₁ hE₁).symm.trans
    (((h₁.symm.trans h₂).presentedVal_eq hθ (RibbonDiagramB.isCentred_boundary A)
      (RibbonDiagramB.isCentred_boundary B)).trans
      (RibbonDiagramB.hasValue_presentedVal hθ D' E₂ hE₂))
  rwa [cancel_epi, cancel_mono] at h

/-- Over the plane the skein category gives the coefficients back: for a ribbon structure there
is a linear equivalence from the category of coefficients to the skein category of the plane
that sends an object to the point `(1 / 2, 1 / 2)` with the framing `(1, 0)`, that colour and
the sign `+`. So the relations identify neither more nor fewer morphisms than the coefficients
do. -/
theorem plane_exists_equivalence_colours (hθ : TensorCat.IsRibbon θ) :
    ∃ F : C ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)), F.IsEquivalence ∧
      (∀ {V W : C} (a : k) (f g : V ⟶ W), F.map (a • f + g) = a • F.map f + F.map g) ∧
      ∀ V : C, ∃ P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C,
        F.obj V = obj k θ P ∧ P.pts = {(centreFramed, (V, true))} :=
  ⟨pointCoupon k θ hθ, isEquivalence_pointCoupon_of_isRibbon k hθ,
    fun a f g => pointCoupon_map_smul_add k θ hθ a f g, fun V =>
      ⟨SurfaceBoundary.single ⊤ centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) V true,
        congrArg (obj k θ) (point_toSurface_inclusion (U := ⊤) _ trivial _ V true), rfl⟩⟩

/-- The outside of the cube matters. If the unit object of the coefficients is not zero, then,
over every surface, the diagram without ribbons and coupons and a diagram with a coupon
coloured by zero do not vanish in a cube with the coefficients `1` and `c`: a cube without the
coupon sees a difference outside, and in a cube that meets the coupon the value of the second
part is zero and that of the empty part is not. -/
theorem not_isCubeRelation_empty_zeroCoupon (hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (c : k)
    (T T' : SurfaceDiagram U X Y) (hT : T.figure = (∅, ∅))
    {w : (unitSquare → M × ℝ) × Arrow C} (hw : w ∈ T'.figure.2)
    (h0 : w.2 = Arrow.mk (0 : 𝟙_ C ⟶ 𝟙_ C)) :
    ¬ SurfaceDiagram.IsCubeRelation k θ ![1, c] ![T, T'] :=
  SurfaceDiagram.not_isCubeRelation_of_figure_eq_empty_of_zero hne c T T' hT hw h0

/-- The outside of the cube matters over the plane: the empty diagram over the square and the
single coupon coloured by zero do not vanish in a cube with the coefficients `1` and `c`, if
the unit object of the coefficients is not zero. -/
theorem not_isCubeRelation_void_floating (hne : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (c : k)
    {U : Opens (ℝ × ℝ)} (hle : openSquareOpens ≤ U) {A B : Boundary C} (hA : A.pts = ∅)
    (hB : B.pts = ∅) :
    ¬ SurfaceDiagram.IsCubeRelation k θ ![1, c]
      ![(Diagram.void hA hB : Diagram A B).toSurface.inclusion hle,
        (Diagram.floating hA hB (0 : 𝟙_ C ⟶ 𝟙_ C)).toSurface.inclusion hle] := by
  have hv : ((Diagram.void hA hB : Diagram A B).toSurface.inclusion hle).figure = (∅, ∅) := by
    refine (Diagram.void hA hB : Diagram A B).figure_toSurface.trans ?_
    rw [Diagram.void_figure]
    simp [Figure.toSurface]
  have hf : ((fun p : ℝ × ℝ × ℝ => (((p.1, p.2.1), p.2.2) : (ℝ × ℝ) × ℝ)) ∘
      unitSquare.domRestrict Diagram.midPlaque, Arrow.mk (0 : 𝟙_ C ⟶ 𝟙_ C)) ∈
      ((Diagram.floating hA hB (0 : 𝟙_ C ⟶ 𝟙_ C)).toSurface.inclusion hle).figure.2 := by
    have e : ((Diagram.floating hA hB (0 : 𝟙_ C ⟶ 𝟙_ C)).toSurface.inclusion hle).figure =
        (Diagram.floating hA hB (0 : 𝟙_ C ⟶ 𝟙_ C) : Diagram A B).figure.toSurface :=
      Diagram.figure_toSurface _
    rw [e, Diagram.floating_figure]
    exact ⟨_, rfl, rfl⟩
  exact not_isCubeRelation_empty_zeroCoupon k θ hne c _ _ hv hf rfl

/-- A combination that vanishes in a cube for every category of coefficients, of any
characteristic: a drawing taken once with the coefficient `1` and once with `-1`. -/
theorem plane_isCubeRelation_sub_self (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    {A B : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C A B) :
    ∃ T : SurfaceDiagram U ((RibbonDiagramB.boundary A).toSurface.inclusion hle)
        ((RibbonDiagramB.boundary B).toSurface.inclusion hle),
      SurfaceDiagram.IsCubeRelation k θ ![1, -1] ![T, T] := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  refine ⟨E.toSurface.inclusion hle, ?_⟩
  have h := Diagram.isCubeRelation_toSurface k θ hθ hU hle ![1, -1] ![D, D] ![E, E]
    (fun i => by fin_cases i <;> exact hE)
    (by
      rw [Fin.sum_univ_two]
      change (1 : k) • RibbonDiagramB.eval θ D + (-1 : k) • RibbonDiagramB.eval θ D = 0
      rw [one_smul, neg_smul, one_smul, add_neg_cancel])
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- Three diagrams that vanish in a cube, for every category of coefficients: the coupons of
`f`, of `g` and of `f + g`, with the coefficients `1`, `1` and `-1`. -/
theorem plane_isCubeRelation_coupon_add (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    (A B : FreeMonoidalCategory (C × Bool)) (f g : RibbonDiagramB.obj A ⟶ RibbonDiagramB.obj B) :
    ∃ E : Fin 3 → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B),
      (∀ i, (E i).figure = RibbonDiagramB.figure
        (RibbonDiagramB.coupon A B (![f, g, f + g] i))) ∧
      SurfaceDiagram.IsCubeRelation k θ ![1, 1, -1]
        fun i => (E i).toSurface.inclusion hle := by
  choose E hE using fun i : Fin 3 => RibbonDiagramB.isDrawn_coupon A B (![f, g, f + g] i)
  refine ⟨E, hE, Diagram.isCubeRelation_toSurface k θ hθ hU hle _ _ E hE ?_⟩
  rw [Fin.sum_univ_three]
  change (1 : k) • f + (1 : k) • g + (-1 : k) • (f + g) = 0
  rw [one_smul, one_smul, neg_smul, one_smul, add_neg_cancel]

/-- A drawing is its value. Over the plane, any two drawings of expressions with the same value
under the functor of Reshetikhin and Turaev give one morphism, and if the value of an expression
is a combination of the values of two others, so is its morphism. -/
theorem plane_two_term_relation (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) {X Y : Boundary C}
    {A B : FreeMonoidalCategory (C × Bool)} (a b : k) (D D₁ D₂ : RibbonDiagramB C A B)
    (E E₁ E₂ : Diagram X Y) (hE : E.figure = RibbonDiagramB.figure D)
    (hE₁ : E₁.figure = RibbonDiagramB.figure D₁) (hE₂ : E₂.figure = RibbonDiagramB.figure D₂)
    (h : RibbonDiagramB.eval θ D =
      a • RibbonDiagramB.eval θ D₁ + b • RibbonDiagramB.eval θ D₂) :
    homMk k θ (E.toSurface.inclusion hle) =
      a • homMk k θ (E₁.toSurface.inclusion hle) + b • homMk k θ (E₂.toSurface.inclusion hle) := by
  have hrel := sum_smul_homMk_toSurface_eq_zero k θ hθ hU hle ![1, -a, -b] ![D, D₁, D₂]
    ![E, E₁, E₂] (fun i => by fin_cases i <;> [exact hE; exact hE₁; exact hE₂])
    (by
      rw [Fin.sum_univ_three]
      change (1 : k) • RibbonDiagramB.eval θ D + (-a) • RibbonDiagramB.eval θ D₁ +
        (-b) • RibbonDiagramB.eval θ D₂ = 0
      rw [h, one_smul, neg_smul, neg_smul]
      abel)
  rw [Fin.sum_univ_three] at hrel
  have hrel' : (1 : k) • homMk k θ (E.toSurface.inclusion hle) +
      (-a) • homMk k θ (E₁.toSurface.inclusion hle) +
      (-b) • homMk k θ (E₂.toSurface.inclusion hle) = 0 := hrel
  rw [one_smul, neg_smul, neg_smul] at hrel'
  rw [← sub_eq_zero, ← hrel']
  abel

/-- The relations of the coefficients hold on coupons: over the plane there is a functor from
the coefficients to the skein category that sends a colour to its point and every morphism to
the diagram of its coupon, it is linear, and it sends the value of an expression between single
colours to the diagram drawn by the expression. So coupons compose and add as their colours
do, and the coupon of an identity is the identity. -/
theorem plane_exists_functor_point_coupon (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    (hc : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ U) (hv : ((1, 0) : ℝ × ℝ) ≠ 0) :
    ∃ F : C ⥤ SkeinCat k θ U,
      (∀ V : C, F.obj V = obj k θ (SurfaceBoundary.single U
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)) ∧
      (∀ {V W : C} (a : k) (f g : V ⟶ W), F.map (a • f + g) = a • F.map f + F.map g) ∧
      ∀ {V W : C} (D : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)))
        (T : SurfaceDiagram U
          (SurfaceBoundary.single U
            (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv V true)
          (SurfaceBoundary.single U
            (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hc hv W true)),
        T.figure = (RibbonDiagramB.figure D).toSurface →
          Arrow.mk (F.map (RibbonDiagramB.eval θ D)) = Arrow.mk (homMk k θ T) := by
  obtain ⟨F, hobj, hF⟩ := exists_functor_point_coupon k θ hθ hU hle hc hv
  exact ⟨F, hobj, fun {V W} a f g => functor_point_coupon_map_smul_add k θ hθ hU hle hF a f g,
    fun {V W} D T hT => functor_point_coupon_map_of_eval k θ hθ hU hle hF _ D rfl T hT⟩

/-- The unknot. Let `V` be a colour whose dimension is the multiple `d` of the identity of the
unit object. Over the plane the unknot of colour `V`, the closure of a vertical strand, is drawn
by a diagram between empty boundaries, and the morphism of every diagram that draws it is `d`
times the identity, that is `d` times the empty diagram. -/
theorem unknot_eq_smul_id (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) (V : C) (d : k)
    (hd : TensorCat.ribbonTrace θ (𝟙 V) = d • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C)) :
    (∃ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
          FreeMonoidalCategory (C × Bool))) (RibbonDiagramB.boundary FreeMonoidalCategory.unit),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) : RibbonDiagramB C _ _).closure) ∧
    ∀ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
          FreeMonoidalCategory (C × Bool))) (RibbonDiagramB.boundary FreeMonoidalCategory.unit),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) : RibbonDiagramB C _ _).closure →
      homMk k θ (E.toSurface.inclusion hle) = d • 𝟙 _ := by
  refine ⟨RibbonDiagramB.isDrawn_closure_id V, fun E hE => ?_⟩
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := C) FreeMonoidalCategory.unit
  have hvert : (I.toSurface.inclusion hle).IsVertical :=
    SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)
  have h := plane_two_term_relation k θ hθ hU hle d 0 _
    (RibbonDiagramB.id FreeMonoidalCategory.unit)
    (RibbonDiagramB.id FreeMonoidalCategory.unit) E I I hE hI hI (by
      rw [zero_smul, add_zero, RibbonDiagramB.eval_closure, RibbonDiagramB.eval_id,
        RibbonDiagramB.eval_id]
      exact (TensorCat.ribbonTrace_eq_braiding_comp_evaluation θ (𝟙 V)).symm.trans hd)
  rw [h, zero_smul, add_zero, homMk_eq_id k θ hvert]

/-- The skein relations of a braiding that is a combination of the identity and of a turnback,
with the relation of the loop. Let `V` be a colour and `p : V ⊗ V ⟶ 𝟙`, `i : 𝟙 ⟶ V ⊗ V` be
morphisms with `β = a • 𝟙 + b • (p ≫ i)`, `β⁻¹ = b • 𝟙 + a • (p ≫ i)` and `i ≫ p = δ • 𝟙`.
Over the plane, the two crossings of the colour `V` are the same combinations of the two parallel
ribbons and of the turnback made of the coupons `p` and `i`, and the loop made of `i` and `p`
is `δ` times the empty diagram. -/
theorem kauffman_relations (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U) (V : C) (a b δ : k)
    (p : V ⊗ V ⟶ 𝟙_ C) (i : 𝟙_ C ⟶ V ⊗ V)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + b • (p ≫ i))
    (hβ' : (β_ V V).inv = b • 𝟙 (V ⊗ V) + a • (p ≫ i)) (hloop : i ≫ p = δ • 𝟙 (𝟙_ C)) :
    let W : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.of (V, true)
    let cp : RibbonDiagramB C (W.tensor W) FreeMonoidalCategory.unit :=
      RibbonDiagramB.coupon (W.tensor W) FreeMonoidalCategory.unit p
    let ci : RibbonDiagramB C FreeMonoidalCategory.unit (W.tensor W) :=
      RibbonDiagramB.coupon FreeMonoidalCategory.unit (W.tensor W) i
    (∀ E F Z : Diagram (RibbonDiagramB.boundary (W.tensor W))
        (RibbonDiagramB.boundary (W.tensor W)),
      F.figure = (RibbonDiagramB.boundary (W.tensor W)).cylinder →
      Z.figure = RibbonDiagramB.figure (cp.comp ci) →
      (E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossing W W) →
        homMk k θ (E.toSurface.inclusion hle) =
          a • 𝟙 _ + b • homMk k θ (Z.toSurface.inclusion hle)) ∧
      (E.figure = RibbonDiagramB.figure (RibbonDiagramB.crossingInv W W) →
        homMk k θ (E.toSurface.inclusion hle) =
          b • 𝟙 _ + a • homMk k θ (Z.toSurface.inclusion hle))) ∧
    ∀ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.unit :
          FreeMonoidalCategory (C × Bool))) (RibbonDiagramB.boundary FreeMonoidalCategory.unit),
      E.figure = RibbonDiagramB.figure (ci.comp cp) →
      homMk k θ (E.toSurface.inclusion hle) = δ • 𝟙 _ := by
  intro W cp ci
  refine ⟨fun E F Z hF hZ => ?_, fun E hE => ?_⟩
  · have hvert : (F.toSurface.inclusion hle).IsVertical :=
      SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff F).2 hF)
    constructor
    · intro hE
      rw [plane_two_term_relation k θ hθ hU hle a b _ (RibbonDiagramB.id _) _ E F Z hE hF hZ hβ,
        homMk_eq_id k θ hvert]
    · intro hE
      rw [plane_two_term_relation k θ hθ hU hle b a _ (RibbonDiagramB.id _) _ E F Z hE hF hZ hβ',
        homMk_eq_id k θ hvert]
  · obtain ⟨N, hN⟩ := RibbonDiagramB.isDrawn_id (C := C) FreeMonoidalCategory.unit
    have hvert : (N.toSurface.inclusion hle).IsVertical :=
      SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff N).2 hN)
    rw [plane_two_term_relation k θ hθ hU hle δ 0 _ (RibbonDiagramB.id FreeMonoidalCategory.unit)
      (RibbonDiagramB.id FreeMonoidalCategory.unit) E N N hE hN hN
      (by rw [zero_smul, add_zero]; exact hloop), zero_smul, add_zero, homMk_eq_id k θ hvert]

/-! ### Coefficients in graded lines -/

section Lines

open CategoryTheory.SphericalStructureSanity

variable {G : Type} [CommGroup G] (ϑ : 𝟭 (Ln (ZMod 2) G) ≅ 𝟭 (Ln (ZMod 2) G)) {W : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W (Ln (ZMod 2) G)}

/-- The skein category of a surface is not zero. Let the coefficients be the lines graded by a
commutative group, over the field with two elements, with any twist. Over every open subset of
every oriented surface, empty or not, the identity of every object of the skein category is
not the zero morphism. -/
theorem lines_id_ne_zero (P : SkeinCat (ZMod 2) ϑ W) : 𝟙 P ≠ 0 :=
  id_ne_zero_of_lines ϑ P

/-- With coefficients in graded lines over the field with two elements, the morphism of the
skein category given by a diagram without coupons is not zero, over every surface. -/
theorem lines_homMk_ne_zero (T : SurfaceDiagram W A B) (hT : T.graph.coupons = 0) :
    homMk (ZMod 2) ϑ T ≠ 0 :=
  homMk_ne_zero_of_weight ϑ T (T.weight_eq_one_of_coupons hT)

/-- A single diagram does not vanish in a cube: with coefficients in graded lines over the field
with two elements, the combination of one diagram without coupons, with the coefficient `1`,
does not vanish in a cube, over every surface. -/
theorem lines_not_isCubeRelation_single (T : SurfaceDiagram W A B) (hT : T.graph.coupons = 0) :
    ¬ SurfaceDiagram.IsCubeRelation (ZMod 2) ϑ (fun _ : Fin 1 => (1 : ZMod 2)) fun _ => T :=
  SurfaceDiagram.not_isCubeRelation_single ϑ T (T.weight_eq_one_of_coupons hT)

/-- A combination of two diagrams that vanishes in a cube. Over an open subset of the plane that
contains the closed unit square, with coefficients in graded lines over the field with two
elements and the identity as twist, there is a diagram without coupons whose double, the
combination of the diagram taken twice with the coefficients `1` and `1`, vanishes in a cube:
the values of the two parts in the cube cancel, `1 + 1` being zero, while neither is zero. -/
theorem lines_exists_isCubeRelation_double {U : Opens (ℝ × ℝ)} (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (G : Type) [CommGroup G] :
    ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Ln (ZMod 2) G)) (T : SurfaceDiagram U X X),
      T.graph.coupons = 0 ∧
      SurfaceDiagram.IsCubeRelation (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G)))
        (fun _ : Fin 2 => (1 : ZMod 2)) fun _ => T := by
  obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn_id (C := Ln (ZMod 2) G) FreeMonoidalCategory.unit
  have h0 : I.graph.coupons = 0 := by
    have e : I.figure.2 = ∅ := by
      rw [hI]
      rfl
    have hE : IsEmpty (Fin I.graph.coupons) := range_eq_empty_iff.1 e
    by_contra hne
    exact hE.false ⟨0, Nat.pos_of_ne_zero hne⟩
  refine ⟨_, I.toSurface.inclusion hle, h0, ?_⟩
  refine Diagram.isCubeRelation_toSurface (ZMod 2) _ isRibbon_refl hU hle _
    (fun _ => RibbonDiagramB.id FreeMonoidalCategory.unit) (fun _ => I) (fun _ => hI) ?_
  rw [Fin.sum_univ_two, ← add_smul]
  have e : (1 : ZMod 2) + 1 = 0 := by decide
  rw [e, zero_smul]

/-- The twist relation for graded lines. Over an open subset of the plane that contains the
closed unit square, with coefficients in graded lines over the field with two elements and the
identity as twist, the ribbon of any colour with one full twist is drawn by a diagram, and the
morphism of every diagram that draws it is the identity, which is not zero. -/
theorem lines_twist_eq_id {U : Opens (ℝ × ℝ)} (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (g : Ln (ZMod 2) G) :
    (∃ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (g, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (g, true))),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (g, true)))) ∧
    ∀ E : Diagram (RibbonDiagramB.boundary (FreeMonoidalCategory.of (g, true)))
        (RibbonDiagramB.boundary (FreeMonoidalCategory.of (g, true))),
      E.figure = RibbonDiagramB.figure
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (g, true))) →
      homMk (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) (E.toSurface.inclusion hle) = 𝟙 _ ∧
        homMk (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) (E.toSurface.inclusion hle) ≠ 0 := by
  have h := twist_eq_smul_id (ZMod 2) (Iso.refl (𝟭 (Ln (ZMod 2) G))) isRibbon_refl hU hle g 1
    (by rw [one_smul]; rfl)
  refine ⟨h.1, fun E hE => ?_⟩
  have e := h.2 E hE
  rw [one_smul] at e
  exact ⟨e, e ▸ id_ne_zero_of_lines _ _⟩

end Lines

/-! ### The helpers -/

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The standard cube: over an open subset of the plane that contains the closed unit square,
the map `(x, y, t) ↦ ((x, y), t)` is an orientation-preserving embedding of the cube. -/
theorem isSurfaceCube_standard {U : Opens (ℝ × ℝ)} (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) :
    IsSurfaceCube U fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2) :=
  isSurfaceCube_surfacePt hU

/-- The standard cube lies over an open subset of the plane only if the subset contains the closed
unit square: a cube covers no puncture. -/
theorem isSurfaceCube_standard_iff {U : Opens (ℝ × ℝ)} :
    (IsSurfaceCube U fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) ↔ Icc (0 : ℝ × ℝ) 1 ⊆ U :=
  ⟨fun h q hq => (h.2.2.2 (q.1, q.2, 0)
    ⟨⟨hq.1.1, hq.1.2, le_rfl⟩, hq.2.1, hq.2.2, zero_le_one⟩).1, isSurfaceCube_standard⟩

/-- The mirror image of the standard cube is not an embedded cube: the map
`(x, y, t) ↦ ((y, x), t)`, which exchanges the two coordinates of the plane, reverses the
orientation. -/
theorem not_isSurfaceCube_mirror (U : Opens (ℝ × ℝ)) :
    ¬ IsSurfaceCube U fun p : ℝ × ℝ × ℝ => ((p.2.1, p.1), p.2.2) := by
  intro h
  have hpos := (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).2.2
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hd : ∀ w : ℝ × ℝ × ℝ,
      spaceDeriv (M := ℝ × ℝ) (fun p : ℝ × ℝ × ℝ => ((p.2.1, p.1), p.2.2)) 0 w = L w := by
    intro w
    have e := spaceDeriv_plane (f := fun p : ℝ × ℝ × ℝ => L p) (x := 0)
      L.differentiableAt w
    rw [ContinuousLinearMap.fderiv] at e
    exact e
  rw [hd, hd, hd] at hpos
  norm_num [det3, L] at hpos

/-- An embedded cube does not overlap itself: the map
`(x, y, t) ↦ (((1 + x) cos 4πy, (1 + x) sin 4πy), t)`, which winds the cube twice round an annulus
of the plane, is no embedded cube, although it is smooth and keeps the orientation. -/
theorem not_isSurfaceCube_winding (U : Opens (ℝ × ℝ)) :
    ¬ IsSurfaceCube U fun p : ℝ × ℝ × ℝ =>
      (((1 + p.1) * Real.cos (4 * Real.pi * p.2.1), (1 + p.1) * Real.sin (4 * Real.pi * p.2.1)),
        p.2.2) := by
  intro h
  have hinj := h.2.2.1
  have h2 : 4 * Real.pi * 2⁻¹ = 2 * Real.pi := by ring
  have e := @hinj (0, 0, 0) (by simp [Prod.le_def]) (0, 1 / 2, 0) (by norm_num [Prod.le_def])
    (by simp [h2])
  norm_num at e

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- An embedded cube lies over a non-empty surface: the empty open subset contains no embedded
cube. -/
theorem isSurfaceCube_ne_bot {ε : ℝ × ℝ × ℝ → M × ℝ} (h : IsSurfaceCube U ε) : U ≠ ⊥ := by
  rintro rfl
  exact not_isSurfaceCube_bot ε h

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- An embedded cube of an open subset is an embedded cube of every larger open subset. -/
theorem isSurfaceCube_of_le {V : Opens M} (hUV : U ≤ V) {ε : ℝ × ℝ × ℝ → M × ℝ}
    (h : IsSurfaceCube U ε) : IsSurfaceCube V ε :=
  h.mono hUV

/-- Over the empty surface no linear combination of diagrams vanishes in a cube, not even the
empty combination: the relation needs an embedded cube. -/
theorem isCubeRelation_ne_bot {n : ℕ} {c : Fin n → k} {T : Fin n → SurfaceDiagram U X Y}
    (h : SurfaceDiagram.IsCubeRelation k θ c T) : U ≠ ⊥ := by
  rintro rfl
  exact SurfaceDiagram.not_isCubeRelation_bot k θ c T h

/-- A linear combination of diagrams that vanishes in a cube of an open subset vanishes in a
cube of every larger open subset, where the diagrams are read over the larger subset. -/
theorem isCubeRelation_of_le {V : Opens M} (hUV : U ≤ V) {n : ℕ} {c : Fin n → k}
    {T : Fin n → SurfaceDiagram U X Y} (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).inclusion hUV :=
  h.inclusion k θ hUV

omit [BraidedCategory C] [Preadditive C] in
/-- Over the open square of the plane, the stacks of diagrams are the stacks of diagrams over
the square, `RibbonGraphB.Diagram.IsStack`. -/
theorem isStack_square_iff {A B D : Boundary C} (F : Diagram A B) (G : Diagram B D)
    (H : Diagram A D) : F.toSurface.IsStack G.toSurface H.toSurface ↔ F.IsStack G H :=
  Diagram.isStack_toSurface_iff F G H

omit [BraidedCategory C] [Preadditive C] in
/-- Over the open square of the plane, the diagrams of vertical ribbons are those over the
square, `RibbonGraphB.Diagram.IsVertical`. -/
theorem isVertical_square_iff {A : Boundary C} (E : Diagram A A) :
    E.toSurface.IsVertical ↔ E.IsVertical :=
  Diagram.isVertical_toSurface_iff E

omit [BraidedCategory C] [Preadditive C] in
/-- Over every oriented surface the diagram of one vertical ribbon over a framed point consists
of vertical ribbons, and it is a stack of itself below itself. -/
theorem vertical_isVertical_and_isStack (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (V : C) (d : Bool) :
    (SurfaceDiagram.vertical U ξ hξ hv V d).IsVertical ∧
      (SurfaceDiagram.vertical U ξ hξ hv V d).IsStack (SurfaceDiagram.vertical U ξ hξ hv V d)
        (SurfaceDiagram.vertical U ξ hξ hv V d) :=
  ⟨SurfaceDiagram.isVertical_vertical U ξ hξ hv V d,
    (SurfaceDiagram.isVertical_vertical U ξ hξ hv V d).isStack⟩

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The two retractions send the heights `[0, 1]` onto the two halves: the lower one sends the
heights `0` and `1` to `0` and `1 / 2`, the upper one to `1 / 2` and `1`, and both keep the
point of the surface. -/
theorem surfaceSqueeze_heights (p : M) :
    surfaceSqueeze false (p, 0) = (p, 0) ∧ surfaceSqueeze false (p, 1) = (p, 1 / 2) ∧
      surfaceSqueeze true (p, 0) = (p, 1 / 2) ∧ surfaceSqueeze true (p, 1) = (p, 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [surfaceSqueeze, level]

/-- Isotopy in the widest sense changes nothing. If a diagram is deformed smoothly through ribbon
diagrams on one coloured graph with fixed bottom and top, the ribbons sliding along the bases of the
coupons and the coupons being parametrised anew on the way, then the diagrams at the beginning and
at the end give one morphism of the skein category. -/
theorem homMk_eq_of_isDeformationStep {S S' : SurfaceDiagram U X Y} (h : IsDeformationStep S S') :
    homMk k θ S = homMk k θ S' :=
  isomorphic_relation k θ (.rel _ _ (.inr h))

end Skein

/-! ### Stacks over every surface -/

section EverySurface

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Over every oriented surface, closed surfaces among them, every two composable diagrams have a
stack, the composite of their morphisms in the category of ribbon diagrams is the morphism of that
one diagram, and so the morphisms between two boundaries are the linear combinations of the
morphisms of single diagrams. -/
theorem ribbon_hom_mem_span :
    (∀ {B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
        (G : SurfaceDiagram U B Y), ∃ H : SurfaceDiagram U X Y,
          F.IsStack G H ∧ F.toHom k ≫ G.toHom k = H.toHom k) ∧
      ∀ f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y,
        f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => T.toHom k) := by
  refine ⟨fun F G => ?_, fun f => ribbon_hom_mem_span_of_exists_isStack k
    (fun F G => Checks.SkeinCategory.exists_isStack F G) f⟩
  obtain ⟨H, hH⟩ := Checks.SkeinCategory.exists_isStack F G
  exact ⟨H, hH, SurfaceRibbonCat.toHom_comp_toHom k hH⟩

/-- Over every oriented Hausdorff surface the morphisms of the category of ribbon diagrams between
two boundaries have the isomorphism classes of diagrams as a basis: over a non-zero ring two
diagrams give one morphism exactly when they are isomorphic. -/
theorem ribbon_toHom_eq_iff_and_exists_basis [T2Space M] :
    (Nontrivial k → ∀ T T' : SurfaceDiagram U X Y, T.toHom k = T'.toHom k ↔ T.Isomorphic T') ∧
      ∃ b : Module.Basis (Quot (SurfaceDiagram.Isomorphic (A := X) (B := Y))) k
        (SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y), ∀ T, b (Quot.mk _ T) = T.toHom k :=
  ⟨fun _ _ _ => Checks.SkeinCategory.toHom_eq_toHom_iff k,
    Checks.SkeinCategory.exists_basis_toHom k X Y⟩

variable [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Over every oriented surface the morphisms of the skein category between two boundaries are the
linear combinations of the morphisms of single diagrams. -/
theorem hom_mem_span (f : obj k θ X ⟶ obj k θ Y) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => homMk k θ T) :=
  hom_mem_span_of_exists_isStack k θ (fun F G => Checks.SkeinCategory.exists_isStack F G) f

/-- The morphisms are the diagrams modulo isotopy and the relations in cubes. Over every oriented
Hausdorff surface a linear combination of diagrams from `X` to `Y` is zero in the skein category
exactly when it is a linear combination of differences of two isomorphic diagrams and of
combinations of diagrams from `X` to `Y` that vanish in a cube. -/
theorem ker_linearCombination_homMk [T2Space M] :
    LinearMap.ker (Finsupp.linearCombination k fun T : SurfaceDiagram U X Y => homMk k θ T) =
      Submodule.span k ({r | ∃ T T' : SurfaceDiagram U X Y, T.Isomorphic T' ∧
          r = Finsupp.single T 1 - Finsupp.single T' 1} ∪
        {r | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → SurfaceDiagram U X Y),
          SurfaceDiagram.IsCubeRelation k θ c T ∧ r = ∑ i, Finsupp.single (T i) (c i)}) :=
  Checks.SkeinCategory.ker_linearCombination_homMk k θ

/-- **The endomorphisms of the empty boundary are the skein algebra.** They are the linear
combinations of the closed diagrams, those without bottom and top, and such a combination is zero
exactly when it comes from isotopies and from relations in cubes. The unit is the empty diagram, and
the product of two closed diagrams is each of their stacks. -/
theorem end_empty_eq_skein_algebra [T2Space M] :
    let O := SurfaceBoundary.empty U C
    Submodule.span k (range fun T : SurfaceDiagram U O O => homMk k θ T) = ⊤ ∧
      LinearMap.ker (Finsupp.linearCombination k fun T : SurfaceDiagram U O O => homMk k θ T) =
        Submodule.span k ({r | ∃ T T' : SurfaceDiagram U O O, T.Isomorphic T' ∧
            r = Finsupp.single T 1 - Finsupp.single T' 1} ∪
          {r | ∃ (n : ℕ) (c : Fin n → k) (T : Fin n → SurfaceDiagram U O O),
            SurfaceDiagram.IsCubeRelation k θ c T ∧ r = ∑ i, Finsupp.single (T i) (c i)}) ∧
      homMk k θ (SurfaceDiagram.empty U) = 𝟙 (obj k θ O) ∧
      ∀ F G H : SurfaceDiagram U O O, F.IsStack G H → homMk k θ F ≫ homMk k θ G = homMk k θ H := by
  refine ⟨eq_top_iff.2 fun f _ => hom_mem_span k θ f, ker_linearCombination_homMk k θ,
    vertical_relation k θ ?_, fun F G H h => stack_relation k θ h⟩
  refine (SurfaceDiagram.figure_empty U).trans ?_
  simp [SurfaceBoundary.cylinder, SurfaceBoundary.empty_pts]

end EverySurface

/-! ### Diagrams that differ outside every cube -/

/-- **The skein category sees the hole of an annulus.** The coefficients are the toric code. Let a
point of the annulus make one full turn about the hole, and let `T` be the ribbon that it traces,
coloured by the electric charge. Over the annulus `T` is no multiple of the vertical ribbon. Over
the plane, where the hole is filled, it is the vertical ribbon. -/
theorem annulus_exists_ne_smul_id (k : Type*) [CommRing k] (h2 : (2 : k) ≠ 0) :
    ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) annulus (TensorCat.Pointed
        (TensorCat.Pointed.toricBicharacter k))) (T : SurfaceDiagram annulus X X),
      T.figure = traced.figure planeTurn X ∧
        (∀ c : k, homMk k (TensorCat.Pointed.quadraticTwist _) T ≠ c • 𝟙 _) ∧
        homMk k (TensorCat.Pointed.quadraticTwist _) (T.inclusion le_top) = 𝟙 _ :=
  exists_homMk_ne_smul_id_annulus k h2 fun _ => Iff.rfl

open Checks.AnnulusLoop TensorCat in
/-- The ribbons that go around the hole of an annulus `0`, `1`, `2`, … times are linearly
independent, for the lines graded by the integers with the braiding `2 ^ (m n)` in degrees `m` and
`n`: the ribbon of degree `1` that goes around it once satisfies no polynomial equation. -/
theorem annulus_exists_transcendental :
    ∃ T : SurfaceDiagram annulusOpens (basePoint (⟨1⟩ : Pointed Bicharacter.twoPow))
        (basePoint ⟨1⟩),
      T.figure = frameStrand (turnPath 0 1 0) ⟨1⟩ ∧
        Transcendental ℚ (A := End (obj ℚ (Pointed.quadraticTwist Bicharacter.twoPow)
          (basePoint ⟨1⟩))) (homMk ℚ _ T) :=
  exists_transcendental

/-! ### Surfaces with boundary -/

section Bordered

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {S : Set M}

/-- Let the surface `S` with compact boundary be a subset of a surface without boundary, which near
each boundary point is a half-plane. Two diagrams over its interior are isotopic in `S` exactly when
they are isotopic in the interior, and every diagram of `S` between objects of the interior is
isotopic to a diagram over the interior. -/
theorem isomorphic_toIn_interior (hc : IsCompact (S \ interior S))
    (hS : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M,
      (∀ q, χ.toFun q ∈ S ↔ 0 ≤ q.1) ∧ χ.toFun 0 = p)
    (X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C) :
    (∀ T T' : SurfaceDiagram (Opens.interior S) X Y,
      (T.toIn interior_subset).Isomorphic (T'.toIn interior_subset) ↔ T.Isomorphic T') ∧
    ∀ E : DiagramIn (X.toIn interior_subset) (Y.toIn interior_subset),
      ∃ T : SurfaceDiagram (Opens.interior S) X Y, E.Isomorphic (T.toIn interior_subset) :=
  ⟨fun _ _ => ⟨FurtherNotions.BorderedSurface.isomorphic_of_toIn hc hS, fun h => h.toIn _⟩,
    FurtherNotions.BorderedSurface.exists_isomorphic_toIn hS⟩

/-- Such a surface has the category of ribbon diagrams of its interior: a functor that sends the
morphism of each diagram of the interior to that of the same diagram is an equivalence. -/
theorem ribbon_exists_equivalence_interior (hc : IsCompact (S \ interior S))
    (hS : ∀ p ∈ S \ interior S, ∃ χ : PlaneEmbedding M,
      (∀ q, χ.toFun q ∈ S ↔ 0 ≤ q.1) ∧ χ.toFun 0 = p) :
    ∃ F : SurfaceRibbonCat k (Opens.interior S) C ⥤ RibbonCatIn k S C, F.IsEquivalence ∧
      ∀ {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (Opens.interior S) C}
        (T : SurfaceDiagram (Opens.interior S) X Y),
          HEq (F.map (T.toHom k)) ((T.toIn interior_subset).toHom k) :=
  ⟨FurtherNotions.BorderedSurface.interiorFunctor k S C,
    FurtherNotions.BorderedSurface.isEquivalence_interiorFunctor k hc hS,
    fun T => heq_of_eq (FurtherNotions.BorderedSurface.interiorFunctor_map_toHom k T)⟩

/-- The closed disc is such a surface. -/
theorem ribbon_exists_equivalence_closedDisc :
    ∃ F : SurfaceRibbonCat k (Opens.interior {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}) C ⥤
      RibbonCatIn k {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} C, F.IsEquivalence :=
  ⟨_, FurtherNotions.BorderedSurface.isEquivalence_interiorFunctor k
    FurtherNotions.BorderedSurface.isCompact_boundary_closedDisc
    fun _ => FurtherNotions.BorderedSurface.exists_isHalfPlane_closedDisc⟩

end Bordered

/-! ### Surfaces in pieces -/

section Pieces

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-- A relation in one piece of a surface. If a linear combination of diagrams over `V` vanishes in a
cube, then so does the combination of the diagrams that have one diagram over `W` beside them, for
`V` and `W` disjoint. -/
theorem isCubeRelation_juxtapose {V W : Opens M} (hV : V ≤ U) (hW : W ≤ U)
    (hVW : Disjoint (V : Set M) W) {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} (S : SurfaceDiagram W A' B') {n : ℕ}
    (c : Fin n → k) (T : Fin n → SurfaceDiagram V A B) (h : SurfaceDiagram.IsCubeRelation k θ c T) :
    SurfaceDiagram.IsCubeRelation k θ c fun i => SurfaceDiagram.juxtapose hV hW hVW (T i) S :=
  SurfaceDiagram.isCubeRelation_glue (hV := hV) (hVW := hVW) S
    (fun T => SurfaceDiagram.juxtapose hV hW hVW T S)
    (fun T => SurfaceDiagram.figure_juxtapose hV hW hVW T S) h

/-- A disjoint union of surfaces has the tensor product of the skein categories. Let `U` be the
union of finitely many open pieces with disjoint closures. Diagrams over the pieces beside each
other are a functor that is universal among those linear in each variable: any other is, up to
isomorphism, this one followed by a linear functor on the skein category of `U`, and the
transformations between two linear functors are those between their composites with it. -/
theorem juxtaposeFamily_universal [T2Space M] {n : ℕ} {V : Fin n → Opens M} (hle : ∀ i, V i ≤ U)
    (hdisj : Pairwise fun i j => Disjoint (V i : Set M) (V j))
    (hU : (U : Set M) ⊆ ⋃ i, (V i : Set M))
    (hcl : Pairwise fun i j => Disjoint (closure (V i : Set M)) (closure (V j)))
    (hθ : TensorCat.IsRibbon θ) {E : Type*} [Category E] [Preadditive E] [Linear k E] :
    (∀ G : (∀ i, SkeinCat k θ (V i)) ⥤ E, G.IsSlotwiseLinear k →
      ∃ (Φ : SkeinCat k θ U ⥤ E) (_ : Φ.Additive), Φ.Linear k ∧
        Nonempty (juxtaposeFamily k θ hle hdisj ⋙ Φ ≅ G)) ∧
      ∀ (Φ Φ' : SkeinCat k θ U ⥤ E) [Φ.Additive] [Φ.Linear k] [Φ'.Additive] [Φ'.Linear k]
        (α : juxtaposeFamily k θ hle hdisj ⋙ Φ ⟶ juxtaposeFamily k θ hle hdisj ⋙ Φ'),
        ∃! β : Φ ⟶ Φ', ∀ P, β.app ((juxtaposeFamily k θ hle hdisj).obj P) = α.app P :=
  ⟨fun _ hG => exists_extension_juxtaposeFamily hle hdisj hU k θ hcl hθ hG,
    fun Φ Φ' _ _ _ _ α => existsUnique_natTrans_juxtaposeFamily hle hdisj hU k θ Φ Φ' α⟩

end Pieces

end SkeinCat

end RibbonGraphB
