import Canon.RibbonGraph.RibCat
import Canon.RibbonGraph.Hom.Sanity
import Canon.RibbonGraph.Monoidal.Sanity
import Canon.Lemmas.ComplementaryLemmas.RibbonGraph.CouponOrder
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.RowIso
import Canon.Lemmas.RibbonGraph.RibCatMonoidal
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Tests of the category of coloured ribbon graphs between sequences and its tensor product

* Rows: the empty sequence gives the object without points, a sequence with one entry the
  centre of the square and a sequence with two entries the points at the heights `1 / 4` and
  `3 / 4` of the centre line; the points of a row lie on the centre line, framed towards the
  viewer, equally spaced in the order of the sequence, with the colours and signs of the
  entries; read in their order they give the sequence back, so sequences with the same row are
  equal; the row of a concatenated sequence consists of the rows of the two sequences, each
  compressed into its strip.
* Isotopy classes: the classes of graphs form a basis of every module of morphisms, two graphs give
  the same morphism exactly when they can be deformed into each other, the class of a graph is not
  zero and a sum of two classes is not a class; coupons may bend, which no motion of space does.
* The isotopy classes over the square: the category of sequences is the full linear subcategory on
  the rows, the inclusion is an equivalence of categories, and the places chosen for the points of
  a row do not matter up to isomorphism.
* Identities and composites: the identity of a sequence is the class of the vertical bands over
  its row, the composite of the classes of two graphs is the class of every stack of them, and
  composition is bilinear.
* Examples of graphs: the endomorphisms of the empty sequence given by the empty graph and by
  a coupon; the vertical band of a sequence with one entry, directed upwards for the sign `+`;
  the coupon of a morphism between two bands of either sign, and two such coupons that do not
  commute.
* The ribbon functor of Reshetikhin and Turaev is defined on the category of sequences.
* The joining ribbons: they form a diagram from the juxtaposition of two rows to the row of the
  concatenated sequence, and with an empty sequence on one side they are the ribbons of a
  unitor of juxtaposition.
* Classes side by side: exactly one isotopy class shows two isotopy classes side by side.
* The tensor product: the tensor product of two graphs is the class of every graph that shows
  them side by side; it is bilinear; the laws of a monoidal category hold, with identities as
  associator and unitors; the tensor product of two composites is the composite of the tensor
  products; it is the juxtaposition of every monoidal structure of juxtaposition on the ribbon
  diagrams over the square, between the joining ribbons; the tensor product of two bands is the
  pair of bands, the first on the left; and the tensor product in the reverse order satisfies the
  laws of a monoidal category and is another structure.
-/

namespace RibbonGraphB

namespace RibCatSanity

open CategoryTheory MonoidalCategory Set
open Published3 (RibbonIsotopyCat)
open Published3.Links.SquareClasses (mk_eq_mk_iff)

universe w v u

section Rows

variable {C : Type u}

/-! ### Rows -/

/-- The row of the empty sequence has no point. -/
theorem row_nil : (RibCat.row ([] : List (C × Bool))).pts = ∅ := by
  ext a
  simp only [RibCat.row, mem_range, mem_empty_iff_false, iff_false]
  rintro ⟨i, -⟩
  exact absurd i.2 (by simp)

/-- The row of the empty sequence is the object with no point. -/
theorem row_nil_eq_empty : RibCat.row ([] : List (C × Bool)) = Boundary.empty :=
  Boundary.eq_of_pts_eq row_nil

/-- The row of a sequence with one entry `(X, ε)` has one point: the centre of the square,
framed by the first coordinate direction, with colour `X` and direction `ε`. -/
theorem row_singleton (X : C) (ε : Bool) :
    (RibCat.row [(X, ε)]).pts = {((1 / 2, 1 / 2), (1, 0), X, ε)} := by
  ext a
  simp only [RibCat.row, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by simpa using hi
    simp [RibCat.rowPt]
  · rintro rfl
    refine ⟨⟨0, by simp⟩, ?_⟩
    simp [RibCat.rowPt]

/-- The row of a sequence with two entries `(X, ε)` and `(Y, ε')` has two points on the centre
line: the point of the first entry at the height `1 / 4` and the point of the second entry at
the height `3 / 4`. -/
theorem row_pair (X Y : C) (ε ε' : Bool) :
    (RibCat.row [(X, ε), (Y, ε')]).pts =
      {((1 / 2, 1 / 4), (1, 0), X, ε), ((1 / 2, 3 / 4), (1, 0), Y, ε')} := by
  ext a
  simp only [RibCat.row, mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := i
    have hi' : i < 2 := by simpa using hi
    interval_cases i
    · left
      simp [RibCat.rowPt]
      norm_num
    · right
      simp [RibCat.rowPt]
      norm_num
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by simp⟩, ?_⟩
      simp [RibCat.rowPt]
      norm_num
    · refine ⟨⟨1, by simp⟩, ?_⟩
      simp [RibCat.rowPt]
      norm_num

/-- The points of a row lie on the centre line of the square and are framed by the first
coordinate direction. -/
theorem row_centre (η : List (C × Bool)) :
    ∀ a ∈ (RibCat.row η).pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, rfl⟩

/-- Along the centre line, the point of an earlier entry of a sequence comes before the point of
a later entry. -/
theorem rowPt_lt (η : List (C × Bool)) (i j : Fin η.length) (h : i < j) :
    (RibCat.rowPt η i).1.2 < (RibCat.rowPt η j).1.2 :=
  RibCat.rowPt_lt η h

/-- The point of the entry `i` of a sequence is a point of its row, and it has the colour and
the direction of that entry. -/
theorem rowPt_mem (η : List (C × Bool)) (i : Fin η.length) :
    RibCat.rowPt η i ∈ (RibCat.row η).pts ∧ (RibCat.rowPt η i).2.2 = η.get i :=
  ⟨mem_range_self i, rfl⟩

/-- The points of a row, read in their order along the centre line, have the colours and the
directions of the entries of the sequence, in the order of the sequence. -/
theorem pointList_row [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (η : List (C × Bool)) :
    (RibCat.row η).pointList.map (fun a => a.2.2) = η := by
  have h : List.ofFn (RibCat.rowPt η) = (RibCat.row η).pointList := by
    refine Boundary.eq_pointList _ ?_ fun a => ?_
    · rw [List.pairwise_ofFn]
      exact fun i j hij => Or.inl (rowPt_lt η i j hij)
    · rw [List.mem_ofFn]
      rfl
  rw [← h, List.map_ofFn]
  exact List.ofFn_get η

/-- A row has as many points as the sequence has entries. -/
theorem ncard_row (η : List (C × Bool)) : (RibCat.row η).pts.ncard = η.length := by
  have hinj : Function.Injective (RibCat.rowPt η) := fun i j h =>
    RibCat.rowPt_position_injective η (congrArg Prod.fst h)
  show (range (RibCat.rowPt η)).ncard = η.length
  rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Sequences with the same row are equal. -/
theorem row_injective [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    Function.Injective (RibCat.row (C := C)) := fun η η' h => by
  rw [← pointList_row η, h, pointList_row η']

/-- The points of a row are equally spaced: the point of the entry `i` of a sequence of `n`
entries stands at the height `(2 i + 1) / (2 n)` of the centre line, so two consecutive points
are `1 / n` apart and the first and the last are `1 / (2 n)` away from the ends of the line. -/
theorem rowPt_height (η : List (C × Bool)) (i : Fin η.length) :
    (RibCat.rowPt η i).1 = (1 / 2, (2 * ((i : ℕ) : ℝ) + 1) / (2 * η.length)) :=
  rfl

/-- The row of a concatenated sequence consists of the row of the first sequence, compressed
into the strip `y < n / (n + n')` of the square, and the row of the second, compressed into the
strip `y > n / (n + n')`, where `n` and `n'` are the numbers of entries: these are the places
at which the ribbons that join the two rows to the row of the concatenated sequence end. -/
theorem row_append_pts (η η' : List (C × Bool)) :
    (RibCat.row (η ++ η')).pts =
      Boundary.movePt (Block.rect 0 1 0 (η.length / (η.length + η'.length))) '' (RibCat.row η).pts ∪
        Boundary.movePt (Block.rect 0 1 (η.length / (η.length + η'.length))
          (η'.length / (η.length + η'.length))) '' (RibCat.row η').pts := by
  have h := iSup_fin_length_append η η' fun (a : C × Bool) (j : ℕ) =>
    Boundary.movePt (Block.strip (η ++ η').length j) '' (Boundary.centre a).pts
  simp only [iSup_eq_iUnion] at h
  have h₀ : (RibCat.row (η ++ η')).pts = _ := RibCat.row_isPlaced (η ++ η')
  have h₁ : (RibCat.row η).pts = _ := RibCat.row_isPlaced η
  have h₂ : (RibCat.row η').pts = _ := RibCat.row_isPlaced η'
  rw [h₀, h, h₁, h₂, image_iUnion, image_iUnion]
  congr 1
  · refine iUnion_congr fun j => ?_
    rw [← Boundary.image_movePt_comp, List.length_append, Block.rect_comp_strip_left _ j.2]
  · refine iUnion_congr fun j => ?_
    rw [← Boundary.image_movePt_comp, List.length_append, Block.rect_comp_strip_right _ j.2]

end Rows

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

/-! ### Isotopy classes -/

/-- Over a non-trivial ring of coefficients, two graphs between rows give the same morphism exactly
when they can be deformed into each other. -/
theorem ofGraph_eq_ofGraph_iff [Nontrivial k] {η η' : List (C × Bool)}
    {F G : Diagram (RibCat.row η) (RibCat.row η')} :
    RibCat.ofGraph k F = RibCat.ofGraph k G ↔ F.IsDeformableTo G :=
  ⟨fun h => mk_eq_mk_iff.1 (Finsupp.single_left_injective one_ne_zero
    (congrArg InducedCategory.Hom.hom h)),
    fun h => InducedCategory.hom_ext (congrArg (Free.embedding k _).map (mk_eq_mk_iff.2 h))⟩

/-- The isotopy classes of the graphs between the rows of two sequences form a basis of the module
of morphisms between the sequences. -/
theorem exists_basis_hom (η η' : List (C × Bool)) :
    ∃ b : Module.Basis (Quot (Diagram.IsDeformableTo (A := RibCat.row η) (B := RibCat.row η'))) k
        (RibCat.Seq.of k η ⟶ RibCat.Seq.of k η'),
      ∀ F : Diagram (RibCat.row η) (RibCat.row η'), b (Quot.mk _ F) = RibCat.ofGraph k F := by
  let e : Quot (Diagram.IsDeformableTo (A := RibCat.row η) (B := RibCat.row η')) ≃
      (RibCat.rowEnds η ⟶ RibCat.rowEnds η') := Equiv.ofBijective
    (Quot.lift (fun F => RibbonIsotopyCat.mk F.toSurface) fun _ _ h => mk_eq_mk_iff.2 h)
    ⟨by
      rintro ⟨F⟩ ⟨G⟩ h
      exact Quot.sound (mk_eq_mk_iff.1 h), fun f => by
      obtain ⟨F, hF⟩ := ComplementaryLemmas.exists_mk_toSurface_eq f
      exact ⟨Quot.mk _ F, hF⟩⟩
  let b : Module.Basis (RibCat.rowEnds η ⟶ RibCat.rowEnds η') k
      (Free.of k (RibCat.rowEnds η) ⟶ Free.of k (RibCat.rowEnds η')) := Finsupp.basisSingleOne
  refine ⟨(b.map (InducedCategory.homLinearEquiv (R := k)
    (X := RibCat.Seq.of k η) (Y := RibCat.Seq.of k η')).symm).reindex e.symm, fun F => ?_⟩
  refine (Module.Basis.reindex_apply _ _ _).trans ((Module.Basis.map_apply _ _ _).trans ?_)
  exact congrArg InducedCategory.homMk (congrFun Finsupp.coe_basisSingleOne _)

/-- The class of a graph is not zero, and the sum of the classes of two graphs is not the class of a
graph, over a non-trivial ring of coefficients. -/
theorem ofGraph_ne_zero [Nontrivial k] {η η' : List (C × Bool)}
    (F G H : Diagram (RibCat.row η) (RibCat.row η')) :
    RibCat.ofGraph k F ≠ 0 ∧ RibCat.ofGraph k F + RibCat.ofGraph k G ≠ RibCat.ofGraph k H := by
  obtain ⟨b, hb⟩ := exists_basis_hom k η η'
  rw [← hb, ← hb, ← hb]
  refine ⟨b.ne_zero _, fun h => ?_⟩
  have h1 := congrArg (b.constr k fun _ => (1 : k)) h
  simp at h1

/-- **Coupons may bend.** Two flat coupons joined by a ribbon, and the same coupons moved sideways
and bent, give one endomorphism of the empty sequence, although no motion of space leads from the
one graph to the other. -/
theorem ofGraph_dumbbellSlide (ε : Bool) (col : (dumbbellGraph ε).Colouring C) :
    RibCat.ofGraph k (Diagram.dumbbell row_nil row_nil ε col) =
        RibCat.ofGraph k (Diagram.dumbbellSlide row_nil row_nil ε col (1 / 6) (by norm_num)) ∧
      ¬ Relation.EqvGen (fun D D' : Diagram (RibCat.row ([] : List (C × Bool)))
          (RibCat.row ([] : List (C × Bool))) => ∃ H, D.IsIsotopy H D')
        (Diagram.dumbbell row_nil row_nil ε col)
        (Diagram.dumbbellSlide row_nil row_nil ε col (1 / 6) (by norm_num)) :=
  ⟨InducedCategory.hom_ext (congrArg (Free.embedding k _).map
    (mk_eq_mk_iff.2 (Diagram.isDeformableTo_dumbbellSlide _ _ ε col))),
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide _ _ ε col⟩

/-! ### The category and the isotopy classes over the square -/

/-- The functor that sends a sequence to its row is full and faithful, additive and linear, and
injective on objects: the category is a full linear subcategory of the category of linear
combinations of isotopy classes of ribbon graphs over the open square, that of the rows. -/
theorem inducedFunctor_row :
    (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).Full ∧
      (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).Faithful ∧
      (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).Additive ∧
      (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).Linear k ∧
      Function.Injective
        (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).obj :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ h =>
    row_injective (Boundary.surfaceEquiv.injective
      ((StackSystem.obj_bijective (S := ComplementaryLemmas.isotopySystem openSquareOpens C)).1 h))⟩

/-- The places of the points of a row do not matter: an object whose points stand on the centre line
at increasing heights, framed by the first coordinate direction, with the colours and the directions
of the entries of a sequence, is isomorphic to the row of the sequence. -/
theorem nonempty_iso_row_of_strictMono (η : List (C × Bool)) (y : Fin η.length → ℝ)
    (hy : StrictMono y) (h0 : ∀ i, y i ∈ Ioo (0 : ℝ) 1) (A : Boundary C)
    (hA : A.pts =
      range fun i => (((1 : ℝ) / 2, y i), ((1 : ℝ), (0 : ℝ)), (η.get i).1, (η.get i).2)) :
    Nonempty (Free.of k (RibbonIsotopyCat.of A.toSurface) ≅ Free.of k (RibCat.rowEnds η)) :=
  (RibbonCat.nonempty_iso_row_of_strictMono k η hy h0 A hA).map (RibCat.toClasses k C).mapIso

/-- Every object of the category of isotopy classes over the open square is isomorphic to a row, so
the inclusion is an equivalence of categories. -/
theorem inducedFunctor_row_isEquivalence :
    (inducedFunctor fun η : List (C × Bool) => Free.of k (RibCat.rowEnds η)).IsEquivalence where
  essSurj := ⟨fun A => by
    obtain ⟨A, rfl⟩ := (StackSystem.obj_bijective
      (S := ComplementaryLemmas.isotopySystem openSquareOpens C)).2 A
    obtain ⟨A, rfl⟩ := Boundary.surfaceEquiv.surjective A
    obtain ⟨η, ⟨e⟩⟩ := RibbonCat.exists_iso_row k A
    exact ⟨η, ⟨((RibCat.toClasses k C).mapIso e).symm⟩⟩⟩

/-! ### Identities and composites -/

/-- The identity of a sequence is the class of every graph of vertical bands over its row. -/
theorem id_eq_ofGraph {η : List (C × Bool)} {E : Diagram (RibCat.row η) (RibCat.row η)}
    (h : E.IsVertical) : 𝟙 (RibCat.Seq.of k η) = RibCat.ofGraph k E :=
  InducedCategory.hom_ext (((Free.embedding k _).map_id _).symm.trans
    (congrArg (Free.embedding k _).map (ComplementaryLemmas.mk_eq_id h).symm))

/-- There is a graph of vertical bands over the row of every sequence: the identity of the sequence
is the class of a graph. -/
theorem exists_id_eq_ofGraph (η : List (C × Bool)) :
    ∃ E : Diagram (RibCat.row η) (RibCat.row η), E.IsVertical ∧
      𝟙 (RibCat.Seq.of k η) = RibCat.ofGraph k E :=
  (RibCat.row η).exists_isVertical.imp fun _ h => ⟨h, id_eq_ofGraph k h⟩

/-- The composite of the classes of two graphs is the class of every stack of them, the first below
the second. -/
theorem ofGraph_comp_ofGraph {η η' η'' : List (C × Bool)}
    {F : Diagram (RibCat.row η) (RibCat.row η')} {G : Diagram (RibCat.row η') (RibCat.row η'')}
    {H : Diagram (RibCat.row η) (RibCat.row η'')} (h : F.IsStack G H) :
    RibCat.ofGraph k F ≫ RibCat.ofGraph k G = RibCat.ofGraph k H :=
  InducedCategory.hom_ext (((Free.embedding k _).map_comp _ _).symm.trans
    (congrArg (Free.embedding k _).map (ComplementaryLemmas.mk_comp_mk h)))

/-- Two composable graphs have a stack, so the composite of the classes of two graphs is the class
of a graph. -/
theorem exists_ofGraph_comp_ofGraph {η η' η'' : List (C × Bool)}
    (F : Diagram (RibCat.row η) (RibCat.row η')) (G : Diagram (RibCat.row η') (RibCat.row η'')) :
    ∃ H : Diagram (RibCat.row η) (RibCat.row η''), F.IsStack G H ∧
      RibCat.ofGraph k F ≫ RibCat.ofGraph k G = RibCat.ofGraph k H :=
  (F.exists_isStack G).imp fun _ h => ⟨h, ofGraph_comp_ofGraph k h⟩

/-- Composition is bilinear. -/
theorem comp_bilinear (η η' η'' : RibCat.Seq k C) (f f' : η ⟶ η') (g g' : η' ⟶ η'') (r : k) :
    (r • f + f') ≫ g = r • (f ≫ g) + f' ≫ g ∧ f ≫ (r • g + g') = r • (f ≫ g) + f ≫ g' := by
  constructor
  · rw [Preadditive.add_comp, Linear.smul_comp]
  · rw [Preadditive.comp_add, Linear.comp_smul]

/-! ### Examples -/

/-- The endomorphisms of the empty sequence: the empty graph gives the identity, and over a
non-trivial ring of coefficients a single coupon, coloured by an endomorphism of the unit
object, gives another endomorphism. -/
theorem end_nil [Nontrivial k] (f : 𝟙_ C ⟶ 𝟙_ C) :
    RibCat.ofGraph k (Diagram.void row_nil row_nil) = 𝟙 (RibCat.Seq.of k ([] : List (C × Bool))) ∧
      RibCat.ofGraph k (Diagram.floating row_nil row_nil f) ≠
        𝟙 (RibCat.Seq.of k ([] : List (C × Bool))) := by
  have h := id_eq_ofGraph k (StackSanity.isVertical_void (row_nil (C := C)))
  refine ⟨h.symm, fun h' => ?_⟩
  have e := ((ofGraph_eq_ofGraph_iff k).1 (h'.trans h)).couponColours_eq
  rw [Diagram.floating_figure, Diagram.void_figure] at e
  simp at e

/-- The identity of a sequence with one entry `(X, ε)` is the class of the vertical band through
the centre of the square, framed by the first coordinate direction and coloured by `X`; the
band is directed upwards for the sign `+`, which is `true`, and downwards for the sign `-`. -/
theorem id_singleton (X : C) (ε : Bool)
    (E : Diagram (RibCat.row [(X, ε)]) (RibCat.row [(X, ε)]))
    (hE : E.figure = ({z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, 1 / 2, t), (0, 0, x * outward ε), (y, 0, w), X)}, ∅)) :
    𝟙 (RibCat.Seq.of k [(X, ε)]) = RibCat.ofGraph k E := by
  refine id_eq_ofGraph k ?_
  rw [Diagram.IsVertical, hE, Boundary.cylinder, row_singleton]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, rfl, t, ht, x, hx, y, hy, w, by simp⟩
  · rintro ⟨_, rfl, t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by simp⟩

/-- A coupon between two bands with the sign `+`: for a morphism `f : X ⟶ Y` of `C` there is a
graph from the sequence `(X, true)` to the sequence `(Y, true)` which is the diagram of one
coupon coloured by `f` between a band coloured by `X` below it and a band coloured by `Y` above
it. -/
theorem exists_elementary {X Y : C} (f : X ⟶ Y) :
    ∃ F : Diagram (RibCat.row [(X, true)]) (RibCat.row [(Y, true)]),
      F.figure = (Diagram.elementary f).figure := by
  have key : ∀ P Q : Boundary C,
      P = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true →
      Q = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Y true →
      ∃ F : Diagram P Q, F.figure = (Diagram.elementary f).figure := by
    rintro P Q rfl rfl
    exact ⟨_, rfl⟩
  exact key _ _ (Boundary.eq_of_pts_eq (row_singleton X true))
    (Boundary.eq_of_pts_eq (row_singleton Y true))

/-- A coupon between two bands with the sign `-`, which count as the duals of their colours: for a
morphism `f : Xᘁ ⟶ Yᘁ` of `C` there is a graph from the sequence `(X, false)` to the sequence
`(Y, false)` which consists of one coupon coloured by `f` with a band below it and a band above
it. -/
theorem exists_coupon_dual {X Y : C} (f : Xᘁ ⟶ Yᘁ) :
    ∃ F : Diagram (RibCat.row [(X, false)]) (RibCat.row [(Y, false)]),
      F.figure = (RibbonDiagramB.coupon (C := C) (.of (X, false)) (.of (Y, false)) f).figure ∧
        Prod.snd '' F.figure.2 = {Arrow.mk f} := by
  have key : ∀ P Q : Boundary C, P = RibbonDiagramB.point (X, false) →
      Q = RibbonDiagramB.point (Y, false) → ∃ F : Diagram P Q,
        F.figure = (RibbonDiagramB.coupon (C := C) (.of (X, false)) (.of (Y, false)) f).figure := by
    rintro P Q rfl rfl
    exact RibbonDiagramB.isDrawn_coupon (.of (X, false)) (.of (Y, false)) f
  obtain ⟨F, hF⟩ := key _ _ (Boundary.eq_of_pts_eq (row_singleton X false))
    (Boundary.eq_of_pts_eq (row_singleton Y false))
  refine ⟨F, hF, ?_⟩
  have e : Arrow.mk (𝟙 (Xᘁ) ≫ f ≫ 𝟙 (Yᘁ)) = Arrow.mk f := by simp
  rw [hF]
  simp only [RibbonDiagramB.figure, Prod.snd_sup, RibbonDiagramB.iSup_legFigure_snd,
    sup_eq_union, empty_union, image_singleton]
  exact congrArg singleton e

/-- The order of a composite. For two different endomorphisms `f` and `g` of an object `X`,
over a non-trivial ring of coefficients, the classes of the coupons of `f` and of `g`, which
are endomorphisms of the sequence `(X, true)`, do not commute: the composite has the coupon of its
first factor below the coupon of its second factor. -/
theorem elementary_comp_ne [Nontrivial k] {X : C} (f g : X ⟶ X) (hfg : f ≠ g)
    (F G : Diagram (RibCat.row [(X, true)]) (RibCat.row [(X, true)]))
    (hF : F.figure = (Diagram.elementary f).figure)
    (hG : G.figure = (Diagram.elementary g).figure) :
    RibCat.ofGraph k F ≫ RibCat.ofGraph k G ≠ RibCat.ofGraph k G ≫ RibCat.ofGraph k F := by
  obtain ⟨H, hH, e⟩ := exists_ofGraph_comp_ofGraph k F G
  obtain ⟨H', hH', e'⟩ := exists_ofGraph_comp_ofGraph k G F
  rw [e, e', Ne, ofGraph_eq_ofGraph_iff]
  have key : ∀ (P : Boundary C)
      (_ : P = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (F G H H' : Diagram P P), F.figure = (Diagram.elementary f).figure →
      G.figure = (Diagram.elementary g).figure → F.IsStack G H → G.IsStack F H' →
      ¬ H.IsDeformableTo H' := by
    rintro P rfl F G H H' hF hG hH hH'
    refine ComplementaryLemmas.not_isDeformableTo_of_isStack_elementary hfg ?_ ?_
    · unfold Diagram.IsStack at hH ⊢
      rwa [hF, hG] at hH
    · unfold Diagram.IsStack at hH' ⊢
      rwa [hF, hG] at hH'
  exact key _ (Boundary.eq_of_pts_eq (row_singleton X true)) F G H H' hF hG hH hH'

/-! ### The ribbon functor -/

/-- Every linear functor on the ribbon diagrams over the square that takes one value on diagrams
that can be deformed into each other is defined on the category of sequences. -/
theorem exists_functor_of_invariant {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟]
    (Φ : RibbonCat k C ⥤ 𝒟) [Φ.Additive] [Φ.Linear k]
    (hΦ : ∀ (A B : RibbonCat k C) (F G : Diagram A B), F.IsDeformableTo G →
      Φ.map (F.hom k) = Φ.map (G.hom k)) :
    ∃ (Ψ : RibCat.Seq k C ⥤ 𝒟) (_ : Ψ.Additive), Ψ.Linear k ∧
      ∀ (η η' : List (C × Bool)) (F : Diagram (RibCat.row η) (RibCat.row η')),
        Arrow.mk (Ψ.map (RibCat.ofGraph k F)) = Arrow.mk (Φ.map (F.hom k)) := by
  choose r hr using fun (η η' : List (C × Bool)) (x : RibCat.rowEnds η ⟶ RibCat.rowEnds η') =>
    ComplementaryLemmas.exists_mk_toSurface_eq x
  let L (η η' : List (C × Bool)) :
      (Free.of k (RibCat.rowEnds (C := C) η) ⟶ Free.of k (RibCat.rowEnds η')) →ₗ[k]
        (Φ.obj (RibCat.rowObj k η) ⟶ Φ.obj (RibCat.rowObj k η')) :=
    Finsupp.linearCombination k fun x => Φ.map ((r η η' x).hom k)
  have hL (η η' : List (C × Bool)) (a : RibbonCat.Hom k (RibCat.row η) (RibCat.row η')) :
      L η η' (RibCat.toClassesMap k _ _ a) =
        Φ.map (X := RibCat.rowObj k η) (Y := RibCat.rowObj k η') a := by
    induction a using RibbonCat.hom_induction with
    | zero => exact ((L η η').map_zero).trans (Φ.map_zero _ _).symm
    | add a b ha hb =>
      exact (congrArg (L η η') (map_add _ a b)).trans (((L η η').map_add _ _).trans
        ((congrArg₂ (· + ·) ha hb).trans Φ.map_add.symm))
    | smul c F =>
      refine (congrArg (L η η') ((map_smul _ c _).trans
        (congrArg (c • ·) (RibCat.toClassesMap_toHom F)))).trans (((L η η').map_smul c _).trans
          (Eq.trans ?_ (Φ.map_smul c (X := RibCat.rowObj k η)
            (Y := RibCat.rowObj k η') (F.toHom k)).symm))
      refine congrArg (c • ·) (((Finsupp.linearCombination_single k 1 _).trans (one_smul k _)).trans
        (hΦ _ _ _ _ (mk_eq_mk_iff.1 (hr _ _ _))))
  let Ψ : RibCat.Seq k C ⥤ 𝒟 :=
    { obj := fun η => Φ.obj (RibCat.rowObj k η)
      map := fun {η η'} f => L η η' f.hom
      map_id := fun η => by
        have e : (𝟙 (RibCat.Seq.of k η) : RibCat.Seq.of k η ⟶ _).hom =
            RibCat.toClassesMap k _ _ (RibbonCat.idHom k (RibCat.row η)) :=
          ((RibCat.toClasses k C).map_id (RibCat.rowObj k η)).symm
        exact (congrArg (L η η) e).trans ((hL η η _).trans (Φ.map_id _))
      map_comp := fun {η η' η''} f g => by
        obtain ⟨a, ha⟩ := RibCat.toClassesMap_surjective _ _ f.hom
        obtain ⟨b, hb⟩ := RibCat.toClassesMap_surjective _ _ g.hom
        have e : (f ≫ g).hom = RibCat.toClassesMap k _ _ (RibbonCat.stackHom k a b) :=
          (congrArg₂ (· ≫ ·) ha.symm hb.symm).trans (RibCat.toClassesMap_stackHom a b).symm
        rw [← ha, ← hb]
        exact (congrArg (L η η'') e).trans ((hL η η'' _).trans ((Φ.map_comp (X := RibCat.rowObj k η)
          (Y := RibCat.rowObj k η') (Z := RibCat.rowObj k η'') a b).trans
            (congrArg₂ (· ≫ ·) (hL η η' a).symm (hL η' η'' b).symm))) }
  refine ⟨Ψ, ⟨fun {η η' f g} => (L η η').map_add _ _⟩, ⟨fun {η η'} f c => (L η η').map_smul _ _⟩,
    fun η η' F => congrArg Arrow.mk ?_⟩
  exact (congrArg (L η η') (RibCat.toClassesMap_toHom F).symm).trans (hL η η' (F.toHom k))

/-- **The functor of Reshetikhin and Turaev is defined on the category of sequences.** For a ribbon
category `V` there is a linear functor from the category of sequences of `V` to `V` that sends the
coupon of a morphism of `V` between two upward bands to this morphism. -/
theorem exists_ribbonFunctor {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
    [RightRigidCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V] {θ : 𝟭 V ≅ 𝟭 V}
    (hθ : TensorCat.IsRibbon θ) :
    ∃ (Ψ : RibCat.Seq k V ⥤ V) (_ : Ψ.Additive), Ψ.Linear k ∧
      ∀ (X Y : V) (f : X ⟶ Y) (F : Diagram (RibCat.row [(X, true)]) (RibCat.row [(Y, true)])),
        F.figure = (Diagram.elementary f).figure →
          Arrow.mk (Ψ.map (RibCat.ofGraph k F)) = Arrow.mk f := by
  obtain ⟨Ψ, hadd, hlin, h⟩ := exists_functor_of_invariant k
    (FurtherNotions.RibbonIsotopy.evaluation k hθ) fun A B _ _ =>
      FurtherNotions.RibbonIsotopy.evaluation_map_eq_of_isDeformableTo k hθ A B
  refine ⟨Ψ, hadd, hlin, fun X Y f F hF => (h _ _ F).trans ?_⟩
  have key : ∀ (P Q : Boundary V)
      (_ : P = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (_ : Q = Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Y true)
      (F : Diagram P Q), F.figure = (Diagram.elementary f).figure →
      Arrow.mk ((FurtherNotions.RibbonIsotopy.evaluation k hθ).map (X := P) (Y := Q) (F.hom k)) =
        Arrow.mk f := by
    rintro P Q rfl rfl F hF
    have e : Arrow.mk ((FurtherNotions.RibbonIsotopy.evaluation k hθ).map
        ((Diagram.elementary f).hom k)) = Arrow.mk f := by
      refine (isCentredEvaluation_presentedVal hθ).arrow_evalHom_planar k _ _ (Diagram.elementary f)
        (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) rfl rfl rfl rfl rfl rfl ?_ ?_ (1 / 2) ?_ ?_
      · show (Diagram.legStrand 0 0).2.2 = 0
        rw [Diagram.legStrand_zero_apply]
        norm_num
      · show (Diagram.legStrand 1 1).2.2 = 1
        rw [Diagram.legStrand_one_apply]
        norm_num
      · intro r s _
        refine ⟨?_, rfl⟩
        show (Diagram.legStrand r s).1 = 1 / 2
        fin_cases r
        · exact congrArg Prod.fst (Diagram.legStrand_zero_apply s)
        · exact congrArg Prod.fst (Diagram.legStrand_one_apply s)
      · intro q _
        exact congrArg Prod.fst (Diagram.midPlaque_apply q)
    rwa [show F.hom k = (Diagram.elementary f).hom k from Diagram.toHom_eq_of_figure_eq k hF.symm]
  exact key _ _ (Boundary.eq_of_pts_eq (row_singleton X true))
    (Boundary.eq_of_pts_eq (row_singleton Y true)) F hF

end Category

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The joining ribbons -/

/-- The ribbons that join two rows to the row of the concatenated sequence form a diagram from
the juxtaposition of the two rows to the row of the concatenated sequence. -/
theorem exists_diagram_joinFigure (η η' : List (C × Bool)) :
    ∃ S : Diagram ((RibCat.row η).tensor (RibCat.row η')) (RibCat.row (η ++ η')),
      S.figure = RibCat.joinFigure η η' :=
  ComplementaryLemmas.exists_join (RibCat.row_isPlaced η) (RibCat.row_isPlaced η')
    (RibCat.row_isPlaced (η ++ η'))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- With the empty sequence on the left, the joining ribbons are those of the left unitor of
juxtaposition: the row slides from the half `y > 1 / 2` of the square to the whole square. -/
theorem joinFigure_nil_left (η : List (C × Bool)) :
    RibCat.joinFigure [] η = (RibCat.row η).tubeFigure (Block.slide Block.rHalf Block.one) := by
  unfold RibCat.joinFigure
  rw [row_nil_eq_empty, Boundary.tubeFigure_empty, bot_sup_eq]
  rcases eq_or_ne η [] with rfl | hη
  · rw [row_nil_eq_empty, Boundary.tubeFigure_empty, Boundary.tubeFigure_empty]
  · have hn : (η.length : ℝ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff.2 hη).ne'
    congr 2
    simp [Block.one, Block.rect, hn]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- With the empty sequence on the right, the joining ribbons are those of the right unitor of
juxtaposition: the row slides from the half `y < 1 / 2` of the square to the whole square. -/
theorem joinFigure_nil_right (η : List (C × Bool)) :
    RibCat.joinFigure η [] = (RibCat.row η).tubeFigure (Block.slide Block.lHalf Block.one) := by
  unfold RibCat.joinFigure
  rw [row_nil_eq_empty, Boundary.tubeFigure_empty, sup_bot_eq]
  rcases eq_or_ne η [] with rfl | hη
  · rw [row_nil_eq_empty, Boundary.tubeFigure_empty, Boundary.tubeFigure_empty]
  · have hn : (η.length : ℝ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff.2 hη).ne'
    congr 2
    simp [Block.one, Block.rect, hn]

/-! ### Classes side by side -/

/-- **Exactly one isotopy class shows two isotopy classes of graphs between rows side by side.** -/
theorem existsUnique_isSideBySide {η θ η' θ' : List (C × Bool)}
    (x : RibCat.rowEnds η ⟶ RibCat.rowEnds θ) (y : RibCat.rowEnds η' ⟶ RibCat.rowEnds θ') :
    ∃! z, RibCat.IsSideBySide x y z :=
  (RibCat.exists_isSideBySide x y).elim fun z hz => ⟨z, hz, fun _ h => h.unique hz⟩

variable (k : Type w) [CommRing k]

/-! ### The tensor product -/

/-- **The tensor product of two graphs.** Let `J` be the juxtaposition of two graphs `F` and `G`,
and let `H` be a graph between the rows of the concatenated sequences such that the joining ribbons
of the sources followed by `H` can be deformed into `J` followed by the joining ribbons of the
targets. Then the tensor product of the classes of `F` and `G` is the class of `H`. -/
theorem tensorHom_ofGraph {η θ η' θ' : List (C × Bool)} {F : Diagram (RibCat.row η) (RibCat.row θ)}
    {G : Diagram (RibCat.row η') (RibCat.row θ')}
    {J : Diagram ((RibCat.row η).tensor (RibCat.row η')) ((RibCat.row θ).tensor (RibCat.row θ'))}
    {S : Diagram ((RibCat.row η).tensor (RibCat.row η')) (RibCat.row (η ++ η'))}
    {S' : Diagram ((RibCat.row θ).tensor (RibCat.row θ')) (RibCat.row (θ ++ θ'))}
    {H : Diagram (RibCat.row (η ++ η')) (RibCat.row (θ ++ θ'))}
    {K K' : Diagram ((RibCat.row η).tensor (RibCat.row η')) (RibCat.row (θ ++ θ'))}
    (hJ : F.IsTensor G J) (hS : S.figure = RibCat.joinFigure η η')
    (hS' : S'.figure = RibCat.joinFigure θ θ') (hK : S.IsStack H K) (hK' : J.IsStack S' K')
    (h : K.IsDeformableTo K') :
    (RibCat k C).tensorHom (RibCat.ofGraph k F) (RibCat.ofGraph k G) = RibCat.ofGraph k H := by
  have e : RibCat.IsSideBySide (RibbonIsotopyCat.mk F.toSurface) (RibbonIsotopyCat.mk G.toSurface)
      (RibbonIsotopyCat.mk H.toSurface) := ⟨F, G, J, S, S', rfl, rfl, hJ, hS, hS', by
    rw [ComplementaryLemmas.mk_comp_mk hK, ComplementaryLemmas.mk_comp_mk hK', mk_eq_mk_iff.2 h]⟩
  exact InducedCategory.hom_ext ((RibCat.tensorHom_map _ _).trans e.sideBySide_eq)

/-- The tensor product of the classes of two graphs is the class of a graph that shows them side by
side. -/
theorem exists_tensorHom_ofGraph {η θ η' θ' : List (C × Bool)}
    (F : Diagram (RibCat.row η) (RibCat.row θ)) (G : Diagram (RibCat.row η') (RibCat.row θ')) :
    ∃ H : Diagram (RibCat.row (η ++ η')) (RibCat.row (θ ++ θ')),
      RibCat.IsSideBySide (RibbonIsotopyCat.mk F.toSurface) (RibbonIsotopyCat.mk G.toSurface)
          (RibbonIsotopyCat.mk H.toSurface) ∧
        (RibCat k C).tensorHom (RibCat.ofGraph k F) (RibCat.ofGraph k G) = RibCat.ofGraph k H := by
  obtain ⟨z, hz⟩ := RibCat.exists_isSideBySide (RibbonIsotopyCat.mk F.toSurface)
    (RibbonIsotopyCat.mk G.toSurface)
  obtain ⟨H, rfl⟩ := ComplementaryLemmas.exists_mk_toSurface_eq z
  exact ⟨H, hz, InducedCategory.hom_ext ((RibCat.tensorHom_map _ _).trans hz.sideBySide_eq)⟩

/-- The tensor product of morphisms is bilinear. -/
theorem tensorHom_bilinear {η θ η' θ' : RibCat.Seq k C} (f f' : η ⟶ θ) (g g' : η' ⟶ θ')
    (r : k) :
    (RibCat k C).tensorHom (r • f + f') g =
        r • (RibCat k C).tensorHom f g + (RibCat k C).tensorHom f' g ∧
      (RibCat k C).tensorHom f (r • g + g') =
        r • (RibCat k C).tensorHom f g + (RibCat k C).tensorHom f g' := by
  have hl : ∀ (a a' : Free.of k (RibCat.rowEnds η) ⟶ Free.of k (RibCat.rowEnds θ))
      (b : Free.of k (RibCat.rowEnds η') ⟶ Free.of k (RibCat.rowEnds θ')),
      RibCat.tensorHom k (r • a + a') b =
        r • RibCat.tensorHom k a b + RibCat.tensorHom k a' b := fun a a' b => by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hr : ∀ (a : Free.of k (RibCat.rowEnds η) ⟶ Free.of k (RibCat.rowEnds θ))
      (b b' : Free.of k (RibCat.rowEnds η') ⟶ Free.of k (RibCat.rowEnds θ')),
      RibCat.tensorHom k a (r • b + b') =
        r • RibCat.tensorHom k a b + RibCat.tensorHom k a b' := fun a b b' => by
    rw [map_add, map_smul]
  exact ⟨InducedCategory.hom_ext (hl f.hom f'.hom g.hom),
    InducedCategory.hom_ext (hr f.hom g.hom g'.hom)⟩

/-- **The laws of a monoidal category hold**: the tensor products of objects and of morphisms,
the unit, the associator and the unitors are those of a monoidal category. -/
theorem exists_monoidalCategory :
    ∃ M : MonoidalCategory (RibCat.Seq k C), M.toMonoidalCategoryStruct = RibCat k C :=
  ⟨RibCat.monoidalCategory k C, rfl⟩

/-- The tensor product of two composites is the composite of the tensor products: graphs
placed side by side are stacked side by side. -/
theorem tensorHom_comp {η₁ η₂ η₃ θ₁ θ₂ θ₃ : RibCat.Seq k C} (f₁ : η₁ ⟶ η₂) (f₂ : η₂ ⟶ η₃)
    (g₁ : θ₁ ⟶ θ₂) (g₂ : θ₂ ⟶ θ₃) :
    (RibCat k C).tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) =
      (RibCat k C).tensorHom f₁ g₁ ≫ (RibCat k C).tensorHom f₂ g₂ :=
  (@MonoidalCategory.tensorHom_comp_tensorHom _ _ (RibCat.monoidalCategory k C) _ _ _ _ _ _
    f₁ g₁ f₂ g₂).symm

/-- The tensor product of objects: the unit object is a unit on both sides, the tensor
product of objects is strictly associative, the tensor product of the sequences `(X, +)` and
`(X, -)` is the sequence `(X, +), (X, -)`, and these two sequences do not commute. -/
theorem tensorObj_values (X : C) (η η' η'' : List (C × Bool)) :
    (RibCat k C).tensorObj (RibCat k C).tensorUnit (RibCat.Seq.of k η) = RibCat.Seq.of k η ∧
      (RibCat k C).tensorObj (RibCat.Seq.of k η) (RibCat k C).tensorUnit = RibCat.Seq.of k η ∧
      (RibCat k C).tensorObj ((RibCat k C).tensorObj (RibCat.Seq.of k η) (RibCat.Seq.of k η'))
          (RibCat.Seq.of k η'') =
        (RibCat k C).tensorObj (RibCat.Seq.of k η)
          ((RibCat k C).tensorObj (RibCat.Seq.of k η') (RibCat.Seq.of k η'')) ∧
      (RibCat k C).tensorObj (RibCat.Seq.of k [(X, true)]) (RibCat.Seq.of k [(X, false)]) =
        RibCat.Seq.of k [(X, true), (X, false)] ∧
      (RibCat k C).tensorObj (RibCat.Seq.of k [(X, true)]) (RibCat.Seq.of k [(X, false)]) ≠
        (RibCat k C).tensorObj (RibCat.Seq.of k [(X, false)]) (RibCat.Seq.of k [(X, true)]) := by
  refine ⟨rfl, congrArg (RibCat.Seq.of k) (List.append_nil η),
    congrArg (RibCat.Seq.of k) (List.append_assoc η η' η''), rfl, fun e => ?_⟩
  have e' : [(X, true), (X, false)] = [(X, false), (X, true)] := e
  simp at e'

/-- **The tensor product of two bands.** The tensor product of the identities of the sequences
`(X, ε)` and `(Y, ε')` is the class of every graph of vertical bands over the row of the
sequence `(X, ε), (Y, ε')`: the band of the first factor through the point at the height
`1 / 4` of the centre line, on the left for the viewer, and the band of the second factor
through the point at the height `3 / 4`. -/
theorem tensorHom_id_id (X Y : C) (ε ε' : Bool)
    (E : Diagram (RibCat.row [(X, ε), (Y, ε')]) (RibCat.row [(X, ε), (Y, ε')]))
    (hE : E.IsVertical) :
    (RibCat k C).tensorHom (𝟙 (RibCat.Seq.of k [(X, ε)])) (𝟙 (RibCat.Seq.of k [(Y, ε')])) =
      RibCat.ofGraph k E :=
  (@MonoidalCategory.id_tensorHom_id _ _ (RibCat.monoidalCategory k C)
    (RibCat.Seq.of k [(X, ε)]) (RibCat.Seq.of k [(Y, ε')])).trans (id_eq_ofGraph k hE)

/-- The associator and the unitors are identities. -/
theorem associator_unitors (η η' η'' : RibCat.Seq k C) :
    Arrow.mk ((RibCat k C).associator η η' η'').hom =
        Arrow.mk (𝟙 ((RibCat k C).tensorObj ((RibCat k C).tensorObj η η') η'')) ∧
      Arrow.mk ((RibCat k C).leftUnitor η).hom = Arrow.mk (𝟙 η) ∧
      Arrow.mk ((RibCat k C).rightUnitor η).hom = Arrow.mk (𝟙 η) :=
  ⟨RibCat.arrow_eqToHom (List.append_assoc η η' η''), RibCat.arrow_eqToHom' (List.nil_append η),
    RibCat.arrow_eqToHom' (List.append_nil η)⟩

/-- **The tensor product is the juxtaposition of ribbon diagrams over the square.** For every
monoidal structure of juxtaposition on the category of ribbon diagrams over the square, the
tensor product of the classes of two graphs between rows is the class of a graph `H` such that
the joining ribbons of the sources followed by `H` can be deformed into a diagram of the tensor
product of the two graphs in that structure followed by the joining ribbons of the targets. -/
theorem exists_of_isJuxtaposition (M : MonoidalCategory (RibbonCat k C))
    (hM : RibbonCat.IsCrossingTwist.IsJuxtaposition M) {η θ η' θ' : List (C × Bool)}
    (F : Diagram (RibCat.row η) (RibCat.row θ)) (G : Diagram (RibCat.row η') (RibCat.row θ')) :
    ∃ (J : Diagram ((RibCat.row η).tensor (RibCat.row η'))
        ((RibCat.row θ).tensor (RibCat.row θ')))
      (S : Diagram ((RibCat.row η).tensor (RibCat.row η')) (RibCat.row (η ++ η')))
      (S' : Diagram ((RibCat.row θ).tensor (RibCat.row θ')) (RibCat.row (θ ++ θ')))
      (H : Diagram (RibCat.row (η ++ η')) (RibCat.row (θ ++ θ')))
      (K K' : Diagram ((RibCat.row η).tensor (RibCat.row η')) (RibCat.row (θ ++ θ'))),
      Arrow.mk (M.tensorHom (F.hom k) (G.hom k)) = Arrow.mk (J.hom k) ∧
        S.figure = RibCat.joinFigure η η' ∧ S'.figure = RibCat.joinFigure θ θ' ∧
        S.IsStack H K ∧ J.IsStack S' K' ∧ K.IsDeformableTo K' ∧
        (RibCat k C).tensorHom (RibCat.ofGraph k F) (RibCat.ofGraph k G) = RibCat.ofGraph k H := by
  obtain ⟨H, ⟨F', G', J', S, S', hF, hG, hJ', hS, hS', h⟩, e⟩ := exists_tensorHom_ofGraph k F G
  obtain ⟨J, hJ⟩ := F.exists_isTensor G
  obtain ⟨K, hK⟩ := S.exists_isStack H
  obtain ⟨K', hK'⟩ := J.exists_isStack S'
  refine ⟨J, S, S', H, K, K',
    @tensorHom_eq_hom_of_isJuxtaposition _ _ _ _ _ _ M hM _ _ _ _ F G J hJ, hS, hS', hK, hK', ?_, e⟩
  rw [← mk_eq_mk_iff, ← ComplementaryLemmas.mk_comp_mk hK, ← ComplementaryLemmas.mk_comp_mk hK', h,
    mk_eq_mk_iff.2 (Export.isDeformableTo_of_isTensor (mk_eq_mk_iff.1 hF) (mk_eq_mk_iff.1 hG)
      hJ' hJ)]

/-- **A structure that fails.** The tensor product taken in the reverse order, which places
the second graph on the left of the first, satisfies the laws of a monoidal category on the
category of sequences, and it is not the tensor product of coloured ribbon graphs. -/
theorem exists_monoidalCategory_ne (X : C) :
    ∃ M : MonoidalCategory (RibCat.Seq k C),
      (∀ η η' : List (C × Bool), M.tensorObj (RibCat.Seq.of k η) (RibCat.Seq.of k η') =
        RibCat.Seq.of k (η' ++ η)) ∧ M.toMonoidalCategoryStruct ≠ RibCat k C := by
  refine ⟨(letI := RibCat.monoidalCategory k C
    Monoidal.transport (MonoidalOpposite.unmopEquiv (RibCat.Seq k C))), fun _ _ => rfl,
    fun h => ?_⟩
  have e : RibCat.Seq.of k [(X, false), (X, true)] = RibCat.Seq.of k [(X, true), (X, false)] :=
    congrArg (fun S : MonoidalCategoryStruct (RibCat.Seq k C) =>
      S.tensorObj (RibCat.Seq.of k [(X, true)]) (RibCat.Seq.of k [(X, false)])) h
  have e' : [(X, false), (X, true)] = [(X, true), (X, false)] := e
  simp at e'

end Tensor

end RibCatSanity

end RibbonGraphB
