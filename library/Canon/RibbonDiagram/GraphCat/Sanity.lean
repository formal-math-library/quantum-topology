/-
Tests of the category of coloured ribbon graphs.
-/
import Canon.RibbonDiagram.GraphCat
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.FurtherNotions.RibbonPresentation
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the category of coloured ribbon graphs

The morphisms of `RibbonDiagramB.GraphCat C` are the diagrams of ribbon graphs up to isotopy and
nothing else: every morphism is the class of a diagram, and two diagrams have the same class
exactly when they are isotopic. The tensor product concatenates rows in their order and puts
diagrams side by side, and the composite stacks diagrams.

A diagram is drawn by a coloured ribbon graph in the cube. Every coloured ribbon graph in the cube
between two rows can be deformed into a drawing, and ribbon graphs that can be deformed into each
other are drawings of one morphism. So a ribbon graph in the cube is exactly one morphism.

In this category the two crossings are inverse to each other, every graph slides through a
crossing, the full twists are inverse to each other, the full twist of a tensor product is a
double crossing followed by the two twists, and a zigzag of a cup and a cap is straightened.

The ribbon tangles, the graphs without coupons, contain the identities, the rebracketings, the
crossings, the twists, the cups and the caps, and they are closed under stacking and under the
tensor product. A coupon is not a tangle: the number of coupons is an invariant of isotopy. For
the same reason two coupons stacked on each other, or side by side, are not one coupon coloured
by the composite, or by the tensor product, so that the category of ribbon graphs is finer than
`C`.

For a ribbon structure on `C`, the evaluation of Reshetikhin and Turaev does not depend on the
diagram of a morphism, so that it is a functor from the category of ribbon graphs to `C`; it
sends a coupon to its colour and the tensor product of two morphisms to the tensor product of
their values.

The object of `C` carried by a tensor product of rows is the tensor product of the objects of
the rows in the same order, which matters: in the discrete category of the permutations of three
letters the rows of one strand coloured by two transpositions `s` and `t` have a tensor product
carrying `s * t` and not `t * s`. On the ribbon tangles the functor is that of Reshetikhin and
Turaev: it sends the crossings to the braidings, the full twists to the twists, the cups to the
coevaluations and the caps to the evaluations, and these values with the compatibility with
composites and tensor products determine it on every ribbon tangle.

The examples are the category of ribbon graphs coloured by the finite-dimensional
representations of a Hopf algebra over a field, which is the category of the sources, and by
the pointed braided category of the bicharacter `2 ^ (x * y)` on `ℤ/4` with values in
`(ℤ/5)ˣ`, where a full twist and a straight strand, or the two crossings, are different
morphisms with different values.
-/

namespace RibbonDiagramB.GraphCatSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Fixtures -/

/-- The number of coupons of a diagram. -/
def numCoupons : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → ℕ
  | _, _, RibbonDiagramB.comp f g => numCoupons f + numCoupons g
  | _, _, RibbonDiagramB.tensor f g => numCoupons f + numCoupons g
  | _, _, RibbonDiagramB.coupon _ _ _ => 1
  | _, _, _ => 0

/-- The morphisms of the category of ribbon graphs that are ribbon tangles: the classes of the
diagrams without coupons. -/
def IsTangle {X Y : GraphCat C} (f : X ⟶ Y) : Prop :=
  ∃ T : RibbonDiagramB C X Y, numCoupons T = 0 ∧ GraphCat.homMk T = f

/-- The row with the single entry `(V, +)`. -/
abbrev pos (V : C) : GraphCat C :=
  FreeMonoidalCategory.of (V, true)

/-- The row with the single entry `(V, -)`. -/
abbrev neg (V : C) : GraphCat C :=
  FreeMonoidalCategory.of (V, false)

/-! ### Morphisms are diagrams up to isotopy -/

/-- Two diagrams give the same morphism exactly when they are isotopic. -/
theorem homMk_eq_homMk_iff {X Y : GraphCat C} (T T' : RibbonDiagramB C X Y) :
    GraphCat.homMk T = GraphCat.homMk T' ↔ IsotopicB T T' :=
  ⟨fun h => Quotient.exact h, GraphCat.Hom.sound⟩

/-! ### Morphisms are ribbon graphs in space up to isotopy -/

/-- Isotopic ribbon graphs in space are one morphism. Let `D` and `D'` be coloured ribbon graphs in
the cube that draw the diagrams `T` and `T'`. If `D` can be deformed into `D'` through ribbon
graphs, then `T` and `T'` give the same morphism. -/
theorem homMk_eq_of_isDeformableTo {X Y : GraphCat C} {T T' : RibbonDiagramB C X Y}
    {D D' : RibbonGraphB.Diagram (boundary X) (boundary Y)} (hD : D.figure = T.figure)
    (hD' : D'.figure = T'.figure) (h : D.IsDeformableTo D') :
    GraphCat.homMk T = GraphCat.homMk T' :=
  GraphCat.Hom.sound (FurtherNotions.RibbonPresentation.isotopicB_of_isDeformableTo hD hD' h)

/-- Every coloured ribbon graph in the cube between two rows is exactly one morphism: it can be
deformed into a drawing of some diagram, and all such diagrams give the same morphism. -/
theorem existsUnique_isDeformableTo_drawn {X Y : GraphCat C}
    (D : RibbonGraphB.Diagram (boundary X) (boundary Y)) :
    ∃! f : X ⟶ Y, ∃ (T : RibbonDiagramB C X Y)
      (E : RibbonGraphB.Diagram (boundary X) (boundary Y)),
      GraphCat.homMk T = f ∧ E.figure = T.figure ∧ D.IsDeformableTo E := by
  obtain ⟨T, E, hE, h⟩ := D.exists_isDeformableTo_drawn
  refine ⟨GraphCat.homMk T, ⟨T, E, rfl, hE, h⟩, ?_⟩
  rintro _ ⟨T', E', rfl, hE', h'⟩
  exact homMk_eq_of_isDeformableTo hE' hE (h'.symm.trans h)

/-! ### The number of coupons -/

/-- The number of coupons is an invariant of isotopy. -/
theorem numCoupons_eq_of_homMk_eq {X Y : GraphCat C} {T T' : RibbonDiagramB C X Y}
    (h : GraphCat.homMk T = GraphCat.homMk T') : numCoupons T = numCoupons T' := by
  have hi := (homMk_eq_homMk_iff T T').1 h
  induction hi with
  | refl => rfl
  | symm _ ih => exact (ih ((homMk_eq_homMk_iff _ _).2 ‹_›)).symm
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ ((homMk_eq_homMk_iff _ _).2 h₁)).trans (ih₂ ((homMk_eq_homMk_iff _ _).2 h₂))
  | comp h₁ h₂ ih₁ ih₂ =>
    simp only [numCoupons, ih₁ ((homMk_eq_homMk_iff _ _).2 h₁),
      ih₂ ((homMk_eq_homMk_iff _ _).2 h₂)]
  | tensor h₁ h₂ ih₁ ih₂ =>
    simp only [numCoupons, ih₁ ((homMk_eq_homMk_iff _ _).2 h₁),
      ih₂ ((homMk_eq_homMk_iff _ _).2 h₂)]
  | _ => simp only [numCoupons] <;> omega

/-- Every morphism is the class of a diagram, and the tensor product of two morphisms is given
by a diagram of the first with a diagram of the second on its right. -/
theorem exists_homMk_tensor_eq {X₁ Y₁ X₂ Y₂ : GraphCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ∃ (T₁ : RibbonDiagramB C X₁ Y₁) (T₂ : RibbonDiagramB C X₂ Y₂),
      GraphCat.homMk T₁ = f ∧ GraphCat.homMk T₂ = g ∧
        GraphCat.homMk (T₁.tensor T₂) = f ⊗ₘ g := by
  obtain ⟨T₁, rfl⟩ := GraphCat.Hom.mk_surjective f
  obtain ⟨T₂, rfl⟩ := GraphCat.Hom.mk_surjective g
  exact ⟨T₁, T₂, rfl, rfl, rfl⟩

/-- The tensor product of the classes of two diagrams, followed by the class of a third, equals
the class of a diagram exactly when that diagram is isotopic to the first two side by side with
the third stacked on them. -/
theorem tensorHom_comp_eq_homMk_iff {X₁ Y₁ X₂ Y₂ Z : GraphCat C} (T₁ : RibbonDiagramB C X₁ Y₁)
    (T₂ : RibbonDiagramB C X₂ Y₂) (T₃ : RibbonDiagramB C (FreeMonoidalCategory.tensor Y₁ Y₂) Z)
    (T : RibbonDiagramB C (FreeMonoidalCategory.tensor X₁ X₂) Z) :
    (GraphCat.homMk T₁ ⊗ₘ GraphCat.homMk T₂) ≫ GraphCat.homMk T₃ = GraphCat.homMk T ↔
      IsotopicB ((T₁.tensor T₂).comp T₃) T :=
  homMk_eq_homMk_iff ((T₁.tensor T₂).comp T₃) T

/-! ### The tensor product -/

/-- The tensor product of two rows is their concatenation, the second row on the right, and the
unit is the empty row. -/
theorem tensorObj_eq (X Y : GraphCat C) :
    X ⊗ Y = FreeMonoidalCategory.tensor X Y ∧ 𝟙_ (GraphCat C) = FreeMonoidalCategory.unit :=
  ⟨rfl, rfl⟩

/-- The objects of `C` carried by rows: the tensor product of two rows carries the tensor
product of their objects in the same order, the empty row carries the unit object, the row
`(V, +)` carries `V` and the row `(V, -)` carries the dual of `V`. -/
theorem obj_tensorObj (X Y : GraphCat C) (V : C) :
    obj (X ⊗ Y : GraphCat C) = obj X ⊗ obj Y ∧ obj (𝟙_ (GraphCat C)) = 𝟙_ C ∧ obj (pos V) = V ∧
      obj (neg V) = Vᘁ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In the discrete category of the group of permutations of three letters, with `s` the
transposition of `0` and `1` and `t` that of `1` and `2`, the tensor product of the row of one
strand coloured `s` and the row of one strand coloured `t` carries `s * t`, which is not
`t * s`. -/
theorem obj_pos_tensorObj_pos_perm :
    (obj (pos ⟨Equiv.swap 0 1⟩ ⊗ pos ⟨Equiv.swap 1 2⟩ :
          GraphCat (DiscreteGroupCat (Equiv.Perm (Fin 3))))).val =
        Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (obj (pos ⟨Equiv.swap 0 1⟩ ⊗ pos ⟨Equiv.swap 1 2⟩ :
          GraphCat (DiscreteGroupCat (Equiv.Perm (Fin 3))))).val ≠
        Equiv.swap 1 2 * Equiv.swap 0 1 :=
  ⟨rfl, by decide⟩

/-- For two diagrams of one row, the tensor product of the morphisms that they present is
presented by the first diagram with the second on its right. -/
theorem homMk_tensor_eq_tensorHom {X : GraphCat C} (T₁ T₂ : RibbonDiagramB C X X) :
    GraphCat.homMk (T₁.tensor T₂) = GraphCat.homMk T₁ ⊗ₘ GraphCat.homMk T₂ :=
  rfl

/-- A diagram of the tensor product of two morphisms followed by a third has as many coupons as
diagrams of the three together. -/
theorem numCoupons_of_homMk_eq_tensorHom_comp {X₁ Y₁ X₂ Y₂ Z : GraphCat C}
    (T₁ : RibbonDiagramB C X₁ Y₁) (T₂ : RibbonDiagramB C X₂ Y₂)
    (T₃ : RibbonDiagramB C (FreeMonoidalCategory.tensor Y₁ Y₂) Z)
    (T : RibbonDiagramB C (FreeMonoidalCategory.tensor X₁ X₂) Z)
    (h : (GraphCat.homMk T₁ ⊗ₘ GraphCat.homMk T₂) ≫ GraphCat.homMk T₃ = GraphCat.homMk T) :
    numCoupons T = numCoupons T₁ + numCoupons T₂ + numCoupons T₃ :=
  (numCoupons_eq_of_homMk_eq (T := (T₁.tensor T₂).comp T₃) h).symm

/-! ### Crossings, twists, cups and caps -/

/-- The two crossings of two rows are inverse to each other: the second Reidemeister move. -/
theorem crossing_comp_crossingInv (X Y : GraphCat C) :
    GraphCat.homMk (RibbonDiagramB.crossing X Y) ≫
        GraphCat.homMk (RibbonDiagramB.crossingInv X Y) = 𝟙 (X ⊗ Y) ∧
      GraphCat.homMk (RibbonDiagramB.crossingInv X Y) ≫
        GraphCat.homMk (RibbonDiagramB.crossing X Y) = 𝟙 (Y ⊗ X) :=
  ⟨GraphCat.Hom.sound (IsotopicB.crossing_crossingInv X Y),
    GraphCat.Hom.sound (IsotopicB.crossingInv_crossing X Y)⟩

/-- Two graphs side by side slide through a crossing of their rows and change places. -/
theorem tensorHom_comp_crossing {X₁ Y₁ X₂ Y₂ : GraphCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ GraphCat.homMk (RibbonDiagramB.crossing Y₁ Y₂) =
      GraphCat.homMk (RibbonDiagramB.crossing X₁ X₂) ≫ (g ⊗ₘ f) := by
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
  exact GraphCat.Hom.sound (IsotopicB.crossing_naturality T T')

/-- The two full twists of a row are inverse to each other, every graph slides through a full
twist, and the full twist of the tensor product of two rows is the double crossing of the rows
followed by their two full twists side by side. -/
theorem twist_comp_twistInv {X Y : GraphCat C} (f : X ⟶ Y) :
    GraphCat.homMk (RibbonDiagramB.twist X) ≫ GraphCat.homMk (RibbonDiagramB.twistInv X) =
        𝟙 X ∧
      f ≫ GraphCat.homMk (RibbonDiagramB.twist Y) =
        GraphCat.homMk (RibbonDiagramB.twist X) ≫ f ∧
      GraphCat.homMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X Y)) =
        GraphCat.homMk (RibbonDiagramB.crossing X Y) ≫
          GraphCat.homMk (RibbonDiagramB.crossing Y X) ≫
            (GraphCat.homMk (RibbonDiagramB.twist X) ⊗ₘ
              GraphCat.homMk (RibbonDiagramB.twist Y)) := by
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  exact ⟨GraphCat.Hom.sound (IsotopicB.twist_twistInv X),
    GraphCat.Hom.sound (IsotopicB.twist_naturality T),
    GraphCat.Hom.sound (IsotopicB.twist_tensor X Y)⟩

/-- A zigzag is straightened: the cup beside a strand, followed by the strand beside the cap,
is the strand, up to the bracketing of the rows. -/
theorem cup_comp_cap (V : C) :
    (GraphCat.homMk (RibbonDiagramB.cup V) ⊗ₘ 𝟙 (pos V)) ≫ (α_ (pos V) (neg V) (pos V)).hom ≫
        (𝟙 (pos V) ⊗ₘ GraphCat.homMk (RibbonDiagramB.cap V)) =
      (λ_ (pos V)).hom ≫ (ρ_ (pos V)).inv :=
  (GraphCat.Hom.sound (IsotopicB.cup_cap V)).trans (GraphCat.rebracket_comp _ _)

/-! ### Ribbon tangles and coupons -/

/-- The ribbon tangles contain the identities and are closed under composition and under the
tensor product. -/
theorem isTangle_id_comp_tensorHom {X Y Z X' Y' : GraphCat C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} (hf : IsTangle f) (hg : IsTangle g) (hf' : IsTangle f') :
    IsTangle (𝟙 X) ∧ IsTangle (f ≫ g) ∧ IsTangle (f ⊗ₘ f') := by
  obtain ⟨T, hT, rfl⟩ := hf
  obtain ⟨T', hT', rfl⟩ := hg
  obtain ⟨T'', hT'', rfl⟩ := hf'
  exact ⟨⟨RibbonDiagramB.id X, rfl, rfl⟩, ⟨T.comp T', by simp only [numCoupons, hT, hT'], rfl⟩,
    T.tensor T'', by simp only [numCoupons, hT, hT''], rfl⟩

/-- The rebracketings of rows, the crossings, the full twists, the cups and the caps are ribbon
tangles. -/
theorem isTangle_associator_crossing_twist_cup_cap (X Y Z : GraphCat C) (V : C) :
    IsTangle (α_ X Y Z).hom ∧ IsTangle (λ_ X).hom ∧ IsTangle (ρ_ X).hom ∧
      IsTangle (GraphCat.homMk (RibbonDiagramB.crossing X Y)) ∧
      IsTangle (GraphCat.homMk (RibbonDiagramB.twist X)) ∧
      IsTangle (GraphCat.homMk (RibbonDiagramB.cup V)) ∧
      IsTangle (GraphCat.homMk (RibbonDiagramB.cap V)) :=
  ⟨⟨RibbonDiagramB.struct _, rfl, rfl⟩, ⟨RibbonDiagramB.struct _, rfl, rfl⟩,
    ⟨RibbonDiagramB.struct _, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, rfl, rfl⟩⟩

/-- Two bracketings of the same row are isomorphic through ribbon tangles: a rebracketing of a
row and its inverse are ribbon tangles of parallel strands, inverse to each other, so that the
category of ribbon graphs does not see the bracketing of a row. -/
theorem isTangle_rebracket {X Y : FreeMonoidalCategory (C × Bool)} (s : X ≅ Y) :
    IsTangle (GraphCat.rebracket (C := C) s.hom) ∧ IsTangle (GraphCat.rebracket (C := C) s.inv) ∧
      GraphCat.rebracket s.hom ≫ GraphCat.rebracket s.inv = @CategoryStruct.id (GraphCat C) _ X ∧
      GraphCat.rebracket s.inv ≫ GraphCat.rebracket s.hom = @CategoryStruct.id (GraphCat C) _ Y :=
  ⟨⟨RibbonDiagramB.struct _, rfl, rfl⟩, ⟨RibbonDiagramB.struct _, rfl, rfl⟩,
    (GraphCat.rebracketIso s).hom_inv_id, (GraphCat.rebracketIso s).inv_hom_id⟩

/-- A coupon is not a ribbon tangle, whatever its colour, and neither is a coupon beside any
graph. -/
theorem not_isTangle_coupon (X Y : GraphCat C) (f : obj X ⟶ obj Y) {X' Y' : GraphCat C}
    (g : X' ⟶ Y') :
    ¬ IsTangle (GraphCat.homMk (RibbonDiagramB.coupon X Y f)) ∧
      ¬ IsTangle (GraphCat.homMk (RibbonDiagramB.coupon X Y f) ⊗ₘ g) := by
  obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT, h⟩
    have := numCoupons_eq_of_homMk_eq h
    simp only [numCoupons, hT] at this
    omega
  · rintro ⟨T, hT, h⟩
    have := numCoupons_eq_of_homMk_eq (T' := (RibbonDiagramB.coupon X Y f).tensor T') h
    simp only [numCoupons, hT] at this
    omega

/-- Coupons are not merged. A coupon coloured by an identity is not the identity of its row; two
coupons stacked on each other are not the coupon coloured by the composite of their colours; and
two coupons side by side are not the coupon coloured by the tensor product of their colours. -/
theorem homMk_coupon_ne (X Y Z X' Y' : GraphCat C) (f : obj X ⟶ obj Y) (g : obj Y ⟶ obj Z)
    (f' : obj X' ⟶ obj Y') :
    GraphCat.homMk (RibbonDiagramB.coupon X X (𝟙 (obj X))) ≠ 𝟙 X ∧
      GraphCat.homMk (RibbonDiagramB.coupon X Y f) ≫
          GraphCat.homMk (RibbonDiagramB.coupon Y Z g) ≠
        GraphCat.homMk (RibbonDiagramB.coupon X Z (f ≫ g)) ∧
      GraphCat.homMk (RibbonDiagramB.coupon X Y f) ⊗ₘ
          GraphCat.homMk (RibbonDiagramB.coupon X' Y' f') ≠
        GraphCat.homMk (RibbonDiagramB.coupon (X ⊗ X') (Y ⊗ Y') (f ⊗ₘ f')) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := numCoupons_eq_of_homMk_eq (T' := RibbonDiagramB.id X) h
    simp only [numCoupons] at this
    omega
  · have := numCoupons_eq_of_homMk_eq
      (T := (RibbonDiagramB.coupon X Y f).comp (RibbonDiagramB.coupon Y Z g)) h
    simp only [numCoupons] at this
    omega
  · have := numCoupons_eq_of_homMk_eq
      (T := (RibbonDiagramB.coupon X Y f).tensor (RibbonDiagramB.coupon X' Y' f')) h
    simp only [numCoupons] at this
    omega

/-! ### The category of the sources: representations of a Hopf algebra -/

/-- For a Hopf algebra `A` over a field, in the category of ribbon graphs coloured by the
finite-dimensional representations of `A`, linear maps of representations `f : V → W` and
`g : V' → W'` colour two coupons side by side, from the row `(V, +), (V', +)` to the row
`(W, +), (W', +)`; this morphism is not a ribbon tangle, and it is not the coupon coloured by
the tensor product of `f` and `g`. -/
theorem fdRep_coupon {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (V W V' W' : Hopf.FDRep k A) (f : V ⟶ W) (g : V' ⟶ W') :
    ¬ IsTangle (GraphCat.homMk (RibbonDiagramB.coupon (pos V) (pos W) f) ⊗ₘ
        GraphCat.homMk (RibbonDiagramB.coupon (pos V') (pos W') g)) ∧
      GraphCat.homMk (RibbonDiagramB.coupon (pos V) (pos W) f) ⊗ₘ
          GraphCat.homMk (RibbonDiagramB.coupon (pos V') (pos W') g) ≠
        GraphCat.homMk (RibbonDiagramB.coupon (pos V ⊗ pos V') (pos W ⊗ pos W') (f ⊗ₘ g)) :=
  ⟨(not_isTangle_coupon (pos V) (pos W) f _).2,
    (homMk_coupon_ne (pos V) (pos W) (pos W) (pos V') (pos W') f (𝟙 W) g).2.2⟩

/-! ### The functor of Reshetikhin and Turaev -/

section Evaluation

variable [BraidedCategory C]

/-- For a ribbon structure, the evaluation of Reshetikhin and Turaev depends only on the
morphism of the category of ribbon graphs that a diagram gives. -/
theorem eval_eq_of_homMk_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {X Y : GraphCat C}
    {T T' : RibbonDiagramB C X Y} (h : GraphCat.homMk T = GraphCat.homMk T') :
    eval θ T = eval θ T' :=
  eval_eq_of_isotopic hθ ((homMk_eq_homMk_iff T T').1 h)

/-- The functor of Reshetikhin and Turaev from the category of ribbon graphs to `C`, for a
ribbon structure on `C`: a row goes to the tensor product of its signed colours and the class
of a diagram to the evaluation of the diagram. -/
def evalFunctor {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) : GraphCat C ⥤ C where
  obj X := RibbonDiagramB.obj X
  map {X Y} f := Quotient.liftOn (s := GraphCat.isotopy X Y) f (eval θ) fun _ _ h =>
    eval_eq_of_isotopic hθ h
  map_id _ := rfl
  map_comp f g := by
    obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
    obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
    rfl

/-- The functor of Reshetikhin and Turaev sends a coupon to its colour, so that it is full, and
the tensor product of two morphisms to the tensor product of their values. -/
theorem evalFunctor_map_coupon_tensorHom {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {X₁ Y₁ X₂ Y₂ : GraphCat C} (c : obj X₁ ⟶ obj Y₁) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.coupon X₁ Y₁ c)) = c ∧
      (evalFunctor hθ).map (f ⊗ₘ g) = (evalFunctor hθ).map f ⊗ₘ (evalFunctor hθ).map g := by
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
  exact ⟨rfl, rfl⟩

/-- The functor of Reshetikhin and Turaev sends the class of a diagram to the evaluation of the
diagram, and it has the values of Reshetikhin and Turaev on the elementary ribbon tangles: a
crossing of two rows goes to the braiding of their objects and the opposite crossing to the
inverse braiding, the full twist of a row to the twist of its object, a cup to the coevaluation
and a cap to the evaluation. -/
theorem evalFunctor_map_homMk {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {X Y : GraphCat C}
    (T : RibbonDiagramB C X Y) (V : C) :
    (evalFunctor hθ).map (GraphCat.homMk T) = eval θ T ∧
      (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.crossing X Y)) =
        (β_ (obj X) (obj Y)).hom ∧
      (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.crossingInv X Y)) =
        (β_ (obj X) (obj Y)).inv ∧
      (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.twist X)) = θ.hom.app (obj X) ∧
      (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.cup V)) = η_ V Vᘁ ∧
      (evalFunctor hθ).map (GraphCat.homMk (RibbonDiagramB.cap V)) = ε_ V Vᘁ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The functor agrees with the functor of Reshetikhin and Turaev on the ribbon tangles, which
is determined by its values on the elementary tangles: an assignment of morphisms of `C` to
the morphisms of the category of ribbon graphs that respects identities, composites and tensor
products and sends the rebracketings of rows to the isomorphisms of `C` that they name, the
crossings to the braidings, the full twists to the twists, the cups to the coevaluations and
the caps to the evaluations has the values of the functor on all ribbon tangles. -/
theorem evalFunctor_map_eq_of_isTangle {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (F : ∀ {X Y : GraphCat C}, (X ⟶ Y) → (obj X ⟶ obj Y))
    (hid : ∀ X : GraphCat C, F (𝟙 X) = 𝟙 (obj X))
    (hcomp : ∀ {X Y Z : GraphCat C} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F f ≫ F g)
    (htensor : ∀ {X₁ Y₁ X₂ Y₂ : GraphCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      F (f ⊗ₘ g) = F f ⊗ₘ F g)
    (hstruct : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y),
      F (GraphCat.rebracket s) = (FreeMonoidalCategory.project signedObj).map s)
    (hcrossing : ∀ X Y : GraphCat C,
      F (GraphCat.homMk (RibbonDiagramB.crossing X Y)) = (β_ (obj X) (obj Y)).hom)
    (htwist : ∀ X : GraphCat C, F (GraphCat.homMk (RibbonDiagramB.twist X)) = θ.hom.app (obj X))
    (hcup : ∀ V : C, F (GraphCat.homMk (RibbonDiagramB.cup V)) = η_ V Vᘁ)
    (hcap : ∀ V : C, F (GraphCat.homMk (RibbonDiagramB.cap V)) = ε_ V Vᘁ)
    {X Y : GraphCat C} {f : X ⟶ Y} (hf : IsTangle f) : F f = (evalFunctor hθ).map f := by
  obtain ⟨T, hT, rfl⟩ := hf
  induction T with
  | id X => exact hid X
  | comp f g ihf ihg =>
    simp only [numCoupons, Nat.add_eq_zero_iff] at hT
    exact (hcomp (GraphCat.homMk f) (GraphCat.homMk g)).trans
      (congrArg₂ (· ≫ ·) (ihf hT.1) (ihg hT.2))
  | tensor f g ihf ihg =>
    simp only [numCoupons, Nat.add_eq_zero_iff] at hT
    exact (htensor (GraphCat.homMk f) (GraphCat.homMk g)).trans
      (congrArg₂ (· ⊗ₘ ·) (ihf hT.1) (ihg hT.2))
  | struct s => exact hstruct s
  | crossing X Y => exact hcrossing X Y
  | crossingInv X Y =>
    have h : (β_ (obj X) (obj Y)).hom ≫ F (GraphCat.homMk (RibbonDiagramB.crossingInv X Y)) =
        𝟙 _ :=
      (congrArg (· ≫ F (GraphCat.homMk (RibbonDiagramB.crossingInv X Y)))
        (hcrossing X Y)).symm.trans ((hcomp _ _).symm.trans
          ((congrArg (fun g => F g) (crossing_comp_crossingInv (C := C) X Y).1).trans (hid _)))
    exact (cancel_epi (β_ (obj X) (obj Y)).hom).1 (h.trans (β_ (obj X) (obj Y)).hom_inv_id.symm)
  | twist X => exact htwist X
  | twistInv X =>
    have h : θ.hom.app (obj X) ≫ F (GraphCat.homMk (RibbonDiagramB.twistInv X)) = 𝟙 _ :=
      (congrArg (· ≫ F (GraphCat.homMk (RibbonDiagramB.twistInv X))) (htwist X)).symm.trans
        ((hcomp _ _).symm.trans ((congrArg (fun g => F g)
          (twist_comp_twistInv (C := C) (@CategoryStruct.id (GraphCat C) _ X)).1).trans (hid _)))
    exact (cancel_epi (θ.hom.app (obj X))).1 (h.trans (θ.hom_inv_id_app (obj X)).symm)
  | cup V => exact hcup V
  | cap V => exact hcap V
  | coupon X Y f => simp [numCoupons] at hT

/-- The first factor of a tensor product of morphisms is on the left: every diagram of the
tensor product of a coupon coloured `c` with the identity of the same row, that is, of the
coupon with straight strands on its right, evaluates to `c ⊗ id` and not to `id ⊗ c`. -/
theorem eval_eq_whiskerRight_of_tensorHom_id_eq_homMk {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {X : GraphCat C} (c : obj X ⟶ obj X)
    (T : RibbonDiagramB C (FreeMonoidalCategory.tensor X X) (FreeMonoidalCategory.tensor X X))
    (h : GraphCat.homMk (RibbonDiagramB.coupon X X c) ⊗ₘ 𝟙 X = GraphCat.homMk T) :
    eval θ T = c ▷ obj X :=
  (eval_eq_of_homMk_eq hθ
    (T := (RibbonDiagramB.coupon X X c).tensor (RibbonDiagramB.id X)) h).symm.trans
      (tensorHom_id c (obj X))

end Evaluation

/-! ### Numbers -/

/-- The values of the two crossings of two strands of degree `1`, of the full twist of one
such strand beside a straight strand and of two straight strands under the evaluation of
Reshetikhin and Turaev of the example are `2`, `3`, `3` and `1`. -/
theorem scalar_eval_signTwist :
    scalar (eval signTwist (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1)))) = 2 ∧
      scalar (eval signTwist (RibbonDiagramB.crossingInv (pos (ob 1)) (pos (ob 1)))) = 3 ∧
      scalar (eval signTwist ((RibbonDiagramB.twist (pos (ob 1))).tensor
        (RibbonDiagramB.id (pos (ob 1))))) = 3 ∧
      scalar (eval signTwist ((RibbonDiagramB.id (pos (ob 1))).tensor
        (RibbonDiagramB.id (pos (ob 1))))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- In the category of ribbon graphs of the example, the two crossings of two strands of degree
`1` are different morphisms. -/
theorem homMk_crossing_ne_homMk_crossingInv_signTwist :
    (GraphCat.homMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) :
        pos (ob 1) ⊗ pos (ob 1) ⟶ pos (ob 1) ⊗ pos (ob 1)) ≠
      GraphCat.homMk (RibbonDiagramB.crossingInv (pos (ob 1)) (pos (ob 1))) := fun h => by
  have h' := congrArg scalar (eval_eq_of_homMk_eq isRibbon_signTwist h)
  rw [scalar_eval_signTwist.1, scalar_eval_signTwist.2.1] at h'
  exact absurd h' (by decide)

/-- In the category of ribbon graphs of the example, a full twist of the strand of degree `1`
beside a straight strand is not the identity: the framing of a ribbon matters. -/
theorem homMk_twist_tensorHom_id_ne_id_signTwist :
    GraphCat.homMk (RibbonDiagramB.twist (pos (ob 1))) ⊗ₘ 𝟙 (pos (ob 1)) ≠
      𝟙 (pos (ob 1)) ⊗ₘ 𝟙 (pos (ob 1)) := fun h => by
  have h' := congrArg scalar (eval_eq_of_homMk_eq isRibbon_signTwist
    (T := (RibbonDiagramB.twist (pos (ob 1))).tensor (RibbonDiagramB.id (pos (ob 1))))
    (T' := (RibbonDiagramB.id (pos (ob 1))).tensor (RibbonDiagramB.id (pos (ob 1)))) h)
  rw [scalar_eval_signTwist.2.2.1, scalar_eval_signTwist.2.2.2] at h'
  exact absurd h' (by decide)

/-- Values of the functor on ribbon tangles of the example: the double crossing of two strands
of degree `1` has the value `4`, the full twist of such a strand beside a straight strand has
the value `3`, and the closure of the straight strand of degree `1`, an unknot, has the value
`4`, which is `-1`. -/
theorem scalar_evalFunctor_map_signTwist :
    scalar ((evalFunctor isRibbon_signTwist).map
        (GraphCat.homMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) ≫
          GraphCat.homMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))))) = 4 ∧
      scalar ((evalFunctor isRibbon_signTwist).map
        (GraphCat.homMk (RibbonDiagramB.twist (pos (ob 1))) ⊗ₘ 𝟙 (pos (ob 1)))) = 3 ∧
      scalar ((evalFunctor isRibbon_signTwist).map
        (GraphCat.homMk (closure (RibbonDiagramB.id (pos (ob 1)))))) = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

end RibbonDiagramB.GraphCatSanity
