/-
Tests of the graphical calculus of tangles of a ribbon category.
-/
import Canon.TensorCat.TangleCalculus
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# Tests for the graphical calculus of tangles of a ribbon category

The five pictures of the calculus are drawn as morphisms of the category of coloured tangles,
and the functor `TensorCat.RibbonStructure.tangleCalculus r` has the values of the source on
them: the box marked `f` depicts `f`, the positive crossing the braiding, the negative crossing
the inverse braiding, and the two arcs depict an evaluation `X ⊗ Xᘁ ⟶ 𝟙` and a coevaluation
`𝟙 ⟶ Xᘁ ⊗ X` which make `Xᘁ` a dual of `X` on the other side.  Pieces side by side depict
the tensor product and pieces one after the other the composite, and the five pictures with
the full twist determine the calculus.

The tangles are framed: a kink in a strand depicts the twist, a kink of the other sign its
inverse, and the closure of a box depicts the trace of its mark, so that an unknot depicts the
dimension of its colour.

The example is the pointed braided category of the bicharacter `2 ^ (x * y)` on `ℤ/4` with
values in `(ℤ/5)ˣ`, with the ribbon structure of the twist `2 ^ (x * x + 2 * x)`: for the
object of degree `1` the positive crossing depicts `2`, the negative crossing `3`, the kink
`3`, and the unknot `4`.  For the twist `2 ^ (x * x + x)` of the same category, which is not
a ribbon structure, two diagrams of the same tangle are read as different morphisms, so that
it has no calculus.
-/

namespace TensorCat

namespace TangleCalculusSanity

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB ModifiedTrace.Example TensorCat.Pointed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-! ### The pictures -/

/-- The row of one end labelled `X`. -/
def pos (X : C) : GraphCat C := FreeMonoidalCategory.of (X, true)

/-- The row of one end labelled by the dual of `X`. -/
def neg (X : C) : GraphCat C := FreeMonoidalCategory.of (X, false)

/-- Picture (1): the box marked `f`. -/
def box {X Y : C} (f : X ⟶ Y) : pos X ⟶ pos Y :=
  GraphCat.homMk (RibbonDiagramB.coupon (pos X) (pos Y) f)

/-- Picture (2): the positive crossing of the strands labelled `X` and `Y`. -/
def posCrossing (X Y : C) : pos X ⊗ pos Y ⟶ pos Y ⊗ pos X :=
  GraphCat.homMk (RibbonDiagramB.crossing (pos X) (pos Y))

/-- Picture (3): the negative crossing of the strands labelled `X` and `Y`. -/
def negCrossing (X Y : C) : pos X ⊗ pos Y ⟶ pos Y ⊗ pos X :=
  GraphCat.homMk (RibbonDiagramB.crossingInv (pos Y) (pos X))

/-- Picture (4): the arc of colour `X` from the row of the ends labelled `X` and its dual to
the empty row. -/
def evArc (X : C) : pos X ⊗ neg X ⟶ 𝟙_ (GraphCat C) :=
  GraphCat.homMk (RibbonDiagramB.twist (pos X)) ▷ neg X ≫
    GraphCat.homMk (RibbonDiagramB.crossing (pos X) (neg X)) ≫
      GraphCat.homMk (RibbonDiagramB.cap X)

/-- Picture (5): the arc of colour `X` from the empty row to the row of the ends labelled by
the dual of `X` and `X`. -/
def coevArc (X : C) : 𝟙_ (GraphCat C) ⟶ neg X ⊗ pos X :=
  GraphCat.homMk (RibbonDiagramB.cup X) ≫
    GraphCat.homMk (RibbonDiagramB.crossingInv (neg X) (pos X)) ≫
      neg X ◁ GraphCat.homMk (RibbonDiagramB.twistInv (pos X))

/-! ### Rows -/

/-- An end labelled `X` goes to `X`, an end labelled by the dual to the dual, the empty row to
the unit object and a row made of two rows to the tensor product. -/
theorem tangleCalculus_obj (r : RibbonStructure C) (X : C) (A B : GraphCat C) :
    r.tangleCalculus.obj (pos X) = X ∧ r.tangleCalculus.obj (neg X) = Xᘁ ∧
      r.tangleCalculus.obj (𝟙_ (GraphCat C)) = 𝟙_ C ∧
      r.tangleCalculus.obj (A ⊗ B) = r.tangleCalculus.obj A ⊗ r.tangleCalculus.obj B :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### The five pictures -/

/-- Picture (1): the box marked `f` depicts `f`. -/
theorem tangleCalculus_map_box (r : RibbonStructure C) {X Y : C} (f : X ⟶ Y) :
    r.tangleCalculus.map (box f) = f :=
  rfl

/-- Picture (2): the positive crossing depicts the braiding. -/
theorem tangleCalculus_map_posCrossing (r : RibbonStructure C) (X Y : C) :
    r.tangleCalculus.map (posCrossing X Y) = (β_ X Y).hom :=
  rfl

/-- Picture (3): the negative crossing depicts the inverse braiding. -/
theorem tangleCalculus_map_negCrossing (r : RibbonStructure C) (X Y : C) :
    r.tangleCalculus.map (negCrossing X Y) = (β_ Y X).inv :=
  rfl

/-- Picture (4): the arc from the ends labelled `X` and its dual depicts the twist of `X`
beside a strand, the braiding and the evaluation of the dual. -/
theorem tangleCalculus_map_evArc (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (evArc X) =
      r.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  change (r.twist.hom.app X ⊗ₘ 𝟙 Xᘁ) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = _
  rw [tensorHom_id]

/-- Picture (5): the arc to the ends labelled by the dual of `X` and `X` depicts the
coevaluation of the dual, the inverse braiding and the inverse twist of `X` beside a strand. -/
theorem tangleCalculus_map_coevArc (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (coevArc X) =
      η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ r.twist.inv.app X := by
  change η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ (𝟙 Xᘁ ⊗ₘ r.twist.inv.app X) = _
  rw [id_tensorHom]

/-! ### The duality of pictures (4) and (5) -/

/-- The morphisms of pictures (4) and (5) are the evaluation and the coevaluation of the
duality on the other side of a ribbon category, the pairing of `Xᘁ` and `X` that the braiding
and the twist give. -/
theorem tangleCalculus_map_evArc_coevArc_eq_twistedPairing (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (evArc X) =
        @ExactPairing.evaluation C _ _ Xᘁ X (twistedPairing r.twist X) ∧
      r.tangleCalculus.map (coevArc X) =
        @ExactPairing.coevaluation C _ _ Xᘁ X (twistedPairing r.twist X) := by
  refine ⟨?_, ?_⟩
  · rw [tangleCalculus_map_evArc]
    rfl
  · rw [tangleCalculus_map_coevArc]
    change _ = (η_ X Xᘁ ≫ (β_ Xᘁ X).inv) ≫ Xᘁ ◁ r.twist.inv.app X
    rw [Category.assoc]

/-- The morphisms `ev : X ⊗ Xᘁ ⟶ 𝟙` and `coev : 𝟙 ⟶ Xᘁ ⊗ X` of pictures (4) and (5) make
`Xᘁ` a dual of `X` on the other side: a zigzag of the two arcs is a straight strand. -/
theorem tangleCalculus_zigzag (r : RibbonStructure C) (X : C) :
    X ◁ r.tangleCalculus.map (coevArc X) ≫ (α_ X Xᘁ X).inv ≫
        r.tangleCalculus.map (evArc X) ▷ X = (ρ_ X).hom ≫ (λ_ X).inv ∧
      r.tangleCalculus.map (coevArc X) ▷ Xᘁ ≫ (α_ Xᘁ X Xᘁ).hom ≫
        Xᘁ ◁ r.tangleCalculus.map (evArc X) = (λ_ Xᘁ).hom ≫ (ρ_ Xᘁ).inv := by
  obtain ⟨h₁, h₂⟩ := tangleCalculus_map_evArc_coevArc_eq_twistedPairing r X
  rw [h₁, h₂]
  exact ⟨@ExactPairing.coevaluation_evaluation C _ _ Xᘁ X (twistedPairing r.twist X),
    @ExactPairing.evaluation_coevaluation C _ _ Xᘁ X (twistedPairing r.twist X)⟩

/-- The arcs of the other direction and the full twist: the cap depicts the evaluation
`Xᘁ ⊗ X ⟶ 𝟙` and the cup the coevaluation `𝟙 ⟶ X ⊗ Xᘁ` of the dual, and a full twist of a
strand depicts the twist. -/
theorem tangleCalculus_map_cap_cup_twist (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.cap X)) = ε_ X Xᘁ ∧
      r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.cup X)) = η_ X Xᘁ ∧
      r.tangleCalculus.map (GraphCat.homMk (RibbonDiagramB.twist (pos X))) =
        r.twist.hom.app X :=
  ⟨rfl, rfl, rfl⟩

omit [BraidedCategory C] in
/-- The arcs of pictures (4) and (5) and the arcs of the other direction are drawn from each
other: as tangles, the cap is the negative crossing, the inverse full twist and the arc of
picture (4), and the cup is the arc of picture (5) followed by the full twist and the positive
crossing. -/
theorem homMk_cap_cup_eq (X : C) :
    GraphCat.homMk (RibbonDiagramB.cap X) =
        GraphCat.homMk (RibbonDiagramB.crossingInv (pos X) (neg X)) ≫
          GraphCat.homMk (RibbonDiagramB.twistInv (pos X)) ▷ neg X ≫ evArc X ∧
      GraphCat.homMk (RibbonDiagramB.cup X) =
        coevArc X ≫ neg X ◁ GraphCat.homMk (RibbonDiagramB.twist (pos X)) ≫
          GraphCat.homMk (RibbonDiagramB.crossing (neg X) (pos X)) := by
  have hT : IsotopicB (((RibbonDiagramB.twistInv (pos X)).tensor (RibbonDiagramB.id (neg X))).comp
      ((RibbonDiagramB.twist (pos X)).tensor (RibbonDiagramB.id (neg X))))
      (RibbonDiagramB.id ((pos X).tensor (neg X))) :=
    ((IsotopicB.tensor_comp _ _ _ _).symm.trans
      (IsotopicB.tensor (IsotopicB.twistInv_twist (pos X)) (IsotopicB.id_comp _))).trans
      (IsotopicB.tensor_id _ _)
  have hT' : IsotopicB (((RibbonDiagramB.id (neg X)).tensor (RibbonDiagramB.twistInv (pos X))).comp
      ((RibbonDiagramB.id (neg X)).tensor (RibbonDiagramB.twist (pos X))))
      (RibbonDiagramB.id ((neg X).tensor (pos X))) :=
    ((IsotopicB.tensor_comp _ _ _ _).symm.trans
      (IsotopicB.tensor (IsotopicB.id_comp _) (IsotopicB.twistInv_twist (pos X)))).trans
      (IsotopicB.tensor_id _ _)
  refine ⟨(GraphCat.Hom.sound (T := (RibbonDiagramB.crossingInv (pos X) (neg X)).comp
      (((RibbonDiagramB.twistInv (pos X)).tensor (RibbonDiagramB.id (neg X))).comp
        (((RibbonDiagramB.twist (pos X)).tensor (RibbonDiagramB.id (neg X))).comp
          ((RibbonDiagramB.crossing (pos X) (neg X)).comp (RibbonDiagramB.cap X)))))
      (T' := RibbonDiagramB.cap X) ?_).symm,
    (GraphCat.Hom.sound (T := ((RibbonDiagramB.cup X).comp
      ((RibbonDiagramB.crossingInv (neg X) (pos X)).comp
        ((RibbonDiagramB.id (neg X)).tensor (RibbonDiagramB.twistInv (pos X))))).comp
      (((RibbonDiagramB.id (neg X)).tensor (RibbonDiagramB.twist (pos X))).comp
        (RibbonDiagramB.crossing (neg X) (pos X))))
      (T' := RibbonDiagramB.cup X) ?_).symm⟩
  · exact (IsotopicB.comp (IsotopicB.refl _)
      (((IsotopicB.assoc _ _ _).symm.trans (IsotopicB.comp hT (IsotopicB.refl _))).trans
        (IsotopicB.id_comp _))).trans
      (((IsotopicB.assoc _ _ _).symm.trans
        (IsotopicB.comp (IsotopicB.crossingInv_crossing (pos X) (neg X)) (IsotopicB.refl _))).trans
        (IsotopicB.id_comp _))
  · exact ((IsotopicB.assoc _ _ _).trans (IsotopicB.comp (IsotopicB.refl _)
      ((IsotopicB.assoc _ _ _).trans (IsotopicB.comp (IsotopicB.refl _)
        (((IsotopicB.assoc _ _ _).symm.trans (IsotopicB.comp hT' (IsotopicB.refl _))).trans
          (IsotopicB.id_comp _)))))).trans
      ((IsotopicB.comp (IsotopicB.refl _)
        (IsotopicB.crossingInv_crossing (neg X) (pos X))).trans (IsotopicB.comp_id _))

/-! ### Composites, tensor products and coherence -/

/-- The calculus reads a diagram piece by piece: the tangle of a diagram depicts the morphism
that the recursion over the pieces of the diagram gives. -/
theorem tangleCalculus_map_homMk (r : RibbonStructure C) {A B : GraphCat C}
    (T : RibbonDiagramB C A B) :
    r.tangleCalculus.map (GraphCat.homMk T) = RibbonDiagramB.eval r.twist T :=
  rfl

/-- Pieces side by side depict the tensor product: the tensor product of two tangles goes to
the tensor product of their morphisms, and a tangle with parallel strands on its right or on
its left to the whiskered morphism. -/
theorem tangleCalculus_map_tensorHom (r : RibbonStructure C) {A B A' B' : GraphCat C}
    (f : A ⟶ B) (g : A' ⟶ B') :
    r.tangleCalculus.map (f ⊗ₘ g) = r.tangleCalculus.map f ⊗ₘ r.tangleCalculus.map g ∧
      r.tangleCalculus.map (f ▷ A') = r.tangleCalculus.map f ▷ r.tangleCalculus.obj A' ∧
      r.tangleCalculus.map (A ◁ g) = r.tangleCalculus.obj A ◁ r.tangleCalculus.map g := by
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  obtain ⟨T', rfl⟩ := GraphCat.Hom.mk_surjective g
  exact ⟨rfl, tensorHom_id _ _, id_tensorHom _ _⟩

/-- The rebracketings of rows, which are parallel strands, depict the associator and the
unitors of `C`. -/
theorem tangleCalculus_map_associator (r : RibbonStructure C) (A B D : GraphCat C) :
    r.tangleCalculus.map (α_ A B D).hom =
        (α_ (r.tangleCalculus.obj A) (r.tangleCalculus.obj B) (r.tangleCalculus.obj D)).hom ∧
      r.tangleCalculus.map (λ_ A).hom = (λ_ (r.tangleCalculus.obj A)).hom ∧
      r.tangleCalculus.map (ρ_ A).hom = (ρ_ (r.tangleCalculus.obj A)).hom :=
  ⟨rfl, rfl, rfl⟩

/-- Coherence: two diagrams of the same tangle are read as the same morphism of `C`. -/
theorem eval_eq_of_homMk_eq (r : RibbonStructure C) {A B : GraphCat C}
    {T T' : RibbonDiagramB C A B} (h : GraphCat.homMk T = GraphCat.homMk T') :
    RibbonDiagramB.eval r.twist T = RibbonDiagramB.eval r.twist T' :=
  congrArg r.tangleCalculus.map h

/-- The pictures determine the calculus: an assignment of morphisms of `C` to the coloured
tangles that respects composites and tensor products and sends the rebracketings of rows to
the isomorphisms of `C` that they name, the box to its mark, the positive crossing to the
braiding, the full twist to the twist and the arcs of pictures (4) and (5) to the evaluation
and the coevaluation of the source is the calculus. -/
theorem eq_tangleCalculus_map (r : RibbonStructure C)
    (F : ∀ {A B : GraphCat C}, (A ⟶ B) → (r.tangleCalculus.obj A ⟶ r.tangleCalculus.obj B))
    (hcomp : ∀ {A B D : GraphCat C} (f : A ⟶ B) (g : B ⟶ D), F (f ≫ g) = F f ≫ F g)
    (htensor : ∀ {A B A' B' : GraphCat C} (f : A ⟶ B) (g : A' ⟶ B'), F (f ⊗ₘ g) = F f ⊗ₘ F g)
    (hstruct : ∀ {A B : FreeMonoidalCategory (C × Bool)} (s : A ⟶ B),
      F (GraphCat.rebracket s) = (FreeMonoidalCategory.project signedObj).map s)
    (hbox : ∀ (A B : GraphCat C) (f : r.tangleCalculus.obj A ⟶ r.tangleCalculus.obj B),
      F (GraphCat.homMk (RibbonDiagramB.coupon A B f)) = f)
    (hcrossing : ∀ A B : GraphCat C, F (GraphCat.homMk (RibbonDiagramB.crossing A B)) =
      (β_ (r.tangleCalculus.obj A) (r.tangleCalculus.obj B)).hom)
    (htwist : ∀ A : GraphCat C,
      F (GraphCat.homMk (RibbonDiagramB.twist A)) = r.twist.hom.app (r.tangleCalculus.obj A))
    (hev : ∀ X : C, F (evArc X) = r.twist.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ)
    (hcoev : ∀ X : C, F (coevArc X) = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ r.twist.inv.app X)
    {A B : GraphCat C} (f : A ⟶ B) : F f = r.tangleCalculus.map f := by
  have hid : ∀ A : GraphCat C, F (𝟙 A) = 𝟙 (r.tangleCalculus.obj A) := fun A =>
    (congrArg (fun g => F g) (GraphCat.rebracket_id A).symm).trans
      ((hstruct (@CategoryStruct.id (FreeMonoidalCategory (C × Bool)) _ A)).trans
        ((FreeMonoidalCategory.project signedObj).map_id A))
  have hcrossingInv : ∀ A B : GraphCat C,
      F (GraphCat.homMk (RibbonDiagramB.crossingInv A B)) =
        (β_ (r.tangleCalculus.obj A) (r.tangleCalculus.obj B)).inv := fun A B =>
    (cancel_epi (β_ (r.tangleCalculus.obj A) (r.tangleCalculus.obj B)).hom).1
      (((congrArg (· ≫ F (GraphCat.homMk (RibbonDiagramB.crossingInv A B)))
        (hcrossing A B).symm).trans ((hcomp _ _).symm.trans
          ((congrArg (fun g => F g) (GraphCat.Hom.sound
            (IsotopicB.crossing_crossingInv A B))).trans (hid _)))).trans
        (β_ (r.tangleCalculus.obj A) (r.tangleCalculus.obj B)).hom_inv_id.symm)
  have htwistInv : ∀ A : GraphCat C, F (GraphCat.homMk (RibbonDiagramB.twistInv A)) =
      r.twist.inv.app (r.tangleCalculus.obj A) := fun A =>
    (cancel_epi (r.twist.hom.app (r.tangleCalculus.obj A))).1
      (((congrArg (· ≫ F (GraphCat.homMk (RibbonDiagramB.twistInv A))) (htwist A).symm).trans
        ((hcomp _ _).symm.trans ((congrArg (fun g => F g) (GraphCat.Hom.sound
          (IsotopicB.twist_twistInv A))).trans (hid _)))).trans
        (r.twist.hom_inv_id_app (r.tangleCalculus.obj A)).symm)
  have hcap : ∀ X : C, F (GraphCat.homMk (RibbonDiagramB.cap X)) = ε_ X Xᘁ := fun X => by
    have key : (β_ X Xᘁ).inv ≫ r.twist.inv.app X ▷ Xᘁ ≫ r.twist.hom.app X ▷ Xᘁ ≫
        (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
      rw [← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
      simp
    have h : F (GraphCat.homMk (RibbonDiagramB.twistInv (pos X)) ▷ neg X) =
        r.twist.inv.app X ▷ Xᘁ :=
      (htensor (GraphCat.homMk (RibbonDiagramB.twistInv (pos X))) (𝟙 (neg X))).trans
        ((congrArg₂ (· ⊗ₘ ·) (htwistInv (pos X)) (hid (neg X))).trans (tensorHom_id _ _))
    exact ((congrArg (fun g => F g) (homMk_cap_cup_eq X).1).trans
      ((hcomp _ _).trans (congrArg₂ (· ≫ ·) (hcrossingInv (pos X) (neg X))
        ((hcomp _ _).trans (congrArg₂ (· ≫ ·) h (hev X)))))).trans key
  have hcup : ∀ X : C, F (GraphCat.homMk (RibbonDiagramB.cup X)) = η_ X Xᘁ := fun X => by
    have key : (η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ r.twist.inv.app X) ≫
        Xᘁ ◁ r.twist.hom.app X ≫ (β_ Xᘁ X).hom = η_ X Xᘁ := by
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
      simp
    have h : F (neg X ◁ GraphCat.homMk (RibbonDiagramB.twist (pos X))) =
        Xᘁ ◁ r.twist.hom.app X :=
      (htensor (𝟙 (neg X)) (GraphCat.homMk (RibbonDiagramB.twist (pos X)))).trans
        ((congrArg₂ (· ⊗ₘ ·) (hid (neg X)) (htwist (pos X))).trans (id_tensorHom _ _))
    exact ((congrArg (fun g => F g) (homMk_cap_cup_eq X).2).trans
      ((hcomp _ _).trans (congrArg₂ (· ≫ ·) (hcoev X)
        ((hcomp _ _).trans (congrArg₂ (· ≫ ·) h (hcrossing (neg X) (pos X))))))).trans key
  obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
  induction T with
  | id A => exact hid A
  | comp f g ihf ihg =>
    exact (hcomp (GraphCat.homMk f) (GraphCat.homMk g)).trans (congrArg₂ (· ≫ ·) ihf ihg)
  | tensor f g ihf ihg =>
    exact (htensor (GraphCat.homMk f) (GraphCat.homMk g)).trans (congrArg₂ (· ⊗ₘ ·) ihf ihg)
  | struct s => exact hstruct s
  | crossing A B => exact hcrossing A B
  | crossingInv A B => exact hcrossingInv A B
  | twist A => exact htwist A
  | twistInv A => exact htwistInv A
  | cup X => exact hcup X
  | cap X => exact hcap X
  | coupon A B f => exact hbox A B f

/-! ### Framing: kinks and closures -/

/-- The positive kink in a strand of colour `X`: the positive crossing of the strand with
itself, closed on the right by the arcs of the two directions. -/
def kink (X : C) : pos X ⟶ pos X :=
  (ρ_ (pos X)).inv ≫ pos X ◁ GraphCat.homMk (RibbonDiagramB.cup X) ≫
    (α_ (pos X) (pos X) (neg X)).inv ≫ posCrossing X X ▷ neg X ≫
      (α_ (pos X) (pos X) (neg X)).hom ≫ pos X ◁ evArc X ≫ (ρ_ (pos X)).hom

/-- The negative kink in a strand of colour `X`: the negative crossing of the strand with
itself, closed on the left by the arcs of the two directions. -/
def negKink (X : C) : pos X ⟶ pos X :=
  (λ_ (pos X)).inv ≫ coevArc X ▷ pos X ≫ (α_ (neg X) (pos X) (pos X)).hom ≫
    neg X ◁ negCrossing X X ≫ (α_ (neg X) (pos X) (pos X)).inv ≫
      GraphCat.homMk (RibbonDiagramB.cap X) ▷ pos X ≫ (λ_ (pos X)).hom

/-- The closure of the box marked `f`: the arc of the other direction, the box on its first
strand, and the arc of picture (4). -/
def boxClosure {X : C} (f : X ⟶ X) : 𝟙_ (GraphCat C) ⟶ 𝟙_ (GraphCat C) :=
  GraphCat.homMk (RibbonDiagramB.cup X) ≫ box f ▷ neg X ≫ evArc X

/-- The tangles are framed: a positive kink depicts the twist of the ribbon category, not the
identity. -/
theorem tangleCalculus_map_kink (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (kink X) = r.twist.hom.app X := by
  have h := Pivotal.rightPartialTrace_braiding X Xᘁ (r.twist.app X)
  dsimp only [Pivotal.rightPartialTrace] at h
  rw [Pivotal.twistedSwap_evaluation] at h
  refine Eq.trans ?_ h
  change (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η_ X Xᘁ) ≫ (α_ X X Xᘁ).inv ≫ ((β_ X X).hom ⊗ₘ 𝟙 Xᘁ) ≫
    (α_ X X Xᘁ).hom ≫ (𝟙 X ⊗ₘ ((r.twist.hom.app X ⊗ₘ 𝟙 Xᘁ) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ)) ≫
      (ρ_ X).hom = _
  simp only [tensorHom_id, id_tensorHom]
  rfl

/-- A negative kink depicts the inverse of the twist. -/
theorem tangleCalculus_map_negKink (r : RibbonStructure C) (X : C) :
    r.tangleCalculus.map (negKink X) = r.twist.inv.app X := by
  have h := Pivotal.leftPartialTrace_braiding_inv X Xᘁ (r.twist.app X)
  dsimp only [Pivotal.leftPartialTrace] at h
  rw [Pivotal.twistedSwap_coevaluation] at h
  refine Eq.trans ?_ h
  change (λ_ X).inv ≫ ((η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ (𝟙 Xᘁ ⊗ₘ r.twist.inv.app X)) ⊗ₘ 𝟙 X) ≫
    (α_ Xᘁ X X).hom ≫ (𝟙 Xᘁ ⊗ₘ (β_ X X).inv) ≫ (α_ Xᘁ X X).inv ≫ (ε_ X Xᘁ ⊗ₘ 𝟙 X) ≫
      (λ_ X).hom = _
  simp only [tensorHom_id, id_tensorHom, Category.assoc]
  rfl

/-- The closure of the box marked `f` depicts the trace of `f` in the ribbon category, and the
unknot of colour `X`, the closure of the empty box, depicts the dimension of `X`. -/
theorem tangleCalculus_map_boxClosure (r : RibbonStructure C) {X : C} (f : X ⟶ X) :
    r.tangleCalculus.map (boxClosure f) = ribbonTrace r.twist f ∧
      r.tangleCalculus.map (boxClosure (𝟙 X)) = ribbonDim r.twist X := by
  have h : ∀ g : X ⟶ X, r.tangleCalculus.map (boxClosure g) = ribbonTrace r.twist g := fun g => by
    rw [ribbonTrace_eq_braiding_comp_evaluation]
    change η_ X Xᘁ ≫ (g ⊗ₘ 𝟙 Xᘁ) ≫ (r.twist.hom.app X ⊗ₘ 𝟙 Xᘁ) ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = _
    simp only [tensorHom_id, comp_whiskerRight, Category.assoc]
  exact ⟨h f, h (𝟙 X)⟩

/-! ### The example -/

/-- The ribbon category of the example: the pointed braided category of the bicharacter
`2 ^ (x * y)` on `ℤ/4` with values in `(ℤ/5)ˣ`, with the twist `2 ^ (x * x + 2 * x)`. -/
def signRibbon : RibbonStructure (Pointed b45) :=
  ⟨signTwist, isRibbon_signTwist⟩

/-- The values of the calculus of the example on the pictures coloured by the object of degree
`1`: the positive crossing depicts `2`, the negative crossing `3`, the positive kink `3`, the
negative kink `2` and the unknot `4`. -/
theorem signRibbon_tangleCalculus_values :
    scalar (signRibbon.tangleCalculus.map (posCrossing (ob 1) (ob 1))) = 2 ∧
      scalar (signRibbon.tangleCalculus.map (negCrossing (ob 1) (ob 1))) = 3 ∧
      scalar (signRibbon.tangleCalculus.map (kink (ob 1))) = 3 ∧
      scalar (signRibbon.tangleCalculus.map (negKink (ob 1))) = 2 ∧
      scalar (signRibbon.tangleCalculus.map (boxClosure (𝟙 (ob 1)))) = 4 := by
  decide

/-- The pictures are different tangles: the positive and the negative crossing are not the
same tangle, and a kink is not a straight strand. -/
theorem posCrossing_ne_negCrossing :
    posCrossing (ob 1) (ob 1) ≠ negCrossing (ob 1) (ob 1) ∧ kink (ob 1) ≠ 𝟙 (pos (ob 1)) :=
  ⟨fun h => absurd (congrArg (fun g => scalar (signRibbon.tangleCalculus.map g)) h) (by decide),
    fun h => absurd (congrArg (fun g => scalar (signRibbon.tangleCalculus.map g)) h) (by decide)⟩

/-- The twist `2 ^ (x * x + x)` of the example category is not a ribbon structure, and it has
no calculus: the cup with a full twist on its first end and the cup with a full twist on its
second end are diagrams of the same tangle, which the recursion over the pieces reads as the
different morphisms `4` and `1`, so that no assignment of morphisms to tangles agrees with
this reading of diagrams. -/
theorem skewTwist_not_coherent :
    (∀ r : RibbonStructure (Pointed b45), r.twist ≠ skewTwist) ∧
      GraphCat.homMk ((RibbonDiagramB.cup (ob 1)).comp
          ((RibbonDiagramB.twist (pos (ob 1))).tensor (RibbonDiagramB.id (neg (ob 1))))) =
        GraphCat.homMk ((RibbonDiagramB.cup (ob 1)).comp
          ((RibbonDiagramB.id (pos (ob 1))).tensor (RibbonDiagramB.twist (neg (ob 1))))) ∧
      ¬ ∃ F : ∀ {A B : GraphCat (Pointed b45)}, (A ⟶ B) → (obj A ⟶ obj B),
        ∀ {A B : GraphCat (Pointed b45)} (T : RibbonDiagramB (Pointed b45) A B),
          F (GraphCat.homMk T) = RibbonDiagramB.eval skewTwist T := by
  refine ⟨fun r h => not_isRibbon_skewTwist (h ▸ r.isRibbon),
    GraphCat.Hom.sound (IsotopicB.twist_cup (ob 1)), fun ⟨F, hF⟩ => ?_⟩
  have h := (hF _).symm.trans ((congrArg (fun g => F g)
    (GraphCat.Hom.sound (IsotopicB.twist_cup (ob 1)))).trans (hF _))
  exact absurd (congrArg scalar h) (by decide)

end TangleCalculusSanity

end TensorCat
