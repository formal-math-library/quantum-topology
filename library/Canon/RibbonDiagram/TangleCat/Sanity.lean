/-
Tests of the category of coloured ribbon tangles.
-/
import Canon.RibbonDiagram.TangleCat
import Canon.RibbonDiagram.GraphCat.Sanity
import Canon.Hopf.FDRep.RibbonCategory.Sanity
import Canon.Lemmas.RibbonDiagram.LinkCode

/-!
# Tests for the category of coloured ribbon tangles

The morphisms of `RibbonDiagramB.TangleCat C` are the diagrams without coupons up to isotopy
and nothing else: every morphism is the class of such a diagram, two such diagrams give the same
morphism exactly when they are isotopic, and a diagram isotopic to a diagram without coupons has
no coupon. The tensor product concatenates rows in their order and puts tangles side by side,
and the composite stacks tangles, as in the category of ribbon graphs.

The ribbons of a tangle join its ends in pairs and keep their colours and their directions: for
every weight of the colours the signed number of ends is the same on the two boundary lines. So
no ribbon tangle has a single end, and a cap joins two ends only if they have the same colour
and opposite directions, whereas a coupon of the category of ribbon graphs joins any two rows.

The identities, the rebracketings of rows, the crossings, the full twists, the cups and the caps
are morphisms of this category. In it the two crossings are inverse to each other, tangles
slide through a crossing and through a full twist, the full twist of a tensor product of two
rows is their double crossing followed by the two full twists, and a zigzag of a cup and a cap
is straightened. A coupon is not a morphism of the category of ribbon tangles, whatever its
colour.

For a ribbon structure on `C`, the functor of Reshetikhin and Turaev of the category of ribbon
graphs restricts to the ribbon tangles: it sends tensor products to tensor products, the
crossings to the braidings, the full twists to the twists, the cups to the coevaluations and
the caps to the evaluations.

The examples are the category of ribbon tangles coloured by the finite-dimensional
representations of a Hopf algebra over a field, which is the category of the source; that of
the group algebra of `ℤ/3` with the R-matrix of a primitive cube root of unity, a ribbon Hopf
algebra for which the double crossing of two strands coloured by the regular representation is
not the tangle of two parallel strands; and the pointed braided category of the bicharacter
`2 ^ (x * y)` on `ℤ/4` with values in `(ℤ/5)ˣ`, where the two crossings of two strands, a full
twist and a straight strand, and the unknots with one and with no full turn of the ribbon are
different tangles with different values.
-/

namespace RibbonDiagramB.TangleCatSanity

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Fixtures -/

/-- A row of signed colours, as an object of the category of ribbon tangles. -/
abbrev row (X : FreeMonoidalCategory (C × Bool)) : TangleCat C :=
  WideSubcategory.mk X

/-- The morphism of the category of ribbon tangles that a diagram without coupons presents. -/
def tangleMk {X Y : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X Y)
    (hT : T.IsTangle) : row X ⟶ row Y :=
  ⟨GraphCat.homMk T, T, hT, rfl⟩

/-- The row with the single entry `(V, +)`. -/
abbrev pos (V : C) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.of (V, true)

/-- The row with the single entry `(V, -)`. -/
abbrev neg (V : C) : FreeMonoidalCategory (C × Bool) :=
  FreeMonoidalCategory.of (V, false)

/-- The signed number of ends of a row for a weight `w` of the colours: an end coloured `V`
counts `w V` if it is directed upwards and `- w V` if it is directed downwards. -/
def weight (w : C → ℤ) : FreeMonoidalCategory (C × Bool) → ℤ
  | .of (V, true) => w V
  | .of (V, false) => -w V
  | .unit => 0
  | .tensor X Y => weight w X + weight w Y

/-- The functor of Reshetikhin and Turaev on the category of ribbon tangles, for a ribbon
structure on `C`: the restriction of the functor on the category of ribbon graphs. -/
def tangleEval [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) : TangleCat C ⥤ C :=
  wideSubcategoryInclusion (GraphCat.tangles C) ⋙ GraphCatSanity.evalFunctor hθ

/-! ### Diagrams without coupons -/

/-- A diagram isotopic to a diagram without coupons has no coupon: an isotopy of ribbon tangles
in the category of ribbon graphs is an isotopy of ribbon tangles. -/
theorem isTangle_iff_of_isotopicB {X Y : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X Y} (h : IsotopicB T T') : T.IsTangle ↔ T'.IsTangle := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [IsTangle, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [IsTangle, ih₁, ih₂]
  | _ => simp only [IsTangle] <;> tauto

/-- A diagram has no coupon in the sense of this file exactly when it has none in the sense of
the lemmas on the pictures drawn by diagrams. -/
theorem isTangle_iff_noCoupon {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) : T.IsTangle ↔ LinkPicture.NoCoupon T := by
  induction T with
  | comp f g ihf ihg => simp only [IsTangle, LinkPicture.NoCoupon, ihf, ihg]
  | tensor f g ihf ihg => simp only [IsTangle, LinkPicture.NoCoupon, ihf, ihg]
  | _ => simp [IsTangle, LinkPicture.NoCoupon]

/-! ### Morphisms are tangles up to isotopy -/

/-- The tensor product of two rows is their concatenation, the second row on the right, and the
unit is the empty row; every morphism is the class of a diagram without coupons, and the tensor
product of two morphisms is given by a diagram of the first with a diagram of the second on its
right. -/
theorem exists_isTangle_tensorHom {X₁ Y₁ X₂ Y₂ : TangleCat C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (X₁ ⊗ X₂).obj = FreeMonoidalCategory.tensor X₁.obj X₂.obj ∧
      (𝟙_ (TangleCat C)).obj = FreeMonoidalCategory.unit ∧
      ∃ (T₁ : RibbonDiagramB C X₁.obj Y₁.obj) (T₂ : RibbonDiagramB C X₂.obj Y₂.obj),
        T₁.IsTangle ∧ T₂.IsTangle ∧ f.hom = GraphCat.homMk T₁ ∧ g.hom = GraphCat.homMk T₂ ∧
          (f ⊗ₘ g).hom = GraphCat.homMk (T₁.tensor T₂) := by
  obtain ⟨_, T₁, h₁, rfl⟩ := f
  obtain ⟨_, T₂, h₂, rfl⟩ := g
  exact ⟨rfl, rfl, T₁, T₂, h₁, h₂, rfl, rfl, rfl⟩

/-- Two diagrams without coupons give the same morphism exactly when they are isotopic. -/
theorem tangleMk_eq_tangleMk_iff {X Y : FreeMonoidalCategory (C × Bool)}
    (T T' : RibbonDiagramB C X Y) (hT : T.IsTangle) (hT' : T'.IsTangle) :
    tangleMk T hT = tangleMk T' hT' ↔ IsotopicB T T' :=
  ⟨fun h => Quotient.exact (congrArg InducedWideCategory.Hom.hom h), fun h =>
    WideSubcategory.hom_ext _ (GraphCat.Hom.sound h)⟩

/-- Morphisms are isotopy classes: the tensor products of two pairs of ribbon tangles are the
same morphism exactly when the diagrams of the first pair side by side are isotopic to the
diagrams of the second pair side by side. -/
theorem tensorHom_tangleMk_eq_iff {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (T₁ T₁' : RibbonDiagramB C X₁ Y₁) (T₂ T₂' : RibbonDiagramB C X₂ Y₂) (h₁ : T₁.IsTangle)
    (h₁' : T₁'.IsTangle) (h₂ : T₂.IsTangle) (h₂' : T₂'.IsTangle) :
    tangleMk T₁ h₁ ⊗ₘ tangleMk T₂ h₂ = tangleMk T₁' h₁' ⊗ₘ tangleMk T₂' h₂' ↔
      IsotopicB (T₁.tensor T₂) (T₁'.tensor T₂') :=
  tangleMk_eq_tangleMk_iff (T₁.tensor T₂) (T₁'.tensor T₂') ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩

/-- The composite and the tensor product of the category of ribbon tangles are those of the
category of ribbon graphs: the tensor product of two tangles followed by a third is the class
of the first two side by side with the third stacked on them. -/
theorem tensorHom_comp_tangleMk {X₁ Y₁ X₂ Y₂ Z : FreeMonoidalCategory (C × Bool)}
    (T₁ : RibbonDiagramB C X₁ Y₁) (T₂ : RibbonDiagramB C X₂ Y₂)
    (T₃ : RibbonDiagramB C (FreeMonoidalCategory.tensor Y₁ Y₂) Z) (h₁ : T₁.IsTangle)
    (h₂ : T₂.IsTangle) (h₃ : T₃.IsTangle) :
    (tangleMk T₁ h₁ ⊗ₘ tangleMk T₂ h₂) ≫ tangleMk T₃ h₃ =
      tangleMk ((T₁.tensor T₂).comp T₃) ⟨⟨h₁, h₂⟩, h₃⟩ :=
  rfl

/-! ### The ends of a ribbon tangle -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A rebracketing does not change the signed number of ends of a row. -/
theorem weight_eq_of_hom (w : C → ℤ) {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    weight w X = weight w Y := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id X => rfl
    | α_hom X Y Z => simp only [weight, add_assoc]
    | α_inv X Y Z => simp only [weight, add_assoc]
    | l_hom X => simp only [weight, zero_add]
    | l_inv X => simp only [weight, zero_add]
    | ρ_hom X => simp only [weight, add_zero]
    | ρ_inv X => simp only [weight, add_zero]
    | comp f g ihf ihg => exact ihf.trans ihg
    | whiskerLeft X f ih => simp only [weight, ih]
    | whiskerRight f Y ih => simp only [weight, ih]
    | tensor f g ihf ihg => simp only [weight, ihf, ihg]

/-- A diagram without coupons has the same signed number of ends on its two boundary lines. -/
theorem weight_eq_of_isTangle (w : C → ℤ) {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) (hT : T.IsTangle) : weight w X = weight w Y := by
  induction T with
  | id X => rfl
  | comp f g ihf ihg => exact (ihf hT.1).trans (ihg hT.2)
  | tensor f g ihf ihg => simp only [weight, ihf hT.1, ihg hT.2]
  | struct s => exact weight_eq_of_hom w s
  | crossing X Y => simp only [weight, add_comm]
  | crossingInv X Y => simp only [weight, add_comm]
  | twist X => rfl
  | twistInv X => rfl
  | cup V => simp only [weight, add_neg_cancel]
  | cap V => simp only [weight, neg_add_cancel]
  | coupon X Y f => exact hT.elim

/-- The ribbons of a tangle join its ends in pairs, keeping their colours and their directions:
for every weight of the colours, the signed number of ends of a ribbon tangle from a tensor
product of two rows is the same on the two boundary lines. -/
theorem weight_eq_of_hom_tensorObj (w : C → ℤ) {X₁ X₂ Y : TangleCat C} (f : X₁ ⊗ X₂ ⟶ Y) :
    weight w X₁.obj + weight w X₂.obj = weight w Y.obj := by
  obtain ⟨_, T, hT, rfl⟩ := f
  exact weight_eq_of_isTangle w T hT

/-- Non-examples. No ribbon tangle has a single end; no ribbon tangle joins two ends at the
bottom that are both directed upwards, or two ends of different colours; the cap joins an end
coloured `V` directed downwards with an end coloured `V` directed upwards on its right. -/
theorem isEmpty_hom_tensorUnit (V W : C) (hVW : V ≠ W) :
    IsEmpty (row (pos V) ⟶ 𝟙_ (TangleCat C)) ∧
      IsEmpty (row (pos V) ⊗ row (pos V) ⟶ 𝟙_ (TangleCat C)) ∧
      IsEmpty (row (neg V) ⊗ row (pos W) ⟶ 𝟙_ (TangleCat C)) ∧
      Nonempty (row (neg V) ⊗ row (pos V) ⟶ 𝟙_ (TangleCat C)) := by
  classical
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩, ⟨tangleMk (RibbonDiagramB.cap V) trivial⟩⟩
  · obtain ⟨_, T, hT, rfl⟩ := f
    have h : weight (fun _ => 1) (pos V) = weight (fun _ => 1) FreeMonoidalCategory.unit :=
      weight_eq_of_isTangle (fun _ => 1) T hT
    simp [weight] at h
  · have h : weight (fun _ => 1) (pos V) + weight (fun _ => 1) (pos V) =
        weight (fun _ => 1) FreeMonoidalCategory.unit :=
      weight_eq_of_hom_tensorObj (fun _ => 1) f
    simp [weight] at h
  · have h : weight (fun U => if U = V then 1 else 0) (neg V) +
        weight (fun U => if U = V then 1 else 0) (pos W) =
          weight (fun U => if U = V then 1 else 0) FreeMonoidalCategory.unit :=
      weight_eq_of_hom_tensorObj (fun U => if U = V then 1 else 0) f
    simp [weight, hVW.symm] at h

/-! ### Crossings, twists, cups, caps and coupons -/

/-- The rebracketings of rows, the crossings, the full twists, the cups and the caps are
morphisms of the category of ribbon tangles. -/
theorem exists_hom_associator_crossing_twist_cup_cap (X Y Z : FreeMonoidalCategory (C × Bool))
    (V : C) :
    (α_ (row X) (row Y) (row Z)).hom.hom =
        GraphCat.homMk (RibbonDiagramB.struct (α_ X Y Z).hom) ∧
      (∃ f : row X ⊗ row Y ⟶ row Y ⊗ row X,
        f.hom = GraphCat.homMk (RibbonDiagramB.crossing X Y)) ∧
      (∃ f : row X ⊗ row Y ⟶ row X ⊗ row Y,
        f.hom = GraphCat.homMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X Y))) ∧
      (∃ f : 𝟙_ (TangleCat C) ⟶
          row (FreeMonoidalCategory.of (V, true)) ⊗ row (FreeMonoidalCategory.of (V, false)),
        f.hom = GraphCat.homMk (RibbonDiagramB.cup V)) ∧
      ∃ f : row (FreeMonoidalCategory.of (V, false)) ⊗ row (FreeMonoidalCategory.of (V, true)) ⟶
          𝟙_ (TangleCat C),
        f.hom = GraphCat.homMk (RibbonDiagramB.cap V) :=
  ⟨rfl, ⟨tangleMk (RibbonDiagramB.crossing X Y) trivial, rfl⟩,
    ⟨tangleMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X Y)) trivial, rfl⟩,
    ⟨tangleMk (RibbonDiagramB.cup V) trivial, rfl⟩,
    ⟨tangleMk (RibbonDiagramB.cap V) trivial, rfl⟩⟩

/-- The two crossings of two rows are inverse to each other in the category of ribbon tangles:
the second Reidemeister move. -/
theorem crossing_comp_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
    tangleMk (RibbonDiagramB.crossing X Y) trivial ≫
        tangleMk (RibbonDiagramB.crossingInv X Y) trivial = 𝟙 (row X ⊗ row Y) ∧
      tangleMk (RibbonDiagramB.crossingInv X Y) trivial ≫
        tangleMk (RibbonDiagramB.crossing X Y) trivial = 𝟙 (row Y ⊗ row X) :=
  ⟨WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.crossing_crossingInv X Y)),
    WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.crossingInv_crossing X Y))⟩

/-- Two ribbon tangles side by side slide through a crossing of their rows and change places;
this contains the third Reidemeister move. -/
theorem tensorHom_comp_crossing {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : row X₁ ⟶ row Y₁) (g : row X₂ ⟶ row Y₂) :
    (f ⊗ₘ g) ≫ tangleMk (RibbonDiagramB.crossing Y₁ Y₂) trivial =
      tangleMk (RibbonDiagramB.crossing X₁ X₂) trivial ≫ (g ⊗ₘ f) := by
  obtain ⟨_, T, hT, rfl⟩ := f
  obtain ⟨_, T', hT', rfl⟩ := g
  exact WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.crossing_naturality T T'))

/-- The two full twists of a tensor product of rows are inverse to each other, every ribbon
tangle slides through a full twist, and the full twist of the tensor product of two rows is the
double crossing of the rows followed by their two full twists side by side. -/
theorem twist_comp_twistInv {X₁ X₂ Y : FreeMonoidalCategory (C × Bool)}
    (f : row X₁ ⊗ row X₂ ⟶ row Y) :
    tangleMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X₁ X₂)) trivial ≫
        tangleMk (RibbonDiagramB.twistInv (FreeMonoidalCategory.tensor X₁ X₂)) trivial =
        𝟙 (row X₁ ⊗ row X₂) ∧
      f ≫ tangleMk (RibbonDiagramB.twist Y) trivial =
        tangleMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X₁ X₂)) trivial ≫ f ∧
      (tangleMk (RibbonDiagramB.twist (FreeMonoidalCategory.tensor X₁ X₂)) trivial :
          row X₁ ⊗ row X₂ ⟶ row X₁ ⊗ row X₂) =
        tangleMk (RibbonDiagramB.crossing X₁ X₂) trivial ≫
          tangleMk (RibbonDiagramB.crossing X₂ X₁) trivial ≫
            (tangleMk (RibbonDiagramB.twist X₁) trivial ⊗ₘ
              tangleMk (RibbonDiagramB.twist X₂) trivial) := by
  obtain ⟨_, T, hT, rfl⟩ := f
  exact ⟨WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.twist_twistInv _)),
    WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.twist_naturality T)),
    WideSubcategory.hom_ext _ (GraphCat.Hom.sound (IsotopicB.twist_tensor X₁ X₂))⟩

/-- A zigzag is straightened: the cup beside a strand, followed by the strand beside the cap,
is the strand, up to the bracketing of the rows; and likewise for the strand directed
downwards, with the cup and the cap on the other sides. -/
theorem cup_comp_cap (V : C) :
    (tangleMk (RibbonDiagramB.cup V) trivial ⊗ₘ 𝟙 (row (pos V))) ≫
        (α_ (row (pos V)) (row (neg V)) (row (pos V))).hom ≫
          (𝟙 (row (pos V)) ⊗ₘ tangleMk (RibbonDiagramB.cap V) trivial) =
        (λ_ (row (pos V))).hom ≫ (ρ_ (row (pos V))).inv ∧
      (𝟙 (row (neg V)) ⊗ₘ tangleMk (RibbonDiagramB.cup V) trivial) ≫
        (α_ (row (neg V)) (row (pos V)) (row (neg V))).inv ≫
          (tangleMk (RibbonDiagramB.cap V) trivial ⊗ₘ 𝟙 (row (neg V))) =
        (ρ_ (row (neg V))).hom ≫ (λ_ (row (neg V))).inv :=
  ⟨WideSubcategory.hom_ext _
      ((GraphCat.Hom.sound (IsotopicB.cup_cap V)).trans (GraphCat.rebracket_comp _ _)),
    WideSubcategory.hom_ext _
      ((GraphCat.Hom.sound (IsotopicB.cap_cup V)).trans (GraphCat.rebracket_comp _ _))⟩

/-- A coupon is not a morphism of the category of ribbon tangles, whatever its colour: no
morphism from a tensor product of two rows is the class of a coupon. -/
theorem not_exists_hom_eq_coupon (X₁ X₂ Y : FreeMonoidalCategory (C × Bool))
    (c : obj (FreeMonoidalCategory.tensor X₁ X₂) ⟶ obj Y) :
    ¬ ∃ f : row X₁ ⊗ row X₂ ⟶ row Y,
      f.hom = GraphCat.homMk (RibbonDiagramB.coupon (FreeMonoidalCategory.tensor X₁ X₂) Y c) := by
  rintro ⟨⟨_, T, hT, rfl⟩, h⟩
  exact (isTangle_iff_of_isotopicB (Quotient.exact h)).1 hT

/-! ### The category of the source: representations of a Hopf algebra -/

/-- For a Hopf algebra `A` over a field, in the category of ribbon tangles coloured by the
finite-dimensional representations of `A`, the crossing of a strand coloured `V` over a strand
coloured `W` is a morphism from the row `(V, +), (W, +)` to the row `(W, +), (V, +)`, and no
coupon coloured by a linear map of representations `f : V ⊗ W → W ⊗ V` is one. -/
theorem fdRep_crossing_coupon {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]
    (V W : Hopf.FDRep k A) (f : V ⊗ W ⟶ W ⊗ V) :
    (∃ t : row (FreeMonoidalCategory.of (V, true)) ⊗ row (FreeMonoidalCategory.of (W, true)) ⟶
          row (FreeMonoidalCategory.of (W, true)) ⊗ row (FreeMonoidalCategory.of (V, true)),
        t.hom = GraphCat.homMk (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)))) ∧
      ¬ ∃ t : row (FreeMonoidalCategory.of (V, true)) ⊗ row (FreeMonoidalCategory.of (W, true)) ⟶
          row (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (W, true))
            (FreeMonoidalCategory.of (V, true))),
        t.hom = GraphCat.homMk (RibbonDiagramB.coupon
          (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (W, true)))
          (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (W, true))
            (FreeMonoidalCategory.of (V, true))) f) :=
  ⟨⟨tangleMk (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (W, true))) trivial, rfl⟩,
    not_exists_hom_eq_coupon (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true))
      (FreeMonoidalCategory.tensor (FreeMonoidalCategory.of (W, true))
        (FreeMonoidalCategory.of (V, true))) f⟩

/-! ### The functor of Reshetikhin and Turaev on ribbon tangles -/

section Evaluation

variable [BraidedCategory C]

/-- For a ribbon structure on `C`, the functor of Reshetikhin and Turaev from the category of
ribbon tangles to `C` sends a tensor product of rows to the tensor product of their objects and
the tensor product of two tangles to the tensor product of their values; a crossing of two rows
goes to the braiding of their objects, the full twist of a row to the twist of its object, a cup
to the coevaluation and a cap to the evaluation. -/
theorem tangleEval_map_tensorHom {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {X₁ Y₁ X₂ Y₂ : TangleCat C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (X Y : FreeMonoidalCategory (C × Bool)) (V : C) :
    (tangleEval hθ).obj (X₁ ⊗ X₂) = (tangleEval hθ).obj X₁ ⊗ (tangleEval hθ).obj X₂ ∧
      (tangleEval hθ).map (f ⊗ₘ g) = (tangleEval hθ).map f ⊗ₘ (tangleEval hθ).map g ∧
      (tangleEval hθ).map (tangleMk (RibbonDiagramB.crossing X Y) trivial) =
        (β_ (obj X) (obj Y)).hom ∧
      (tangleEval hθ).map (tangleMk (RibbonDiagramB.twist X) trivial) = θ.hom.app (obj X) ∧
      (tangleEval hθ).map (tangleMk (RibbonDiagramB.cup V) trivial) = η_ V Vᘁ ∧
      (tangleEval hθ).map (tangleMk (RibbonDiagramB.cap V) trivial) = ε_ V Vᘁ := by
  obtain ⟨_, T, hT, rfl⟩ := f
  obtain ⟨_, T', hT', rfl⟩ := g
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Evaluation

/-! ### The category of the source: a ribbon Hopf algebra -/

/-- The row of one strand directed upwards and coloured by the regular representation of the
group algebra of `ℤ/3` over a field `k`. -/
noncomputable abbrev regularRow (k : Type u) [Field k] :
    FreeMonoidalCategory (Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))) × Bool) :=
  pos (Hopf.FDRep.regular k (MonoidAlgebra k (Multiplicative (ZMod 3))))

/-- Counterexample. For the ribbon Hopf algebra of the group algebra of `ℤ/3` over a field `k`,
with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, `ζ` a root of `X² + X + 1`, and its Drinfeld element
as ribbon element, in the category of ribbon tangles coloured by the finite-dimensional
representations, the double crossing of two strands coloured by the regular representation is
not the tangle of two parallel strands, and the two crossings are different tangles: the
functor of Reshetikhin and Turaev sends the double crossing to the double braiding, which is not
the identity. -/
theorem tangleMk_crossing_comp_crossing_ne_id_cyclicThree {k : Type u} [Field k]
    [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial ≫
        tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial ≠
        𝟙 (row (regularRow k) ⊗ row (regularRow k)) ∧
      (tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial :
        row (regularRow k) ⊗ row (regularRow k) ⟶ row (regularRow k) ⊗ row (regularRow k)) ≠
        tangleMk (RibbonDiagramB.crossingInv (regularRow k) (regularRow k)) trivial := by
  have key : tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial ≫
        tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial ≠
        𝟙 (row (regularRow k) ⊗ row (regularRow k)) :=
    fun h => Hopf.FDRep.RibbonCategorySanity.braiding_comp_braiding_cyclicThree_ne hζ
      (@eval_eq_of_isotopic _ _ _ _
        (Hopf.FDRep.ribbonCategory (Hopf.CyclicThree.isRibbonElement_drinfeldElement k hζ)).1.1
        _ (Hopf.FDRep.ribbonCategory (Hopf.CyclicThree.isRibbonElement_drinfeldElement k hζ)).2
        _ _ _ _ (Quotient.exact (congrArg InducedWideCategory.Hom.hom h)))
  exact ⟨key, fun h => key ((congrArg
    (tangleMk (RibbonDiagramB.crossing (regularRow k) (regularRow k)) trivial ≫ ·) h).trans
      (crossing_comp_crossingInv (regularRow k) (regularRow k)).1)⟩

section ZModSeven

/-- Seven is a prime number. -/
local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Three is invertible in the field with seven elements. -/
local instance invertibleThree : Invertible (3 : ZMod 7) := ⟨5, by decide, by decide⟩

/-- Example. Over the field with seven elements, where `2` is a root of `X² + X + 1`: in the
category of ribbon tangles coloured by the finite-dimensional representations of the group
algebra of `ℤ/3`, the double crossing of two strands coloured by the regular representation is
not the tangle of two parallel strands. -/
theorem tangleMk_crossing_comp_crossing_ne_id_zmodSeven :
    tangleMk (RibbonDiagramB.crossing (regularRow (ZMod 7)) (regularRow (ZMod 7))) trivial ≫
        tangleMk (RibbonDiagramB.crossing (regularRow (ZMod 7)) (regularRow (ZMod 7))) trivial ≠
      𝟙 (row (regularRow (ZMod 7)) ⊗ row (regularRow (ZMod 7))) :=
  (tangleMk_crossing_comp_crossing_ne_id_cyclicThree (k := ZMod 7) (ζ := 2) (by decide)).1

end ZModSeven

/-! ### Numbers -/

/-- In the category of ribbon tangles of the example, the double crossing of two strands of
degree `1` is not the tangle of two parallel strands, and the two crossings are different
morphisms: their values under the evaluation of Reshetikhin and Turaev are `2` and `3`. -/
theorem tangleMk_crossing_ne_tangleMk_crossingInv_signTwist :
    tangleMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) trivial ≫
        tangleMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) trivial ≠
        𝟙 (row (pos (ob 1)) ⊗ row (pos (ob 1))) ∧
      (tangleMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) trivial :
          row (pos (ob 1)) ⊗ row (pos (ob 1)) ⟶ row (pos (ob 1)) ⊗ row (pos (ob 1))) ≠
        tangleMk (RibbonDiagramB.crossingInv (pos (ob 1)) (pos (ob 1))) trivial :=
  ⟨fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist
      ((tangleMk_eq_tangleMk_iff
        ((RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))).comp
          (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))))
        (RibbonDiagramB.id (FreeMonoidalCategory.tensor (pos (ob 1)) (pos (ob 1))))
        ⟨trivial, trivial⟩ trivial).1 h))) (by decide),
    fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist
      ((tangleMk_eq_tangleMk_iff (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1)))
        (RibbonDiagramB.crossingInv (pos (ob 1)) (pos (ob 1))) trivial trivial).1 h)))
      (by decide)⟩

/-- The closure of a diagram without coupons has no coupon. -/
theorem isTangle_closure {V : C}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    (hT : T.IsTangle) : (closure T).IsTangle :=
  ⟨trivial, ⟨⟨hT, trivial⟩, trivial⟩, trivial, trivial⟩

/-- Values of the functor on ribbon tangles of the example: the double crossing of two strands
of degree `1` has the value `4`, the full twist of such a strand beside a straight strand has
the value `3` while two straight strands have the value `1`, the closure of the straight strand
of degree `1`, an unknot, has the value `4`, which is `-1`, and the closure of its full twist,
an unknot whose ribbon has one full turn, has the value `2`. -/
theorem scalar_tangleEval_map_signTwist :
    scalar ((tangleEval isRibbon_signTwist).map
        (tangleMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) trivial ≫
          tangleMk (RibbonDiagramB.crossing (pos (ob 1)) (pos (ob 1))) trivial)) = 4 ∧
      scalar ((tangleEval isRibbon_signTwist).map
        (tangleMk (RibbonDiagramB.twist (pos (ob 1))) trivial ⊗ₘ 𝟙 (row (pos (ob 1))))) = 3 ∧
      scalar ((tangleEval isRibbon_signTwist).map (𝟙 (row (pos (ob 1)) ⊗ row (pos (ob 1))))) = 1 ∧
      scalar ((tangleEval isRibbon_signTwist).map
        (tangleMk (closure (RibbonDiagramB.id (pos (ob 1)))) (isTangle_closure trivial) :
          𝟙_ (TangleCat (Pointed b45)) ⟶ 𝟙_ (TangleCat (Pointed b45)))) = 4 ∧
      scalar ((tangleEval isRibbon_signTwist).map
        (tangleMk (closure (RibbonDiagramB.twist (pos (ob 1)))) (isTangle_closure trivial) :
          𝟙_ (TangleCat (Pointed b45)) ⟶ 𝟙_ (TangleCat (Pointed b45)))) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- In the category of ribbon tangles of the example, a full twist of the strand of degree `1`
beside a straight strand is not the tangle of two straight strands, and the unknot whose ribbon
has one full turn is not the unknot whose ribbon has none: the framing of a ribbon matters. -/
theorem tangleMk_twist_tensorHom_id_ne_id_signTwist :
    tangleMk (RibbonDiagramB.twist (pos (ob 1))) trivial ⊗ₘ 𝟙 (row (pos (ob 1))) ≠
        𝟙 (row (pos (ob 1)) ⊗ row (pos (ob 1))) ∧
      (tangleMk (closure (RibbonDiagramB.twist (pos (ob 1)))) (isTangle_closure trivial) :
          𝟙_ (TangleCat (Pointed b45)) ⟶ 𝟙_ (TangleCat (Pointed b45))) ≠
        tangleMk (closure (RibbonDiagramB.id (pos (ob 1)))) (isTangle_closure trivial) :=
  ⟨fun h => absurd (congrArg (fun f => scalar ((tangleEval isRibbon_signTwist).map f)) h)
      (by decide),
    fun h => absurd (congrArg (fun f => scalar ((tangleEval isRibbon_signTwist).map f)) h)
      (by decide)⟩

end RibbonDiagramB.TangleCatSanity
