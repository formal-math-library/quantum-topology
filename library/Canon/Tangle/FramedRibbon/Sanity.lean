/-
Tests of `Canon.Tangle.FramedRibbon`: the component of the twist of the category of framed
tangles at the word `[true]` is the class of the straight ribbon with one full right-handed
turn, it is not the identity and not an involution; the twist is balanced with the braiding and
compatible with the duals, it is not monoidal, the identity is not balanced, and the twist is
the only balanced automorphism of the identity functor with this component at the word
`[true]`; the braiding of two letters is the class of the crossing in which the strand from the
bottom left passes in front, it is not its own inverse, these crossings fix the braiding of all
words, they satisfy the braid relation, and crossings of three strands do not commute; the dual
of a word, on the right and on the left, is the word of the opposite signs in the reverse order,
with the classes of a cup and a cap as coevaluation and evaluation of a letter on either side, a
letter is not its own dual and the dual of the dual of a word is the word; the twist of a letter
is the curl made of the braiding, the coevaluation of the right dual and the evaluation of the
left dual, and the left duals are not the ones that the braiding makes from the right duals; the
tensor product under these structures is the concatenation of words and the juxtaposition of
tangles: tangles slide through the braiding, the balancing law reads on members side by side, a
crossing beside a strand is a crossing of three strands, the dual of a tensor product is the
tensor product of the duals in the opposite order, and the tensor product of two morphisms is
the one class of a member of the first with a member of the second placed to its right; with
these structures the constructed category has the property `TangleB.IsFramedTangleCategory` that
singles out the category of framed tangles.
-/
import Canon.Tangle.FramedRibbon
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.Ribbon.ThreeStrands
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Models.EndFraming.Classes

namespace TangleB.FramedRibbonSanity

open CategoryTheory MonoidalCategory

/-! ### The twist at the word `[true]` -/

/-- The component of the twist at the word `[true]` is the class of the straight ribbon
with one full turn. -/
theorem isClassOf_twist_app_generator :
    FramedHom.IsClassOf (FT.twist.hom.app (FT.of [true])) FramedTangleB.fullTwist :=
  ⟨_, FT.twistHom_singleton true⟩

/-- Every strand in the class of the twist of the word `[true]` has the framing number `1`:
the framing makes one full turn, and the turn is right-handed. -/
theorem framingNumber_of_isClassOf_twist_app {T : FramedTangleB 1 0}
    (h : FramedHom.IsClassOf (FT.twist.hom.app (FT.of [true])) T) : T.framingNumber 0 = 1 :=
  (isClassOf_twist_app_generator.framingNumber_eq h).trans
    ((FramedHom.framingNumber_twist 1).trans Int.cast_one)

/-- The twist of the word `[true]` is not the identity. -/
theorem twist_app_generator_ne_id : FT.twist.hom.app (FT.of [true]) ≠ 𝟙 (FT.of [true]) := by
  rw [show FT.twist.hom.app (FT.of [true]) = FT.fullTwist from FT.twistHom_singleton true]
  exact FramedHom.twist_ne_strands

/-- The twist of the word `[true]` is not an involution: two full turns do not cancel. -/
theorem twist_app_generator_comp_self_ne_id :
    FT.twist.hom.app (FT.of [true]) ≫ FT.twist.hom.app (FT.of [true]) ≠ 𝟙 (FT.of [true]) := by
  rw [show FT.twist.hom.app (FT.of [true]) = FT.fullTwist from FT.twistHom_singleton true]
  exact FramedHom.comp_twist_twist_ne_strands

/-! ### The braiding -/

/-- The braiding of two letters is the class of the crossing in which the strand from the
bottom left passes in front, as a morphism between the two-letter words. -/
theorem braiding_hom_singleton (s t : Bool) :
    (β_ (FT.of [s]) (FT.of [t])).hom =
      (FramedHom.crossing true s t : FT.of [s] ⊗ FT.of [t] ⟶ FT.of [t] ⊗ FT.of [s]) :=
  (FT.classFunctor_map_braiding_hom [s] [t]).symm.trans
    ((congrArg (fun e : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
      FT.classFunctor.map e.hom) (RibbonCat.braiding_pt_pt s t)).trans
      (FramedHom.stacking.real_X_hom s t))

/-- The inverse of the braiding of two letters is the class of the crossing in which the strand
from the bottom left passes behind, as a morphism between the two-letter words. -/
theorem braiding_inv_singleton (s t : Bool) :
    (β_ (FT.of [s]) (FT.of [t])).inv =
      (FramedHom.crossing false t s : FT.of [t] ⊗ FT.of [s] ⟶ FT.of [s] ⊗ FT.of [t]) := by
  have h : FT.classFunctor.mapIso (β_ (RibbonCat.pt s) (RibbonCat.pt t)) =
      β_ (FT.of [s]) (FT.of [t]) :=
    Iso.ext (FT.classFunctor_map_braiding_hom [s] [t])
  rw [← h]
  exact (congrArg (fun e : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
    FT.classFunctor.map e.inv) (RibbonCat.braiding_pt_pt s t)).trans
    (FramedHom.stacking.real_X_inv s t)

/-- The braiding of two letters is the class of the crossing in which the strand from the
bottom left passes in front. -/
theorem isClassOf_braiding_hom (s t : Bool) :
    FramedHom.IsClassOf (β_ (FT.of [s]) (FT.of [t])).hom
      (FramedTangleB.crossing true (!s) (!t)) :=
  ⟨_, braiding_hom_singleton s t⟩

/-- The inverse of the braiding of two letters is the class of the crossing in which the strand
from the bottom left passes behind. -/
theorem isClassOf_braiding_inv (s t : Bool) :
    FramedHom.IsClassOf (β_ (FT.of [s]) (FT.of [t])).inv
      (FramedTangleB.crossing false (!t) (!s)) :=
  ⟨_, braiding_inv_singleton s t⟩

/-- The braiding of a letter with itself is not its own inverse: the category of framed tangles
is not symmetric. -/
theorem braiding_hom_ne_inv (s : Bool) :
    (β_ (FT.of [s]) (FT.of [s])).hom ≠ (β_ (FT.of [s]) (FT.of [s])).inv := by
  rw [braiding_hom_singleton, braiding_inv_singleton]
  exact FramedHom.crossing_true_ne_false s s

/-- The braiding of two words in a braided structure `B` on the monoidal category of framed
tangles, which need not be the one of `TangleB.FT.braidedCategory`. -/
noncomputable def braidingOf (B : BraidedCategory FT) (v w : FT) : v ⊗ w ≅ w ⊗ v :=
  @BraidedCategory.braiding _ _ _ B v w

/-- The crossings fix the braiding of all words: a braiding of the monoidal category of framed
tangles with the same components on the pairs of letters has the same components on all pairs
of words. Indeed the hexagon identities express the braiding of a concatenation through the
braidings of its factors, and the braiding with the empty word is given by the unitors. -/
theorem braiding_eq_of_singleton (B : BraidedCategory FT)
    (h : ∀ s t : Bool, (braidingOf B (FT.of [s]) (FT.of [t])).hom =
      (@BraidedCategory.braiding _ _ _ FT.braidedCategory (FT.of [s]) (FT.of [t])).hom)
    (v w : FT) :
    (braidingOf B v w).hom = (@BraidedCategory.braiding _ _ _ FT.braidedCategory v w).hom := by
  let P : FT → FT → Prop := fun v w => (@BraidedCategory.braiding _ _ _ B v w).hom =
    (@BraidedCategory.braiding _ _ _ FT.braidedCategory v w).hom
  have unitL : ∀ w : FT, P (𝟙_ FT) w := fun w =>
    (@braiding_tensorUnit_left _ _ _ B w).trans
      (@braiding_tensorUnit_left _ _ _ FT.braidedCategory w).symm
  have unitR : ∀ v : FT, P v (𝟙_ FT) := fun v =>
    (@braiding_tensorUnit_right _ _ _ B v).trans
      (@braiding_tensorUnit_right _ _ _ FT.braidedCategory v).symm
  have tensL : ∀ X Y Z : FT, P X Z → P Y Z → P (X ⊗ Y) Z := fun X Y Z hX hY => by
    change (@BraidedCategory.braiding _ _ _ B X Z).hom = _ at hX
    change (@BraidedCategory.braiding _ _ _ B Y Z).hom = _ at hY
    change (@BraidedCategory.braiding _ _ _ B (X ⊗ Y) Z).hom = _
    rw [@BraidedCategory.braiding_tensor_left_hom _ _ _ B,
      @BraidedCategory.braiding_tensor_left_hom _ _ _ FT.braidedCategory, hX, hY]
  have tensR : ∀ X Y Z : FT, P X Y → P X Z → P X (Y ⊗ Z) := fun X Y Z hY hZ => by
    change (@BraidedCategory.braiding _ _ _ B X Y).hom = _ at hY
    change (@BraidedCategory.braiding _ _ _ B X Z).hom = _ at hZ
    change (@BraidedCategory.braiding _ _ _ B X (Y ⊗ Z)).hom = _
    rw [@BraidedCategory.braiding_tensor_right_hom _ _ _ B,
      @BraidedCategory.braiding_tensor_right_hom _ _ _ FT.braidedCategory, hY, hZ]
  have single : ∀ (s : Bool) (w : List Bool), P (FT.of [s]) (FT.of w) := by
    intro s w
    induction w with
    | nil => exact unitR (FT.of [s])
    | cons t w ih => exact tensR (FT.of [s]) (FT.of [t]) (FT.of w) (h s t) ih
  have all : ∀ v w : List Bool, P (FT.of v) (FT.of w) := by
    intro v w
    induction v with
    | nil => exact unitL (FT.of w)
    | cons s v ih => exact tensL (FT.of [s]) (FT.of v) (FT.of w) (single s w) ih
  exact all v w

/-- Crossings of three strands do not commute: the crossing of the first two strands followed
by the crossing of the last two is not the crossing of the last two followed by the crossing of
the first two. -/
theorem braiding_whisker_ne (s : Bool) :
    (β_ (FT.of [s]) (FT.of [s])).hom ▷ FT.of [s] ≫ FT.of [s] ◁ (β_ (FT.of [s]) (FT.of [s])).hom ≠
      FT.of [s] ◁ (β_ (FT.of [s]) (FT.of [s])).hom ≫
        (β_ (FT.of [s]) (FT.of [s])).hom ▷ FT.of [s] := by
  rw [braiding_hom_singleton]
  exact FramedHom.comp_tensor_crossing_ne s

/-- The crossings of three strands satisfy the braid relation: crossing the first two strands,
then the last two, then the first two again is crossing the last two, then the first two, then
the last two again. -/
theorem braiding_yang_baxter (u v w : FT) :
    (α_ u v w).inv ≫ (β_ u v).hom ▷ w ≫ (α_ v u w).hom ≫ v ◁ (β_ u w).hom ≫ (α_ v w u).inv ≫
        (β_ v w).hom ▷ u ≫ (α_ w v u).hom =
      u ◁ (β_ v w).hom ≫ (α_ u w v).inv ≫ (β_ u w).hom ▷ v ≫ (α_ w u v).hom ≫
        w ◁ (β_ u v).hom :=
  BraidedCategory.yang_baxter u v w

/-- The braiding of a word with the empty word is given by the unitors: no strand is
crossed. -/
theorem braiding_hom_unit (v : FT) : (β_ v (𝟙_ FT)).hom = (ρ_ v).hom ≫ (λ_ v).inv :=
  braiding_tensorUnit_right v

/-! ### The twist is a ribbon structure -/

/-- The twist is balanced with the braiding: the twist of a tensor product is the double
braiding followed by the twists of the two factors. -/
theorem twist_app_tensor (v w : FT) :
    FT.twist.hom.app (v ⊗ w) =
      (β_ v w).hom ≫ (β_ w v).hom ≫ (FT.twist.hom.app v ⊗ₘ FT.twist.hom.app w) := by
  have h := congrArg FT.classFunctor.map
    (RibbonCat.isTwist_twist (RibbonCat.ofList v) (RibbonCat.ofList w))
  refine ((FT.classFunctor_map_twistApp (v ⊗ w : FT)).symm.trans h).trans ?_
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    FT.classFunctor_map_braiding_hom v w, FT.classFunctor_map_braiding_hom w v,
    FT.classFunctor_map_tensorHom, FT.classFunctor_map_twistApp v, FT.classFunctor_map_twistApp w]
  rfl

/-- The twist is a twist in the sense of `TensorCat.IsTwist`. -/
theorem isTwist_twist : TensorCat.IsTwist FT.twist :=
  twist_app_tensor

/-- The class functor from the presented ribbon category carries the mate of an endomorphism
of a strand, with respect to the cup and the cap, to the mate of its class. -/
theorem classFunctor_map_rightMate (s : Bool) (f : RibbonCat.pt s ⟶ RibbonCat.pt s) :
    FT.classFunctor.map (@Pivotal.rightMate _ _ _ (RibbonCat.pt s) (RibbonCat.pt (!s))
      (RibbonCat.pt s) (RibbonCat.pt (!s)) (RibbonCat.pairing s) (RibbonCat.pairing s) f) =
      @Pivotal.rightMate FT _ _ (FT.of [s]) (FT.of [!s]) (FT.of [s]) (FT.of [!s])
        (FT.strandPairing s) (FT.strandPairing s) (FT.classFunctor.map f) := by
  unfold Pivotal.rightMate
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_rightUnitor_inv, FT.classFunctor_map_whiskerLeft,
    FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_whiskerRight,
    FT.classFunctor_map_associator_inv, FT.classFunctor_map_whiskerRight,
    FT.classFunctor_map_cup, FT.classFunctor_map_cap]
  rfl

/-- The mate of the twisted ribbon on a strand, with respect to the cup and the cap, is the
twisted ribbon on the strand of the opposite sign. -/
theorem rightMate_strandTwist (s : Bool) :
    @Pivotal.rightMate FT _ _ (FT.of [s]) (FT.of [!s]) (FT.of [s]) (FT.of [!s])
      (FT.strandPairing s) (FT.strandPairing s) (FT.strandTwist s) = FT.strandTwist (!s) := by
  refine (congrArg (@Pivotal.rightMate FT _ _ (FT.of [s]) (FT.of [!s]) (FT.of [s]) (FT.of [!s])
    (FT.strandPairing s) (FT.strandPairing s)) (FT.classFunctor_map_twistPt s).symm).trans ?_
  refine (classFunctor_map_rightMate s (RibbonCat.twistPt s).hom).symm.trans ?_
  exact (congrArg FT.classFunctor.map (RibbonCat.rightMate_twistPt s)).trans
    (FT.classFunctor_map_twistPt (!s))

/-- The dual of an endomorphism `f` of a word: the endomorphism of the dual word that is made
of `f`, the coevaluation and the evaluation (the right mate of `f`). -/
noncomputable def dualHom {v : FT} (f : v ⟶ v) : (vᘁ : FT) ⟶ vᘁ :=
  rightAdjointMate f

/-- The dual of the twist of a sign word is the twist of the dual word. -/
theorem rightAdjointMate_twist_app_of : ∀ v : List Bool,
    dualHom (FT.twistHom v) = FT.twist.hom.app ((FT.of v)ᘁ)
  | [] => rightAdjointMate_id
  | s :: v => by
    let _ := FT.strandPairing s
    have h := Pivotal.rightMate_monodromy_comp_tensorHom (FT.of [s]) (FT.of [!s]) (FT.of v)
      ((FT.of v)ᘁ) (FT.strandTwist s) (FT.twistHom v)
    rw [rightMate_strandTwist s] at h
    have ih : Pivotal.rightMate (FT.of v) ((FT.of v)ᘁ) (FT.of v) ((FT.of v)ᘁ) (FT.twistHom v) =
        FT.twist.hom.app ((FT.of v)ᘁ) := rightAdjointMate_twist_app_of v
    rw [ih] at h
    have h2 := twist_app_tensor ((FT.of v)ᘁ) (FT.of [!s])
    rw [show FT.twist.hom.app (FT.of [!s]) = FT.twistHom [!s] from rfl,
      FT.twistHom_singleton] at h2
    have hcons : FT.twistHom (s :: v) = (show FT.of (s :: v) ⟶ FT.of (s :: v) from
        Pivotal.monodromy (FT.of [s]) (FT.of v) ≫ (FT.strandTwist s ⊗ₘ FT.twistHom v)) :=
      (Category.assoc _ _ _).symm
    refine Eq.trans (congrArg rightAdjointMate hcons) (Eq.trans ?_ (h.trans ?_))
    · rfl
    · exact ((Category.assoc _ _ _).trans h2.symm)

/-- The twist is compatible with the duals: the dual of the twist of a word is the twist of the
dual word. -/
theorem rightAdjointMate_twist_app (v : FT) :
    dualHom (FT.twist.hom.app v) = FT.twist.hom.app vᘁ :=
  rightAdjointMate_twist_app_of v

/-- The twist is a ribbon structure in the sense of `TensorCat.IsRibbon`: it is balanced with
the braiding, and the dual of its component at a word is its component at the dual word. -/
theorem isRibbon_twist : TensorCat.IsRibbon FT.twist :=
  ⟨isTwist_twist, rightAdjointMate_twist_app⟩

/-- The twist is not monoidal: the twist of two strands is not the two twisted strands side by
side, because the double crossing of two strands is not the identity. -/
theorem twist_app_tensor_ne :
    FT.twist.hom.app (FT.of [true] ⊗ FT.of [true]) ≠
      (FT.twist.hom.app (FT.of [true]) ⊗ₘ FT.twist.hom.app (FT.of [true])) := by
  intro e
  rw [twist_app_tensor, ← Category.assoc] at e
  have h : (β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom =
      𝟙 (FT.of [true] ⊗ FT.of [true]) :=
    (cancel_mono (FT.twist.hom.app (FT.of [true]) ⊗ₘ FT.twist.hom.app (FT.of [true]))).1
      (e.trans (Category.id_comp _).symm)
  rw [braiding_hom_singleton] at h
  exact FramedHom.comp_crossing_crossing_ne_strands true h

/-- The identity of the identity functor is not balanced with the braiding, so it is not a
twist of the category of framed tangles: the double crossing of two strands is not trivial. -/
theorem not_isTwist_refl : ¬ TensorCat.IsTwist (Iso.refl (𝟭 FT)) := by
  intro h
  have e : 𝟙 (FT.of [true] ⊗ FT.of [true]) =
      (β_ (FT.of [true]) (FT.of [true])).hom ≫ (β_ (FT.of [true]) (FT.of [true])).hom ≫
        (𝟙 (FT.of [true]) ⊗ₘ 𝟙 (FT.of [true])) := h (FT.of [true]) (FT.of [true])
  rw [id_tensorHom_id, Category.comp_id, braiding_hom_singleton] at e
  exact FramedHom.comp_crossing_crossing_ne_strands true e.symm

/-- Two twists of a braided monoidal category with the same component at the left partner `A` of
an exact pairing `(A, B)` have the same component at the right partner `B`: a twist is natural at
the coevaluation and trivial at the unit object, so the coevaluation absorbs the quotient of the
two components at `B`, which is therefore the identity. -/
theorem app_eq_of_isTwist_of_exactPairing {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] {θ θ' : 𝟭 C ≅ 𝟭 C} (h : TensorCat.IsTwist θ) (h' : TensorCat.IsTwist θ')
    (A B : C) [ExactPairing A B] (hA : θ.hom.app A = θ'.hom.app A) :
    θ.hom.app B = θ'.hom.app B := by
  obtain ⟨a, ha⟩ : ∃ a : A ⟶ A, a = θ.hom.app A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : B ⟶ B, b = θ.hom.app B := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : B ⟶ B, b' = θ'.hom.app B := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : B ⟶ B, c = θ.inv.app B := ⟨_, rfl⟩
  have hbc : b ≫ c = 𝟙 B := by
    rw [hb, hc]
    exact θ.hom_inv_id_app B
  have n : η_ A B ≫ (β_ A B).hom ≫ (β_ B A).hom ≫ (a ⊗ₘ b) = η_ A B := by
    have e := θ.hom.naturality (η_ A B)
    rw [h.app_unit, h A B] at e
    rw [ha, hb]
    simpa using e
  have n' : η_ A B ≫ (β_ A B).hom ≫ (β_ B A).hom ≫ (a ⊗ₘ b') = η_ A B := by
    have e := θ'.hom.naturality (η_ A B)
    rw [h'.app_unit, h' A B, ← hA] at e
    rw [ha, hb']
    simpa using e
  have e : (a ⊗ₘ b') = (a ⊗ₘ b) ≫ (𝟙 A ⊗ₘ (c ≫ b')) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, ← Category.assoc, hbc, Category.id_comp]
  have n'' : η_ A B ≫ (𝟙 A ⊗ₘ (c ≫ b')) = η_ A B :=
    calc η_ A B ≫ (𝟙 A ⊗ₘ (c ≫ b'))
        = (η_ A B ≫ (β_ A B).hom ≫ (β_ B A).hom ≫ (a ⊗ₘ b)) ≫ (𝟙 A ⊗ₘ (c ≫ b')) := by rw [n]
      _ = η_ A B ≫ (β_ A B).hom ≫ (β_ B A).hom ≫ (a ⊗ₘ b') := by
        rw [e]
        simp only [Category.assoc]
      _ = η_ A B := n'
  have k := ExactPairing.rightMate_comp_hom (𝟙 A) (c ≫ b') n''
  rw [ExactPairing.rightMate_id, Category.id_comp] at k
  rw [← hb, ← hb']
  calc b = b ≫ (c ≫ b') := by rw [k, Category.comp_id]
    _ = b' := by rw [← Category.assoc, hbc, Category.id_comp]

/-- The twist is the only balanced automorphism of the identity functor whose component at the
word `[true]` is the class of the straight ribbon with one full turn: the balancing law and
this one component fix the components at all words. -/
theorem eq_twist_of_isTwist {θ : 𝟭 FT ≅ 𝟭 FT} (h : TensorCat.IsTwist θ)
    (h1 : FramedHom.IsClassOf (θ.hom.app (FT.of [true])) FramedTangleB.fullTwist) :
    θ = FT.twist := by
  have h1' : θ.hom.app (FT.of [true]) = FT.twist.hom.app (FT.of [true]) :=
    (h1.eq (FramedHom.isClassOf_mk _ _)).trans (FT.twistHom_singleton true).symm
  have key : ∀ v : List Bool, θ.hom.app (FT.of v) = FT.twist.hom.app (FT.of v) := by
    intro v
    induction v with
    | nil => exact h.app_unit.trans isTwist_twist.app_unit.symm
    | cons s v ih =>
      have hs : θ.hom.app (FT.of [s]) = FT.twist.hom.app (FT.of [s]) := by
        cases s
        · exact @app_eq_of_isTwist_of_exactPairing FT _ _ _ θ FT.twist h isTwist_twist
            (FT.of [true]) (FT.of [false]) (FT.strandPairing true) h1'
        · exact h1'
      refine (h (FT.of [s]) (FT.of v)).trans
        (Eq.trans ?_ (isTwist_twist (FT.of [s]) (FT.of v)).symm)
      rw [hs, ih]
  exact Iso.ext (NatTrans.ext (funext key))

/-! ### The duals -/

/-- The dual of a word is the word of the opposite signs in the reverse order. -/
theorem rightDual_eq : ∀ v : List Bool, (FT.of v)ᘁ = FT.of (v.reverse.map not)
  | [] => rfl
  | s :: v => by
    have h : (FT.of (s :: v))ᘁ = (FT.of v)ᘁ ⊗ FT.of [!s] := rfl
    rw [h, rightDual_eq v]
    show v.reverse.map not ++ [!s] = (s :: v).reverse.map not
    simp

/-- The coevaluation of the tensor product of an exact pairing with the pairing of the unit
object is the coevaluation of the pairing, up to the unitors. -/
theorem coevaluation_tensor_unit {C : Type*} [Category C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] :
    @ExactPairing.coevaluation C _ _ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ExactPairing.tensor =
      η_ X Y ≫ ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) := by
  unfold ExactPairing.coevaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show η_ (𝟙_ C) (𝟙_ C) = (ρ_ _).inv from rfl]
  monoidal

/-- The evaluation of the tensor product of an exact pairing with the pairing of the unit object
is the evaluation of the pairing, up to the unitors. -/
theorem evaluation_tensor_unit {C : Type*} [Category C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] :
    @ExactPairing.evaluation C _ _ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ExactPairing.tensor =
      ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ ε_ X Y := by
  unfold ExactPairing.evaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ _).hom from rfl]
  monoidal

/-- The coevaluation of a letter and its dual is the class of the cup, as a morphism from the
empty word to the two-letter word. -/
theorem coevaluation_singleton (s : Bool) :
    η_ (FT.of [s]) ((FT.of [s])ᘁ) = (FramedHom.cup s : 𝟙_ FT ⟶ FT.of [s] ⊗ FT.of [!s]) := by
  refine (@coevaluation_tensor_unit FT _ _ (FT.of [s]) (FT.of [!s]) (FT.strandPairing s)).trans ?_
  have h : ((ρ_ (FT.of [s])).inv ⊗ₘ (λ_ (FT.of [!s])).inv) = 𝟙 (FT.of [s] ⊗ FT.of [!s]) :=
    id_tensorHom_id (FT.of [s]) (FT.of [!s])
  exact (congrArg (_ ≫ ·) h).trans (Category.comp_id _)

/-- The evaluation of a letter and its dual is the class of the cap, as a morphism from the
two-letter word to the empty word. -/
theorem evaluation_singleton (s : Bool) :
    ε_ (FT.of [s]) ((FT.of [s])ᘁ) = (FramedHom.cap s : FT.of [!s] ⊗ FT.of [s] ⟶ 𝟙_ FT) := by
  refine (@evaluation_tensor_unit FT _ _ (FT.of [s]) (FT.of [!s]) (FT.strandPairing s)).trans ?_
  have h : ((λ_ (FT.of [!s])).hom ⊗ₘ (ρ_ (FT.of [s])).hom) = 𝟙 (FT.of [!s] ⊗ FT.of [s]) :=
    id_tensorHom_id (FT.of [!s]) (FT.of [s])
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

/-- The coevaluation of a letter and its dual is the class of the cup. -/
theorem isClassOf_coevaluation (s : Bool) :
    FramedHom.IsClassOf (η_ (FT.of [s]) (FT.of [s])ᘁ) (FramedTangleB.cup s) :=
  ⟨_, coevaluation_singleton s⟩

/-- The evaluation of a letter and its dual is the class of the cap. -/
theorem isClassOf_evaluation (s : Bool) :
    FramedHom.IsClassOf (ε_ (FT.of [s]) (FT.of [s])ᘁ) (FramedTangleB.cap s) :=
  ⟨_, evaluation_singleton s⟩

/-- The left dual of a word is the word of the opposite signs in the reverse order. -/
theorem leftDual_eq : ∀ v : List Bool, (ᘁ(FT.of v) : FT) = FT.of (v.reverse.map not)
  | [] => rfl
  | s :: v => by
    have h : (ᘁ(FT.of (s :: v)) : FT) = (ᘁ(FT.of v) : FT) ⊗ FT.of [!s] := rfl
    rw [h, leftDual_eq v]
    show v.reverse.map not ++ [!s] = (s :: v).reverse.map not
    simp

/-- The coevaluation of the tensor product of the pairing of the unit object with an exact
pairing is the coevaluation of the pairing, up to the unitors. -/
theorem coevaluation_unit_tensor {C : Type*} [Category C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] :
    @ExactPairing.coevaluation C _ _ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C) ExactPairing.tensor =
      η_ X Y ≫ ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) := by
  unfold ExactPairing.coevaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show η_ (𝟙_ C) (𝟙_ C) = (ρ_ _).inv from rfl]
  monoidal

/-- The evaluation of the tensor product of the pairing of the unit object with an exact pairing
is the evaluation of the pairing, up to the unitors. -/
theorem evaluation_unit_tensor {C : Type*} [Category C] [MonoidalCategory C] (X Y : C)
    [ExactPairing X Y] :
    @ExactPairing.evaluation C _ _ (𝟙_ C ⊗ X) (Y ⊗ 𝟙_ C) ExactPairing.tensor =
      ((ρ_ Y).hom ⊗ₘ (λ_ X).hom) ≫ ε_ X Y := by
  unfold ExactPairing.evaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ _).hom from rfl]
  monoidal

/-- The coevaluation of the left dual of a letter and the letter is the class of the cup of the
opposite sign, as a morphism from the empty word to the two-letter word. -/
theorem coevaluation_leftDual_singleton (s : Bool) :
    η_ (ᘁ(FT.of [s])) (FT.of [s]) = (FramedHom.cup' s : 𝟙_ FT ⟶ FT.of [!s] ⊗ FT.of [s]) := by
  refine (@coevaluation_unit_tensor FT _ _ (FT.of [!s]) (FT.of [s]) (FT.strandPairing' s)).trans ?_
  have h : ((λ_ (FT.of [!s])).inv ⊗ₘ (ρ_ (FT.of [s])).inv) = 𝟙 (FT.of [!s] ⊗ FT.of [s]) :=
    id_tensorHom_id (FT.of [!s]) (FT.of [s])
  exact (congrArg (_ ≫ ·) h).trans (Category.comp_id _)

/-- The evaluation of the left dual of a letter and the letter is the class of the cap of the
opposite sign, as a morphism from the two-letter word to the empty word. -/
theorem evaluation_leftDual_singleton (s : Bool) :
    ε_ (ᘁ(FT.of [s])) (FT.of [s]) = (FramedHom.cap' s : FT.of [s] ⊗ FT.of [!s] ⟶ 𝟙_ FT) := by
  refine (@evaluation_unit_tensor FT _ _ (FT.of [!s]) (FT.of [s]) (FT.strandPairing' s)).trans ?_
  have h : ((ρ_ (FT.of [s])).hom ⊗ₘ (λ_ (FT.of [!s])).hom) = 𝟙 (FT.of [s] ⊗ FT.of [!s]) :=
    id_tensorHom_id (FT.of [s]) (FT.of [!s])
  exact (congrArg (· ≫ _) h).trans (Category.id_comp _)

/-- The coevaluation of the left dual of a letter and the letter is the class of the cup of the
opposite sign. -/
theorem isClassOf_coevaluation_leftDual (s : Bool) :
    FramedHom.IsClassOf (η_ (ᘁ(FT.of [s])) (FT.of [s])) (FramedTangleB.cup (!s)) := by
  cases s
  · exact ⟨_, coevaluation_leftDual_singleton false⟩
  · exact ⟨_, coevaluation_leftDual_singleton true⟩

/-- The evaluation of the left dual of a letter and the letter is the class of the cap of the
opposite sign. -/
theorem isClassOf_evaluation_leftDual (s : Bool) :
    FramedHom.IsClassOf (ε_ (ᘁ(FT.of [s])) (FT.of [s])) (FramedTangleB.cap (!s)) := by
  cases s
  · exact ⟨_, evaluation_leftDual_singleton false⟩
  · exact ⟨_, evaluation_leftDual_singleton true⟩

/-- The dual of the word `[true]` is the one-letter word of the opposite sign. -/
theorem rightDual_generator : (FT.of [true])ᘁ = FT.of [false] :=
  rightDual_eq [true]

/-- A letter is not its own dual. -/
theorem rightDual_singleton_ne (s : Bool) : (FT.of [s])ᘁ ≠ FT.of [s] := by
  intro h
  have h' : ([s].reverse.map not : List Bool) = [s] := (rightDual_eq [s]).symm.trans h
  cases s <;> simp at h'

/-- The dual of the dual of a word is the word. -/
theorem rightDual_rightDual (v : List Bool) : ((FT.of v)ᘁ)ᘁ = FT.of v := by
  have h : (FT.of v)ᘁ = FT.of (v.reverse.map not) := rightDual_eq v
  rw [h, rightDual_eq]
  show (v.reverse.map not).reverse.map not = v
  have hnot : (not ∘ not : Bool → Bool) = id := funext Bool.not_not
  simp [hnot]

/-- The left dual and the right dual of a word are the same word. -/
theorem leftDual_eq_rightDual (v : List Bool) : (ᘁ(FT.of v) : FT) = (FT.of v)ᘁ :=
  (leftDual_eq v).trans (rightDual_eq v).symm

/-! ### The twist, the braiding and the duals -/

/-- The class functor from the presented ribbon category carries the curl of a strand to its
right, the partial trace of the braiding of the strand with itself with respect to the cup and
the cap of the opposite sign, to the same curl of classes. -/
theorem classFunctor_map_rightPartialTrace_braiding (s : Bool) :
    FT.classFunctor.map (@Pivotal.rightPartialTrace _ _ _ (RibbonCat.pt s) (RibbonCat.pt (!s))
      (RibbonCat.pairing s) (RibbonCat.pairing' s) _ _
      (β_ (RibbonCat.pt s) (RibbonCat.pt s)).hom) =
      @Pivotal.rightPartialTrace FT _ _ (FT.of [s]) (FT.of [!s]) (FT.strandPairing s)
        (FT.strandPairing' s) _ _ (β_ (FT.of [s]) (FT.of [s])).hom := by
  unfold Pivotal.rightPartialTrace
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_rightUnitor_inv, FT.classFunctor_map_whiskerLeft,
    FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_associator_inv,
    FT.classFunctor_map_whiskerRight, FT.classFunctor_map_cup, FT.classFunctor_map_cap',
    FT.classFunctor_map_braiding_hom [s] [s]]
  rfl

/-- The twist of a letter is the curl of the strand to its right: the strand crosses itself,
passing in front, and the loop is closed by the coevaluation of the right dual and the evaluation
of the left dual. So the twist, the braiding and the duals on the two sides fit together as in a
ribbon category. -/
theorem twist_app_singleton_eq_curl (s : Bool) :
    FT.twist.hom.app (FT.of [s]) =
      (ρ_ (FT.of [s])).inv ≫ FT.of [s] ◁ η_ (FT.of [s]) ((FT.of [s])ᘁ) ≫
        (α_ (FT.of [s]) (FT.of [s]) ((FT.of [s])ᘁ)).inv ≫
        (β_ (FT.of [s]) (FT.of [s])).hom ▷ ((FT.of [s])ᘁ) ≫
        (α_ (FT.of [s]) (FT.of [s]) ((FT.of [s])ᘁ)).hom ≫
        FT.of [s] ◁ ε_ (ᘁ(FT.of [s])) (FT.of [s]) ≫ (ρ_ (FT.of [s])).hom := by
  rw [coevaluation_singleton, evaluation_leftDual_singleton]
  refine (FT.twistHom_singleton s).trans ((FT.classFunctor_map_twistPt s).symm.trans ?_)
  exact (congrArg FT.classFunctor.map (RibbonCat.curlR_true s)).trans
    (classFunctor_map_rightPartialTrace_braiding s)

/-- In a braided monoidal category, the curl of an object `X` that is closed by the coevaluation
of a pairing and by the evaluation of the same pairing after the braiding is the identity: the
strand slides off the cup, and the zigzag that remains is straight. -/
theorem curl_braiding_comp_evaluation {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (X Y : C) [ExactPairing X Y] :
    (ρ_ X).inv ≫ X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫
      X ◁ ((β_ X Y).hom ≫ ε_ X Y) ≫ (ρ_ X).hom = 𝟙 X := by
  have hex : (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom =
      (β_ X (X ⊗ Y)).hom ≫ (α_ X Y X).hom := by
    rw [BraidedCategory.braiding_tensor_right_hom]
    simp
  have nat : X ◁ η_ X Y ≫ (β_ X (X ⊗ Y)).hom = (β_ X (𝟙_ C)).hom ≫ η_ X Y ▷ X :=
    BraidedCategory.braiding_naturality_right X (η_ X Y)
  calc (ρ_ X).inv ≫ X ◁ η_ X Y ≫ (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫
        X ◁ ((β_ X Y).hom ≫ ε_ X Y) ≫ (ρ_ X).hom
      = (ρ_ X).inv ≫ X ◁ η_ X Y ≫ ((α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom ≫
          X ◁ (β_ X Y).hom) ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (ρ_ X).inv ≫ (X ◁ η_ X Y ≫ (β_ X (X ⊗ Y)).hom) ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫
          (ρ_ X).hom := by
        rw [hex]
        simp only [Category.assoc]
    _ = (ρ_ X).inv ≫ (β_ X (𝟙_ C)).hom ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫
          (ρ_ X).hom := by
        rw [nat]
        simp only [Category.assoc]
    _ = 𝟙 X := by
        rw [ExactPairing.evaluation_coevaluation, braiding_tensorUnit_right]
        simp

/-- The left duals are not the ones that the braiding makes from the right duals: the evaluation
of the left dual of a letter is not the braiding followed by the evaluation of the right dual,
which is a cap with a kink. Otherwise the twist of the letter, a curl, would be the identity. -/
theorem evaluation_leftDual_ne_braiding_comp :
    ε_ (ᘁ(FT.of [true])) (FT.of [true]) ≠
      (β_ (FT.of [true]) ((FT.of [true])ᘁ)).hom ≫ ε_ (FT.of [true]) ((FT.of [true])ᘁ) := by
  intro e
  have h := twist_app_singleton_eq_curl true
  rw [e, curl_braiding_comp_evaluation (FT.of [true]) ((FT.of [true])ᘁ)] at h
  exact twist_app_generator_ne_id h

/-! ### The tensor product under the braiding, the duals and the twist -/

/-- Every framed tangle in the class of the braiding of two words goes from the first word
followed by the second to the second followed by the first: the tensor product of two words is
their concatenation. -/
theorem hasEnds_of_isClassOf_braiding_hom {v w : List Bool} {a c : ℕ} {T : FramedTangleB a c}
    (h : FramedHom.IsClassOf (β_ (FT.of v) (FT.of w)).hom T) : T.HasEnds (v ++ w) (w ++ v) :=
  h.1

/-- Every framed tangle in the class of the coevaluation of a letter goes from the empty word
to the letter followed by the opposite letter: the unit object is the empty word. -/
theorem hasEnds_of_isClassOf_coevaluation {s : Bool} {a c : ℕ} {T : FramedTangleB a c}
    (h : FramedHom.IsClassOf (η_ (FT.of [s]) (FT.of [s])ᘁ) T) : T.HasEnds [] [s, !s] :=
  h.1

/-- Tangles slide through the braiding, and the tensor product of two morphisms is the one
class of a member of the first with a member of the second to its right: a class `k` is a
member of `g` with a member of `f` to its right exactly when the braiding of the sources
followed by `k` is `f ⊗ₘ g` followed by the braiding of the targets. -/
theorem isTensor_iff_braiding_comp {v v' w w' : FT} (f : v ⟶ v') (g : w ⟶ w')
    (k : w ⊗ v ⟶ w' ⊗ v') :
    FramedHom.IsTensor g f k ↔ (β_ v w).hom ≫ k = (f ⊗ₘ g) ≫ (β_ v' w').hom := by
  rw [BraidedCategory.braiding_naturality f g]
  constructor
  · intro h
    rw [(FramedHom.isTensor_iff g f k).1 h]
    rfl
  · intro h
    have e : k = g ⊗ₘ f := (cancel_epi (β_ v w).hom).1 h
    exact (FramedHom.isTensor_iff g f k).2 e

/-- The balancing law in terms of framed tangles: a class `h` is a member of the twist of `v`
with a member of the twist of `w` to its right exactly when the twist of `v ⊗ w` is the double
braiding followed by `h`. -/
theorem isTensor_twist_app_iff (v w : FT) (h : v ⊗ w ⟶ v ⊗ w) :
    FramedHom.IsTensor (FT.twist.hom.app v) (FT.twist.hom.app w) h ↔
      FT.twist.hom.app (v ⊗ w) = (β_ v w).hom ≫ (β_ w v).hom ≫ h := by
  constructor
  · intro H
    rw [(FramedHom.isTensor_iff _ _ h).1 H]
    exact twist_app_tensor v w
  · intro H
    have e : h = (FT.twist.hom.app v ⊗ₘ FT.twist.hom.app w) :=
      (cancel_epi (β_ w v).hom).1
        ((cancel_epi (β_ v w).hom).1 (H.symm.trans (twist_app_tensor v w)))
    exact (FramedHom.isTensor_iff _ _ h).2 e

/-- The crossing of the first two of three strands: the braiding of two letters with a third
letter to its right is the class of the crossing with a vertical strand placed to its right. -/
theorem isClassOf_braiding_hom_whiskerRight (s t r : Bool) :
    FramedHom.IsClassOf ((β_ (FT.of [s]) (FT.of [t])).hom ▷ FT.of [r])
      ((FramedTangleB.crossing true (!s) (!t)).tensor (FramedTangleB.strands [r]) rfl) := by
  have hU := FramedTangleB.isTensor_tensor (FramedTangleB.crossing true (!s) (!t))
    (FramedTangleB.strands [r]) rfl
  have hS : (FramedTangleB.crossing true (!s) (!t)).HasEnds [s, t] [t, s] :=
    ⟨(TangleB.crossing_botWord true (!s) (!t)).trans (by simp),
      (TangleB.crossing_topWord true (!s) (!t)).trans (by simp)⟩
  have hT := FramedTangleB.strands_hasEnds [r]
  refine ⟨hU.hasEnds hS hT, ?_⟩
  rw [braiding_hom_singleton]
  exact FramedHom.tensor_mk hS hT hU (hU.hasEnds hS hT)

/-- The crossing of the last two of three strands: the braiding of two letters with a third
letter to its left is the class of the crossing with a vertical strand placed to its left. -/
theorem isClassOf_whiskerLeft_braiding_hom (r s t : Bool) :
    FramedHom.IsClassOf (FT.of [r] ◁ (β_ (FT.of [s]) (FT.of [t])).hom)
      ((FramedTangleB.strands [r]).tensor (FramedTangleB.crossing true (!s) (!t)) rfl) := by
  have hU := FramedTangleB.isTensor_tensor (FramedTangleB.strands [r])
    (FramedTangleB.crossing true (!s) (!t)) rfl
  have hS : (FramedTangleB.crossing true (!s) (!t)).HasEnds [s, t] [t, s] :=
    ⟨(TangleB.crossing_botWord true (!s) (!t)).trans (by simp),
      (TangleB.crossing_topWord true (!s) (!t)).trans (by simp)⟩
  have hT := FramedTangleB.strands_hasEnds [r]
  refine ⟨hU.hasEnds hT hS, ?_⟩
  rw [braiding_hom_singleton]
  exact FramedHom.tensor_mk hT hS hU (hU.hasEnds hT hS)

/-- The dual of a tensor product of two words is the tensor product of their duals in the
opposite order. -/
theorem rightDual_tensor (v w : List Bool) :
    (FT.of v ⊗ FT.of w)ᘁ = (FT.of w)ᘁ ⊗ (FT.of v)ᘁ := by
  rw [rightDual_eq v, rightDual_eq w]
  refine (rightDual_eq (v ++ w)).trans ?_
  show (v ++ w).reverse.map not = w.reverse.map not ++ v.reverse.map not
  simp

/-- The tensor product of two morphisms is the one class that is made of a member of the first
with a member of the second placed to its right: the class chosen in the definition of the
tensor product is the only one that could be chosen. -/
theorem isTensor_iff_eq_tensorHom {u v w z : FT} (f : u ⟶ v) (g : w ⟶ z) (h : u ⊗ w ⟶ v ⊗ z) :
    FramedHom.IsTensor f g h ↔ h = f ⊗ₘ g :=
  FramedHom.isTensor_iff f g h

/-- The tensor product of the classes of two framed tangles is the class of the second tangle
placed to the right of the first. -/
theorem isClassOf_tensorHom {u v w z : FT} {f : u ⟶ v} {g : w ⟶ z} {a₁ c₁ a₂ c₂ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hf : FramedHom.IsClassOf f S) (hg : FramedHom.IsClassOf g T) (hU : S.IsTensor T U) :
    FramedHom.IsClassOf (f ⊗ₘ g) U := by
  obtain ⟨hS, rfl⟩ := hf
  obtain ⟨hT, rfl⟩ := hg
  have hends := hU.hasEnds hS hT
  exact ⟨hends, FramedHom.tensor_mk hS hT hU hends⟩

/-- The tensor product has a left and a right: a crossing of two strands with a vertical strand
to its right is not the vertical strand with the crossing to its right. -/
theorem tensorHom_braiding_id_ne (s : Bool) :
    (β_ (FT.of [s]) (FT.of [s])).hom ⊗ₘ 𝟙 (FT.of [s]) ≠
      𝟙 (FT.of [s]) ⊗ₘ (β_ (FT.of [s]) (FT.of [s])).hom := by
  rw [tensorHom_id, id_tensorHom]
  intro e
  apply braiding_whisker_ne s
  rw [e]

/-! ### The constructed category is the category of framed tangles -/

/-- The constructed category with its braiding, its duals and its twist has the property
`TangleB.IsFramedTangleCategory`: its morphisms are the classes of framed tangles with the
composition and the tensor product of classes, its braiding, coevaluations and evaluations of
letters are the classes of a crossing, of cups and of caps, and its twist is balanced with the
component of the full turn at the word `[true]`. -/
theorem isFramedTangleCategory_twist :
    @IsFramedTangleCategory (inferInstance : Category FT) (inferInstance : MonoidalCategory FT)
      (inferInstance : BraidedCategory FT) (inferInstance : RightRigidCategory FT) FT.twist :=
  ⟨fun f => f, FramedHom.isClassMap_id, fun s t => ⟨_, braiding_hom_singleton s t⟩,
    ⟨isTwist_twist, ⟨_, FT.twistHom_singleton true⟩⟩,
    fun s => ⟨rfl, ⟨_, coevaluation_singleton s⟩, ⟨_, evaluation_singleton s⟩⟩⟩

end TangleB.FramedRibbonSanity

namespace TangleB.FramedRibbonSanity

open CategoryTheory MonoidalCategory

/-! ### The vector of the framing at the end points

The members of the morphisms of `TangleB.FT` carry the framing vector `(0, -1, 0)` at their end
points; other authors prescribe the vector `(1, 0, 0)` there. A framing with the end vector
`(1, 0, 0)` (`TangleB.IsFraming`) becomes a framed tangle of this library by a quarter turn about
the vertical axis near the bottom and the top face (`FramedTangleB.IsQuarterTurnOf`), and all its
quarter turns are members of one morphism. The tests below read the braiding, the duals and
the twist through this quarter turn. -/

/-- The braiding of two letters, read with the end vector `(1, 0, 0)`: the constant field
`(1, 0, 0)` is a framing of the crossing in which the strand from the bottom left passes in
front, the framed crossing is a quarter turn of it, and every quarter turn of it is a member
of the braiding. -/
theorem braiding_hom_isQuarterTurnOf (s t : Bool) :
    (TangleB.crossing true (!s) (!t)).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0))
        (fun _ _ => (1, 0, 0)) ∧
      (FramedTangleB.crossing true (!s) (!t)).IsQuarterTurnOf (TangleB.crossing true (!s) (!t))
        (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) ∧
      ∀ G : FramedTangleB 2 0, G.IsQuarterTurnOf (TangleB.crossing true (!s) (!t))
        (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) →
        FramedHom.IsClassOf (β_ (FT.of [s]) (FT.of [t])).hom G :=
  ⟨isFraming_crossing true (!s) (!t), FramedTangleB.isQuarterTurnOf_crossing true (!s) (!t),
    fun _ hG => (isClassOf_braiding_hom s t).of_isQuarterTurnOf
      (isFraming_crossing true (!s) (!t)) (FramedTangleB.isQuarterTurnOf_crossing true (!s) (!t))
      hG⟩

/-- The inverse of the braiding of two letters, read with the end vector `(1, 0, 0)`: every
quarter turn of the crossing in which the strand from the bottom left passes behind, with the
constant framing `(1, 0, 0)`, is a member of it. -/
theorem braiding_inv_isQuarterTurnOf (s t : Bool) :
    (TangleB.crossing false (!t) (!s)).IsFraming (1, 0, 0) (fun _ _ => (1, 0, 0))
        (fun _ _ => (1, 0, 0)) ∧
      (FramedTangleB.crossing false (!t) (!s)).IsQuarterTurnOf
        (TangleB.crossing false (!t) (!s)) (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) ∧
      ∀ G : FramedTangleB 2 0, G.IsQuarterTurnOf (TangleB.crossing false (!t) (!s))
        (fun _ _ => (1, 0, 0)) (fun _ _ => (1, 0, 0)) →
        FramedHom.IsClassOf (β_ (FT.of [s]) (FT.of [t])).inv G :=
  ⟨isFraming_crossing false (!t) (!s), FramedTangleB.isQuarterTurnOf_crossing false (!t) (!s),
    fun _ hG => (isClassOf_braiding_inv s t).of_isQuarterTurnOf
      (isFraming_crossing false (!t) (!s))
      (FramedTangleB.isQuarterTurnOf_crossing false (!t) (!s)) hG⟩

/-- The braiding of two words, read with the end vector `(1, 0, 0)`: it is the class of the
quarter turns of a framing with the end vector `(1, 0, 0)` of a tangle from the first word
followed by the second to the second followed by the first. -/
theorem exists_isQuarterTurnOf_braiding_hom (v w : List Bool) :
    ∃ (a c : ℕ) (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ),
      T.IsFraming (1, 0, 0) ν μ ∧ T.botWord = v ++ w ∧ T.topWord = w ++ v ∧
        (∃ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ) ∧
        ∀ G : FramedTangleB a c, G.IsQuarterTurnOf T ν μ →
          FramedHom.IsClassOf (β_ (FT.of v) (FT.of w)).hom G := by
  obtain ⟨a, c, T, ν, μ, G, hfr, -, hq, hG⟩ :=
    FramedHom.exists_isClassOf_isQuarterTurnOf (β_ (FT.of v) (FT.of w)).hom
  have he := hG.1
  have hT := hq.1
  subst hT
  exact ⟨a, c, G.toTangleB, ν, μ, hfr, he.1, he.2, ⟨G, hq⟩,
    fun _ hG' => hG.of_isQuarterTurnOf hfr hq hG'⟩

/-- The coevaluation of a letter and its dual, read with the end vector `(1, 0, 0)`: the framed
cup is a quarter turn of a framing of the cup with the end vector `(1, 0, 0)`, and every
quarter turn of that framing is a member of the coevaluation. -/
theorem exists_isQuarterTurnOf_coevaluation (s : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cup s).IsFraming (1, 0, 0) ν μ ∧
        (FramedTangleB.cup s).IsQuarterTurnOf (TangleB.cup s) ν μ ∧
        ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cup s) ν μ →
          FramedHom.IsClassOf (η_ (FT.of [s]) (FT.of [s])ᘁ) G := by
  obtain ⟨ν, μ, hfr, hq⟩ := FramedTangleB.exists_isQuarterTurnOf_cup s
  exact ⟨ν, μ, hfr, hq, fun _ hG => (isClassOf_coevaluation s).of_isQuarterTurnOf hfr hq hG⟩

/-- The evaluation of a letter and its dual, read with the end vector `(1, 0, 0)`: the framed
cap is a quarter turn of a framing of the cap with the end vector `(1, 0, 0)`, and every
quarter turn of that framing is a member of the evaluation. -/
theorem exists_isQuarterTurnOf_evaluation (s : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cap s).IsFraming (1, 0, 0) ν μ ∧
        (FramedTangleB.cap s).IsQuarterTurnOf (TangleB.cap s) ν μ ∧
        ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cap s) ν μ →
          FramedHom.IsClassOf (ε_ (FT.of [s]) (FT.of [s])ᘁ) G := by
  obtain ⟨ν, μ, hfr, hq⟩ := FramedTangleB.exists_isQuarterTurnOf_cap s
  exact ⟨ν, μ, hfr, hq, fun _ hG => (isClassOf_evaluation s).of_isQuarterTurnOf hfr hq hG⟩

/-- The coevaluation of the left dual of a letter, read with the end vector `(1, 0, 0)`: every
quarter turn of a framing of the cup of the opposite sign with the end vector `(1, 0, 0)`, of
which the framed cup is a quarter turn, is a member of it. -/
theorem exists_isQuarterTurnOf_coevaluation_leftDual (s : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cup (!s)).IsFraming (1, 0, 0) ν μ ∧
        (FramedTangleB.cup (!s)).IsQuarterTurnOf (TangleB.cup (!s)) ν μ ∧
        ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cup (!s)) ν μ →
          FramedHom.IsClassOf (η_ (ᘁ(FT.of [s])) (FT.of [s])) G := by
  obtain ⟨ν, μ, hfr, hq⟩ := FramedTangleB.exists_isQuarterTurnOf_cup (!s)
  exact ⟨ν, μ, hfr, hq,
    fun _ hG => (isClassOf_coevaluation_leftDual s).of_isQuarterTurnOf hfr hq hG⟩

/-- The evaluation of the left dual of a letter, read with the end vector `(1, 0, 0)`: every
quarter turn of a framing of the cap of the opposite sign with the end vector `(1, 0, 0)`, of
which the framed cap is a quarter turn, is a member of it. -/
theorem exists_isQuarterTurnOf_evaluation_leftDual (s : Bool) :
    ∃ (ν : Fin 1 → ℝ → ℝ × ℝ × ℝ) (μ : Fin 0 → ℝ → ℝ × ℝ × ℝ),
      (TangleB.cap (!s)).IsFraming (1, 0, 0) ν μ ∧
        (FramedTangleB.cap (!s)).IsQuarterTurnOf (TangleB.cap (!s)) ν μ ∧
        ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.cap (!s)) ν μ →
          FramedHom.IsClassOf (ε_ (ᘁ(FT.of [s])) (FT.of [s])) G := by
  obtain ⟨ν, μ, hfr, hq⟩ := FramedTangleB.exists_isQuarterTurnOf_cap (!s)
  exact ⟨ν, μ, hfr, hq,
    fun _ hG => (isClassOf_evaluation_leftDual s).of_isQuarterTurnOf hfr hq hG⟩

/-- The twist of the word `[true]`, read with the end vector `(1, 0, 0)`: the horizontal field
that starts as `(1, 0, 0)` and makes one full turn, clockwise as seen from above, is a framing
of the straight strand, the straight ribbon with one full turn is a quarter turn of it, and
every quarter turn of it is a member of the twist. -/
theorem twist_app_generator_isQuarterTurnOf :
    (TangleB.strands [true]).IsFraming (1, 0, 0) (fun _ => Curve.flatTurningFrame 1)
        (fun _ _ => (1, 0, 0)) ∧
      FramedTangleB.fullTwist.IsQuarterTurnOf (TangleB.strands [true])
        (fun _ => Curve.flatTurningFrame 1) (fun _ _ => (1, 0, 0)) ∧
      ∀ G : FramedTangleB 1 0, G.IsQuarterTurnOf (TangleB.strands [true])
        (fun _ => Curve.flatTurningFrame 1) (fun _ _ => (1, 0, 0)) →
        FramedHom.IsClassOf (FT.twist.hom.app (FT.of [true])) G :=
  ⟨isFraming_flatTurningFrame 1, FramedTangleB.isQuarterTurnOf_twist 1,
    fun _ hG => isClassOf_twist_app_generator.of_isQuarterTurnOf (isFraming_flatTurningFrame 1)
      (FramedTangleB.isQuarterTurnOf_twist 1) hG⟩

/-- The tensor product, read with the end vector `(1, 0, 0)`: if a framing with the end vector
`(1, 0, 0)` is a second such framing placed to the right of a first one, then its quarter turns
are members of the tensor product of the morphism of the quarter turns of the first with the
morphism of the quarter turns of the second. -/
theorem isClassOf_tensorHom_of_isQuarterTurnOf {u v w z : FT} {f : u ⟶ v} {g : w ⟶ z}
    {a₁ c₁ a₂ c₂ a c : ℕ} {S : TangleB a₁ c₁} {T : TangleB a₂ c₂} {U : TangleB a c}
    {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ} {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ}
    {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ} {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htU : U.HasTransversalEnds) (hP : S.IsTensor T U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S.width, 0, 0), q.2)) ''
        T.frameSet νT μT)
    {GS : FramedTangleB a₁ c₁} {GT : FramedTangleB a₂ c₂} {GU : FramedTangleB a c}
    (hGS : GS.IsQuarterTurnOf S νS μS) (hGT : GT.IsQuarterTurnOf T νT μT)
    (hGU : GU.IsQuarterTurnOf U νU μU) (hf : FramedHom.IsClassOf f GS)
    (hg : FramedHom.IsClassOf g GT) : FramedHom.IsClassOf (f ⊗ₘ g) GU :=
  FramedHom.isClassOf_tensor_of_isQuarterTurnOf hS hT hU htU hP hfr hGS hGT hGU hf hg

end TangleB.FramedRibbonSanity
