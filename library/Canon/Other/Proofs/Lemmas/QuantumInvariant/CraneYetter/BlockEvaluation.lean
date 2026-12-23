import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.BundleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.NegativeNetwork
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.PositiveNetwork

/-!
# The value of the block of a 4-simplex

Closed by functionals on its five bundles, the block of a 4-simplex has the value of the network
of the simplex on their maps.

## Main results

* `Canon.CraneYetter.eval_positiveBlock`, `Canon.CraneYetter.eval_negativeBlock`
* `Canon.CraneYetter.endScalar_block_closeRow`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.CraneYetter

open SlicedTangle StateSum
open ChainMail (closeEnds closeRow crossBundles)

universe v u w w' z t

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ}

omit [BraidedCategory C] [RibbonCategory C] in
private theorem functional_eq_bendL {a b c d : κ} (g : F c ⊗ F d ⟶ F b ⊗ F a) :
    functional F g = (F a)ᘁ ◁ (F b)ᘁ ◁ F c ◁ (ρ_ (F d)).hom ≫
      (F a)ᘁ ◁ bendL (Iso.refl (F b)ᘁ) g ≫ ε_ (F a) (F a)ᘁ := by
  simp only [functional, bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  monoidal

omit [RightRigidCategory C] [RibbonCategory C] in
private theorem overUnder_congr {S S' X X' : C} (e : S ≅ S') (f : X ≅ X') (o : Bool) :
    overUnder S X o = (e.hom ⊗ₘ f.hom) ≫ overUnder S' X' o ≫ (f.inv ⊗ₘ e.inv) := by
  cases o
  · simp only [overUnder]
    rw [← cancel_epi (β_ X S).hom, Iso.hom_inv_id, ← Category.assoc,
      ← BraidedCategory.braiding_naturality]
    simp
  · simp only [overUnder]
    rw [BraidedCategory.braiding_naturality_assoc]
    simp

omit [RightRigidCategory C] [RibbonCategory C] in
private theorem overUnder_two (A B Z : C) (o : Bool) : overUnder (A ⊗ (B ⊗ 𝟙_ C)) (Z ⊗ 𝟙_ C) o =
    (A ◁ (ρ_ B).hom ⊗ₘ (ρ_ Z).hom) ≫ overUnder (A ⊗ B) Z o ≫
      ((ρ_ Z).inv ⊗ₘ A ◁ (ρ_ B).inv) :=
  overUnder_congr (whiskerLeftIso A (ρ_ B)) (ρ_ Z) o

omit [RightRigidCategory C] [RibbonCategory C] in
private theorem overUnder_four (A B P Q Z : C) (o : Bool) :
    overUnder (A ⊗ (B ⊗ (P ⊗ (Q ⊗ 𝟙_ C)))) (Z ⊗ 𝟙_ C) o =
    (A ◁ B ◁ P ◁ (ρ_ Q).hom ⊗ₘ (ρ_ Z).hom) ≫ overUnder (A ⊗ (B ⊗ (P ⊗ Q))) Z o ≫
      ((ρ_ Z).inv ⊗ₘ A ◁ B ◁ P ◁ (ρ_ Q).inv) :=
  overUnder_congr (whiskerLeftIso A (whiskerLeftIso B (whiskerLeftIso P (ρ_ Q)))) (ρ_ Z) o

omit [RightRigidCategory C] [RibbonCategory C] in
private theorem overUnder_one_two (A B Z : C) (o : Bool) :
    overUnder (Z ⊗ 𝟙_ C) (A ⊗ (B ⊗ 𝟙_ C)) o =
    ((ρ_ Z).hom ⊗ₘ A ◁ (ρ_ B).hom) ≫ overUnder Z (A ⊗ B) o ≫
      (A ◁ (ρ_ B).inv ⊗ₘ (ρ_ Z).inv) :=
  overUnder_congr (ρ_ Z) (whiskerLeftIso A (ρ_ B)) o

omit [RightRigidCategory C] [RibbonCategory C] in
private theorem overUnder_one_four (A B P Q Z : C) (o : Bool) :
    overUnder (Z ⊗ 𝟙_ C) (A ⊗ (B ⊗ (P ⊗ (Q ⊗ 𝟙_ C)))) o =
    ((ρ_ Z).hom ⊗ₘ A ◁ B ◁ P ◁ (ρ_ Q).hom) ≫ overUnder Z (A ⊗ (B ⊗ (P ⊗ Q))) o ≫
      (A ◁ B ◁ P ◁ (ρ_ Q).inv ⊗ₘ (ρ_ Z).inv) :=
  overUnder_congr (ρ_ Z) (whiskerLeftIso A (whiskerLeftIso B (whiskerLeftIso P (ρ_ Q)))) o

private theorem evalPath_cons' (x : Slice κ Coupon) {t : List (TangleEnd κ)}
    (w : List (Slice κ Coupon)) (h : IsPath x.src (x :: w) t) :
    evalPath F G (x :: w) h = x.eval F G ≫ evalPath F G w h.2 := by
  simp [evalPath]

private theorem evalPath_nil' {s : List (TangleEnd κ)} (h : IsPath s [] s) :
    evalPath F G ([] : List (Slice κ Coupon)) h = 𝟙 _ :=
  rfl

/-- The positive block closed by five functionals is the trace of the network on their maps. -/
theorem eval_positiveBlock_closeEnds (g4 : F a023 ⊗ F a012 ⟶ F a123 ⊗ F a013)
    (g2 : F a034 ⊗ F a013 ⟶ F a134 ⊗ F a014) (g0 : F a134 ⊗ F a123 ⟶ F a234 ⊗ F a124)
    (f3 : F a124 ⊗ F a014 ⟶ F a024 ⊗ F a012) (f1 : F a234 ⊗ F a024 ⟶ F a034 ⊗ F a023) :
    (positiveBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
      closeEnds F (functional F g4) (closeEnds F (functional F f1) (closeEnds F (functional F f3)
        (closeEnds F (functional F g0) (functional F g2)))) =
    catTrace (F a034 ◁ g4 ≫ (α_ _ _ _).inv ≫ (β_ (F a034) (F a123)).hom ▷ F a013 ≫
      (α_ _ _ _).hom ≫ F a123 ◁ g2 ≫ (α_ _ _ _).inv ≫
      (β_ (F a134) (F a123)).inv ▷ F a014 ≫ g0 ▷ F a014 ≫ (α_ _ _ _).hom ≫
      F a234 ◁ f3 ≫ (α_ _ _ _).inv ≫ f1 ▷ F a012 ≫ (α_ _ _ _).hom) := by
  rw [positiveBlock]
  simp only [eval_comp, eval_whiskerLeft, eval_whiskerRight, eval_copy, eval_ofGenerator,
    crossBundles, eval_crossingDiagram]
  repeat erw [eqToHom_refl]
  simp only [Category.comp_id]
  change ((evalPath F G [_, _, _, _, _, _, _, _, _] _ ≫ _) ≫ _) ≫ _ = _
  erw [evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons',
    evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons', evalPath_nil']
  simp only [Slice.eval, padLeft, padRight, padEnds_cons, padEnds_cup, cupMap,
    List.cons_append, List.nil_append, tensorListAppendIso_cons, tensorListAppendIso_nil,
    functional_eq_bendL, closeEnds]
  simp only [Generator.eval, cupMap]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true, Bool.not_false, Bool.not, tensorList_cons, tensorList_nil, Slice.src, Slice.tgt,
    Generator.src, Generator.tgt, List.cons_append, List.nil_append, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, bundle]
  simp only [← pivotalCoevaluation_eq_leftCoevaluation]
  erw [overUnder_two, overUnder_four, overUnder_four]
  erw [tensorListAppendIso_nil]
  simp only [overUnder, tensorHom_def', Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id,
    Category.assoc]
  dsimp [tensorList, tensorListAppendIso, endObject, signedObject]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  refine Eq.trans ?_ (positive_network g4 g2 g0 f3 f1)
  monoidal

/-- The negative block closed by five functionals is the trace of the network on their maps. -/
theorem eval_negativeBlock_closeEnds (g1 : F a034 ⊗ F a023 ⟶ F a234 ⊗ F a024)
    (g3 : F a024 ⊗ F a012 ⟶ F a124 ⊗ F a014) (f0 : F a234 ⊗ F a124 ⟶ F a134 ⊗ F a123)
    (f2 : F a134 ⊗ F a014 ⟶ F a034 ⊗ F a013) (f4 : F a123 ⊗ F a013 ⟶ F a023 ⊗ F a012) :
    (negativeBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
      closeEnds F (functional F f2) (closeEnds F (functional F f0) (closeEnds F (functional F g3)
        (closeEnds F (functional F g1) (functional F f4)))) =
    catTrace ((α_ _ _ _).inv ≫ g1 ▷ F a012 ≫ (α_ _ _ _).hom ≫
      F a234 ◁ g3 ≫ (α_ _ _ _).inv ≫ f0 ▷ F a014 ≫ (β_ (F a134) (F a123)).hom ▷ F a014 ≫
      (α_ _ _ _).hom ≫ F a123 ◁ f2 ≫ (α_ _ _ _).inv ≫
      (β_ (F a034) (F a123)).inv ▷ F a013 ≫ (α_ _ _ _).hom ≫ F a034 ◁ f4) := by
  rw [negativeBlock]
  simp only [eval_comp, eval_whiskerLeft, eval_whiskerRight, eval_copy, eval_ofGenerator,
    crossBundles, eval_crossingDiagram]
  repeat erw [eqToHom_refl]
  simp only [Category.comp_id]
  change ((evalPath F G [_, _, _, _, _, _, _, _, _] _ ≫ _) ≫ _) ≫ _ = _
  erw [evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons',
    evalPath_cons', evalPath_cons', evalPath_cons', evalPath_cons', evalPath_nil']
  simp only [Slice.eval, padLeft, padRight, padEnds_cons, padEnds_cup, cupMap,
    List.cons_append, List.nil_append, tensorListAppendIso_cons, tensorListAppendIso_nil,
    functional_eq_bendL, closeEnds]
  simp only [Generator.eval, cupMap]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true, Bool.not_false, Bool.not, tensorList_cons, tensorList_nil, Slice.src, Slice.tgt,
    Generator.src, Generator.tgt, List.cons_append, List.nil_append, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, bundle]
  simp only [← pivotalCoevaluation_eq_leftCoevaluation]
  erw [overUnder_one_two, overUnder_one_four, overUnder_one_four]
  erw [tensorListAppendIso_nil]
  simp only [overUnder, tensorHom_def, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id,
    Category.assoc]
  dsimp [tensorList, tensorListAppendIso, endObject, signedObject]
  dsimp [whiskerLeftIso, Iso.trans, Iso.symm]
  refine Eq.trans ?_ (negative_network g1 g3 f0 f2 f4)
  monoidal

end Ribbon

section Blocks

variable {k : Type z} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ}

/-- The positive block closed by five functionals has the value of a positive 4-simplex. -/
theorem eval_positiveBlock (g4 : F a023 ⊗ F a012 ⟶ F a123 ⊗ F a013)
    (g2 : F a034 ⊗ F a013 ⟶ F a134 ⊗ F a014) (g0 : F a134 ⊗ F a123 ⟶ F a234 ⊗ F a124)
    (f3 : F a124 ⊗ F a014 ⟶ F a024 ⊗ F a012) (f1 : F a234 ⊗ F a024 ⟶ F a034 ⊗ F a023) :
    endScalar k (X := 𝟙_ C)
      ((positiveBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
        closeEnds F (functional F g4) (closeEnds F (functional F f1) (closeEnds F (functional F f3)
          (closeEnds F (functional F g0) (functional F g2))))) =
      fifteenJPos k g4 g2 g0 f3 f1 :=
  congrArg (endScalar k) (eval_positiveBlock_closeEnds F G g4 g2 g0 f3 f1)

/-- The negative block closed by five functionals has the value of a negative 4-simplex. -/
theorem eval_negativeBlock (g1 : F a034 ⊗ F a023 ⟶ F a234 ⊗ F a024)
    (g3 : F a024 ⊗ F a012 ⟶ F a124 ⊗ F a014) (f0 : F a234 ⊗ F a124 ⟶ F a134 ⊗ F a123)
    (f2 : F a134 ⊗ F a014 ⟶ F a034 ⊗ F a013) (f4 : F a123 ⊗ F a013 ⟶ F a023 ⊗ F a012) :
    endScalar k (X := 𝟙_ C)
      ((negativeBlock a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).eval F G ≫
        closeEnds F (functional F f2) (closeEnds F (functional F f0) (closeEnds F (functional F g3)
          (closeEnds F (functional F g1) (functional F f4))))) =
      fifteenJNeg k g1 g3 f0 f2 f4 :=
  congrArg (endScalar k) (eval_negativeBlock_closeEnds F G g1 g3 f0 f2 f4)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] in
private theorem closeRow_five {β : Type*} (ends : β → List (TangleEnd κ))
    (φ : ∀ p, endsObject F (ends p) ⟶ 𝟙_ C) {L : List β} {a b c d e : β}
    (h : L = [a, b, c, d, e]) :
    closeRow F ends φ L = eqToHom (congrArg (endsObject F) (by subst h; simp)) ≫
      closeEnds F (φ a) (closeEnds F (φ b) (closeEnds F (φ c) (closeEnds F (φ d) (φ e)))) := by
  subst h
  rw [closeRow, ChainMail.closeRow_four F ends φ (L := [b, c, d, e]) rfl]
  exact ChainMail.closeEnds_eqToHom F (by simp) _ _

variable {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → κ) (U : ∀ τ, UpSpace F ec τ) (D : ∀ τ, DownSpace F ec τ)

/-- The block of a 4-simplex closed by the maps of the tetrahedra has the value of its network. -/
theorem endScalar_block_closeRow (ξ : W.Simplex 4) :
    endScalar k (X := 𝟙_ C) ((block W ec ξ).eval F G ≫
      closeRow F (sideEnds W ec) (sideFunctional F W ec U D) (blockSides W ξ)) =
      networkValue k F ec U D ξ := by
  by_cases h : W.sign ξ = 1
  · have e : blockSides W ξ = [(ξ.face 4, true), (ξ.face 1, false), (ξ.face 3, false),
        (ξ.face 0, true), (ξ.face 2, true)] := by
      simp [blockSides, blockOrder, side, h, pow_succ]
    rw [closeRow_five F (sideEnds W ec) _ e, block, dif_pos h, eval_copy, networkValue, if_pos h]
    simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (endScalar k) (ChainMail.comp_eqToHom_eqToHom_comp _ _ _ _)).trans
      (eval_positiveBlock F G _ _ _ _ _)
  · have h' : W.sign ξ = -1 := (Int.units_eq_one_or _).resolve_left h
    have e : blockSides W ξ = [(ξ.face 2, false), (ξ.face 0, false), (ξ.face 3, true),
        (ξ.face 1, true), (ξ.face 4, false)] := by
      simp [blockSides, blockOrder, side, h', pow_succ]
    rw [closeRow_five F (sideEnds W ec) _ e, block, dif_neg h, eval_copy, networkValue, if_neg h]
    simp only [eqToHom_refl, Category.id_comp]
    exact (congrArg (endScalar k) (ChainMail.comp_eqToHom_eqToHom_comp _ _ _ _)).trans
      (eval_negativeBlock F G _ _ _ _ _)

end Blocks

end Canon.CraneYetter
