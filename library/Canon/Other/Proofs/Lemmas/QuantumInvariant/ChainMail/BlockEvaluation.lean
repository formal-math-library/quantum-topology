import Canon.Other.Proofs.Lemmas.Category.Modular.Encircling
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Block
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationPadding

/-!
# The value of the block of a tetrahedron

The states and dual states of a triangle are functionals on its two bundles. The block of a
tetrahedron closed by four of them is the functional of the tetrahedron, and the Kirby loop around
a bundle, capped with the mirrored one, is the dimension times the sum over dual bases of the two
functionals.

## Main definitions

* `Canon.ChainMail.closeEnds`, `Canon.ChainMail.functional`, `Canon.ChainMail.dualFunctional`

## Main statements

* `Canon.ChainMail.eval_positiveBlock`, `Canon.ChainMail.eval_negativeBlock`
* `Canon.ChainMail.kirbyLoop_bundleCaps`
-/

open CategoryTheory MonoidalCategory

namespace Canon.ChainMail

open SlicedTangle StateSum

universe v u w w' z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- Functionals on two lines of ends, side by side. -/
abbrev closeEnds {s t : List (TangleEnd κ)} (φ : endsObject F s ⟶ 𝟙_ C)
    (ψ : endsObject F t ⟶ 𝟙_ C) : endsObject F (s ++ t) ⟶ 𝟙_ C :=
  (tensorListAppendIso _ s t).hom ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ C)).hom

omit [BraidedCategory C] [RibbonCategory C] in
/-- Strands on the left of a morphism go into the first functional. -/
theorem padLeft_closeEnds {l s t : List (TangleEnd κ)} (f : endsObject F s ⟶ endsObject F t)
    (φ : endsObject F l ⟶ 𝟙_ C) (ψ : endsObject F t ⟶ 𝟙_ C) :
    padLeft F l f ≫ closeEnds F φ ψ = closeEnds F φ (f ≫ ψ) := by
  simp [closeEnds, tensorHom_def, whisker_exchange_assoc]

/-- A strand that passes a bundle passes a functional on it. -/
theorem pass_closeEnds (x : TangleEnd κ) (o : Bool) (s r : List (TangleEnd κ))
    (φ : endsObject F s ⟶ 𝟙_ C) (ψ : endsObject F (x :: r) ⟶ 𝟙_ C) :
    padRight F ((passDiagram x o s).eval F G) r ≫
        eqToHom (congrArg (endsObject F) (List.append_assoc s [x] r)) ≫ closeEnds F φ ψ =
      endObject F x ◁ ((tensorListAppendIso _ s r).hom ≫ φ ▷ endsObject F r ≫
        (λ_ (endsObject F r)).hom) ≫ ψ := by
  have h := endsSnocIso_append F s x r
  rw [eval_passDiagram]
  have k : ∀ {X S R A A' T V W : C} (β : X ⊗ S ⟶ S ⊗ X) (i : A ≅ S ⊗ X) (P : T ⟶ S ⊗ R)
      (Q : A' ≅ A ⊗ R) (e : A' ⟶ V) (J : V ≅ S ⊗ (X ⊗ R)) (φ : S ⟶ 𝟙_ C) (ψ : X ⊗ R ⟶ W),
      β ≫ φ ▷ X = X ◁ φ ≫ (ρ_ X).hom ≫ (λ_ X).inv →
      i.inv ▷ R ≫ Q.inv ≫ e = (α_ S X R).hom ≫ J.inv →
        (X ◁ P ≫ (α_ X S R).inv) ≫ (β ≫ i.inv) ▷ R ≫ Q.inv ≫ e ≫ J.hom ≫ φ ▷ (X ⊗ R) ≫
            𝟙_ C ◁ ψ ≫ (λ_ W).hom =
          X ◁ (P ≫ φ ▷ R ≫ (λ_ R).hom) ≫ ψ := by
    intro X S R A A' T V W β i P Q e J φ ψ hβ he
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% he, Iso.inv_hom_id_assoc, ← associator_naturality_left_assoc,
      ← comp_whiskerRight_assoc, hβ, leftUnitor_naturality]
    monoidal
  have hβ : overUnder (endObject F x) (endsObject F s) o ≫ φ ▷ endObject F x =
      endObject F x ◁ φ ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← overUnder_naturality_right]
    cases o <;> simp [overUnder, braiding_tensorUnit_right, braiding_inv_tensorUnit_left]
  have := k _ (endsSnocIso F s x) (tensorListAppendIso _ s r).hom
    (tensorListAppendIso _ (s ++ [x]) r) _ (tensorListAppendIso _ s (x :: r)) φ ψ hβ h
  rw [closeEnds, tensorHom_def]
  simp only [Category.assoc]
  exact this

private theorem evalPath_cons (x : Slice κ Coupon) {t : List (TangleEnd κ)}
    (w : List (Slice κ Coupon))
    (h : IsPath x.src (x :: w) t) :
    evalPath F G (x :: w) h = x.eval F G ≫ evalPath F G w h.2 := by
  simp [evalPath]

private theorem evalPath_nil {s : List (TangleEnd κ)} (h : IsPath s [] s) :
    evalPath F G ([] : List (Slice κ Coupon)) h = 𝟙 _ := rfl


/-- Two diagrams side by side, closed by functionals, give the product of their values. -/
theorem eval_tensor_closeEnds {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon [] s)
    (d' : SlicedTangle κ Coupon [] t) (φ : endsObject F s ⟶ 𝟙_ C) (ψ : endsObject F t ⟶ 𝟙_ C) :
    (d.tensor d').eval F G ≫ closeEnds F φ ψ = (d.eval F G ≫ φ) ≫ d'.eval F G ≫ ψ := by
  refine (congrArg (· ≫ _) (eval_comp F G _ _)).trans ?_
  rw [Category.assoc, eval_whiskerLeft, eval_whiskerRight, padLeft_closeEnds]
  simp only [padRight, closeEnds, tensorHom_def, Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  simp only [tensorListAppendIso_nil, Iso.symm_hom]
  monoidal

omit [BraidedCategory C] [RibbonCategory C] in
/-- Strands on the right of a functional go into the second functional. -/
theorem padRight_closeEnds {s r : List (TangleEnd κ)} (φ : endsObject F s ⟶ endsObject F [])
    (ψ : endsObject F r ⟶ 𝟙_ C) : padRight F φ r ≫ ψ = closeEnds F φ ψ := by
  have key : ∀ {U R : C} (f : U ⟶ 𝟙_ C) (g : R ⟶ 𝟙_ C),
      f ▷ R ≫ (λ_ R).hom ≫ g = (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
    intros
    simp [tensorHom_def]
  simp only [padRight, closeEnds, Category.assoc, tensorListAppendIso_nil, Iso.symm_inv]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (key φ ψ))

variable {a b c d e f : κ}

/-- The object of a bundle, rebracketed. -/
def bundleIso (a b c : κ) : endsObject F (bundle a b c) ≅ (F a ⊗ F c) ⊗ (F b)ᘁ :=
  whiskerLeftIso (F a) (whiskerLeftIso (F c) (ρ_ (F b)ᘁ)) ≪≫ (α_ _ _ _).symm

/-- A dual state of a triangle as a functional on its bundle. -/
noncomputable def functional (y : F a ⊗ F c ⟶ F b) : endsObject F (bundle a b c) ⟶ 𝟙_ C :=
  (bundleIso F a b c).hom ≫ bendR (Iso.refl (F b)ᘁ) (y ≫ (λ_ (F b)).inv)

/-- A state of a triangle as a vector of its bundle. -/
def vector (x : F b ⟶ F a ⊗ F c) : 𝟙_ C ⟶ endsObject F (bundle a b c) :=
  bendR' (Iso.refl (F b)ᘁ) ((λ_ (F b)).hom ≫ x) ≫ (bundleIso F a b c).inv

/-- A state of a triangle as a functional on its mirrored bundle. -/
noncomputable def dualFunctional (x : F b ⟶ F a ⊗ F c) :
    endsObject F (dualBundle a b c) ⟶ 𝟙_ C :=
  F b ◁ (F c)ᘁ ◁ (ρ_ (F a)ᘁ).hom ≫ (α_ (F b) (F c)ᘁ (F a)ᘁ).inv ≫
    bendR (Iso.refl (F c)ᘁ) x ▷ (F a)ᘁ ≫ pivotalEvaluation (F a)

/-- The functional of a dual state, written out. -/
theorem functional_eq (y : F a ⊗ F c ⟶ F b) :
    functional F y = F a ◁ F c ◁ (ρ_ (F b)ᘁ).hom ≫ (α_ (F a) (F c) (F b)ᘁ).inv ≫ y ▷ (F b)ᘁ ≫
      pivotalEvaluation (F b) := by
  have h : ∀ {X Y : C} (g : X ⟶ Y),
      bendR (Iso.refl Yᘁ) (g ≫ (λ_ Y).inv) = g ▷ Yᘁ ≫ pivotalEvaluation Y := by
    intro X Y g
    simp only [bendR, capR, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    monoidal
  rw [functional, h]
  exact Category.assoc _ _ _

/-- The vector of a state, capped with the mirrored bundle, is the functional of the state. -/
theorem vector_bundleCaps (x : F b ⟶ F a ⊗ F c) :
    padRight F (s := []) (vector F x) (dualBundle a b c) ≫ (bundleCaps a b c).eval F G =
      dualFunctional F x := by
  change _ ≫ evalPath F G [_, _, _] _ = _
  erw [evalPath_cons, evalPath_cons, evalPath_cons, evalPath_nil]
  simp only [Slice.eval, padEnds_cons, padEnds_cap, List.cons_append, List.nil_append, padRight,
    tensorListAppendIso_cons, tensorListAppendIso_nil, capMap, dualFunctional, vector, bundleIso]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true, Bool.not_false, Bool.not, tensorList_cons, tensorList_nil, Slice.tgt,
    Generator.tgt, List.cons_append, List.nil_append]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv, ← pivotalEvaluation_eq_leftEvaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ (F b) (F b)ᘁ ▷ ((F b) ⊗ (F c)ᘁ ⊗ (F a)ᘁ) ⊗≫
          ((x ▷ ((F b)ᘁ ⊗ (F b)) ≫ ((F a) ⊗ (F c)) ◁ ε_ (F b) (F b)ᘁ) ▷ ((F c)ᘁ ⊗ (F a)ᘁ)) ⊗≫
          (F a) ◁ pivotalEvaluation (F c) ▷ (F a)ᘁ ⊗≫ pivotalEvaluation (F a) := by
      simp only [bendR', cupR, Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ (F b) (F b)ᘁ ▷ (F b) ⊗≫ (F b) ◁ ε_ (F b) (F b)ᘁ) ▷ ((F c)ᘁ ⊗ (F a)ᘁ) ⊗≫
          x ▷ ((F c)ᘁ ⊗ (F a)ᘁ) ⊗≫
          (F a) ◁ pivotalEvaluation (F c) ▷ (F a)ᘁ ⊗≫ pivotalEvaluation (F a) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      simp only [bendR, capR, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      monoidal

/-- (F a) coevaluation and a cap undo each other. -/
private theorem zigzag_close {W X : C} (g : W ⟶ X) :
    (ρ_ W).inv ≫ W ◁ pivotalCoevaluation X ≫ (α_ W Xᘁ X).inv ≫
      (g ▷ Xᘁ ≫ pivotalEvaluation X) ▷ X ≫ (λ_ X).hom = g := by
  calc
    _ = 𝟙 W ⊗≫ (W ◁ pivotalCoevaluation X ≫ g ▷ (Xᘁ ⊗ X)) ⊗≫
          pivotalEvaluation X ▷ X ⊗≫ 𝟙 X := by monoidal
    _ = 𝟙 W ⊗≫ g ⊗≫ (X ◁ cupL (Iso.refl Xᘁ) ⊗≫ capR (Iso.refl Xᘁ) ▷ X) ⊗≫ 𝟙 X := by
      rw [whisker_exchange]; simp only [cupL, capR, Iso.refl_inv, Iso.refl_hom, id_whiskerRight,
        MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
      monoidal
    _ = _ := by rw [cupL_capR]; monoidal

/-- Bending down the right leg of a morphism is undone by a coevaluation. -/
private theorem bend_close {W X Y : C} (x : W ⟶ Y ⊗ X) :
    (ρ_ W).inv ≫ W ◁ pivotalCoevaluation X ≫ (α_ W Xᘁ X).inv ≫ bendR (Iso.refl Xᘁ) x ▷ X = x := by
  calc
    _ = 𝟙 W ⊗≫ (W ◁ pivotalCoevaluation X ≫ x ▷ (Xᘁ ⊗ X)) ⊗≫
          Y ◁ capR (Iso.refl Xᘁ) ▷ X ⊗≫ 𝟙 (Y ⊗ X) := by rw [bendR]; monoidal
    _ = 𝟙 W ⊗≫ x ⊗≫ Y ◁ (X ◁ cupL (Iso.refl Xᘁ) ⊗≫ capR (Iso.refl Xᘁ) ▷ X) ⊗≫ 𝟙 (Y ⊗ X) := by
      rw [whisker_exchange]; simp only [cupL, Iso.refl_inv, id_whiskerRight, Category.comp_id]
      monoidal
    _ = _ := by rw [cupL_capR]; monoidal

/-- Bending down both legs of a morphism is undone by two coevaluations. -/
private theorem bend_bend_close {W X Y : C} (x : W ⟶ Y ⊗ X) :
    (ρ_ W).inv ≫ W ◁ pivotalCoevaluation X ≫ (α_ W Xᘁ X).inv ≫
      ((ρ_ (W ⊗ Xᘁ)).inv ≫ (W ⊗ Xᘁ) ◁ pivotalCoevaluation Y ≫ (α_ _ Yᘁ Y).inv) ▷ X ≫
        (α_ _ Y X).hom ≫ (bendR (Iso.refl Xᘁ) x ▷ Yᘁ ≫ pivotalEvaluation Y) ▷ (Y ⊗ X) ≫
          (λ_ (Y ⊗ X)).hom = x := by
  calc
    _ = 𝟙 W ⊗≫ W ◁ pivotalCoevaluation X ⊗≫
          ((ρ_ (W ⊗ Xᘁ)).inv ≫ (W ⊗ Xᘁ) ◁ pivotalCoevaluation Y ≫ (α_ _ Yᘁ Y).inv ≫
            (bendR (Iso.refl Xᘁ) x ▷ Yᘁ ≫ pivotalEvaluation Y) ▷ Y ≫ (λ_ Y).hom) ▷ X ⊗≫
              𝟙 (Y ⊗ X) := by
      monoidal
    _ = (ρ_ W).inv ≫ W ◁ pivotalCoevaluation X ≫ (α_ W Xᘁ X).inv ≫
          bendR (Iso.refl Xᘁ) x ▷ X := by rw [zigzag_close]; monoidal
    _ = _ := bend_close x

private theorem positive_contraction {A B K D E F : C} (y2 : E ⊗ A ⟶ F) (x1 : F ⟶ D ⊗ B)
    (x3 : B ⟶ K ⊗ A) (y0 : D ⊗ K ⟶ E) :
    (𝟙 (𝟙_ C) ⊗≫ η_ E Eᘁ ⊗≫ E ◁ η_ A Aᘁ ▷ Eᘁ ⊗≫
      (E ⊗ A) ◁ pivotalCoevaluation F ▷ (Aᘁ ⊗ Eᘁ) ⊗≫
      (E ⊗ A ⊗ Fᘁ ⊗ F) ◁ pivotalCoevaluation B ▷ (Aᘁ ⊗ Eᘁ) ⊗≫
      (E ⊗ A ⊗ Fᘁ ⊗ F ⊗ Bᘁ ⊗ B ⊗ Aᘁ) ◁ pivotalCoevaluation K ▷ Eᘁ ⊗≫
      (E ⊗ A ⊗ Fᘁ ⊗ F ⊗ Bᘁ) ◁ pivotalCoevaluation D ▷ (B ⊗ Aᘁ ⊗ Kᘁ ⊗ K ⊗ Eᘁ) ⊗≫
      (E ⊗ A ⊗ Fᘁ) ◁
        ((𝟙 (F ⊗ Bᘁ ⊗ Dᘁ) ⊗≫ bendR (Iso.refl Bᘁ) x1 ▷ Dᘁ ≫ pivotalEvaluation D) ▷
            (D ⊗ B ⊗ Aᘁ ⊗ Kᘁ ⊗ K ⊗ Eᘁ) ⊗≫
          D ◁ (bendR (Iso.refl Aᘁ) x3 ▷ Kᘁ ≫ pivotalEvaluation K) ▷ (K ⊗ Eᘁ) ⊗≫
            y0 ▷ Eᘁ ≫ pivotalEvaluation E) ⊗≫
      y2 ▷ Fᘁ ⊗≫ pivotalEvaluation F ⊗≫ 𝟙 (𝟙_ C)) =
    catTrace (x1 ≫ D ◁ x3 ≫ (α_ _ _ _).inv ≫ y0 ▷ A ≫ y2) := by
  let M : F ⊗ Aᘁ ⟶ E := 𝟙 _ ⊗≫ F ◁ pivotalCoevaluation B ▷ Aᘁ ⊗≫
    (F ⊗ Bᘁ ⊗ B ⊗ Aᘁ) ◁ pivotalCoevaluation K ⊗≫
    (F ⊗ Bᘁ) ◁ pivotalCoevaluation D ▷ (B ⊗ Aᘁ ⊗ Kᘁ ⊗ K) ⊗≫
    (bendR (Iso.refl Bᘁ) x1 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ B ⊗ Aᘁ ⊗ Kᘁ ⊗ K) ⊗≫
    D ◁ (bendR (Iso.refl Aᘁ) x3 ▷ Kᘁ ≫ pivotalEvaluation K) ▷ K ⊗≫ y0
  have hM : M = bendR (Iso.refl Aᘁ) (x1 ≫ D ◁ x3 ≫ (α_ _ _ _).inv ≫ y0 ▷ A) := by
    have e : bendR (Iso.refl Aᘁ) (x1 ≫ D ◁ x3 ≫ (α_ _ _ _).inv ≫ y0 ▷ A) =
        x1 ▷ Aᘁ ≫ (α_ D B Aᘁ).hom ≫ D ◁ bendR (Iso.refl Aᘁ) x3 ≫ y0 := by
      simp only [← Category.assoc]
      rw [bendR_comp]
      simp only [Category.assoc]
      rw [bendR_whiskerLeft]
      simp
    rw [e]
    let N : F ⊗ Bᘁ ⊗ B ⊗ Aᘁ ⟶ D ⊗ B ⊗ Aᘁ :=
      𝟙 _ ⊗≫ (F ⊗ Bᘁ) ◁ pivotalCoevaluation D ▷ (B ⊗ Aᘁ) ⊗≫
        (bendR (Iso.refl Bᘁ) x1 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ B ⊗ Aᘁ) ⊗≫ 𝟙 _
    calc
      M = 𝟙 _ ⊗≫ F ◁ pivotalCoevaluation B ▷ Aᘁ ⊗≫
            ((F ⊗ Bᘁ ⊗ B ⊗ Aᘁ) ◁ pivotalCoevaluation K ≫ N ▷ (Kᘁ ⊗ K)) ⊗≫
            D ◁ (bendR (Iso.refl Aᘁ) x3 ▷ Kᘁ ≫ pivotalEvaluation K) ▷ K ⊗≫ y0 := by
        simp only [M, N]; monoidal
      _ = 𝟙 _ ⊗≫ F ◁ pivotalCoevaluation B ▷ Aᘁ ⊗≫
            (N ▷ 𝟙_ C ≫ (D ⊗ B ⊗ Aᘁ) ◁ pivotalCoevaluation K) ⊗≫
            D ◁ (bendR (Iso.refl Aᘁ) x3 ▷ Kᘁ ≫ pivotalEvaluation K) ▷ K ⊗≫ y0 := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((ρ_ F).inv ≫ F ◁ pivotalCoevaluation B ≫ (α_ F Bᘁ B).inv ≫
            ((ρ_ (F ⊗ Bᘁ)).inv ≫ (F ⊗ Bᘁ) ◁ pivotalCoevaluation D ≫ (α_ _ Dᘁ D).inv) ▷ B ≫
              (α_ _ D B).hom ≫ (bendR (Iso.refl Bᘁ) x1 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ B) ≫
                (λ_ (D ⊗ B)).hom) ▷ Aᘁ ⊗≫
            D ◁ ((ρ_ (B ⊗ Aᘁ)).inv ≫ (B ⊗ Aᘁ) ◁ pivotalCoevaluation K ≫ (α_ _ Kᘁ K).inv ≫
              (bendR (Iso.refl Aᘁ) x3 ▷ Kᘁ ≫ pivotalEvaluation K) ▷ K ≫ (λ_ K).hom) ⊗≫ y0 := by
        simp only [N]; monoidal
      _ = _ := by rw [zigzag_close (bendR (Iso.refl Aᘁ) x3), bend_bend_close x1]; monoidal
  have hg := catTrace_bendR'_comp_bendR (Iso.refl Aᘁ) y2 (x1 ≫ D ◁ x3 ≫ (α_ _ _ _).inv ≫ y0 ▷ A)
  rw [← hM] at hg
  simp only [Category.assoc] at hg
  rw [← hg]
  calc
    _ = 𝟙 _ ⊗≫ η_ E Eᘁ ⊗≫ (E ◁ η_ A Aᘁ) ▷ Eᘁ ⊗≫
          (E ⊗ A) ◁ pivotalCoevaluation F ▷ (Aᘁ ⊗ Eᘁ) ⊗≫
          ((E ⊗ A ⊗ Fᘁ) ◁ (𝟙 (F ⊗ Aᘁ ⊗ Eᘁ) ⊗≫ M ▷ Eᘁ ⊗≫ pivotalEvaluation E) ≫
            (𝟙 (E ⊗ A ⊗ Fᘁ) ⊗≫ y2 ▷ Fᘁ ≫ pivotalEvaluation F) ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
      simp only [M]; monoidal
    _ = 𝟙 _ ⊗≫ η_ E Eᘁ ⊗≫ (E ◁ η_ A Aᘁ) ▷ Eᘁ ⊗≫
          (((ρ_ (E ⊗ A)).inv ≫ (E ⊗ A) ◁ pivotalCoevaluation F ≫ (α_ _ Fᘁ F).inv ≫
            (y2 ▷ Fᘁ ≫ pivotalEvaluation F) ▷ F ≫ (λ_ F).hom) ▷ Aᘁ ⊗≫ M) ▷ Eᘁ ⊗≫
          pivotalEvaluation E := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ E Eᘁ ⊗≫ (bendR' (Iso.refl Aᘁ) y2 ≫ M) ▷ Eᘁ ⊗≫ pivotalEvaluation E := by
      rw [zigzag_close y2, bendR', cupR]
      simp only [Iso.refl_inv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      monoidal
    _ = _ := by
      rw [catTrace, leftQuantumTrace, pivotalEvaluation]
      simp only [comp_whiskerRight, Category.assoc]
      monoidal

/-- The positive block closed by four states is the trace of their composite. -/
theorem eval_positiveBlock_closeEnds (y2 : F e ⊗ F a ⟶ F f) (x1 : F f ⟶ F d ⊗ F b)
    (x3 : F b ⟶ F c ⊗ F a) (y0 : F d ⊗ F c ⟶ F e) :
    (positiveBlock a b c d e f).eval F G ≫ closeEnds F (functional F y2)
      (closeEnds F (dualFunctional F x1) (closeEnds F (dualFunctional F x3) (functional F y0))) =
    catTrace (x1 ≫ F d ◁ x3 ≫ (α_ _ _ _).inv ≫ y0 ▷ F a ≫ y2) := by
  rw [positiveBlock, tetrahedronBlock]
  refine (congrArg (· ≫ _) (eval_comp F G _ _)).trans ?_
  rw [Category.assoc]
  erw [eval_whiskerLeft, eval_whiskerLeft, eval_whiskerRight, padLeft_closeEnds, padLeft_closeEnds]
  have h := pass_closeEnds F G ((d, true) : TangleEnd κ) true
    [(b, true), (a, false), (c, false)] [(c, true), (e, false)] (dualFunctional F x3)
    (functional F y0)
  erw [eqToHom_refl, Category.id_comp] at h
  erw [h]
  simp only [closeEnds]
  rw [tensorHom_def']
  erw [tensorHom_def]
  change (evalPath F G [_, _, _, _, _, _] _) ≫ _ = _
  erw [evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons,
    evalPath_nil]
  simp only [Slice.eval, padEnds_cons, padEnds_cup,
    List.cons_append, List.nil_append, tensorListAppendIso_cons,
    tensorListAppendIso_nil, cupMap, functional_eq,
    dualFunctional, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true,
    Bool.not_false, tensorList_cons, tensorList_nil, Slice.tgt, Generator.tgt, List.cons_append,
    List.nil_append, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  dsimp only [Bool.not_true, Bool.not_false, signedObject_true, signedObject_false, Bool.not]
  simp only [← pivotalCoevaluation_eq_leftCoevaluation]
  refine Eq.trans ?_ (positive_contraction y2 x1 x3 y0)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

private theorem negative_contraction {A B K D E F : C} (x2 : F ⟶ E ⊗ A) (x0 : E ⟶ D ⊗ K)
    (y3 : K ⊗ A ⟶ B) (y1 : D ⊗ B ⟶ F) :
    (𝟙 (𝟙_ C) ⊗≫ η_ F Fᘁ ⊗≫ F ◁ pivotalCoevaluation A ▷ Fᘁ ⊗≫
      (F ⊗ Aᘁ) ◁ pivotalCoevaluation E ▷ (A ⊗ Fᘁ) ⊗≫
      (F ⊗ Aᘁ ⊗ Eᘁ ⊗ E) ◁ pivotalCoevaluation K ▷ (A ⊗ Fᘁ) ⊗≫
      (F ⊗ Aᘁ ⊗ Eᘁ ⊗ E ⊗ Kᘁ ⊗ K ⊗ A) ◁ pivotalCoevaluation B ▷ Fᘁ ⊗≫
      (F ⊗ Aᘁ ⊗ Eᘁ ⊗ E ⊗ Kᘁ) ◁ pivotalCoevaluation D ▷ (K ⊗ A ⊗ Bᘁ ⊗ B ⊗ Fᘁ) ⊗≫
      (F ⊗ Aᘁ ⊗ Eᘁ) ◁
        ((𝟙 (E ⊗ Kᘁ ⊗ Dᘁ) ⊗≫ bendR (Iso.refl Kᘁ) x0 ▷ Dᘁ ≫ pivotalEvaluation D) ▷
            (D ⊗ K ⊗ A ⊗ Bᘁ ⊗ B ⊗ Fᘁ) ⊗≫
          D ◁ (y3 ▷ Bᘁ ≫ pivotalEvaluation B) ▷ (B ⊗ Fᘁ) ⊗≫
            y1 ▷ Fᘁ ≫ pivotalEvaluation F) ⊗≫
      bendR (Iso.refl Aᘁ) x2 ▷ Eᘁ ⊗≫ pivotalEvaluation E ⊗≫ 𝟙 (𝟙_ C)) =
    catTrace (x2 ≫ x0 ▷ A ≫ (α_ _ _ _).hom ≫ D ◁ y3 ≫ y1) := by
  let M : E ⊗ A ⟶ F := 𝟙 _ ⊗≫ E ◁ pivotalCoevaluation K ▷ A ⊗≫
    (E ⊗ Kᘁ ⊗ K ⊗ A) ◁ pivotalCoevaluation B ⊗≫
    (E ⊗ Kᘁ) ◁ pivotalCoevaluation D ▷ (K ⊗ A ⊗ Bᘁ ⊗ B) ⊗≫
    (bendR (Iso.refl Kᘁ) x0 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ K ⊗ A ⊗ Bᘁ ⊗ B) ⊗≫
    D ◁ (y3 ▷ Bᘁ ≫ pivotalEvaluation B) ▷ B ⊗≫ y1
  have hM : M = x0 ▷ A ≫ (α_ _ _ _).hom ≫ D ◁ y3 ≫ y1 := by
    let N : E ⊗ Kᘁ ⊗ K ⊗ A ⟶ D ⊗ K ⊗ A :=
      𝟙 _ ⊗≫ (E ⊗ Kᘁ) ◁ pivotalCoevaluation D ▷ (K ⊗ A) ⊗≫
        (bendR (Iso.refl Kᘁ) x0 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ K ⊗ A) ⊗≫ 𝟙 _
    calc
      M = 𝟙 _ ⊗≫ E ◁ pivotalCoevaluation K ▷ A ⊗≫
            ((E ⊗ Kᘁ ⊗ K ⊗ A) ◁ pivotalCoevaluation B ≫ N ▷ (Bᘁ ⊗ B)) ⊗≫
            D ◁ (y3 ▷ Bᘁ ≫ pivotalEvaluation B) ▷ B ⊗≫ y1 := by
        simp only [M, N]; monoidal
      _ = 𝟙 _ ⊗≫ ((ρ_ E).inv ≫ E ◁ pivotalCoevaluation K ≫ (α_ E Kᘁ K).inv ≫
            ((ρ_ (E ⊗ Kᘁ)).inv ≫ (E ⊗ Kᘁ) ◁ pivotalCoevaluation D ≫ (α_ _ Dᘁ D).inv) ▷ K ≫
              (α_ _ D K).hom ≫ (bendR (Iso.refl Kᘁ) x0 ▷ Dᘁ ≫ pivotalEvaluation D) ▷ (D ⊗ K) ≫
                (λ_ (D ⊗ K)).hom) ▷ A ⊗≫
            D ◁ ((ρ_ (K ⊗ A)).inv ≫ (K ⊗ A) ◁ pivotalCoevaluation B ≫ (α_ _ Bᘁ B).inv ≫
              (y3 ▷ Bᘁ ≫ pivotalEvaluation B) ▷ B ≫ (λ_ B).hom) ⊗≫ y1 := by
        rw [whisker_exchange]; simp only [N]; monoidal
      _ = _ := by rw [zigzag_close y3, bend_bend_close x0]; monoidal
  rw [← hM]
  calc
    _ = 𝟙 _ ⊗≫ η_ F Fᘁ ⊗≫ F ◁ pivotalCoevaluation A ▷ Fᘁ ⊗≫
          (F ⊗ Aᘁ) ◁ pivotalCoevaluation E ▷ (A ⊗ Fᘁ) ⊗≫
          ((F ⊗ Aᘁ ⊗ Eᘁ) ◁ (𝟙 (E ⊗ A ⊗ Fᘁ) ⊗≫ M ▷ Fᘁ ⊗≫ pivotalEvaluation F) ≫
            (𝟙 (F ⊗ Aᘁ ⊗ Eᘁ) ⊗≫ bendR (Iso.refl Aᘁ) x2 ▷ Eᘁ ≫ pivotalEvaluation E) ▷ 𝟙_ C) ⊗≫
          𝟙 (𝟙_ C) := by
      simp only [M]; monoidal
    _ = 𝟙 _ ⊗≫ η_ F Fᘁ ⊗≫
          (((ρ_ F).inv ≫ F ◁ pivotalCoevaluation A ≫ (α_ F Aᘁ A).inv ≫
            ((ρ_ (F ⊗ Aᘁ)).inv ≫ (F ⊗ Aᘁ) ◁ pivotalCoevaluation E ≫ (α_ _ Eᘁ E).inv) ▷ A ≫
              (α_ _ E A).hom ≫ (bendR (Iso.refl Aᘁ) x2 ▷ Eᘁ ≫ pivotalEvaluation E) ▷ (E ⊗ A) ≫
                (λ_ (E ⊗ A)).hom) ⊗≫ M) ▷ Fᘁ ⊗≫ pivotalEvaluation F := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [bend_bend_close x2, catTrace, leftQuantumTrace, pivotalEvaluation]
      simp only [comp_whiskerRight, Category.assoc]
      monoidal

/-- The negative block closed by four states is the trace of their composite. -/
theorem eval_negativeBlock_closeEnds (x2 : F f ⟶ F e ⊗ F a) (x0 : F e ⟶ F d ⊗ F c)
    (y3 : F c ⊗ F a ⟶ F b) (y1 : F d ⊗ F b ⟶ F f) :
    (negativeBlock a b c d e f).eval F G ≫ closeEnds F (dualFunctional F x2)
      (closeEnds F (dualFunctional F x0) (closeEnds F (functional F y3) (functional F y1))) =
    catTrace (x2 ≫ x0 ▷ F a ≫ (α_ _ _ _).hom ≫ F d ◁ y3 ≫ y1) := by
  rw [negativeBlock, tetrahedronBlock]
  refine (congrArg (· ≫ _) (eval_comp F G _ _)).trans ?_
  rw [Category.assoc]
  erw [eval_whiskerLeft, eval_whiskerLeft, eval_whiskerRight, padLeft_closeEnds, padLeft_closeEnds]
  have h := pass_closeEnds F G ((d, true) : TangleEnd κ) true
    [(c, true), (a, true), (b, false)] [(b, true), (f, false)] (functional F y3)
    (functional F y1)
  erw [eqToHom_refl, Category.id_comp] at h
  erw [h]
  simp only [closeEnds]
  rw [tensorHom_def']
  erw [tensorHom_def]
  change (evalPath F G [_, _, _, _, _, _] _) ≫ _ = _
  erw [evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons, evalPath_cons,
    evalPath_nil]
  simp only [Slice.eval, padEnds_cons, padEnds_cup,
    List.cons_append, List.nil_append, tensorListAppendIso_cons,
    tensorListAppendIso_nil, cupMap, functional_eq,
    dualFunctional, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true,
    Bool.not_false, tensorList_cons, tensorList_nil, Slice.tgt, Generator.tgt, List.cons_append,
    List.nil_append, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  dsimp only [Bool.not_true, Bool.not_false, signedObject_true, signedObject_false, Bool.not]
  simp only [← pivotalCoevaluation_eq_leftCoevaluation]
  refine Eq.trans ?_ (negative_contraction x2 x0 y3 y1)
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

section Linear

variable {k : Type z} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The positive block closed by four states is the functional of the positive tetrahedron. -/
theorem eval_positiveBlock (x1 : triangleSpace (F d) (F f) (F b))
    (x3 : triangleSpace (F c) (F b) (F a)) (y0 : dualTriangleSpace (F d) (F e) (F c))
    (y2 : dualTriangleSpace (F e) (F f) (F a)) :
    endScalar k (X := 𝟙_ C) ((positiveBlock a b c d e f).eval F G ≫ closeEnds F (functional F y2)
      (closeEnds F (dualFunctional F x1) (closeEnds F (dualFunctional F x3) (functional F y0)))) =
      tetrahedronPos k x1 x3 y0 y2 :=
  congrArg (endScalar k) (eval_positiveBlock_closeEnds F G y2 x1 x3 y0)

/-- The negative block closed by four states is the functional of the negative tetrahedron. -/
theorem eval_negativeBlock (x0 : triangleSpace (F d) (F e) (F c))
    (x2 : triangleSpace (F e) (F f) (F a)) (y1 : dualTriangleSpace (F d) (F f) (F b))
    (y3 : dualTriangleSpace (F c) (F b) (F a)) :
    endScalar k (X := 𝟙_ C) ((negativeBlock a b c d e f).eval F G ≫
      closeEnds F (dualFunctional F x2)
        (closeEnds F (dualFunctional F x0) (closeEnds F (functional F y3) (functional F y1)))) =
      tetrahedronNeg k x0 x2 y1 y3 :=
  congrArg (endScalar k) (eval_negativeBlock_closeEnds F G x2 x0 y3 y1)

end Linear

section Modular

variable {k : Type z} [Field k] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [IsModularCategory k D]
  [∀ s : SimpleClass D, HasScalarEnd_o k s.rep] [Fintype (SimpleClass D)]
  [DecidableEq (SimpleClass D)] (L : κ → D) {a b c : κ}
  (H : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject L s ⟶ endsObject L t))

/-- The Kirby loop around a bundle, capped with the mirrored bundle, is the dimension times the
sum over dual bases of the functionals of the states and dual states. -/
theorem kirbyLoop_bundleCaps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
      Module.Basis ι k (triangleSpace (L a) (L b) (L c))) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
    padRight L (kirbyLoop k (endsObject L (bundle a b c))) (dualBundle a b c) ≫
        (bundleCaps a b c).eval L H =
      sphericalDim k D • ∑ i,
        closeEnds L (functional L (traceDual B i)) (dualFunctional L (B i)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
  let I := bundleIso L a b c
  have e : kirbyLoop k (endsObject L (bundle a b c)) =
      sphericalDim k D • ∑ i, functional L (traceDual B i) ≫ vector L (B i) := by
    have key : ∀ {U V : D} (I : U ≅ V) (f : ι → (V ⟶ 𝟙_ D)) (g : ι → (𝟙_ D ⟶ V)) (r : k),
        (I.hom ≫ (r • ∑ i, f i ≫ g i)) ≫ I.inv = r • ∑ i, (I.hom ≫ f i) ≫ (g i ≫ I.inv) := by
      intros
      simp [Preadditive.comp_sum, Preadditive.sum_comp]
    rw [← Category.comp_id (kirbyLoop k _), ← I.hom_inv_id, ← Category.assoc,
      ← kirbyLoop_naturality, kirbyLoop_tensor (Iso.refl _) B]
    exact key I _ _ _
  have key : ∀ {U Z Q W : D} (p : Z ⟶ U ⊗ Q) (q : U ⊗ Q ⟶ W) (r : k) (f : ι → (U ⟶ U)),
      p ≫ (r • ∑ i, f i) ▷ Q ≫ q = r • ∑ i, p ≫ f i ▷ Q ≫ q := by
    intros
    simp [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [e]
  simp only [padRight, Category.assoc]
  refine (key _ _ _ _).trans (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  rw [← vector_bundleCaps L H (B i)]
  refine Eq.trans ?_ (padRight_closeEnds L (r := dualBundle a b c) (functional L _) _)
  have key' : ∀ {U V R Z Z' W T : D} (f : U ⟶ T) (v : T ⟶ V) (p : Z ⟶ U ⊗ R) (l : W ≅ T ⊗ R)
      (q : V ⊗ R ⟶ Z') {Y : D} (g : Z' ⟶ Y),
      p ≫ (f ≫ v) ▷ R ≫ q ≫ g = (p ≫ f ▷ R ≫ l.inv) ≫ (l.hom ≫ v ▷ R ≫ q) ≫ g := by
    intros
    simp
  exact key' _ _ _ _ _ _

end Modular

end Canon.ChainMail
