import Canon.Other.Proofs.Lemmas.Category.Modular.CappedLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.BlockEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis

/-!
# The functionals on the bundles of the tetrahedra

A morphism from `c ⊗ d` to `b ⊗ a` is a functional on the bundle `a b c d`. The Kirby loop round
a bundle, capped with its mirror, is the dimension times the sum over dual bases of the
functionals on the two bundles.

## Main definitions

* `Canon.CraneYetter.functional`: a morphism as a functional on a bundle.
* `Canon.CraneYetter.sideFunctional`: the maps of the tetrahedra as functionals on their sides.

## Main results

* `Canon.CraneYetter.eval_bundleCaps`, `Canon.CraneYetter.kirbyLoop_bundleCaps`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.CraneYetter

open SlicedTangle StateSum
open ChainMail (closeEnds)

universe v u w w' z t

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] (F : κ → C)
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))
  {a b c d : κ}

/-- The object of a bundle, as the morphisms that it takes see it. -/
def bundleIso (a b c d : κ) :
    endsObject F (bundle a b c d) ≅ ((F b ⊗ F a)ᘁ : C) ⊗ (F c ⊗ F d) :=
  whiskerLeftIso (F a)ᘁ (whiskerLeftIso (F b)ᘁ (whiskerLeftIso (F c) (ρ_ (F d)))) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (rightDualTensorIso (F b) (F a)).symm _

/-- A morphism from `c ⊗ d` to `b ⊗ a` as a functional on the bundle `a b c d`. -/
def functional (g : F c ⊗ F d ⟶ F b ⊗ F a) : endsObject F (bundle a b c d) ⟶ 𝟙_ C :=
  (F a)ᘁ ◁ (F b)ᘁ ◁ (F c ◁ (ρ_ (F d)).hom ≫ g) ≫
    (F a)ᘁ ◁ ((α_ (F b)ᘁ (F b) (F a)).inv ≫ ε_ (F b) (F b)ᘁ ▷ F a ≫ (λ_ (F a)).hom) ≫
      ε_ (F a) (F a)ᘁ

omit [BraidedCategory C] [RibbonCategory C] in
/-- The functional is the morphism bent down on the left. -/
theorem functional_eq (g : F c ⊗ F d ⟶ F b ⊗ F a) :
    functional F g = (bundleIso F a b c d).hom ≫ leftBentFunctional g := by
  have key : ∀ {A B P Q : C} (g : P ⊗ Q ⟶ B ⊗ A),
      (Aᘁ : C) ◁ (Bᘁ : C) ◁ (P ◁ (ρ_ Q).hom ≫ g) ≫
          (Aᘁ : C) ◁ ((α_ _ _ _).inv ≫ ε_ B (Bᘁ : C) ▷ A ≫ (λ_ A).hom) ≫ ε_ A (Aᘁ : C) =
        ((Aᘁ : C) ◁ (Bᘁ : C) ◁ P ◁ (ρ_ Q).hom ≫ (α_ (Aᘁ : C) (Bᘁ : C) (P ⊗ Q)).inv ≫
          (rightDualTensorIso B A).inv ▷ (P ⊗ Q)) ≫ (B ⊗ A)ᘁ ◁ g ≫ ε_ (B ⊗ A) (B ⊗ A)ᘁ := by
    intro A B P Q g
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, rightDualTensorIso_inv_comp_evaluation, tensor_evaluation]
    monoidal
  exact key g

omit [BraidedCategory C] [RibbonCategory C] in
/-- Four nested caps are the caps of two products. -/
theorem leftNestedCap_tensor [PivotalCategory C] (A B P Q : C) :
    ((rightDualTensorIso B A).inv ▷ (P ⊗ Q) ⊗ₘ (rightDualTensorIso P Q).inv ▷ (B ⊗ A)) ≫
        leftNestedCap (B ⊗ A) (P ⊗ Q) =
      𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ (Bᘁ : C) ⊗ P) ◁ pivotalEvaluation Q ▷ ((Pᘁ : C) ⊗ B ⊗ A) ⊗≫
        ((Aᘁ : C) ⊗ (Bᘁ : C)) ◁ pivotalEvaluation P ▷ (B ⊗ A) ⊗≫
          (Aᘁ : C) ◁ ε_ B (Bᘁ : C) ▷ A ⊗≫ ε_ A (Aᘁ : C) := by
  rw [leftNestedCap, pivotalEvaluation_tensor, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (rightDualTensorIso B A).inv ▷ ((P ⊗ Q) ⊗ ((Qᘁ : C) ⊗ Pᘁ) ⊗ B ⊗ A) ⊗≫
          ((B ⊗ A)ᘁ : C) ◁ ((P ⊗ Q) ◁ ((rightDualTensorIso P Q).inv ≫
            (rightDualTensorIso P Q).hom)) ▷ (B ⊗ A) ⊗≫
          ((B ⊗ A)ᘁ : C) ◁ (𝟙 ((P ⊗ Q) ⊗ (Qᘁ : C) ⊗ Pᘁ) ⊗≫ P ◁ pivotalEvaluation Q ▷ (Pᘁ : C) ⊗≫
            pivotalEvaluation P ⊗≫ 𝟙 (𝟙_ C)) ▷ (B ⊗ A) ⊗≫ ε_ (B ⊗ A) (B ⊗ A)ᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ ((rightDualTensorIso B A).inv ▷ ((P ⊗ Q) ⊗ ((Qᘁ : C) ⊗ Pᘁ) ⊗ B ⊗ A) ≫
          ((B ⊗ A)ᘁ : C) ◁ (𝟙 ((P ⊗ Q) ⊗ ((Qᘁ : C) ⊗ Pᘁ) ⊗ B ⊗ A) ⊗≫
            P ◁ pivotalEvaluation Q ▷ ((Pᘁ : C) ⊗ B ⊗ A) ⊗≫
            pivotalEvaluation P ▷ (B ⊗ A) ⊗≫ 𝟙 (B ⊗ A))) ⊗≫ ε_ (B ⊗ A) (B ⊗ A)ᘁ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ⊗ (Bᘁ : C)) ◁ (𝟙 ((P ⊗ Q) ⊗ ((Qᘁ : C) ⊗ Pᘁ) ⊗ B ⊗ A) ⊗≫
            P ◁ pivotalEvaluation Q ▷ ((Pᘁ : C) ⊗ B ⊗ A) ⊗≫
            pivotalEvaluation P ▷ (B ⊗ A) ⊗≫ 𝟙 (B ⊗ A)) ⊗≫
          ((rightDualTensorIso B A).inv ▷ (B ⊗ A) ≫ ε_ (B ⊗ A) (B ⊗ A)ᘁ) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [rightDualTensorIso_inv_comp_evaluation, tensor_evaluation]; monoidal

/-- The caps of two bundles are the two nested caps. -/
theorem eval_bundleCaps :
    (bundleCaps a b c d).eval F G =
      (tensorListAppendIso _ (bundle a b c d) (bundle d c b a)).hom ≫
        ((bundleIso F a b c d).hom ⊗ₘ (bundleIso F d c b a).hom) ≫
          leftNestedCap (F b ⊗ F a) (F c ⊗ F d) := by
  have hcons : ∀ (x : Slice κ Coupon) {t : List (TangleEnd κ)} (w : List (Slice κ Coupon))
      (h : IsPath x.src (x :: w) t), evalPath F G (x :: w) h = x.eval F G ≫ evalPath F G w h.2 :=
    fun x t w h => by simp [evalPath]
  have hnil : ∀ {t : List (TangleEnd κ)} (h : IsPath t [] t),
      evalPath F G ([] : List (Slice κ Coupon)) h = 𝟙 _ := fun h => rfl
  change evalPath F G [_, _, _, _] _ = _
  erw [hcons, hcons, hcons, hcons, hnil]
  simp only [Slice.eval, padEnds_cons, padEnds_cap, capMap,
    List.cons_append, List.nil_append, tensorListAppendIso_cons, tensorListAppendIso_nil]
  dsimp only [endsObject, endObject, signedObject_true, signedObject_false, TangleEnd.flip,
    Bool.not_true, Bool.not_false, Bool.not, tensorList_cons, tensorList_nil, Slice.tgt,
    Generator.tgt, List.cons_append, List.nil_append, bundleIso, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, whiskerRightIso_hom]
  simp only [← pivotalEvaluation_eq_leftEvaluation]
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  erw [leftNestedCap_tensor]
  monoidal

variable {V : Type t} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)
  (ec : W.Simplex 2 → κ)

/-- The maps of the tetrahedra as functionals on the bundles at their sides: the map from
`acd ⊗ abc` on the side of positive sign, the map back on the other. -/
def sideFunctional (U : ∀ τ, UpSpace F ec τ) (D : ∀ τ, DownSpace F ec τ) :
    ∀ x : W.Simplex 3 × Bool, endsObject F (sideEnds W ec x) ⟶ 𝟙_ C
  | (τ, true) => functional F (U τ)
  | (τ, false) => functional F (D τ)

end Ribbon

section Modular

variable {k : Type z} [Field k] {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D]
  [BraidedCategory D] [RibbonCategory D] [IsModularCategory k D]
  [∀ s : SimpleClass D, HasScalarEnd_o k s.rep] [Fintype (SimpleClass D)]
  [DecidableEq (SimpleClass D)] (L : κ → D) {a b c d : κ}
  (H : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject L s ⟶ endsObject L t))

/-- The Kirby loop round a bundle, capped with its mirror, is the dimension times the sum over
dual bases of the two functionals. -/
theorem kirbyLoop_bundleCaps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
      Module.Basis ι k (L b ⊗ L a ⟶ L c ⊗ L d)) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
    padRight L (kirbyLoop k (endsObject L (bundle a b c d))) (bundle d c b a) ≫
        (bundleCaps a b c d).eval L H =
      sphericalDim k D • ∑ i,
        closeEnds L (functional L (traceDual B i)) (functional L (B i)) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
  have key : ∀ {U U' W W' Z : D} (q : Z ≅ U ⊗ W) (f : U ⟶ U) (f' : U' ⟶ U') (h : U ⟶ U')
      (h' : W ⟶ W') (n : U' ⊗ W' ⟶ 𝟙_ D), f ≫ h = h ≫ f' →
      (q.hom ≫ f ▷ W ≫ q.inv) ≫ q.hom ≫ (h ⊗ₘ h') ≫ n =
        q.hom ≫ (h ⊗ₘ h') ≫ f' ▷ W' ≫ n := by
    intro U U' W W' Z q f f' h h' n e
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc,
      Category.assoc, whisker_exchange_assoc]
  rw [eval_bundleCaps]
  refine (key _ _ (kirbyLoop k _) (bundleIso L a b c d).hom (bundleIso L d c b a).hom _
    (kirbyLoop_naturality _).symm).trans ?_
  rw [kirbyLoop_leftNestedCap B]
  simp only [Linear.comp_smul, Preadditive.comp_sum, closeEnds, functional_eq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

end Modular

end Canon.CraneYetter
