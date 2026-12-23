/-
The contraction of a dual pair reads the loop round it.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.PremodularTrace
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Core
import Canon.TensorCat.Modular
import Canon.TensorCat.TensorWord

/-!
# Reading a loop in a word of two pairs

In the word `[Y', Y, X, X']` with `X'` dual to `X` the contraction of the last pair is a functional
on the vectors.  It kills the vectors glued at a simple object which is not the unit.  On the
vectors glued at the unit it is injective, and the double braiding of `Y` and `X` multiplies its
values by `s(X, Y) / (dim X dim Y)`.

## Main results

* `FarTopology.ConformalBlocks.Separation.exists_loop_functional`: the functional.
-/

open CategoryTheory MonoidalCategory Limits TensorCat
open BordismPresentation.ModularFunctor (contractPair)

noncomputable section

universe v u

namespace FarTopology.ConformalBlocks.Separation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A glued vector is the first vector with the second contracted into its last letter. -/
theorem glued_eq_comp (Y Y' : C) {W W' P : C} (c : W ⊗ W' ⟶ 𝟙_ C)
    (u : 𝟙_ C ⟶ Y' ⊗ Y ⊗ W ⊗ 𝟙_ C) (v : 𝟙_ C ⟶ W' ⊗ P) :
    (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ (α_ Y' (Y ⊗ W ⊗ 𝟙_ C) (W' ⊗ P)).hom ≫
      Y' ◁ ((α_ Y (W ⊗ 𝟙_ C) (W' ⊗ P)).hom ≫ Y ◁ ((ρ_ W).hom ▷ (W' ⊗ P) ≫
        (α_ W W' P).inv ≫ c ▷ P ≫ (λ_ P).hom)) =
    (u ≫ Y' ◁ Y ◁ (ρ_ W).hom) ≫
      Y' ◁ Y ◁ ((ρ_ W).inv ≫ W ◁ v ≫ (α_ W W' P).inv ≫ c ▷ P ≫ (λ_ P).hom) := by
  rw [MonoidalCategory.tensorHom_def, unitors_inv_equal, Category.assoc,
    ← rightUnitor_inv_naturality_assoc, Category.assoc]
  congr 1
  monoidal

/-- A pair in the last letters passes through an endomorphism of the first two. -/
theorem whisker_sandwich {X Y R S : C} (M : Y ⊗ X ⟶ Y ⊗ X) (f : R ⟶ S) (g : S ⟶ R)
    (h : f ≫ g = 𝟙 R) :
    Y ◁ X ◁ f ≫ ((α_ Y X S).inv ≫ M ▷ S ≫ (α_ Y X S).hom) ≫ Y ◁ X ◁ g =
      (α_ Y X R).inv ≫ M ▷ R ≫ (α_ Y X R).hom := by
  simp only [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← whiskerLeft_comp, h, whiskerLeft_id, Category.comp_id]

variable [Preadditive C] [Linear ℂ C] [RightRigidCategory C]

/-- The morphisms from the unit into a simple object times its dual are multiples of the
coevaluation. -/
theorem exists_eq_smul_coevaluation [MonoidalPreadditive C] [MonoidalLinear ℂ C] (X : C)
    (hX : Function.Bijective (algebraMap ℂ (End X))) (g : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    ∃ a : ℂ, g = a • η_ X Xᘁ := by
  obtain ⟨a, ha⟩ := TensorCat.exists_smul_id_eq hX
    ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Xᘁ X).symm g)
  refine ⟨a, (tensorRightHomEquiv (𝟙_ C) X Xᘁ X).symm.injective ?_⟩
  rw [← cancel_epi (λ_ X).inv, ← ha]
  simp [tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

variable [BraidedCategory C]

omit [Preadditive C] [Linear ℂ C] [RightRigidCategory C] in
/-- A loop closed beside a strand is the encircling endomorphism whiskered. -/
theorem pairing_monodromy_pairing (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (B R : C) :
    B ◁ ((λ_ R).inv ≫ η_ A A' ▷ R ≫ (α_ A A' R).hom) ≫ (α_ B A (A' ⊗ R)).inv ≫
        Pivotal.monodromy B A ▷ (A' ⊗ R) ≫ (α_ B A (A' ⊗ R)).hom ≫
          B ◁ ((α_ A A' R).inv ≫ ε_ A' A ▷ R ≫ (λ_ R).hom) =
      Pivotal.encircle A A' B ▷ R := by
  simp only [Pivotal.encircle, Pivotal.rightPartialTrace]
  monoidal

/-- **A closed loop of colour `A` round a simple `B`** multiplies it by `s(B, A) / dim B`. -/
theorem closedLoop_eq_smul {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ) (A B R : C) [Simple B] :
    let _ := twistedPairing θ A
    B ◁ ((λ_ R).inv ≫ η_ A (Aᘁ : C) ▷ R ≫ (α_ A (Aᘁ : C) R).hom) ≫
        (α_ B A ((Aᘁ : C) ⊗ R)).inv ≫ Pivotal.monodromy B A ▷ ((Aᘁ : C) ⊗ R) ≫
          (α_ B A ((Aᘁ : C) ⊗ R)).hom ≫
            B ◁ ((α_ A (Aᘁ : C) R).inv ≫ ε_ (Aᘁ : C) A ▷ R ≫ (λ_ R).hom) =
      (endScalar ℂ (sPairing θ B A) / ribbonScalarDim ℂ θ B) • 𝟙 (B ⊗ R) := by
  intro _
  have := hθ.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  let _ := @Fintype.ofFinite _ hθ.2.1
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ B)
    (Pivotal.encircle A Aᘁ B)
  have hs : endScalar ℂ (sPairing θ B A) = c * ribbonScalarDim ℂ θ B := by
    obtain ⟨d, hd⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ (𝟙_ C))
      (ribbonDim θ B)
    rw [sPairing_eq_ribbonTrace_encircle hθ.1.2.1, ← hc, ribbonTrace_smul]
    show endScalar ℂ (c • ribbonDim θ B) = _
    rw [ribbonScalarDim, ← hd, smul_smul, endScalar_smul_id ℂ (id_nonzero _),
      endScalar_smul_id ℂ (id_nonzero _)]
  rw [pairing_monodromy_pairing, ← hc, hs,
    mul_div_cancel_right₀ _ (ribbonScalarDim_ne_zero ℂ θ B),
    MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- **The loop functional**: the contraction of the last pair of the word. -/
theorem exists_loop_functional {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular ℂ θ) (X X' Y Y' : C) [Simple X]
    [Simple Y] (hX' : Nonempty (X' ≅ Xᘁ)) :
    ∃ Ψ : (𝟙_ C ⟶ tensorWord [Y', Y, X, X']) →ₗ[ℂ] (𝟙_ C ⟶ tensorWord [Y', Y]),
      (∀ W W' : C, Simple W → IsEmpty (W ≅ 𝟙_ C) → ∀ (c : W ⊗ W' ⟶ 𝟙_ C)
          (u : 𝟙_ C ⟶ tensorWord [Y', Y, W]) (v : 𝟙_ C ⟶ tensorWord [W', X, X']),
        Ψ ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair [Y', Y] c [X, X']) = 0) ∧
      ∀ W W' : C, Nonempty (W ≅ 𝟙_ C) → ∀ x ∈ Submodule.span ℂ
          {x : 𝟙_ C ⟶ tensorWord [Y', Y, X, X'] | ∃ (c : W ⊗ W' ⟶ 𝟙_ C)
            (u : 𝟙_ C ⟶ tensorWord [Y', Y, W]) (v : 𝟙_ C ⟶ tensorWord [W', X, X']),
            (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ contractPair [Y', Y] c [X, X'] = x},
        Ψ (x ≫ braidAt [Y'] Y X [X'] ≫ braidAt [Y'] X Y [X']) =
            (endScalar ℂ (sPairing θ X Y) /
              (ribbonScalarDim ℂ θ X * ribbonScalarDim ℂ θ Y)) • Ψ x ∧
          (Ψ x = 0 → x = 0) := by
  have hpre := hθ.1
  have := hpre.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  have := IsFusion.simple_unit ℂ C
  let _ := @Fintype.ofFinite _ hθ.2.1
  obtain ⟨e⟩ := hX'
  have hU := IsTensor.unit_end (k := ℂ) (C := C)
  have hdX := ribbonScalarDim_ne_zero ℂ θ X
  -- the pair and its contraction
  let up : Xᘁ ⟶ X' ⊗ 𝟙_ C := e.inv ≫ (ρ_ X').inv
  let down : X' ⊗ 𝟙_ C ⟶ Xᘁ := (ρ_ X').hom ≫ e.hom
  have hud : up ≫ down = 𝟙 Xᘁ := by simp [up, down]
  have hdu : down ≫ up = 𝟙 (X' ⊗ 𝟙_ C) := by simp [up, down]
  let cup : 𝟙_ C ⟶ X ⊗ X' ⊗ 𝟙_ C := η_ X Xᘁ ≫ X ◁ up
  let cap : X ⊗ X' ⊗ 𝟙_ C ⟶ 𝟙_ C := X ◁ down ≫ rightEval θ X
  have hcc : cup ≫ cap = ribbonScalarDim ℂ θ X • 𝟙 (𝟙_ C) := by
    obtain ⟨d, hd⟩ := TensorCat.exists_smul_id_eq hU (ribbonDim θ X)
    have h : cup ≫ cap = ribbonDim θ X := by
      simp only [cup, cap, Category.assoc]
      rw [← whiskerLeft_comp_assoc, hud, whiskerLeft_id, Category.id_comp, ribbonDim,
        ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
      rfl
    rw [h, ribbonScalarDim, ← hd, endScalar_smul_id ℂ (id_nonzero _)]
  -- the double braiding between the pair
  let M : Y ⊗ X ⊗ X' ⊗ 𝟙_ C ⟶ Y ⊗ X ⊗ X' ⊗ 𝟙_ C :=
    ((α_ Y X (X' ⊗ 𝟙_ C)).inv ≫ (β_ Y X).hom ▷ (X' ⊗ 𝟙_ C) ≫ (α_ X Y (X' ⊗ 𝟙_ C)).hom) ≫
      (α_ X Y (X' ⊗ 𝟙_ C)).inv ≫ (β_ X Y).hom ▷ (X' ⊗ 𝟙_ C) ≫ (α_ Y X (X' ⊗ 𝟙_ C)).hom
  have hT : Y ◁ cup ≫ M ≫ Y ◁ cap =
      (endScalar ℂ (sPairing θ X Y) / ribbonScalarDim ℂ θ Y) • 𝟙 (Y ⊗ 𝟙_ C) := by
    have hM : M = (α_ Y X (X' ⊗ 𝟙_ C)).inv ≫
        ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ (X' ⊗ 𝟙_ C) ≫ (α_ Y X (X' ⊗ 𝟙_ C)).hom := by
      simp [M]
    have ev : @ExactPairing.evaluation C _ _ Xᘁ X (twistedPairing θ X) = rightEval θ X := rfl
    rw [sPairing_symm θ X Y, ← closedLoop_eq_smul hθ X Y (𝟙_ C), ev, hM]
    simp only [cup, cap, whiskerLeft_comp, Category.assoc]
    have h := whisker_sandwich ((β_ Y X).hom ≫ (β_ X Y).hom) up down hud
    simp only [Category.assoc] at h
    rw [reassoc_of% h]
    dsimp only [Pivotal.monodromy]
    monoidal
  let L : (𝟙_ C ⟶ Y' ⊗ Y ⊗ 𝟙_ C) →ₗ[ℂ] (𝟙_ C ⟶ Y' ⊗ Y ⊗ X ⊗ X' ⊗ 𝟙_ C) :=
    Linear.rightComp ℂ (𝟙_ C) (Y' ◁ Y ◁ cup)
  let Ψ : (𝟙_ C ⟶ Y' ⊗ Y ⊗ X ⊗ X' ⊗ 𝟙_ C) →ₗ[ℂ] (𝟙_ C ⟶ Y' ⊗ Y ⊗ 𝟙_ C) :=
    Linear.rightComp ℂ (𝟙_ C) (Y' ◁ Y ◁ cap)
  have h₀ : ∀ z, Ψ (L z) = ribbonScalarDim ℂ θ X • z := fun z => by
    change (z ≫ Y' ◁ Y ◁ cup) ≫ Y' ◁ Y ◁ cap = _
    rw [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, hcc]
    simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  refine ⟨Ψ, fun W W' hW hW1 c u v => ?_, fun W W' hW x hx => ?_⟩
  · have hz : ∀ g : W ⟶ 𝟙_ C, g = 0 := fun g => by_contra fun hg => by
      have := isIso_of_hom_simple hg
      exact hW1.false (asIso g)
    refine (congrArg Ψ (glued_eq_comp Y Y' (P := X ⊗ X' ⊗ 𝟙_ C) c u v)).trans ?_
    change (_ ≫ Y' ◁ Y ◁ _) ≫ Y' ◁ Y ◁ cap = 0
    rw [Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, hz (_ ≫ cap)]
    simp
  obtain ⟨i⟩ := hW
  obtain ⟨z, rfl⟩ : x ∈ LinearMap.range L := by
    refine (Submodule.span_le (R := ℂ) (p := LinearMap.range L)).2 ?_ hx
    rintro _ ⟨c, u, v, rfl⟩
    suffices key : ∀ (w : 𝟙_ C ⟶ Y' ⊗ Y ⊗ W) (F : W ⟶ X ⊗ X' ⊗ 𝟙_ C),
        w ≫ Y' ◁ Y ◁ F ∈ LinearMap.range L by
      exact (glued_eq_comp Y Y' (P := X ⊗ X' ⊗ 𝟙_ C) c u v).symm ▸ key _ _
    intro w F
    obtain ⟨a, ha⟩ := exists_eq_smul_coevaluation X
      (IsLocallyFinite.bijective_algebraMap_end ℂ X) (i.inv ≫ F ≫ X ◁ down)
    have hF : F = i.hom ≫ (a • cup) := by
      rw [show a • cup = (a • η_ X Xᘁ) ≫ X ◁ up from (Linear.smul_comp _ _ _ _ _ _).symm, ← ha]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp, hdu, whiskerLeft_id,
        Category.comp_id]
    refine ⟨a • (w ≫ Y' ◁ Y ◁ i.hom), ?_⟩
    change (a • (w ≫ Y' ◁ Y ◁ i.hom)) ≫ Y' ◁ Y ◁ cup = _
    rw [hF]
    simp [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  refine ⟨?_, fun h => ?_⟩
  · have key : Ψ ((z ≫ Y' ◁ Y ◁ cup) ≫ Y' ◁ M) =
        (endScalar ℂ (sPairing θ X Y) / (ribbonScalarDim ℂ θ X * ribbonScalarDim ℂ θ Y)) •
          Ψ (L z) := by
      rw [h₀, smul_smul, div_mul_eq_div_div_swap, div_mul_cancel₀ _ hdX]
      change ((z ≫ Y' ◁ Y ◁ cup) ≫ Y' ◁ M) ≫ Y' ◁ Y ◁ cap = _
      rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, hT,
        MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.comp_smul, Category.comp_id]
    exact (congrArg (fun m => Ψ ((z ≫ Y' ◁ Y ◁ cup) ≫ m)) (whiskerLeft_comp Y' _ _).symm).trans key
  · have hz : z = 0 := by
      have := (h₀ z).symm.trans h
      exact (smul_eq_zero.1 this).resolve_left hdX
    rw [hz, map_zero]
    rfl

end FarTopology.ConformalBlocks.Separation

end
