import Canon.TensorCat.DualCoendAntipode
import Canon.TensorCat.DualCoendMul
import Canon.Lemmas.TensorCat.DoubleDualLoop
import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.TensorCat.PointedDualCoend
import Canon.Lemmas.TensorCat.PointedClasses

/-!
# Tests for the antipode of the coend of `X ⊗ X∨`

The antipode exists and is unique, does not change the counit, and is a right inverse of the
identity for the convolution of the coend.  In the pointed category of `ℤ/3` over `ℤ/7`, whose
braiding is not symmetric, it sends the basis vector of `g` to that of `-g`.
-/

namespace TensorCat.DualCoendAntipodeSanity

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- The tangle of the antipode carries the evaluation of `L∨` to the evaluation of `L`. -/
theorem dualCoendAntipodeTangle_comp_evaluation (L : C) :
    dualCoendAntipodeTangle L ≫ ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) = ε_ (ᘁL : C) L := by
  rw [dualCoendAntipodeTangle, Category.assoc, whiskerLeft_leftDualLoop_comp_evaluation,
    Iso.hom_inv_id_assoc]

/-- The antipode exists and is unique. -/
theorem existsUnique_isDualCoendAntipode (h : IsDualCoend ι F i) :
    ∃! γ : F ⟶ F, IsDualCoendAntipode ι F i γ := by
  have hd : IsDinaturalDual ι fun L => ι.map (dualCoendAntipodeTangle L) ≫ i (ᘁL : C) := by
    intro A B f
    have e1 : f ▷ (ᘁB : C) ≫ dualCoendAntipodeTangle B =
        ((β_ A (ᘁB : C)).hom ≫ (ᘁB : C) ◁ leftDualLoop A (β_ A (ᘁA : C)).inv) ≫
          (ᘁB : C) ◁ (ᘁ(ᘁf)) := by
      rw [dualCoendAntipodeTangle, BraidedCategory.braiding_naturality_left_assoc,
        ← MonoidalCategory.whiskerLeft_comp, leftDualLoop_braiding_inv_naturality,
        MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have e2 : A ◁ (ᘁf) ≫ dualCoendAntipodeTangle A =
        ((β_ A (ᘁB : C)).hom ≫ (ᘁB : C) ◁ leftDualLoop A (β_ A (ᘁA : C)).inv) ≫
          (ᘁf) ▷ (ᘁ(ᘁA : C) : C) := by
      rw [dualCoendAntipodeTangle, BraidedCategory.braiding_naturality_right_assoc,
        ← whisker_exchange, Category.assoc]
    show ι.map (f ▷ (ᘁB : C)) ≫ ι.map _ ≫ i _ = ι.map (A ◁ (ᘁf)) ≫ ι.map _ ≫ i _
    rw [← ι.map_comp_assoc, ← ι.map_comp_assoc, e1, e2, ι.map_comp _ ((ᘁB : C) ◁ _),
      ι.map_comp _ ((ᘁf) ▷ _), Category.assoc, Category.assoc]
    exact congrArg (ι.map _ ≫ ·) (h.1 (ᘁf)).symm
  obtain ⟨γ, hγ, hu⟩ := h.2 _ hd
  exact ⟨γ, ⟨h, hγ⟩, fun γ' hγ' => hu γ' hγ'.2⟩

/-- The antipode does not change the counit: if `ε ∘ i_L = p ∘ ev_L` for all `L`, then
`ε ∘ γ = ε`. -/
theorem comp_counit {γ : F ⟶ F} (h : IsDualCoendAntipode ι F i γ) {Z : D} {p : ι.obj (𝟙_ C) ⟶ Z}
    {e : F ⟶ Z} (he : ∀ L : C, i L ≫ e = ι.map (ε_ (ᘁL : C) L) ≫ p) : γ ≫ e = e := by
  refine h.1.hom_ext fun L => ?_
  rw [← Category.assoc, h.2, Category.assoc, he, he, ← ι.map_comp_assoc,
    dualCoendAntipodeTangle_comp_evaluation]

end General

section Convolution

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- The dual of the unit object in the left rigid structure of `C`. -/
@[instance_reducible]
def dualUnit : HasLeftDual (𝟙_ C) :=
  LeftRigidCategory.leftDual _

attribute [local instance] dualUnit

/-- The coevaluation of `L` followed by the crossing and the loop through the inverse crossing is
the coevaluation of `L∨`. -/
theorem coevaluation_comp_braiding_comp_leftDualLoop (L : C) :
    η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) =
      η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) := by
  let P := @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) (ᘁL : C) L _
  have he : @ExactPairing.evaluation C _ _ L (ᘁL : C) P = (β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L :=
    rfl
  have hc : @ExactPairing.coevaluation C _ _ L (ᘁL : C) P =
      η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom := rfl
  have hs := @ExactPairing.coevaluation_evaluation'' C _ _ L (ᘁL : C) P
  rw [he, hc] at hs
  calc η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)
      = 𝟙 _ ⊗≫ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫
          ((λ_ L).inv ≫ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ L) ▷ (ᘁL : C)) ⊗≫
          (ᘁ(ᘁL : C) : C) ◁ (((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        dsimp only [leftDualLoop]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ 𝟙_ C ≫
          ((ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C)) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom)) ⊗≫
          (ᘁ(ᘁL : C) : C) ◁ (((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ⊗≫ (ᘁ(ᘁL : C) : C) ◁
          ((ᘁL : C) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom) ⊗≫
            ((β_ L (ᘁL : C)).inv ≫ ε_ (ᘁL : C) L) ▷ (ᘁL : C)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [hs]
        monoidal

/-- The tangle of the antipode undoes the coevaluation after the braid of the multiplication. -/
theorem coevaluation_comp_antipode_comp_braiding (L : C) :
    η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (α_ (ᘁL : C) L (ᘁL : C)).hom ≫
      (ᘁL : C) ◁ dualCoendAntipodeTangle L ≫
      (β_ (ᘁL : C) ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C))).hom ≫
      (α_ (ᘁL : C) (ᘁ(ᘁL : C) : C) (ᘁL : C)).hom =
    (λ_ (ᘁL : C)).hom ≫ (ρ_ (ᘁL : C)).inv ≫
      (ᘁL : C) ◁ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) := by
  have yb := BraidedCategory.yang_baxter (ᘁL : C) L (ᘁL : C)
  have nat : η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (β_ ((ᘁL : C) ⊗ L) (ᘁL : C)).hom =
      (β_ (𝟙_ C) (ᘁL : C)).hom ≫ (ᘁL : C) ◁ η_ (ᘁL : C) L :=
    BraidedCategory.braiding_naturality_left _ _
  rw [BraidedCategory.braiding_naturality_right_assoc, dualCoendAntipodeTangle,
    BraidedCategory.braiding_tensor_right_hom]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  calc _ = η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ ((α_ (ᘁL : C) L (ᘁL : C)).hom ≫
        ((α_ (ᘁL : C) L (ᘁL : C)).inv ≫ (β_ (ᘁL : C) L).hom ▷ (ᘁL : C) ≫
          (α_ L (ᘁL : C) (ᘁL : C)).hom ≫ L ◁ (β_ (ᘁL : C) (ᘁL : C)).hom ≫
          (α_ L (ᘁL : C) (ᘁL : C)).inv ≫ (β_ L (ᘁL : C)).hom ▷ (ᘁL : C) ≫
          (α_ (ᘁL : C) L (ᘁL : C)).hom)) ≫
        (ᘁL : C) ◁ leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C) := by monoidal
    _ = η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (β_ ((ᘁL : C) ⊗ L) (ᘁL : C)).hom ≫
        (ᘁL : C) ◁ ((β_ (ᘁL : C) L).hom ≫
          leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)) := by
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc] at yb ⊢
      simp [← reassoc_of% yb]
    _ = (β_ (𝟙_ C) (ᘁL : C)).hom ≫ (ᘁL : C) ◁ (η_ (ᘁL : C) L ≫ (β_ (ᘁL : C) L).hom ≫
          leftDualLoop L (β_ L (ᘁL : C)).inv ▷ (ᘁL : C)) := by
      rw [reassoc_of% nat, ← MonoidalCategory.whiskerLeft_comp]
    _ = _ := by
      rw [coevaluation_comp_braiding_comp_leftDualLoop, braiding_tensorUnit_left, Category.assoc]

/-- The morphism `𝟙 ≅ 𝟙 ⊗ 𝟙∨` that gives the unit of the coend. -/
def unitLeg : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) :=
  η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫ (λ_ (ᘁ(𝟙_ C) : C)).inv

/-- The morphism `L ⊗ coev_L ⊗ L∨` from `L ⊗ L∨` to `(L ⊗ L∨) ⊗ (L ⊗ L∨)` that gives the
comultiplication of the coend. -/
def comulLeg (L : C) : L ⊗ (ᘁL : C) ⟶ (L ⊗ (ᘁL : C)) ⊗ (L ⊗ (ᘁL : C)) :=
  L ◁ ((λ_ (ᘁL : C)).inv ≫ η_ (ᘁL : C) L ▷ (ᘁL : C) ≫ (α_ (ᘁL : C) L (ᘁL : C)).hom) ≫
    (α_ L (ᘁL : C) (L ⊗ (ᘁL : C))).inv

omit [BraidedCategory C] in
/-- The transpose of `ev_L` is the coevaluation of `L∨`, up to the dual of the unit object. -/
theorem unit_comp_leftAdjointMate_evaluation (L : C) :
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫ (ᘁ(ε_ (ᘁL : C) L)) =
      η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ≫ (leftDualTensorIso L (ᘁL : C)).inv := by
  apply eq_of_whiskerLeft_comp_evaluation_eq (B := L ⊗ (ᘁL : C))
    (B' := (ᘁ(L ⊗ (ᘁL : C)) : C))
  have hd : (L ⊗ (ᘁL : C)) ◁ (leftDualTensorIso L (ᘁL : C)).inv ≫
      ε_ (ᘁ(L ⊗ (ᘁL : C)) : C) (L ⊗ (ᘁL : C)) =
      𝟙 _ ⊗≫ L ◁ (ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L := by
    have := @leftAdjointMate_comp_evaluation C _ _ (L ⊗ (ᘁL : C)) (L ⊗ (ᘁL : C)) _
      ⟨(ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C)⟩ (𝟙 _)
    simp only [id_whiskerRight, Category.id_comp] at this
    exact this
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hd, leftAdjointMate_comp_evaluation]
  calc (L ⊗ (ᘁL : C)) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
        (L ⊗ (ᘁL : C)) ◁ (ρ_ (ᘁ(𝟙_ C) : C)).hom ≫
          ε_ (ᘁL : C) L ▷ (ᘁ(𝟙_ C) : C) ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)
      = 𝟙 _ ⊗≫ ((L ⊗ (ᘁL : C)) ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫
          ε_ (ᘁL : C) L ▷ ((ᘁ(𝟙_ C) : C) ⊗ 𝟙_ C)) ⊗≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ε_ (ᘁL : C) L ⊗≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ L ◁ ((ᘁL : C) ◁ η_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ⊗≫
          ε_ (ᘁ(ᘁL : C) : C) (ᘁL : C) ▷ (ᘁL : C)) ⊗≫ ε_ (ᘁL : C) L ⊗≫ 𝟙 _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        rw [ExactPairing.coevaluation_evaluation]
        monoidal
    _ = _ := by monoidal

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal] {F : D}
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- The antipode is a right inverse of the identity under the convolution of the coend: on the
component of `L`, `m ∘ (F ⊗ γ) ∘ Δ = η ∘ ε`. -/
theorem comulLeg_comp_antipode_comp_mul {hF : IsDualCoend ι F i}
    {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul ι hF m) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode ι F i γ) (L : C) :
    ι.map (comulLeg L) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ (i L ⊗ₘ (i L ≫ γ)) ≫ m =
      ι.map (ε_ (ᘁL : C) L ≫ unitLeg) ≫ i (𝟙_ C) := by
  have h1 : (i L ⊗ₘ (i L ≫ γ)) = ι.obj (L ⊗ (ᘁL : C)) ◁ ι.map (dualCoendAntipodeTangle L) ≫
      (i L ⊗ₘ i (ᘁL : C)) := by
    rw [hγ.2, whiskerLeft_comp_tensorHom]
  have h2 : comulLeg L ≫ (L ⊗ (ᘁL : C)) ◁ dualCoendAntipodeTangle L ≫
      dualCoendBraidLM L (ᘁL : C) =
      (ρ_ (L ⊗ (ᘁL : C))).inv ≫ (L ⊗ (ᘁL : C)) ◁
        (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom) ≫
          (L ⊗ (ᘁL : C)) ◁ (ᘁ(ε_ (ᘁL : C) L)) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, unit_comp_leftAdjointMate_evaluation]
    calc _ = L ◁ ((λ_ (ᘁL : C)).inv ≫ η_ (ᘁL : C) L ▷ (ᘁL : C) ≫
          (α_ (ᘁL : C) L (ᘁL : C)).hom ≫ (ᘁL : C) ◁ dualCoendAntipodeTangle L ≫
          (β_ (ᘁL : C) ((ᘁL : C) ⊗ (ᘁ(ᘁL : C) : C))).hom ≫
          (α_ (ᘁL : C) (ᘁ(ᘁL : C) : C) (ᘁL : C)).hom) ≫
          (α_ L (ᘁL : C) ((ᘁ(ᘁL : C) : C) ⊗ (ᘁL : C))).inv ≫
          (L ⊗ (ᘁL : C)) ◁ (leftDualTensorIso L (ᘁL : C)).inv := by
          dsimp only [comulLeg, dualCoendBraidLM]
          monoidal
      _ = _ := by
          rw [coevaluation_comp_antipode_comp_braiding]
          monoidal
  have h3 : (ρ_ (L ⊗ (ᘁL : C))).inv ≫ (L ⊗ (ᘁL : C)) ◁
      (η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ (ᘁ(𝟙_ C) : C)).hom) ≫ ε_ (ᘁL : C) L ▷ (ᘁ(𝟙_ C) : C) =
      ε_ (ᘁL : C) L ≫ unitLeg := by
    rw [whisker_exchange]
    dsimp only [unitLeg]
    monoidal
  rw [h1, Category.assoc, (hm L (ᘁL : C)).1, Functor.LaxMonoidal.μ_natural_right_assoc,
    Functor.Monoidal.δ_μ_assoc, ← ι.map_comp_assoc, ← ι.map_comp_assoc, Category.assoc, h2,
    ι.map_comp, ι.map_comp, Category.assoc, Category.assoc]
  show _ ≫ _ ≫ ι.map ((L ⊗ (ᘁL : C)) ◁ (ᘁ(ε_ (ᘁL : C) L))) ≫ i (L ⊗ (ᘁL : C)) = _
  rw [← hF.1 (ε_ (ᘁL : C) L), ← ι.map_comp_assoc, ← ι.map_comp_assoc, Category.assoc, h3]

end Convolution

section PointedModel

open Pointed

attribute [local instance] Pointed.rigidCategory

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In a pointed category the tangle of the antipode has the scalar `1`: the crossing and the
loop through its inverse cancel. -/
theorem scalar_dualCoendAntipodeTangle (L : Pointed b) :
    scalar (dualCoendAntipodeTangle L) = 1 := by
  simp [dualCoendAntipodeTangle, leftDualLoop, ← Units.val_mul]

/-- In modules, the antipode of the coend of a pointed category sends the basis vector of `g` to
that of `-g`. -/
theorem isDualCoendAntipode_fiber :
    IsDualCoendAntipode (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg))
      (ModuleCat.ofHom (Finsupp.lmapDomain R R Neg.neg)) := by
  refine ⟨isDualCoend_fiber, fun L => ModuleCat.hom_ext (LinearMap.ext fun r => ?_)⟩
  show Finsupp.mapDomain Neg.neg (Finsupp.single L.deg r) =
    Finsupp.single (-L.deg) (scalar (dualCoendAntipodeTangle L) • r)
  rw [Finsupp.mapDomain_single, scalar_dualCoendAntipodeTangle, one_smul]

/-- For `ℤ/3` over `ℤ/7` the identity is not the antipode of the coend. -/
theorem not_isDualCoendAntipode_id :
    ¬ IsDualCoendAntipode (fiber bicharThree) (ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) (𝟙 _) := by
  intro h
  have h1 := h.2 (⟨1⟩ : Pointed bicharThree)
  have h2 := congrArg (fun p : ModuleCat.of (ZMod 7) (ZMod 7) ⟶
    ModuleCat.of (ZMod 7) (ZMod 3 →₀ ZMod 7) => p.hom 1 (1 : ZMod 3)) h1
  change Finsupp.single (1 : ZMod 3) (1 : ZMod 7) 1 = Finsupp.single (-1 : ZMod 3)
    (scalar (dualCoendAntipodeTangle (⟨1⟩ : Pointed bicharThree)) • (1 : ZMod 7)) 1 at h2
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h2
  exact absurd h2 (by decide)

end PointedModel

end TensorCat.DualCoendAntipodeSanity
