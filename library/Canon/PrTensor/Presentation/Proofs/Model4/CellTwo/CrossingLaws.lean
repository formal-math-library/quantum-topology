import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CodedCrossing

/-!
# The laws of crossings and their behaviour on codes

A crossing of a bimodule category may be compatible with the left action through an exchange on
the first acting category, with the right action through one on the second, and with a tensor
product of acting objects. These are the three conditions of a centered structure at fixed
objects. They are reflected by faithful bimodule functors that carry crossings and pass to
restrictions of the acting categories, so they hold for crossings moved to codes.

## Main definitions

* `BraidedDualizability.BrTensModel.CrossesLeft`, `BraidedDualizability.BrTensModel.CrossesRight`:
  compatibility with the two actions.
* `BraidedDualizability.BrTensModel.CrossesTensor`: compatibility with a tensor product.

## Main results

* `CrossesLeft.of_carriesCrossing`, `CrossesLeft.restrict`, and the same for the other two laws.

-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe w v u u₁ u₂ u₃ u₄ u₅

section Laws

variable (k : Type w) [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- A crossing is compatible with the left action through an exchange of `c`: past `x ⊙ₗ m` it is
the exchange with `x` followed by the crossing of `m`. -/
def CrossesLeft {c : C} {d : D} (η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d)
    (Λ : ∀ x : C, c ⊗ x ≅ x ⊗ c) : Prop :=
  ∀ (x : C) (m : M), η (x ⊙ₗ m) = (αₗ c x m).inv ≫ (Λ x).hom ⊵ₗ m ≫ (αₗ x c m).hom ≫
    x ⊴ₗ η m ≫ (BimoduleCategory.middle k x m d).inv

/-- A crossing is compatible with the right action through an exchange of `d`: past `m ⊙ᵣ y` it
is the crossing of `m` followed by the exchange with `y`. -/
def CrossesRight {c : C} {d : D} (η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d)
    (Ρ : ∀ y : D, d ⊗ y ≅ y ⊗ d) : Prop :=
  ∀ (m : M) (y : D), η (m ⊙ᵣ y) = (BimoduleCategory.middle k c m y).inv ≫
    η m ⊵ᵣ y ≫ (αᵣ m d y).inv ≫ m ⊴ᵣ (Ρ y).hom ≫ (αᵣ m y d).hom

/-- Morphisms out of tensor products of acting objects carry two crossings, the second made
first, to a third. -/
def CrossesTensor {c c' c'' : C} {d d' d'' : D} (η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d)
    (η' : ∀ m : M, c' ⊙ₗ m ⟶ m ⊙ᵣ d') (η'' : ∀ m : M, c'' ⊙ₗ m ⟶ m ⊙ᵣ d'')
    (f : c ⊗ c' ⟶ c'') (g : d ⊗ d' ⟶ d'') : Prop :=
  ∀ m : M, f ⊵ₗ m ≫ η'' m = (αₗ c c' m).hom ≫ c ⊴ₗ η' m ≫
    (BimoduleCategory.middle k c m d').inv ≫ η m ⊵ᵣ d' ≫ (αᵣ m d d').inv ≫ m ⊴ᵣ g

end Laws

section Reflect

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₄} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {F : BimoduleFunctor k C D M N} [F.toFunctor.Faithful]
  {c c' c'' : C} {d d' d'' : D}

/-- A faithful functor that carries crossings reflects compatibility with the left action. -/
theorem CrossesLeft.of_carriesCrossing {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {η' : ∀ n : N, c ⊙ₗ n ⟶ n ⊙ᵣ d} (hF : CarriesCrossing F η η')
    (nat : ∀ {n n' : N} (g : n ⟶ n'), c ⊴ₗ g ≫ η' n' = η' n ≫ g ⊵ᵣ d)
    {Λ : ∀ x : C, c ⊗ x ≅ x ⊗ c} (h : CrossesLeft k η' Λ) : CrossesLeft k η Λ := fun x m ↦ by
  refine F.toFunctor.map_injective ?_
  rw [← cancel_epi (μₗ F.toFunctor c (x ⊙ₗ m)), hF,
    ← cancel_epi (c ⊴ₗ μₗ F.toFunctor x m), reassoc_of% (nat (μₗ F.toFunctor x m)), h]
  have hmid : x ⊴ₗ μᵣ F.toFunctor m d ≫ μₗ F.toFunctor x (m ⊙ᵣ d) ≫
        F.toFunctor.map (BimoduleCategory.middle k x m d).inv =
      (BimoduleCategory.middle k x (F.toFunctor.obj m) d).inv ≫
        μₗ F.toFunctor x m ⊵ᵣ d ≫ μᵣ F.toFunctor (x ⊙ₗ m) d := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (F.μ_middle x m d), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hassoc : (αₗ c x (F.toFunctor.obj m)).inv ≫ μₗ F.toFunctor (c ⊗ x) m =
      c ⊴ₗ μₗ F.toFunctor x m ≫ μₗ F.toFunctor c (x ⊙ₗ m) ≫
        F.toFunctor.map (αₗ c x m).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (μₗ_associativity F.toFunctor c x m),
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hassoc, ← μₗ_naturality_left_assoc, μₗ_associativity_assoc,
    ← μₗ_naturality_right_assoc, ← hmid,
    ← MonoidalLeftAction.actionHomRight_comp_assoc x (μₗ F.toFunctor c m), hF,
    MonoidalLeftAction.actionHomRight_comp_assoc]

/-- A faithful functor that carries crossings reflects compatibility with the right action. -/
theorem CrossesRight.of_carriesCrossing {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {η' : ∀ n : N, c ⊙ₗ n ⟶ n ⊙ᵣ d} (hF : CarriesCrossing F η η')
    (nat : ∀ {n n' : N} (g : n ⟶ n'), c ⊴ₗ g ≫ η' n' = η' n ≫ g ⊵ᵣ d)
    {Ρ : ∀ y : D, d ⊗ y ≅ y ⊗ d} (h : CrossesRight k η' Ρ) : CrossesRight k η Ρ := fun m y ↦ by
  refine F.toFunctor.map_injective ?_
  rw [← cancel_epi (μₗ F.toFunctor c (m ⊙ᵣ y)), hF,
    ← cancel_epi (c ⊴ₗ μᵣ F.toFunctor m y), reassoc_of% (nat (μᵣ F.toFunctor m y)), h]
  have hmid : c ⊴ₗ μᵣ F.toFunctor m y ≫ μₗ F.toFunctor c (m ⊙ᵣ y) ≫
        F.toFunctor.map (BimoduleCategory.middle k c m y).inv =
      (BimoduleCategory.middle k c (F.toFunctor.obj m) y).inv ≫
        μₗ F.toFunctor c m ⊵ᵣ y ≫ μᵣ F.toFunctor (c ⊙ₗ m) y := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (F.μ_middle c m y), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hassoc : μᵣ F.toFunctor m d ⊵ᵣ y ≫ μᵣ F.toFunctor (m ⊙ᵣ d) y ≫
        F.toFunctor.map (αᵣ m d y).inv =
      (αᵣ (F.toFunctor.obj m) d y).inv ≫ μᵣ F.toFunctor m (d ⊗ y) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (μᵣ_associativity F.toFunctor m d y), ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hmid, ← μᵣ_naturality_left_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc (μₗ F.toFunctor c m), hF,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hassoc,
    ← μᵣ_naturality_right_assoc, μᵣ_associativity]

/-- A faithful functor that carries crossings reflects compatibility with tensor products. -/
theorem CrossesTensor.of_carriesCrossing {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {η' : ∀ m : M, c' ⊙ₗ m ⟶ m ⊙ᵣ d'} {η'' : ∀ m : M, c'' ⊙ₗ m ⟶ m ⊙ᵣ d''}
    {θ : ∀ n : N, c ⊙ₗ n ⟶ n ⊙ᵣ d} {θ' : ∀ n : N, c' ⊙ₗ n ⟶ n ⊙ᵣ d'}
    {θ'' : ∀ n : N, c'' ⊙ₗ n ⟶ n ⊙ᵣ d''} (hF : CarriesCrossing F η θ)
    (hF' : CarriesCrossing F η' θ') (hF'' : CarriesCrossing F η'' θ'')
    {f : c ⊗ c' ⟶ c''} {g : d ⊗ d' ⟶ d''} (h : CrossesTensor k θ θ' θ'' f g) :
    CrossesTensor k η η' η'' f g := fun m ↦ by
  refine F.toFunctor.map_injective ?_
  rw [← cancel_epi (μₗ F.toFunctor (c ⊗ c') m)]
  have hmid : c ⊴ₗ μᵣ F.toFunctor m d' ≫ μₗ F.toFunctor c (m ⊙ᵣ d') ≫
        F.toFunctor.map (BimoduleCategory.middle k c m d').inv =
      (BimoduleCategory.middle k c (F.toFunctor.obj m) d').inv ≫
        μₗ F.toFunctor c m ⊵ᵣ d' ≫ μᵣ F.toFunctor (c ⊙ₗ m) d' := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (F.μ_middle c m d'), ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have hassoc : μᵣ F.toFunctor m d ⊵ᵣ d' ≫ μᵣ F.toFunctor (m ⊙ᵣ d) d' ≫
        F.toFunctor.map (αᵣ m d d').inv =
      (αᵣ (F.toFunctor.obj m) d d').inv ≫ μᵣ F.toFunctor m (d ⊗ d') := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (μᵣ_associativity F.toFunctor m d d'),
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Functor.map_comp]
  rw [← μₗ_naturality_left_assoc, hF'', reassoc_of% (h (F.toFunctor.obj m)),
    μₗ_associativity_assoc, ← μₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc c (μₗ F.toFunctor c' m), hF',
    MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% hmid,
    ← μᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc
      (μₗ F.toFunctor c m), hF, MonoidalRightAction.comp_actionHomLeft_assoc,
    reassoc_of% hassoc, μᵣ_naturality_right]

end Reflect

section Restrict

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {C₀ : Type u₄} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear k C₀]
  {D₀ : Type u₅} [Category.{v} D₀] [MonoidalCategory D₀] [Preadditive D₀] [Linear k D₀]
  (J : C₀ ⥤ C) [J.Monoidal] (K : D₀ ⥤ D) [K.Monoidal]
  (hJ : IsRightExactLinear k J) (hK : IsRightExactLinear k K)
  {c c' c'' : C} {d d' d'' : D} {c₀ c₀' c₀'' : C₀} {d₀ d₀' d₀'' : D₀}
  (i : J.obj c₀ ≅ c) (j : K.obj d₀ ≅ d)

/-- Compatibility with the left action passes to restricted actions. -/
theorem CrossesLeft.restrict {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {Λ : ∀ x : C, c ⊗ x ≅ x ⊗ c} (h : CrossesLeft k η Λ) {Λ₀ : ∀ x : C₀, c₀ ⊗ x ≅ x ⊗ c₀}
    (hΛ : ∀ x : C₀, J.map (Λ₀ x).hom = δ J c₀ x ≫ i.hom ▷ J.obj x ≫ (Λ (J.obj x)).hom ≫
      J.obj x ◁ i.inv ≫ μ J x c₀) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    CrossesLeft k (c := c₀) (d := d₀)
      (fun m ↦ (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv : J.obj c₀ ⊙ₗ m ⟶ m ⊙ᵣ K.obj d₀)) Λ₀ := by
  intro x m
  change i.hom ⊵ₗ (J.obj x ⊙ₗ m) ≫ η (J.obj x ⊙ₗ m) ≫ (J.obj x ⊙ₗ m) ⊴ᵣ j.inv =
    ((αₗ (J.obj c₀) (J.obj x) m).inv ≫ μ J c₀ x ⊵ₗ m) ≫ J.map (Λ₀ x).hom ⊵ₗ m ≫
      (δ J x c₀ ⊵ₗ m ≫ (αₗ (J.obj x) (J.obj c₀) m).hom) ≫
        J.obj x ⊴ₗ (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv) ≫
          (BimoduleCategory.middle k (J.obj x) m (K.obj d₀)).inv
  have hmid : J.obj x ⊴ₗ (m ⊴ᵣ j.inv) ≫ (BimoduleCategory.middle k (J.obj x) m (K.obj d₀)).inv =
      (BimoduleCategory.middle k (J.obj x) m d).inv ≫ (J.obj x ⊙ₗ m) ⊴ᵣ j.inv := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_right]
  have e : μ J c₀ x ≫ J.map (Λ₀ x).hom ≫ δ J x c₀ =
      i.hom ▷ J.obj x ≫ (Λ (J.obj x)).hom ≫ J.obj x ◁ i.inv := by
    rw [hΛ]
    simp
  have e' := congrArg (· ⊵ₗ m) e
  simp only [MonoidalLeftAction.comp_actionHomLeft] at e'
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have hi : J.obj x ⊴ₗ (i.inv ⊵ₗ m) ≫ J.obj x ⊴ₗ (i.hom ⊵ₗ m) = 𝟙 _ := by
    simp [← MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% e', hmid, reassoc_of% (h (J.obj x) m)]
  simp [reassoc_of% hi]

/-- Compatibility with the right action passes to restricted actions. -/
theorem CrossesRight.restrict {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {Ρ : ∀ y : D, d ⊗ y ≅ y ⊗ d} (h : CrossesRight k η Ρ) {Ρ₀ : ∀ y : D₀, d₀ ⊗ y ≅ y ⊗ d₀}
    (hΡ : ∀ y : D₀, K.map (Ρ₀ y).hom = δ K d₀ y ≫ j.hom ▷ K.obj y ≫ (Ρ (K.obj y)).hom ≫
      K.obj y ◁ j.inv ≫ μ K y d₀) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    CrossesRight k (c := c₀) (d := d₀)
      (fun m ↦ (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv : J.obj c₀ ⊙ₗ m ⟶ m ⊙ᵣ K.obj d₀)) Ρ₀ := by
  intro m y
  change i.hom ⊵ₗ (m ⊙ᵣ K.obj y) ≫ η (m ⊙ᵣ K.obj y) ≫ (m ⊙ᵣ K.obj y) ⊴ᵣ j.inv =
    (BimoduleCategory.middle k (J.obj c₀) m (K.obj y)).inv ≫
      (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv) ⊵ᵣ K.obj y ≫
        ((αᵣ m (K.obj d₀) (K.obj y)).inv ≫ m ⊴ᵣ μ K d₀ y) ≫ m ⊴ᵣ K.map (Ρ₀ y).hom ≫
          m ⊴ᵣ δ K y d₀ ≫ (αᵣ m (K.obj y) (K.obj d₀)).hom
  have hmid : i.hom ⊵ₗ (m ⊙ᵣ K.obj y) ≫ (BimoduleCategory.middle k c m (K.obj y)).inv =
      (BimoduleCategory.middle k (J.obj c₀) m (K.obj y)).inv ≫ (i.hom ⊵ₗ m) ⊵ᵣ K.obj y := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_left]
  have e : μ K d₀ y ≫ K.map (Ρ₀ y).hom ≫ δ K y d₀ =
      j.hom ▷ K.obj y ≫ (Ρ (K.obj y)).hom ≫ K.obj y ◁ j.inv := by
    rw [hΡ]
    simp
  have e' := congrArg (m ⊴ᵣ ·) e
  simp only [MonoidalRightAction.actionHomRight_comp] at e'
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have hj : (m ⊴ᵣ j.inv) ⊵ᵣ K.obj y ≫ (m ⊴ᵣ j.hom) ⊵ᵣ K.obj y = 𝟙 _ := by
    simp [← MonoidalRightAction.comp_actionHomLeft]
  rw [reassoc_of% e', reassoc_of% (h m (K.obj y)), reassoc_of% hmid]
  simp [reassoc_of% hj]

/-- Compatibility with tensor products passes to restricted actions. -/
theorem CrossesTensor.restrict {η : ∀ m : M, c ⊙ₗ m ⟶ m ⊙ᵣ d}
    {η' : ∀ m : M, c' ⊙ₗ m ⟶ m ⊙ᵣ d'} {η'' : ∀ m : M, c'' ⊙ₗ m ⟶ m ⊙ᵣ d''}
    {f : c ⊗ c' ⟶ c''} {g : d ⊗ d' ⟶ d''} (h : CrossesTensor k η η' η'' f g)
    (i' : J.obj c₀' ≅ c') (j' : K.obj d₀' ≅ d') (i'' : J.obj c₀'' ≅ c'')
    (j'' : K.obj d₀'' ≅ d'') {f₀ : c₀ ⊗ c₀' ⟶ c₀''} {g₀ : d₀ ⊗ d₀' ⟶ d₀''}
    (hf : μ J c₀ c₀' ≫ J.map f₀ ≫ i''.hom = (i.hom ⊗ₘ i'.hom) ≫ f)
    (hg : μ K d₀ d₀' ≫ K.map g₀ ≫ j''.hom = (j.hom ⊗ₘ j'.hom) ≫ g) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    CrossesTensor k (c := c₀) (c' := c₀') (c'' := c₀'') (d := d₀) (d' := d₀') (d'' := d₀'')
      (fun m ↦ (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv : J.obj c₀ ⊙ₗ m ⟶ m ⊙ᵣ K.obj d₀))
      (fun m ↦ (i'.hom ⊵ₗ m ≫ η' m ≫ m ⊴ᵣ j'.inv : J.obj c₀' ⊙ₗ m ⟶ m ⊙ᵣ K.obj d₀'))
      (fun m ↦ (i''.hom ⊵ₗ m ≫ η'' m ≫ m ⊴ᵣ j''.inv : J.obj c₀'' ⊙ₗ m ⟶ m ⊙ᵣ K.obj d₀''))
      f₀ g₀ := by
  intro m
  change J.map f₀ ⊵ₗ m ≫ i''.hom ⊵ₗ m ≫ η'' m ≫ m ⊴ᵣ j''.inv =
    (δ J c₀ c₀' ⊵ₗ m ≫ (αₗ (J.obj c₀) (J.obj c₀') m).hom) ≫
      J.obj c₀ ⊴ₗ (i'.hom ⊵ₗ m ≫ η' m ≫ m ⊴ᵣ j'.inv) ≫
        (BimoduleCategory.middle k (J.obj c₀) m (K.obj d₀')).inv ≫
          (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv) ⊵ᵣ K.obj d₀' ≫
            ((αᵣ m (K.obj d₀) (K.obj d₀')).inv ≫ m ⊴ᵣ μ K d₀ d₀') ≫ m ⊴ᵣ K.map g₀
  have hf' : J.map f₀ ≫ i''.hom = δ J c₀ c₀' ≫ (i.hom ⊗ₘ i'.hom) ≫ f := by
    rw [← hf]
    simp
  have hg' : μ K d₀ d₀' ≫ K.map g₀ = (j.hom ⊗ₘ j'.hom) ≫ g ≫ j''.inv := by
    rw [← reassoc_of% hg]
    simp
  have hmid : J.obj c₀ ⊴ₗ (m ⊴ᵣ j'.inv) ≫
        (BimoduleCategory.middle k (J.obj c₀) m (K.obj d₀')).inv =
      (BimoduleCategory.middle k (J.obj c₀) m d').inv ≫ (J.obj c₀ ⊙ₗ m) ⊴ᵣ j'.inv := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_right]
  have hmid' : i.hom ⊵ₗ (m ⊙ᵣ d') ≫ (BimoduleCategory.middle k c m d').inv =
      (BimoduleCategory.middle k (J.obj c₀) m d').inv ≫ (i.hom ⊵ₗ m) ⊵ᵣ d' := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq,
      BimoduleCategory.middle_naturality_left]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hf',
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% (h m)]
  simp only [← MonoidalRightAction.actionHomRight_comp, hg']
  simp only [MonoidalRightAction.actionHomRight_comp]
  simp [MonoidalCategory.tensorHom_def', MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, reassoc_of% hmid]
  have hL : (αₗ (J.obj c₀) c' m).inv ≫ (i.hom ▷ c') ⊵ₗ m ≫ (αₗ c c' m).hom =
      i.hom ⊵ₗ (c' ⊙ₗ m) := by
    simp
  have hR : (αᵣ m (K.obj d₀) (K.obj d₀')).inv ≫ m ⊴ᵣ (K.obj d₀ ◁ j'.hom) ≫
      (αᵣ m (K.obj d₀) d').hom = (m ⊙ᵣ K.obj d₀) ⊴ᵣ j'.hom := by
    simp
  have hj : (J.obj c₀ ⊙ₗ m) ⊴ᵣ j'.inv ≫ (i.hom ⊵ₗ m) ⊵ᵣ K.obj d₀' ≫
        η m ⊵ᵣ K.obj d₀' ≫ (m ⊴ᵣ j.inv) ⊵ᵣ K.obj d₀' ≫
          (m ⊙ᵣ K.obj d₀) ⊴ᵣ j'.hom ≫ (m ⊴ᵣ j.hom) ⊵ᵣ d' =
      (i.hom ⊵ₗ m) ⊵ᵣ d' ≫ η m ⊵ᵣ d' := by
    have hx := MonoidalRightAction.action_exchange
      (i.hom ⊵ₗ m ≫ η m ≫ m ⊴ᵣ j.inv) j'.inv
    simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc] at hx
    rw [reassoc_of% hx, ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.id_comp,
      ← MonoidalRightAction.comp_actionHomLeft (m ⊴ᵣ j.inv),
      ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id]
    simp
  rw [reassoc_of% hL, reassoc_of% hR, ← MonoidalLeftAction.action_exchange_assoc,
    reassoc_of% hmid', reassoc_of% hj]

end Restrict

end BraidedDualizability.BrTensModel

end
