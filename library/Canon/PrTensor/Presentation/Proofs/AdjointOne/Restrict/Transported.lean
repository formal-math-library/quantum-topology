/-
Comparisons with actions carried along equivalences.
-/
import Canon.Other.Proofs.Lemmas.Category.Linear.Comparison
import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# Comparisons carried along equivalences

Let `Φ : Z ⥤ N` and `Φ' : Z ⥤ N'` be functors into categories with an action and
`θ : Φ ⋙ Ψ ≅ Φ'`. A comparison of `Ψ` at an object `x` carries comparisons of `Φ` at `x` to those
of `Φ'` when they commute with `θ`. This is kept by tensor products, and a morphism read in the
same way by `Φ` and by `Φ'` commutes with such comparisons of `Ψ` when `Φ` is essentially
surjective.

* `BraidedDualizability.AdjointOne.IsTransported`: the condition, with
  `IsTransported.tensor` and `IsTransported.isLeftCompatible`.
* `BraidedDualizability.AdjointOne.exists_leftLinear_transported`: the inverse of a linear
  equivalence followed by a linear functor is linear, carrying one linearity to the other.
* `BraidedDualizability.AdjointOne.isLeftCompatible_δ`, `isLeftCompatible_η`: linearity over a
  restricted action on tensor products and on the unit.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

namespace BraidedDualizability.AdjointOne

open Canon

universe v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Transported

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Z : Type u₂} [Category.{v₂} Z] {N : Type u₃} [Category.{v₃} N]
  {N' : Type u₄} [Category.{v₄} N'] [MonoidalLeftAction X N] [MonoidalLeftAction X N']
  {Φ : Z ⥤ N} {Φ' : Z ⥤ N'} {Ψ : N ⥤ N'}

/-- A comparison of `Ψ` at `x` carries the comparisons of `Φ` to those of `Φ'`. -/
def IsTransported (θ : Φ ⋙ Ψ ≅ Φ') {x : X} {a : Z → Z}
    (ν : ∀ z, x ⊙ₗ Φ.obj z ⟶ Φ.obj (a z)) (ν' : ∀ z, x ⊙ₗ Φ'.obj z ⟶ Φ'.obj (a z))
    (J : ∀ n, x ⊙ₗ Ψ.obj n ⟶ Ψ.obj (x ⊙ₗ n)) : Prop :=
  ∀ z, x ⊴ₗ θ.hom.app z ≫ ν' z = J (Φ.obj z) ≫ Ψ.map (ν z) ≫ θ.hom.app (a z)

namespace IsTransported

variable {θ : Φ ⋙ Ψ ≅ Φ'} {x y : X} {a b : Z → Z}
  {ν : ∀ z, x ⊙ₗ Φ.obj z ⟶ Φ.obj (a z)} {ν' : ∀ z, x ⊙ₗ Φ'.obj z ⟶ Φ'.obj (a z)}
  {J : ∀ n, x ⊙ₗ Ψ.obj n ⟶ Ψ.obj (x ⊙ₗ n)}
  {ρ : ∀ z, y ⊙ₗ Φ.obj z ⟶ Φ.obj (b z)} {ρ' : ∀ z, y ⊙ₗ Φ'.obj z ⟶ Φ'.obj (b z)}
  {J' : ∀ n, y ⊙ₗ Ψ.obj n ⟶ Ψ.obj (y ⊙ₗ n)}

/-- Comparisons carried at two objects are carried at their tensor product. -/
theorem tensor (h : IsTransported θ ν ν' J)
    (hJ : ∀ {n n' : N} (g : n ⟶ n'), x ⊴ₗ Ψ.map g ≫ J n' = J n ≫ Ψ.map (x ⊴ₗ g))
    (h' : IsTransported θ ρ ρ' J') :
    IsTransported θ (a := fun z ↦ a (b z))
      (fun z ↦ (αₗ x y (Φ.obj z)).hom ≫ x ⊴ₗ ρ z ≫ ν (b z))
      (fun z ↦ (αₗ x y (Φ'.obj z)).hom ≫ x ⊴ₗ ρ' z ≫ ν' (b z))
      (leftTensorComparison J J') := fun z ↦ by
  have e : x ⊴ₗ (y ⊴ₗ θ.hom.app z ≫ ρ' z) ≫ ν' (b z) =
      x ⊴ₗ J' (Φ.obj z) ≫ J (y ⊙ₗ Φ.obj z) ≫ Ψ.map (x ⊴ₗ ρ z ≫ ν (b z)) ≫
        θ.hom.app (a (b z)) := by
    rw [h' z, actionHomRight_comp, actionHomRight_comp, Category.assoc, Category.assoc, h (b z),
      reassoc_of% hJ, Functor.map_comp, Category.assoc]
  simp only [leftTensorComparison, MonoidalLeftAction.tensor_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, e, Functor.map_comp_assoc]
  rfl

/-- A morphism read in the same way on both sides commutes with the carried comparisons. -/
theorem isLeftCompatible [Φ.EssSurj] (hρ : ∀ z, IsIso (ρ z)) (h : IsTransported θ ν ν' J)
    (h' : IsTransported θ ρ ρ' J')
    (hJ : ∀ {n n' : N} (g : n ⟶ n'), x ⊴ₗ Ψ.map g ≫ J n' = J n ≫ Ψ.map (x ⊴ₗ g))
    (hJ' : ∀ {n n' : N} (g : n ⟶ n'), y ⊴ₗ Ψ.map g ≫ J' n' = J' n ≫ Ψ.map (y ⊴ₗ g))
    {u : x ⟶ y} {w : ∀ z, a z ⟶ b z} (hu : ∀ z, u ⊵ₗ Φ.obj z ≫ ρ z = ν z ≫ Φ.map (w z))
    (hu' : ∀ z, u ⊵ₗ Φ'.obj z ≫ ρ' z = ν' z ≫ Φ'.map (w z)) :
    IsLeftCompatible J J' u := by
  have e : ∀ z, u ⊵ₗ Ψ.obj (Φ.obj z) ≫ J' (Φ.obj z) =
      J (Φ.obj z) ≫ Ψ.map (u ⊵ₗ Φ.obj z) := fun z ↦ by
    rw [← cancel_mono (Ψ.map (ρ z) ≫ θ.hom.app (b z))]
    simp only [Category.assoc]
    rw [← h' z, ← MonoidalLeftAction.action_exchange_assoc, hu' z, reassoc_of% (h z),
      ← Functor.map_comp_assoc, hu z, Functor.map_comp_assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (θ.hom.naturality (w z)).symm)
  intro n
  let q := Φ.objObjPreimageIso n
  rw [← cancel_epi (x ⊴ₗ Ψ.map q.hom), MonoidalLeftAction.action_exchange_assoc, hJ',
    reassoc_of% (e _), reassoc_of% (hJ q.hom), ← Functor.map_comp,
    ← MonoidalLeftAction.action_exchange, Functor.map_comp]

end IsTransported

end Transported

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : Type u} [Category.{v} Z]
  {N : Type u} [Category.{v} N] {N' : Type u} [Category.{v} N']
  [MonoidalLeftAction C Z] [MonoidalLeftAction C N] [MonoidalLeftAction C N']
  (Φ : Z ⥤ N) [Φ.IsEquivalence] (Φ' : Z ⥤ N')

/-- The isomorphism from `Φ` followed by its inverse and `Φ'` to `Φ'`. -/
noncomputable def inverseCompIso : Φ ⋙ Φ.asEquivalence.inverse ⋙ Φ' ≅ Φ' :=
  NatIso.ofComponents (fun z ↦ Φ'.mapIso (Φ.asEquivalence.unitIso.app z).symm) fun f ↦
    ((Φ'.map_comp _ _).symm.trans
      (congrArg Φ'.map (Φ.asEquivalence.unitInv.naturality f))).trans (Φ'.map_comp _ _)

/-- The inverse of a linear equivalence followed by a linear functor is linear, and carries the
comparisons of the first to those of the second. -/
theorem exists_leftLinear_transported (hΦ : Φ.LeftLinear C) (hΦ' : Φ'.LeftLinear C) :
    ∃ μ : (Φ.asEquivalence.inverse ⋙ Φ').LeftLinear C, ∀ c : C,
      letI := μ
      IsTransported (inverseCompIso Φ Φ') (a := fun z ↦ c ⊙ₗ z)
        (fun z ↦ μₗ Φ c z) (fun z ↦ μₗ Φ' c z)
        (fun n ↦ μₗ (Φ.asEquivalence.inverse ⋙ Φ') c n) := by
  let := hΦ'
  let : Φ.asEquivalence.functor.LeftLinear C := hΦ
  let := TensorCat.inverseLeftLinear (C := C) Φ.asEquivalence
  refine ⟨TensorCat.leftLinearComp Φ.asEquivalence.inverse Φ', fun c z ↦ ?_⟩
  let e := Φ.asEquivalence
  change c ⊴ₗ Φ'.map (e.unitInv.app z) ≫ μₗ Φ' c z =
    (μₗ Φ' c (e.inverse.obj (e.functor.obj z)) ≫
      Φ'.map (μₗ e.inverse c (e.functor.obj z))) ≫
        Φ'.map (e.inverse.map (μₗ e.functor c z)) ≫ Φ'.map (e.unitInv.app (c ⊙ₗ z))
  have h := TensorCat.unit_comp_map_δₗ_comp_δₗ_inverse e c z
  have h' : c ⊴ₗ e.unitInv.app z = μₗ e.inverse c (e.functor.obj z) ≫
      e.inverse.map (μₗ e.functor c z) ≫ e.unitInv.app (c ⊙ₗ z) := by
    have : IsIso (c ⊴ₗ e.unit.app z) := inferInstance
    rw [← cancel_epi (c ⊴ₗ e.unit.app z), ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, ← h]
    simp only [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc]
    rw [← e.inverse.map_comp_assoc, Functor.LeftLinear.δₗ_comp_μₗ, e.inverse.map_id,
      Category.id_comp]
    exact (e.unitIso.hom_inv_id_app (c ⊙ₗ z)).symm
  refine (μₗ_naturality_right Φ' c (e.unitInv.app z)).trans ?_
  refine (congrArg (fun q ↦ _ ≫ Φ'.map q) h').trans ?_
  simp only [Functor.map_comp, Category.assoc]
  rfl

end Linear

section Restricted

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {X : Type u₂} [Category.{v₂} X] [MonoidalCategory X] (F : A ⥤ X) [F.Monoidal]
  {Z : Type u₃} [Category.{v₃} Z] {Z' : Type u₄} [Category.{v₄} Z'] {H : Z ⥤ Z'}
  [MonoidalLeftAction X Z] [MonoidalLeftAction X Z']

/-- The comparisons of a functor linear over a restricted action commute with the comultiplication
of the restricting functor. -/
theorem isLeftCompatible_δ
    (r : letI := restrictLeftAction F Z; letI := restrictLeftAction F Z'; H.LeftLinear A)
    (a b : A) :
    letI := restrictLeftAction F Z
    letI := restrictLeftAction F Z'
    letI := r
    IsLeftCompatible (X := X) (fun z ↦ μₗ H (a ⊗ b) z)
      (leftTensorComparison (X := X) (x := F.obj a) (y := F.obj b) (fun z ↦ μₗ H a z)
        (fun z ↦ μₗ H b z))
      (δ F a b) := fun z ↦ by
  let _ := restrictLeftAction F Z
  let _ := restrictLeftAction F Z'
  let _ := r
  have h : μₗ H (a ⊗ b) z ≫ H.map (MonoidalLeftAction.actionHomLeft (C := X) (δ F a b) z ≫
        (MonoidalLeftAction.actionAssocIso (C := X) (F.obj a) (F.obj b) z).hom) =
      (MonoidalLeftAction.actionHomLeft (C := X) (δ F a b) (H.obj z) ≫
        (MonoidalLeftAction.actionAssocIso (C := X) (F.obj a) (F.obj b) (H.obj z)).hom) ≫
          MonoidalLeftAction.actionHomRight (C := X) (F.obj a) (μₗ H b z) ≫
            μₗ H a ((b ⊙ₗ z : Z)) :=
    μₗ_associativity H a b z
  rw [← cancel_mono (H.map
    (MonoidalLeftAction.actionAssocIso (C := X) (F.obj a) (F.obj b) z).hom)]
  simp only [leftTensorComparison, Category.assoc]
  rw [← H.map_comp (MonoidalLeftAction.actionHomLeft (C := X) _ z)]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))).trans
    ((Category.assoc _ _ _).symm.trans h.symm)
  exact (congrArg (_ ≫ ·) (Iso.map_inv_hom_id
    (MonoidalLeftAction.actionAssocIso (C := X) _ _ z) H)).trans (Category.comp_id _)

/-- The comparisons of a functor linear over a restricted action commute with the counit of the
restricting functor. -/
theorem isLeftCompatible_η
    (r : letI := restrictLeftAction F Z; letI := restrictLeftAction F Z'; H.LeftLinear A) :
    letI := restrictLeftAction F Z
    letI := restrictLeftAction F Z'
    letI := r
    IsLeftCompatible (X := X) (fun z ↦ μₗ H (𝟙_ A) z)
      (fun z ↦ (MonoidalLeftAction.actionUnitIso (C := X) (H.obj z)).hom ≫
        H.map (MonoidalLeftAction.actionUnitIso (C := X) z).inv)
      (η F) := fun z ↦ by
  let _ := restrictLeftAction F Z
  let _ := restrictLeftAction F Z'
  let _ := r
  have h : MonoidalLeftAction.actionHomLeft (C := X) (η F) (H.obj z) ≫
        (MonoidalLeftAction.actionUnitIso (C := X) (H.obj z)).hom =
      μₗ H (𝟙_ A) z ≫ H.map (MonoidalLeftAction.actionHomLeft (C := X) (η F) z ≫
        (MonoidalLeftAction.actionUnitIso (C := X) z).hom) :=
    μₗ_unitality (C := A) H z
  rw [← Category.assoc, h, Category.assoc, ← H.map_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Restricted

end BraidedDualizability.AdjointOne
