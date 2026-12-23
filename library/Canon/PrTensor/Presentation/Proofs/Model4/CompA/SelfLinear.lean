import Canon.Other.Proofs.Category.RestrictedAction
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.RestrictedRight

/-!
# Monoidal equivalences, linear for tensoring

A monoidal functor is linear over its source for tensoring on either side, the target being acted
on along the functor. So is a monoidal quasi-inverse of it, and the two comparisons with the
identities are linear.

## Main definitions

* `BraidedDualizability.BrTensModel.selfRightLinear`,
  `BraidedDualizability.BrTensModel.selfLeftLinear`: the functor.
* `BraidedDualizability.BrTensModel.selfRightLinearBack`,
  `BraidedDualizability.BrTensModel.selfLeftLinearBack`: the quasi-inverse.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ u₁ u₂

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction

variable {T' : Type u₁} [Category.{v₁} T'] [MonoidalCategory T'] {T : Type u₂} [Category.{v₂} T]
  [MonoidalCategory T] (D : T' ⥤ T) [D.Monoidal]

/-- A monoidal functor is linear for tensoring on the right. -/
@[instance_reducible]
def selfRightLinear :
    letI := restrictRightAction D T
    D.RightLinear T' :=
  letI := restrictRightAction D T
  rightLinearOfIso (fun m c ↦ Functor.Monoidal.μIso D m c)
    (fun m {c c'} f ↦ μ_natural_right D m f)
    (fun {m m'} f c ↦ μ_natural_left D f c)
    (fun m c c' ↦ by
      change μ D m (c ⊗ c') ≫ D.map (α_ m c c').inv =
        (D.obj m ◁ δ D c c' ≫ (α_ (D.obj m) (D.obj c) (D.obj c')).inv) ≫
          μ D m c ▷ D.obj c' ≫ μ D (m ⊗ c) c'
      rw [← cancel_mono (D.map (α_ m c c').hom)]
      simp [← MonoidalCategory.whiskerLeft_comp_assoc])
    (fun m ↦ by
      change D.obj m ◁ η D ≫ (ρ_ (D.obj m)).hom = μ D m (𝟙_ T') ≫ D.map (ρ_ m).hom
      simp)

/-- A monoidal functor is linear for tensoring on the left. -/
@[instance_reducible]
def selfLeftLinear :
    letI := restrictLeftAction D T
    D.LeftLinear T' :=
  letI := restrictLeftAction D T
  leftLinearOfIso (fun c m ↦ Functor.Monoidal.μIso D c m)
    (fun {c c'} f m ↦ μ_natural_left D f m)
    (fun c {m m'} f ↦ μ_natural_right D c f)
    (fun c c' m ↦ by
      change μ D (c ⊗ c') m ≫ D.map (α_ c c' m).hom =
        (δ D c c' ▷ D.obj m ≫ (α_ (D.obj c) (D.obj c') (D.obj m)).hom) ≫
          D.obj c ◁ μ D c' m ≫ μ D c (c' ⊗ m)
      rw [Category.assoc, ← Functor.LaxMonoidal.associativity (F := D) c c' m,
        ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, MonoidalCategory.id_whiskerRight,
        Category.id_comp])
    (fun m ↦ by
      change η D ▷ D.obj m ≫ (λ_ (D.obj m)).hom = μ D (𝟙_ T') m ≫ D.map (λ_ m).hom
      simp)

variable {D} {E : T ⥤ T'} [E.Monoidal] (ν : D ⋙ E ≅ 𝟭 T') [NatTrans.IsMonoidal ν.hom]

/-- The inverse comparison carries a tensor product to the tensor product. -/
theorem inv_app_map_δ (c c' : T') :
    ν.inv.app (c ⊗ c') ≫ E.map (δ D c c') =
      (ν.inv.app c ⊗ₘ ν.inv.app c') ≫ μ E (D.obj c) (D.obj c') := by
  have h := inv_app_δ ν c c'
  simp only [Functor.id_obj, Functor.OplaxMonoidal.id_δ, Category.id_comp] at h
  rw [← h]
  simp

/-- The inverse comparison carries the unit to the unit. -/
theorem inv_app_map_η : ν.inv.app (𝟙_ T') ≫ E.map (η D) = ε E := by
  have h := inv_app_η ν
  simp only [Functor.OplaxMonoidal.id_η] at h
  rw [← cancel_mono (η E), Category.assoc, h, Functor.Monoidal.ε_η]
  rfl

/-- A monoidal quasi-inverse is linear for tensoring on the right. -/
@[instance_reducible]
def selfRightLinearBack :
    letI := restrictRightAction D T
    E.RightLinear T' :=
  letI := restrictRightAction D T
  rightLinearOfIso
    (fun x c ↦ whiskerLeftIso (E.obj x) (ν.app c).symm ≪≫ Functor.Monoidal.μIso E x (D.obj c))
    (fun x {c c'} f ↦ by
      change E.obj x ◁ f ≫ E.obj x ◁ ν.inv.app c' ≫ μ E x (D.obj c') =
        (E.obj x ◁ ν.inv.app c ≫ μ E x (D.obj c)) ≫ E.map (x ◁ D.map f)
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← μ_natural_right,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      exact congrArg (fun t ↦ _ ◁ t ≫ _) (ν.inv.naturality f))
    (fun {x x'} f c ↦ by
      change E.map f ▷ c ≫ E.obj x' ◁ ν.inv.app c ≫ μ E x' (D.obj c) =
        (E.obj x ◁ ν.inv.app c ≫ μ E x (D.obj c)) ≫ E.map (f ▷ D.obj c)
      rw [Category.assoc, ← μ_natural_left, ← whisker_exchange_assoc]
      rfl)
    (fun x c c' ↦ by
      change (E.obj x ◁ ν.inv.app (c ⊗ c') ≫ μ E x (D.obj (c ⊗ c'))) ≫
          E.map (x ◁ δ D c c' ≫ (α_ x (D.obj c) (D.obj c')).inv) =
        (α_ (E.obj x) c c').inv ≫ (E.obj x ◁ ν.inv.app c ≫ μ E x (D.obj c)) ▷ c' ≫
          E.obj (x ⊗ D.obj c) ◁ ν.inv.app c' ≫ μ E (x ⊗ D.obj c) (D.obj c')
      rw [E.map_comp, Category.assoc, ← μ_natural_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, inv_app_map_δ, tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
      rw [← cancel_epi (α_ (E.obj x) c c').hom]
      simp
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc])
    (fun x ↦ by
      change (ρ_ (E.obj x)).hom = (E.obj x ◁ ν.inv.app (𝟙_ T') ≫ μ E x (D.obj (𝟙_ T'))) ≫
        E.map (x ◁ η D ≫ (ρ_ x).hom)
      rw [E.map_comp, Category.assoc, ← μ_natural_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, inv_app_map_η]
      simp)

/-- A monoidal quasi-inverse is linear for tensoring on the left. -/
@[instance_reducible]
def selfLeftLinearBack :
    letI := restrictLeftAction D T
    E.LeftLinear T' :=
  letI := restrictLeftAction D T
  leftLinearOfIso
    (fun c x ↦ whiskerRightIso (ν.app c).symm (E.obj x) ≪≫ Functor.Monoidal.μIso E (D.obj c) x)
    (fun {c c'} f x ↦ by
      change f ▷ E.obj x ≫ ν.inv.app c' ▷ E.obj x ≫ μ E (D.obj c') x =
        (ν.inv.app c ▷ E.obj x ≫ μ E (D.obj c) x) ≫ E.map (D.map f ▷ x)
      rw [← comp_whiskerRight_assoc, Category.assoc, ← μ_natural_left,
        ← comp_whiskerRight_assoc]
      exact congrArg (fun t ↦ t ▷ _ ≫ _) (ν.inv.naturality f))
    (fun c {x x'} f ↦ by
      change c ◁ E.map f ≫ ν.inv.app c ▷ E.obj x' ≫ μ E (D.obj c) x' =
        (ν.inv.app c ▷ E.obj x ≫ μ E (D.obj c) x) ≫ E.map (D.obj c ◁ f)
      rw [Category.assoc, ← μ_natural_right, whisker_exchange_assoc]
      rfl)
    (fun c c' x ↦ by
      change (ν.inv.app (c ⊗ c') ▷ E.obj x ≫ μ E (D.obj (c ⊗ c')) x) ≫
          E.map (δ D c c' ▷ x ≫ (α_ (D.obj c) (D.obj c') x).hom) =
        (α_ c c' (E.obj x)).hom ≫ c ◁ (ν.inv.app c' ▷ E.obj x ≫ μ E (D.obj c') x) ≫
          ν.inv.app c ▷ E.obj (D.obj c' ⊗ x) ≫ μ E (D.obj c) (D.obj c' ⊗ x)
      rw [E.map_comp, Category.assoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
        inv_app_map_δ, tensorHom_def']
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← cancel_epi (α_ c c' (E.obj x)).inv]
      simp [whisker_exchange_assoc])
    (fun x ↦ by
      change (λ_ (E.obj x)).hom = (ν.inv.app (𝟙_ T') ▷ E.obj x ≫ μ E (D.obj (𝟙_ T')) x) ≫
        E.map (η D ▷ x ≫ (λ_ x).hom)
      rw [E.map_comp, Category.assoc, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
        inv_app_map_η]
      simp)

/-- The comparison with the identity of the source is linear on the right. -/
theorem selfRight_unit (m c : T') :
    letI := restrictRightAction D T
    letI := selfRightLinear D
    letI := selfRightLinearBack ν
    μᵣ E (D.obj m) c ≫ E.map (μᵣ D m c) ≫ ν.hom.app (m ⊗ c) = ν.hom.app m ▷ c := by
  have h := NatTrans.IsMonoidal.tensor (τ := ν.hom) m c
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.assoc,
    Category.comp_id] at h
  change (E.obj (D.obj m) ◁ ν.inv.app c ≫ μ E (D.obj m) (D.obj c)) ≫
    E.map (μ D m c) ≫ ν.hom.app (m ⊗ c) = _
  rw [Category.assoc, h, tensorHom_def']
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  erw [ν.inv_hom_id_app c]
  simp

/-- The comparison with the identity of the source is linear on the left. -/
theorem selfLeft_unit (c m : T') :
    letI := restrictLeftAction D T
    letI := selfLeftLinear D
    letI := selfLeftLinearBack ν
    μₗ E c (D.obj m) ≫ E.map (μₗ D c m) ≫ ν.hom.app (c ⊗ m) = c ◁ ν.hom.app m := by
  have h := NatTrans.IsMonoidal.tensor (τ := ν.hom) c m
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.assoc,
    Category.comp_id] at h
  change (ν.inv.app c ▷ E.obj (D.obj m) ≫ μ E (D.obj c) (D.obj m)) ≫
    E.map (μ D c m) ≫ ν.hom.app (c ⊗ m) = _
  rw [Category.assoc, h, tensorHom_def]
  dsimp only [Functor.comp_obj, Functor.id_obj]
  rw [← comp_whiskerRight_assoc]
  erw [ν.inv_hom_id_app c]
  simp

variable (ν' : E ⋙ D ≅ 𝟭 T) [NatTrans.IsMonoidal ν'.hom]
  (hν : ∀ c, D.map (ν.hom.app c) = ν'.hom.app (D.obj c))

include hν in
/-- The comparison with the identity of the target is linear on the right. -/
theorem selfRight_counit (x : T) (c : T') :
    letI := restrictRightAction D T
    letI := selfRightLinear D
    letI := selfRightLinearBack ν
    μᵣ D (E.obj x) c ≫ D.map (μᵣ E x c) ≫ ν'.hom.app (x ⊗ D.obj c) =
      ν'.hom.app x ▷ D.obj c := by
  have h := NatTrans.IsMonoidal.tensor (τ := ν'.hom) x (D.obj c)
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.assoc,
    Category.comp_id] at h
  have e : D.map (ν.inv.app c) ≫ ν'.hom.app (D.obj c) = 𝟙 _ := by
    rw [← hν, ← D.map_comp, Iso.inv_hom_id_app]
    simp
  change μ D (E.obj x) c ≫ D.map (E.obj x ◁ ν.inv.app c ≫ μ E x (D.obj c)) ≫
    ν'.hom.app (x ⊗ D.obj c) = _
  rw [D.map_comp, Category.assoc, ← μ_natural_right_assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [tensorHom_def']
  dsimp only [Functor.comp_obj, Functor.id_obj] at e ⊢
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, e]
  simp

include hν in
/-- The comparison with the identity of the target is linear on the left. -/
theorem selfLeft_counit (c : T') (x : T) :
    letI := restrictLeftAction D T
    letI := selfLeftLinear D
    letI := selfLeftLinearBack ν
    μₗ D c (E.obj x) ≫ D.map (μₗ E c x) ≫ ν'.hom.app (D.obj c ⊗ x) =
      D.obj c ◁ ν'.hom.app x := by
  have h := NatTrans.IsMonoidal.tensor (τ := ν'.hom) (D.obj c) x
  simp only [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ, Category.assoc,
    Category.comp_id] at h
  have e : D.map (ν.inv.app c) ≫ ν'.hom.app (D.obj c) = 𝟙 _ := by
    rw [← hν, ← D.map_comp, Iso.inv_hom_id_app]
    simp
  change μ D c (E.obj x) ≫ D.map (ν.inv.app c ▷ E.obj x ≫ μ E (D.obj c) x) ≫
    ν'.hom.app (D.obj c ⊗ x) = _
  rw [D.map_comp, Category.assoc, ← μ_natural_left_assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [tensorHom_def]
  dsimp only [Functor.comp_obj, Functor.id_obj] at e ⊢
  rw [← comp_whiskerRight_assoc, e]
  simp

end BraidedDualizability.BrTensModel

end
