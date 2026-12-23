/-
Tests of the module functors that belong to the objects of a module category.
-/
import Canon.Published3.ModuleCategory.ObjectModuleFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# The module functor of an object, tested

The module functors from `C` to a module category `M` are given by the objects of `M`, and the
object is the value at the unit object.  For the objects of `C` itself they are the functors
`c ↦ c ⊗ x`; for a monoid, as a monoidal category without morphisms, the right multiplications.
-/

namespace Published3.ObjectModuleFunctorSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.OplaxLeftLinear

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The value at the unit object gives the object back, naturally. -/
def unitIso : objectModuleFunctor C M ⋙
    { obj := fun F => F.toFunctor.obj (𝟙_ C), map := fun η => η.natTrans.app (𝟙_ C) } ≅ 𝟭 M :=
  NatIso.ofComponents (fun m => λₗ m) fun f => (actionUnitIso_hom_naturality f).symm

instance faithful : (objectModuleFunctor C M).Faithful where
  map_injective {m n} f g h := by
    have h1 : (𝟙_ C) ⊴ₗ f = (𝟙_ C) ⊴ₗ g :=
      congrArg (fun η : ModuleFunctor.Hom _ _ => η.natTrans.app (𝟙_ C)) h
    simpa using h1

variable {C M}

/-- A module transformation is determined by its component at the unit object. -/
theorem eq_component {m n : M} (η : ∀ c : C, c ⊙ₗ m ⟶ c ⊙ₗ n)
    (h1 : ∀ c, η (c ⊗ 𝟙_ C) ≫ (αₗ c (𝟙_ C) n).hom = (αₗ c (𝟙_ C) m).hom ≫ c ⊴ₗ η (𝟙_ C))
    (h2 : ∀ c, (ρ_ c).hom ⊵ₗ m ≫ η c = η (c ⊗ 𝟙_ C) ≫ (ρ_ c).hom ⊵ₗ n) (c : C) :
    c ⊴ₗ ((λₗ m).inv ≫ η (𝟙_ C) ≫ (λₗ n).hom) = η c := by
  rw [← cancel_epi ((ρ_ c).hom ⊵ₗ m), h2, rightUnitor_actionHom, rightUnitor_actionHom,
    reassoc_of% h1 c]
  simp

/-- The isomorphism `F c ≅ F (c ⊗ 𝟙_ C) ≅ c ⊙ₗ F (𝟙_ C)` for a module functor `F` from `C`. -/
def evalIso (F : ModuleFunctor C C M) (c : C) :
    F.toFunctor.obj c ≅ c ⊙ₗ F.toFunctor.obj (𝟙_ C) :=
  F.toFunctor.mapIso (ρ_ c).symm ≪≫ (Functor.LeftLinear.μₗIso F.toFunctor c (𝟙_ C)).symm

/-- The isomorphisms `evalIso F c` are natural. -/
theorem evalIso_natural (F : ModuleFunctor C C M) {c c' : C} (f : c ⟶ c') :
    F.toFunctor.map f ≫ (evalIso F c').hom =
      (evalIso F c).hom ≫ f ⊵ₗ F.toFunctor.obj (𝟙_ C) := by
  have h : F.toFunctor.map (f ▷ 𝟙_ C) ≫ δₗ F.toFunctor c' (𝟙_ C) =
    δₗ F.toFunctor c (𝟙_ C) ≫ f ⊵ₗ F.toFunctor.obj (𝟙_ C) := δₗ_naturality_left F.toFunctor f (𝟙_ C)
  show F.toFunctor.map f ≫ F.toFunctor.map (ρ_ c').inv ≫ δₗ F.toFunctor c' (𝟙_ C) =
    (F.toFunctor.map (ρ_ c).inv ≫ δₗ F.toFunctor c (𝟙_ C)) ≫ f ⊵ₗ F.toFunctor.obj (𝟙_ C)
  rw [Category.assoc, ← h, ← F.toFunctor.map_comp_assoc, ← F.toFunctor.map_comp_assoc,
    rightUnitor_inv_naturality]

/-- The isomorphisms `evalIso F c` are compatible with the action. -/
theorem evalIso_tensor (F : ModuleFunctor C C M) (c c' : C) :
    (evalIso F (c ⊗ c')).hom ≫ (αₗ c c' _).hom =
      δₗ F.toFunctor c c' ≫ c ⊴ₗ (evalIso F c').hom := by
  have h1 : δₗ F.toFunctor (c ⊗ c') (𝟙_ C) ≫ (αₗ c c' (F.toFunctor.obj (𝟙_ C))).hom =
    F.toFunctor.map (α_ c c' (𝟙_ C)).hom ≫ δₗ F.toFunctor c (c' ⊗ 𝟙_ C) ≫
      c ⊴ₗ δₗ F.toFunctor c' (𝟙_ C) := δₗ_associativity F.toFunctor c c' (𝟙_ C)
  have h2 : F.toFunctor.map (c ◁ (ρ_ c').inv) ≫ δₗ F.toFunctor c (c' ⊗ 𝟙_ C) =
    δₗ F.toFunctor c c' ≫ c ⊴ₗ F.toFunctor.map (ρ_ c').inv :=
      δₗ_naturality_right F.toFunctor c (ρ_ c').inv
  show (F.toFunctor.map (ρ_ (c ⊗ c')).inv ≫ δₗ F.toFunctor (c ⊗ c') (𝟙_ C)) ≫ (αₗ c c' _).hom =
    δₗ F.toFunctor c c' ≫ c ⊴ₗ (F.toFunctor.map (ρ_ c').inv ≫ δₗ F.toFunctor c' (𝟙_ C))
  rw [Category.assoc, h1, actionHomRight_comp, ← reassoc_of% h2, ← F.toFunctor.map_comp_assoc]
  simp

variable (C M)

instance full : (objectModuleFunctor C M).Full where
  map_surjective {m n} η := ⟨(λₗ m).inv ≫ η.natTrans.app (𝟙_ C) ≫ (λₗ n).hom,
    ModuleFunctor.hom_ext (NatTrans.ext (funext (eq_component (fun c => η.natTrans.app c)
      (fun c => η.comm c (𝟙_ C)) fun c => η.natTrans.naturality (ρ_ c).hom)))⟩

instance essSurj : (objectModuleFunctor C M).EssSurj where
  mem_essImage F := ⟨F.toFunctor.obj (𝟙_ C), ⟨(ModuleFunctor.isoMk (NatIso.ofComponents
    (evalIso F) (evalIso_natural F)) (evalIso_tensor F)).symm⟩⟩

/-- **The universal property of the regular module category**: sending an object `m` of `M` to the
module functor `c ↦ c ⊙ₗ m` is an equivalence from `M` onto the category of module functors from `C`
to `M`. -/
theorem isEquivalence : (objectModuleFunctor C M).IsEquivalence where

/-! ### The symmetric group as a monoidal category -/

/-- Value.  For the permutations of three letters, as a monoidal category without morphisms, the
module functor of `x` is the right multiplication by `x`. -/
theorem obj_perm (g x : Equiv.Perm (Fin 3)) :
    ((objectModuleFunctor (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))).obj
      ⟨x⟩).toFunctor.obj ⟨g⟩ = ⟨g * x⟩ :=
  rfl

/-- The left multiplication by a transposition is not of this form. -/
theorem obj_perm_ne (x : Equiv.Perm (Fin 3)) :
    ((objectModuleFunctor (Discrete (Equiv.Perm (Fin 3))) (Discrete (Equiv.Perm (Fin 3)))).obj
      ⟨x⟩).toFunctor ≠ Discrete.functor fun g => ⟨Equiv.swap 0 1 * g⟩ := fun h => by
  have h1 : ∀ g, g * x = Equiv.swap 0 1 * g := fun g =>
    congrArg Discrete.as (Functor.congr_obj h ⟨g⟩)
  have h2 := h1 1
  rw [one_mul, mul_one] at h2
  subst h2
  exact absurd (h1 (Equiv.swap 1 2)) (by decide)

end Published3.ObjectModuleFunctorSanity
