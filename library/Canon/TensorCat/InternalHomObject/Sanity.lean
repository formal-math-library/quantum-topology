/-
Tests for internal Hom objects of a module category.
-/
import Canon.Lemmas.Ostrik.InternalHom
import Canon.TensorCat.InternalHomObject
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.SetTheory.Cardinal.Finite

namespace TensorCat.IsInternalHomObjectSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe w v₁ u₁ v₂ u₂ u

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The contravariant functor `X ↦ Hom(X ⊙ₗ M₁, M₂)` from `C` to sets: acting on `M₁`, followed
by the morphisms to `M₂`. -/
def homFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [MonoidalLeftAction C M]
    (M₁ M₂ : M) : Cᵒᵖ ⥤ Type v₂ :=
  ((curriedAction C M).flip.obj M₁).op ⋙ yoneda.obj M₂

/-- The form of the definition by a representable functor: `H` is an internal Hom from `M₁` to
`M₂` exactly when it represents the functor `X ↦ Hom(X ⊙ₗ M₁, M₂)`. -/
theorem iff_nonempty_representableBy (M₁ M₂ : M) (H : C) :
    IsInternalHomObject C M₁ M₂ H ↔ Nonempty ((homFunctor C M₁ M₂).RepresentableBy H) := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨{ homEquiv := fun {X} => (h.homEquiv X).symm
             homEquiv_comp := fun {X X'} f g =>
               (h.homEquiv X).symm_apply_eq.2
                 (((h.homEquiv_naturality f ((h.homEquiv X').symm g)).trans
                   (congrArg (f ≫ ·) ((h.homEquiv X').apply_symm_apply g))).symm) }⟩
  · rintro ⟨R⟩
    exact ⟨{ obj := H
             homEquiv := fun Z => R.homEquiv.symm
             homEquiv_naturality := fun {Z Z'} f g => (R.comp_homEquiv_symm g f).symm }, rfl⟩

/-- An internal Hom from `M₁` to `M₂` is unique up to isomorphism. -/
theorem nonempty_iso {M₁ M₂ : M} {H H' : C} (h : IsInternalHomObject C M₁ M₂ H)
    (h' : IsInternalHomObject C M₁ M₂ H') : Nonempty (H ≅ H') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨(a.existsUnique_iso_ev b).exists.choose⟩

/-- An object isomorphic to an internal Hom from `M₁` to `M₂` is one. -/
theorem of_iso {M₁ M₂ : M} {H H' : C} (i : H ≅ H') (h : IsInternalHomObject C M₁ M₂ H) :
    IsInternalHomObject C M₁ M₂ H' := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨{ obj := H'
           homEquiv := fun Z => (a.homEquiv Z).trans (Iso.homToEquiv i)
           homEquiv_naturality := fun f g => by simp [a.homEquiv_naturality] }, rfl⟩

/-- When the categories are linear over `k` and the action is additive and `k`-linear in the
acting variable, an internal Hom `H` from `M₁` to `M₂` comes with isomorphisms of `k`-modules
between the morphisms `X ⊙ₗ M₁ ⟶ M₂` and the morphisms `X ⟶ H`, natural in `X`. -/
theorem exists_linearEquiv {k : Type w} [Semiring k] [Preadditive C] [Preadditive M]
    [Linear k C] [Linear k M] {M₁ M₂ : M} {H : C}
    (hadd : ∀ {Z Z' : C} (f g : Z ⟶ Z'), (f + g) ⊵ₗ M₁ = f ⊵ₗ M₁ + g ⊵ₗ M₁)
    (hsmul : ∀ (r : k) {Z Z' : C} (f : Z ⟶ Z'), (r • f) ⊵ₗ M₁ = r • f ⊵ₗ M₁)
    (h : IsInternalHomObject C M₁ M₂ H) :
    ∃ e : ∀ Z : C, (Z ⊙ₗ M₁ ⟶ M₂) ≃ₗ[k] (Z ⟶ H),
      ∀ {Z Z' : C} (f : Z ⟶ Z') (g : Z' ⊙ₗ M₁ ⟶ M₂), e Z (f ⊵ₗ M₁ ≫ g) = f ≫ e Z' g := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨fun Z =>
    { (a.homEquiv Z) with
      map_add' := fun x y => a.homEquiv_add hadd x y
      map_smul' := fun r x => a.homEquiv_smul hsmul r x },
    fun f g => a.homEquiv_naturality f g⟩

end General

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal category acts on itself by its tensor product. If `X` has a dual `X'`, then
`Y ⊗ X'` is an internal Hom from `X` to `Y`: the morphisms `Z ⊗ X ⟶ Y` correspond to the
morphisms `Z ⟶ Y ⊗ X'`. -/
theorem isInternalHomObject_tensor_dual (X X' Y : C) [ExactPairing X X'] :
    IsInternalHomObject C X Y (Y ⊗ X') :=
  ⟨{ obj := Y ⊗ X'
     homEquiv := fun Z => tensorRightHomEquiv Z X X' Y
     homEquiv_naturality := fun {Z Z'} f g => by
       apply (tensorRightHomEquiv Z X X' Y).symm.injective
       rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
       rfl }, rfl⟩

/-- In a monoidal category acting on itself, an internal Hom from the unit object to `Y` is
isomorphic to `Y`. -/
theorem nonempty_iso_of_unit {Y H : C} (h : IsInternalHomObject C (𝟙_ C) Y H) :
    Nonempty (H ≅ Y) := by
  obtain ⟨i⟩ := nonempty_iso h (isInternalHomObject_tensor_dual (𝟙_ C) (𝟙_ C) Y)
  exact ⟨i ≪≫ ρ_ Y⟩

end Regular

section Vec

/-- The finite-dimensional rational vector spaces form a finite tensor category and act on
themselves: every two of them have an internal Hom, the tensor product of the second with
the dual of the first. -/
theorem isInternalHomObject_fgModuleCat (X Y : FGModuleCat.{0} ℚ) :
    IsInternalHomObject (FGModuleCat.{0} ℚ) X Y (Y ⊗ FGModuleCat.FGModuleCatDual ℚ X) :=
  isInternalHomObject_tensor_dual X (FGModuleCat.FGModuleCatDual ℚ X) Y

/-- The dimension of an internal Hom from `X` to `Y` in the finite-dimensional rational vector
spaces is the product of the dimensions of `X` and `Y`. -/
theorem finrank_eq_mul {X Y H : FGModuleCat.{0} ℚ}
    (h : IsInternalHomObject (FGModuleCat.{0} ℚ) X Y H) :
    Module.finrank ℚ H = Module.finrank ℚ X * Module.finrank ℚ Y := by
  obtain ⟨i⟩ := nonempty_iso h (isInternalHomObject_fgModuleCat X Y)
  rw [(FGModuleCat.isoToLinearEquiv i).finrank_eq]
  have e : Module.finrank ℚ (Y ⊗ FGModuleCat.FGModuleCatDual ℚ X : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ (TensorProduct ℚ Y (Module.Dual ℚ X)) := rfl
  rw [e, Module.finrank_tensorProduct, Subspace.dual_finrank_eq, Nat.mul_comm]

/-- The one-dimensional space is not an internal Hom from a two-dimensional space to
itself. -/
theorem not_isInternalHomObject_unit :
    ¬ IsInternalHomObject (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ))
      (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ ℚ) := by
  intro h
  have e := finrank_eq_mul h
  have e1 : Module.finrank ℚ (FGModuleCat.of ℚ ℚ) = 1 := Module.finrank_self ℚ
  have e2 : Module.finrank ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) = 2 := by
    change Module.finrank ℚ (Fin 2 → ℚ) = 2
    simp
  rw [e1, e2] at e
  omega

end Vec

section Types

/-- In the category of types acting on itself by products, the type of functions from `X` to
`Y` is an internal Hom from `X` to `Y`, by currying. -/
theorem isInternalHomObject_fun (X Y : Type u) : IsInternalHomObject (Type u) X Y (X → Y) :=
  ⟨{ obj := X → Y
     homEquiv := fun Z =>
       { toFun := fun g => ↾fun z x => g (z, x)
         invFun := fun f => ↾fun p : Z × X => f p.1 p.2
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
     homEquiv_naturality := fun _ _ => rfl }, rfl⟩

/-- The two-element type is not an internal Hom from the two-element type to itself: there
are four functions. -/
theorem not_isInternalHomObject_bool : ¬ IsInternalHomObject Type Bool Bool Bool := by
  intro h
  obtain ⟨i⟩ := nonempty_iso h (isInternalHomObject_fun Bool Bool)
  have e := Nat.card_congr i.toEquiv
  simp at e

end Types

section Monoid

/-- In the monoidal category of the group of integers, acting on itself, the internal Hom from
`a` to `b` is the element `b - a` and no other. -/
theorem isInternalHomObject_int_iff (a b : Multiplicative ℤ) (H : Discrete (Multiplicative ℤ)) :
    IsInternalHomObject (Discrete (Multiplicative ℤ)) (Discrete.mk a) (Discrete.mk b) H ↔
      H = Discrete.mk (b / a) := by
  constructor
  · rintro ⟨h, rfl⟩
    have e : h.obj.as * a = b := Discrete.eq_of_hom ((h.homEquiv h.obj).symm (𝟙 h.obj))
    exact Discrete.ext (eq_div_of_mul_eq' e)
  · rintro rfl
    exact ⟨{ obj := Discrete.mk (b / a)
             homEquiv := fun Z => equivOfSubsingletonOfSubsingleton
               (fun f => Discrete.eqToHom (eq_div_of_mul_eq' (Discrete.eq_of_hom f)))
               (fun f => Discrete.eqToHom (by
                 have e : Z.as = b / a := Discrete.eq_of_hom f
                 change Z.as * a = b
                 rw [e, div_mul_cancel]))
             homEquiv_naturality := fun _ _ => Subsingleton.elim _ _ }, rfl⟩

/-- The internal Hom from `0` to `1` in the integers is `1`. -/
theorem isInternalHomObject_int_zero_one :
    IsInternalHomObject (Discrete (Multiplicative ℤ)) (Discrete.mk (Multiplicative.ofAdd (0 : ℤ)))
      (Discrete.mk (Multiplicative.ofAdd (1 : ℤ))) (Discrete.mk (Multiplicative.ofAdd (1 : ℤ))) :=
  (isInternalHomObject_int_iff _ _ _).2 (congrArg Discrete.mk (by
    rw [← ofAdd_sub]
    rfl))

/-- The element `0` is not an internal Hom from `0` to `1` in the integers. -/
theorem not_isInternalHomObject_int_zero_one_zero :
    ¬ IsInternalHomObject (Discrete (Multiplicative ℤ))
      (Discrete.mk (Multiplicative.ofAdd (0 : ℤ))) (Discrete.mk (Multiplicative.ofAdd (1 : ℤ)))
      (Discrete.mk (Multiplicative.ofAdd (0 : ℤ))) := by
  rw [isInternalHomObject_int_iff]
  intro e
  have e' := congrArg (fun x => Multiplicative.toAdd x.as) e
  simp at e'

/-- In the monoidal category of the monoid of natural numbers, acting on itself, the element
`0` is not an internal Hom from `1` to `0`: no natural number `n` has `n + 1 = 0`, so there is
none. -/
theorem not_isInternalHomObject_nat_one_zero :
    ¬ IsInternalHomObject (Discrete (Multiplicative ℕ)) (Discrete.mk (Multiplicative.ofAdd 1))
      (Discrete.mk (Multiplicative.ofAdd 0)) (Discrete.mk (Multiplicative.ofAdd 0)) := by
  rintro ⟨h, -⟩
  have e : h.obj.as * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 0 :=
    Discrete.eq_of_hom ((h.homEquiv h.obj).symm (𝟙 h.obj))
  have e' := congrArg Multiplicative.toAdd e
  simp at e'

end Monoid

end TensorCat.IsInternalHomObjectSanity
