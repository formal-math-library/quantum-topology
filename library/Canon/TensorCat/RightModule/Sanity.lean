import Canon.CategoryTheory.Monoidal.Module.Opposite
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CyclicAlgebraNotSeparable
import Canon.Lemmas.TensorCat.RightModule.Abelian
import Canon.Lemmas.TensorCat.RightModule.Separable
import Canon.Lemmas.TensorCat.ToricRep
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.RightModule
import Canon.TensorCat.RightModule.Local

/-!
# Tests for right modules and their local modules

In any monoidal category:

* right modules are Mathlib's modules over `mop A` in the opposite monoidal category;
* over the unit object a module acts through the right unitor, so modules over it are objects;
* `X ⊗ M` is a module for every module `M`;
* the free module `X ⊗ A` is free: module maps out of it are the morphisms out of `X`;
* an action that is zero is the action of a zero object only;
* sums and scalar multiples of module maps are those of the underlying morphisms, and freeness
  is a linear bijection.

With the linear structure `RightMod.linear`:

* it is the only one with a linear forgetful functor or a bilinear action, and over the unit
  object it gives back the ambient category;
* over every algebra of a fusion category the right modules form a linear abelian category.

In a fusion category also:

* the action of the ambient category on right modules is bilinear, and over a separable algebra
  it makes them a semisimple module category;
* in characteristic zero the right modules are a semisimple finite abelian category exactly
  when the algebra is separable; so over a separable algebra their category is abelian, and
  over the dual numbers of finite-dimensional vector spaces it is not semisimple.

In a braided category:

* the local right modules are exactly the modules isomorphic to one of
  `TensorCat.LocalMod A`, and they are closed under isomorphisms and retracts;
* the free module on `X` over a commutative algebra is local exactly when `X` centralizes `A`;
* in a symmetric category every module is local.

In the toric code with the algebra `A = 𝟙 ⊕ e`, the module `m ⊗ A` is a right module that is
not local, and the free module on `e` is local.
-/

namespace TensorCat

namespace RightMod

open CategoryTheory MonoidalCategory MonObj BraidedCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Over the unit object a right module acts through the right unitor. -/
theorem act_eq_rightUnitor (M : RightMod (𝟙_ C)) : M.act = (ρ_ M.X).hom := by
  have h : M.X ◁ 𝟙 (𝟙_ C) ≫ M.act = (ρ_ M.X).hom := M.act_one
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

/-- Every morphism of the ambient category between modules over the unit object is a module
map. -/
theorem exists_hom_unit {M N : RightMod (𝟙_ C)} (f : M.X ⟶ N.X) : ∃ g : M ⟶ N, g.1 = f :=
  ⟨⟨f, by rw [act_eq_rightUnitor, act_eq_rightUnitor, rightUnitor_naturality]⟩, rfl⟩

/-- Every object is a module over the unit object. -/
theorem exists_unit_module (X : C) : ∃ M : RightMod (𝟙_ C), M.X = X := by
  refine ⟨⟨X, (ρ_ X).hom, ?_, ?_⟩, rfl⟩
  · simp
  · simp
    monoidal

variable {A : C} [MonObj A]

/-- The free module is free: a morphism `g` from `X` to a module `M` extends along the unit
`X ⟶ X ⊗ A` to exactly one module map from `X ⊗ A`. -/
theorem free_hom_unique (X : C) (M : RightMod A) (g : X ⟶ M.X) :
    ∃! f : free A X ⟶ M, (ρ_ X).inv ≫ X ◁ η[A] ≫ f.1 = g := by
  have hj : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
    monoidal
  refine ⟨⟨g ▷ A ≫ M.act, ?_⟩, ?_, ?_⟩
  · change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ g ▷ A ≫ M.act = (g ▷ A ≫ M.act) ▷ A ≫ M.act
    rw [Category.assoc, whisker_exchange_assoc, M.act_mul, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]
  · change (ρ_ X).inv ≫ X ◁ η[A] ≫ g ▷ A ≫ M.act = g
    rw [whisker_exchange_assoc, M.act_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  · intro f hf
    have aux : ∀ f1 : X ⊗ A ⟶ M.X, ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f1 = f1 ▷ A ≫ M.act →
        (ρ_ X).inv ≫ X ◁ η[A] ≫ f1 = g → f1 = g ▷ A ≫ M.act := by
      intro f1 hf2 hf1
      have e1 : f1 = ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f1 := by
        rw [← Category.assoc, hj, Category.id_comp]
      rw [e1, hf2, ← comp_whiskerRight_assoc, Category.assoc, hf1]
    exact Subtype.ext (aux f.1 f.2 hf)

/-- Tensoring a right module with an object from the left gives a right module, acted on through
the second factor: right modules are a left module category over the ambient category. -/
theorem exists_tensorLeft_module (X : C) (M : RightMod A) :
    ∃ N : RightMod A, ∃ e : N.X ≅ X ⊗ M.X,
      N.act ≫ e.hom = e.hom ▷ A ≫ (α_ X M.X A).hom ≫ X ◁ M.act :=
  ⟨⟨X ⊗ M.X, (α_ X M.X A).hom ≫ X ◁ M.act, by
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, M.act_one]
      monoidal, by
      rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, M.act_mul]
      monoidal⟩, Iso.refl _, by simp⟩

/-- An action by zero is unital on zero objects only. -/
theorem id_eq_zero_of_act_eq_zero [Preadditive C] (M : RightMod A) (h : M.act = 0) :
    𝟙 M.X = 0 := by
  rw [← Iso.inv_hom_id (ρ_ M.X), ← M.act_one, h, Limits.comp_zero, Limits.comp_zero]

end General

section Mop

open MonoidalOpposite

open scoped CategoryTheory.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Right modules over `A` are Mathlib's modules over `mop A` in the opposite monoidal category:
an equivalence of categories that changes neither the object nor the action. -/
theorem exists_equivalence_mod_mop :
    ∃ F : RightMod A ⥤ CategoryTheory.RightMod C A, F.IsEquivalence ∧
      ∃ i : ∀ M : RightMod A, (F.obj M).X ≅ M.X,
        (∀ M, (ModObj.smul (M := mop A) (X := (F.obj M).X) : (F.obj M).X ⊗ A ⟶ (F.obj M).X) ≫
          (i M).hom = (i M).hom ▷ A ≫ M.act) ∧
        ∀ (M N : RightMod A) (f : M ⟶ N), (F.map f).hom ≫ (i N).hom = (i M).hom ≫ f.1 := by
  let F : RightMod A ⥤ CategoryTheory.RightMod C A :=
    { obj := fun M =>
        letI : ModObj (mop A) M.X :=
          { smul := M.act
            one_smul := M.act_one
            mul_smul := M.act_mul }
        ⟨M.X⟩
      map := fun f => Mod.Hom.mk' f.1 f.2
      map_id := fun M => Mod.hom_ext _ _ rfl
      map_comp := fun f g => Mod.hom_ext _ _ rfl }
  let G : CategoryTheory.RightMod C A ⥤ RightMod A :=
    { obj := fun N =>
        { X := N.X
          act := ModObj.smul (M := mop A) (X := N.X)
          act_one := ModObj.one_smul (M := mop A) N.X
          act_mul := ModObj.mul_smul (M := mop A) N.X }
      map := fun f => ⟨f.hom, IsModHom.smul_hom⟩
      map_id := fun N => rfl
      map_comp := fun f g => rfl }
  have hF : F.IsEquivalence :=
    (CategoryTheory.Equivalence.mk F G (Iso.refl _) (Iso.refl _)).isEquivalence_functor
  exact ⟨F, hF, fun M => Iso.refl M.X,
    fun M => (Category.comp_id _).trans
      ((congrArg (· ≫ M.act) (id_whiskerRight M.X A)).trans (Category.id_comp _)).symm,
    fun M N f => (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Mop

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A : C} [MonObj A]
open MonoidalLeftAction

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- In `RightMod.linear` a scalar multiple of a module map has the scalar multiple as underlying
morphism, and sums and zero are those of the underlying morphisms. -/
theorem linear_val {M N : RightMod A} (r : k) (f g : M ⟶ N) :
    (letI := RightMod.linear (A := A) k; (r • f).1) = r • f.1 ∧ (f + g).1 = f.1 + g.1 ∧
      (0 : M ⟶ N).1 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Restriction along the unit is a linear bijection from the module maps out of a free module
`X ⊗ A` to the morphisms out of `X`. -/
theorem linear_free_homEquiv (X : C) (M : RightMod A) :
    letI := RightMod.linear (A := A) k
    ∃ e : (free A X ⟶ M) ≃ₗ[k] (X ⟶ M.X), ∀ f, e f = (ρ_ X).inv ≫ X ◁ η[A] ≫ f.1 := by
  let F : (free A X ⟶ M) →ₗ[k] (X ⟶ M.X) :=
    { toFun := fun f => (ρ_ X).inv ≫ X ◁ η[A] ≫ f.1
      map_add' := fun f g => by
        change _ ≫ _ ≫ (f.1 + g.1) = _
        exact (congrArg ((ρ_ X).inv ≫ ·) (Preadditive.comp_add ..)).trans
          (Preadditive.comp_add ..)
      map_smul' := fun r f => by
        change _ ≫ _ ≫ (r • f.1) = r • _
        exact (congrArg ((ρ_ X).inv ≫ ·) (Linear.comp_smul ..)).trans (Linear.comp_smul ..) }
  refine ⟨LinearEquiv.ofBijective F ⟨fun f f' h => ?_, fun g => ?_⟩, fun f => rfl⟩
  · obtain ⟨f₀, -, hu⟩ := free_hom_unique X M (F f)
    exact (hu f rfl).trans (hu f' h.symm).symm
  · obtain ⟨f, hf, -⟩ := free_hom_unique X M g
    exact ⟨f, hf⟩

/-- Through the forgetful functor: the underlying morphism of a module map out of a free module
is determined by, and arbitrary on, the generators, linearly. -/
theorem linear_forget_free_homEquiv (X : C) (M : RightMod A) :
    letI := RightMod.linear (A := A) k
    ∃ e : (free A X ⟶ M) ≃ₗ[k] (X ⟶ M.X),
      ∀ f, e f = (ρ_ X).inv ≫ X ◁ η[A] ≫ (forget A).map f :=
  linear_free_homEquiv k X M

/-- A linear structure on right modules for which the forgetful functor is linear is
`RightMod.linear`. -/
theorem linear_unique (L : Linear k (RightMod A))
    (hL : @Functor.Linear k _ (RightMod A) C _ _ _ _ L _ (forget A)) :
    L = RightMod.linear (A := A) k := by
  obtain ⟨L', _, _⟩ := L
  have h : L' = fun M N => (RightMod.linear (A := A) k).homModule M N := by
    funext M N
    exact Module.ext' _ _ fun r f => (forget A).map_injective (hL.map_smul f r)
  subst h
  rfl

/-- The other linear structures are not module category structures: a linear structure for which
the action of the ambient category on right modules is bilinear is `RightMod.linear`. -/
theorem linear_eq_of_actionLinear (L : Linear k (RightMod A))
    (hL : @ActionLinear k _ C _ _ _ _ (RightMod A) _ _ L _) :
    L = RightMod.linear (A := A) k := by
  refine linear_unique k L (@Functor.Linear.mk k _ (RightMod A) C _ _ _ _ L _ (forget A) ?_)
  intro M N f r
  let _ := L
  let j : (𝟙_ C) ⊙ₗ M ≅ M := λₗ M
  have hs : r • f = j.inv ≫ (r • 𝟙 (𝟙_ C)) ⊵ₗ M ≫ j.hom ≫ f := by
    rw [hL.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul, id_actionHomLeft,
      Category.id_comp, Iso.inv_hom_id_assoc]
  change (r • f).1 = r • f.1
  rw [hs]
  change (λ_ M.X).inv ≫ (r • 𝟙 (𝟙_ C)) ▷ M.X ≫ (λ_ M.X).hom ≫ f.1 = r • f.1
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- A scalar multiple is acting by that multiple of the identity of the unit object: the
`k`-linear structure is the one carried by the left action of `C`. -/
theorem linear_smul_eq_unit_action {M N : RightMod A} (r : k) (f : M ⟶ N) :
    (letI := RightMod.linear (A := A) k; r • f) =
      (λₗ M).inv ≫ (r • 𝟙 (𝟙_ C)) ⊵ₗ M ≫ (λₗ M).hom ≫ f := by
  apply hom_ext
  change r • f.1 = (λ_ M.X).inv ≫ (r • 𝟙 (𝟙_ C)) ▷ M.X ≫ (λ_ M.X).hom ≫ f.1
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- Over the unit object the linear category of right modules gives back `C`: the forgetful
functor is a linear equivalence. -/
theorem linear_unit_equivalence :
    letI := RightMod.linear (A := 𝟙_ C) k
    (forget (𝟙_ C)).IsEquivalence ∧ (forget (𝟙_ C)).Linear k := by
  have hfull : (forget (𝟙_ C)).Full := ⟨fun f => exists_hom_unit f⟩
  have hsurj : (forget (𝟙_ C)).EssSurj := ⟨fun X => by
    obtain ⟨M, hM⟩ := exists_unit_module X
    exact ⟨M, ⟨eqToIso hM⟩⟩⟩
  exact ⟨{ }, inferInstance⟩

end Linear

section Fusion

open Limits MonoidalLeftAction

/-- The action of the ambient category on right modules is bilinear for `RightMod.linear`: right
modules are a linear module category. -/
theorem linear_actionLinear {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {A : C} [MonObj A] (k : Type w) [Semiring k] [Linear k C]
    [MonoidalLinear k C] :
    letI := RightMod.linear (A := A) k
    ActionLinear k C (RightMod A) where
  add_actionHomLeft _ _ _ := hom_ext (MonoidalPreadditive.add_whiskerRight ..)
  actionHomRight_add _ _ _ _ _ := hom_ext (MonoidalPreadditive.whiskerLeft_add ..)
  smul_actionHomLeft _ _ _ _ _ := hom_ext (MonoidalLinear.smul_whiskerRight ..)
  actionHomRight_smul _ _ _ _ _ := hom_ext (MonoidalLinear.whiskerLeft_smul ..)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A : C} [MonObj A]

/-- Over a separable algebra of a fusion category the right modules are a semisimple abelian
`k`-linear category with finite-dimensional spaces of morphisms, acted on bilinearly by the
ambient category. -/
theorem linear_isSemisimple_abelian_of_separable (hA : IsSeparableAlgebra A) :
    letI := RightMod.linear (A := A) k
    IsSemisimple (RightMod A) ∧ Nonempty (Abelian (RightMod A)) ∧
      (∀ M N : RightMod A, Module.Finite k (M ⟶ N)) ∧ ActionLinear k C (RightMod A) := by
  have := isFiniteAbelian_of_isSeparableAlgebra k hA
  exact ⟨isSemisimple_of_isSeparableAlgebra k hA, ⟨IsLocallyFinite.toAbelian k (RightMod A)⟩,
    fun M N => IsLocallyFinite.finite_hom M N, linear_actionLinear k⟩

/-- In characteristic zero the right modules over an algebra of a fusion category form a
semisimple finite abelian category exactly when the algebra is separable. -/
theorem linear_semisimple_iff_separable [IsAlgClosed k] [CharZero k] :
    (letI := RightMod.linear (A := A) k
     IsFiniteAbelian k (RightMod A) ∧ IsSemisimple (RightMod A)) ↔ IsSeparableAlgebra A :=
  ⟨fun ⟨_, _⟩ => isSeparableAlgebra_of_isSemisimple k,
    fun h => ⟨isFiniteAbelian_of_isSeparableAlgebra k h, isSemisimple_of_isSeparableAlgebra k h⟩⟩

/-- For every algebra of a fusion category, separable or not, the right modules form a `k`-linear
abelian category. -/
theorem linear_abelian :
    letI := RightMod.linear (A := A) k
    Nonempty (Abelian (RightMod A)) ∧ ActionLinear k C (RightMod A) := by
  have := IsMultitensor.preservesColimits_tensorRight k (C := C)
  let _ : Abelian C := IsLocallyFinite.toAbelian k C
  exact ⟨nonempty_abelian, linear_actionLinear k⟩

/-- For every algebra of an abelian monoidal category with exact tensor product the right modules
form an abelian category. -/
theorem linear_abelian_of_exact {D : Type u} [Category.{v} D] [MonoidalCategory D] [Abelian D]
    [MonoidalPreadditive D] {B : D} [MonObj B] [PreservesFiniteColimits (tensorRight B)] :
    Nonempty (Abelian (RightMod B)) :=
  nonempty_abelian

attribute [local instance] fgModuleCat_isFusion

/-- Non-example. The dual numbers in finite-dimensional complex vector spaces are an algebra
whose right modules are not a semisimple finite abelian category. -/
theorem exists_linear_not_semisimple :
    ∃ (A : FGModuleCat.{0} ℂ) (_ : MonObj A),
      ¬ (IsFiniteAbelian ℂ (RightMod A) ∧ IsSemisimple (RightMod A)) := by
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (FGModuleCat.{0} ℂ)
  let _ : MonObj (CyclicAlgebra.obj (𝟙_ (FGModuleCat.{0} ℂ)) 1) :=
    CyclicAlgebra.monObj _ 1 0 (CyclicAlgebra.zero_central _)
  refine ⟨CyclicAlgebra.obj (𝟙_ (FGModuleCat.{0} ℂ)) 1, inferInstance, fun h => ?_⟩
  refine CyclicAlgebra.not_isSeparableAlgebra_zero (𝟙_ (FGModuleCat.{0} ℂ)) ?_
    (linear_semisimple_iff_separable.1 h)
  intro h0
  have := (IsFusion.unit_end (k := ℂ) (C := FGModuleCat.{0} ℂ)).1 (a₁ := (1 : ℂ)) (a₂ := 0)
    (by rw [map_one, map_zero]; exact h0)
  exact one_ne_zero this

end Fusion

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

/-- A retract of a local module is local. -/
theorem isLocal_of_retract {M N : RightMod A} (r : Retract N M) (h : isLocal A M) :
    isLocal A N := by
  have h0 : r.i.1 ≫ r.r.1 = 𝟙 N.X := congrArg Subtype.val r.retract
  have h2 : N.act = r.i.1 ▷ A ≫ M.act ≫ r.r.1 := by
    rw [r.r.2, ← comp_whiskerRight_assoc, h0, id_whiskerRight, Category.id_comp]
  have h' : (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act := h
  change (β_ N.X A).hom ≫ (β_ A N.X).hom ≫ N.act = N.act
  rw [h2, ← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc,
    reassoc_of% h']

/-- The inclusion of the category of local modules has the local modules as essential image. -/
theorem essImage_toRightMod : (LocalMod.toRightMod A).essImage = isLocal A := by
  ext M
  constructor
  · rintro ⟨L, ⟨e⟩⟩
    exact isLocal_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ L.act_local
  · intro h
    exact ⟨⟨M.X, M.act, M.act_one, M.act_mul, h⟩, ⟨Iso.refl _⟩⟩

/-- The free module on `X` over a commutative algebra is local exactly when `X` centralizes
the algebra. -/
theorem isLocal_free_iff [IsCommMonObj A] (X : C) :
    isLocal A (free A X) ↔ Centralize X A := by
  constructor
  · intro hloc
    have hj : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = 𝟙 (X ⊗ A) := by
      rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
      monoidal
    have hloc' : (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
        (α_ X A A).hom ≫ X ◁ μ[A] := hloc
    have h := congrArg (((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ ·) hloc'
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, hj,
      Category.comp_id] at h
    exact h
  · exact fun h => LocalMod.free_act_local A X h

/-- In a symmetric category every module is local. -/
theorem isLocal_of_symmetric {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [SymmetricCategory D] {B : D} [MonObj B] (M : RightMod B) : isLocal B M := by
  change (β_ M.X B).hom ≫ (β_ B M.X).hom ≫ M.act = M.act
  rw [SymmetricCategory.symmetry_assoc]

end Braided

section Toric

open ToricRep

/-- In the toric code, the free module `m ⊗ (𝟙 ⊕ e)` is a right module that is not local. -/
theorem toric_free_m_not_isLocal : ¬ isLocal chargeAlg (free chargeAlg m) := fun h =>
  have hc : Centralize m chargeAlg := (isLocal_free_iff m).1 h
  ToricRep.braiding_m_chargeAlg_ne hc

/-- In the toric code, the free module on the electric line is local. -/
theorem toric_free_e_isLocal : isLocal chargeAlg (free chargeAlg e) :=
  (isLocal_free_iff e).2 ToricRep.braiding_e_chargeAlg

/-- In the toric code, the inclusion of local modules over `𝟙 ⊕ e` in all modules is not
essentially surjective. -/
theorem toric_toRightMod_not_essSurj : ¬ (LocalMod.toRightMod chargeAlg).EssSurj := fun h =>
  toric_free_m_not_isLocal (essImage_toRightMod.le _ (h.mem_essImage _))

/-- In the toric code twice the identity of the free module `A = 𝟙 ⊗ A` is not the identity. -/
theorem toric_two_smul_id_ne :
    (letI := RightMod.linear (A := chargeAlg) ℂ
     (2 : ℂ) • 𝟙 (free chargeAlg (𝟙_ ToricRep))) ≠ 𝟙 (free chargeAlg (𝟙_ ToricRep)) := by
  intro h
  have h1 : (2 : ℂ) • 𝟙 (𝟙_ ToricRep ⊗ chargeAlg) = 𝟙 (𝟙_ ToricRep ⊗ chargeAlg) :=
    congrArg Subtype.val h
  have h0 : 𝟙 (𝟙_ ToricRep ⊗ chargeAlg) = 0 := by
    rw [two_smul] at h1
    simpa using h1
  have hA : 𝟙 chargeAlg = 0 := by
    rw [← Iso.inv_hom_id (λ_ chargeAlg), ← Category.comp_id (λ_ chargeAlg).inv, Category.assoc,
      Category.id_comp, ← Category.id_comp (λ_ chargeAlg).hom, h0, Limits.zero_comp,
      Limits.comp_zero]
  refine braiding_m_chargeAlg_ne ?_
  rw [braiding_m_chargeAlg]
  have hc : charge chargeAlg = 𝟙 chargeAlg := by
    rw [← Category.comp_id (charge chargeAlg), hA, Limits.comp_zero]
  rw [hc, MonoidalCategory.whiskerLeft_id]

/-- In the toric code the unit of `𝟙 ⊕ e` has charge `1`, while the charge operator of the
algebra is not the identity. -/
theorem toric_charge_chargeAlg :
    η[chargeAlg] ≫ charge chargeAlg = η[chargeAlg] ∧ charge chargeAlg ≠ 𝟙 chargeAlg := by
  refine ⟨?_, fun h => braiding_m_chargeAlg_ne ?_⟩
  · have h1 : charge (𝟙_ ToricRep) = 𝟙 (𝟙_ ToricRep) :=
      applyAsHom_eq_id (𝟙_ (Rep.{0} ℂ (ℤˣ × ℤˣ))) _ fun x => rfl
    rw [charge, ← actHom_naturality]
    exact (congrArg (· ≫ η[chargeAlg]) h1).trans (Category.id_comp _)
  · rw [braiding_m_chargeAlg, h, MonoidalCategory.whiskerLeft_id]

/-- In the toric code the module endomorphisms of the free module `A = 𝟙 ⊗ A` form a line for
`RightMod.linear`, while the endomorphisms of the underlying object do not. -/
theorem toric_finrank_end :
    (letI := RightMod.linear (A := chargeAlg) ℂ
     Module.finrank ℂ (free chargeAlg (𝟙_ ToricRep) ⟶ free chargeAlg (𝟙_ ToricRep)) = 1) ∧
      Module.finrank ℂ (chargeAlg ⟶ chargeAlg) ≠ 1 := by
  constructor
  · obtain ⟨e, -⟩ := linear_free_homEquiv ℂ (𝟙_ ToricRep) (free chargeAlg (𝟙_ ToricRep))
    rw [e.finrank_eq]
    exact ((Linear.homCongr ℂ (Iso.refl (𝟙_ ToricRep)) (λ_ chargeAlg)).finrank_eq).trans
      (finrank_hom_unit_permAlg _ (-1, 1) (by decide))
  · intro h
    obtain ⟨hη, hne⟩ := toric_charge_chargeAlg
    have hid : 𝟙 chargeAlg ≠ 0 := fun h0 => hne (by
      rw [← Category.comp_id (charge chargeAlg), h0, Limits.comp_zero])
    have hη0 : η[chargeAlg] ≠ 0 := fun h0 => hid (by
      rw [← Iso.inv_hom_id (ρ_ chargeAlg), ← MonObj.mul_one, h0,
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero])
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hid).1 h (charge chargeAlg)
    refine hne ?_
    have h1 : c • η[chargeAlg] = η[chargeAlg] := by
      rw [← Category.comp_id η[chargeAlg], ← Linear.comp_smul, hc]
      simpa using hη
    have hc1 : c = 1 := smul_left_injective ℂ hη0 (h1.trans (one_smul ℂ _).symm)
    rw [← hc, hc1, one_smul]

/-- In the toric code not every morphism between the underlying objects of modules over
`𝟙 ⊕ e` is a module map: the charge operator of the algebra is not one. -/
theorem toric_charge_not_module_map :
    ¬ ∃ g : free chargeAlg (𝟙_ ToricRep) ⟶ free chargeAlg (𝟙_ ToricRep),
      (forget chargeAlg).map g = 𝟙_ ToricRep ◁ charge chargeAlg := by
  rintro ⟨g, hg'⟩
  have hg : g.1 = 𝟙_ ToricRep ◁ charge chargeAlg := hg'
  obtain ⟨hη, hne⟩ := toric_charge_chargeAlg
  obtain ⟨f₀, -, hu⟩ := free_hom_unique (𝟙_ ToricRep) (free chargeAlg (𝟙_ ToricRep))
    ((ρ_ (𝟙_ ToricRep)).inv ≫ 𝟙_ ToricRep ◁ η[chargeAlg])
  have h1 : (ρ_ (𝟙_ ToricRep)).inv ≫ 𝟙_ ToricRep ◁ η[chargeAlg] ≫ g.1 =
      (ρ_ (𝟙_ ToricRep)).inv ≫ 𝟙_ ToricRep ◁ η[chargeAlg] := by
    refine congrArg ((ρ_ (𝟙_ ToricRep)).inv ≫ ·) ?_
    exact ((congrArg (𝟙_ ToricRep ◁ η[chargeAlg] ≫ ·) hg).trans
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm).trans (congrArg (𝟙_ ToricRep ◁ ·) hη)
  have h2 : (ρ_ (𝟙_ ToricRep)).inv ≫ 𝟙_ ToricRep ◁ η[chargeAlg] ≫
      (𝟙 (free chargeAlg (𝟙_ ToricRep)) : _ ⟶ _).1 =
      (ρ_ (𝟙_ ToricRep)).inv ≫ 𝟙_ ToricRep ◁ η[chargeAlg] := by
    exact congrArg ((ρ_ (𝟙_ ToricRep)).inv ≫ ·) (Category.comp_id _)
  have h3 : 𝟙_ ToricRep ◁ charge chargeAlg = 𝟙 (𝟙_ ToricRep ⊗ chargeAlg) :=
    hg.symm.trans (congrArg Subtype.val ((hu g h1).trans (hu _ h2).symm))
  refine hne ((cancel_epi (λ_ chargeAlg).hom).1 ?_)
  rw [← leftUnitor_naturality, h3, Category.id_comp, Category.comp_id]

end Toric

end RightMod

end TensorCat
