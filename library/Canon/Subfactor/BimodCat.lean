import Canon.Lemmas.Subfactor.BimoduleTensor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor category of bimodules over an algebra

For an algebra `A` over a commutative ring `k`, the `A`-`A`-bimodules (modules over the
enveloping algebra `A ⊗[k] Aᵐᵒᵖ`) form a monoidal category under the tensor product over `A`,
with `A` itself as the unit object.

## Main definitions

* `Subfactor.BimodCatB k A`: the category of `A`-`A`-bimodules, an abelian `k`-linear category.
* `Subfactor.BimodCatB.monoidal`: its structure of a monoidal category under `⊗_A`; the tensor
  product is additive and `k`-linear in each variable.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

section Category

variable (k : Type w) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- The category of `A`-`A`-bimodules over the commutative ring `k`: the category of modules
over the enveloping algebra `A ⊗[k] Aᵐᵒᵖ`, under a name of its own so that it can carry the
tensor product over `A` as its monoidal structure. -/
def BimodCatB : Type (u + 1) :=
  ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)

instance : Category.{u} (BimodCatB k A) :=
  inferInstanceAs (Category.{u} (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))

instance : Preadditive (BimodCatB k A) :=
  inferInstanceAs (Preadditive (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))

instance : Abelian (BimodCatB k A) :=
  inferInstanceAs (Abelian (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))

instance : Linear k (BimodCatB k A) :=
  inferInstanceAs (Linear k (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))

/-- An `A`-`A`-bimodule, seen as a module over the enveloping algebra. -/
abbrev BimodCatB.toModuleCat {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (X : BimodCatB k A) : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ) :=
  X

instance : CoeSort (BimodCatB k A) (Type u) :=
  ⟨fun X => X.toModuleCat⟩

/-- The tensor category of `A`-`A`-bimodules: the monoidal structure on `BimodCatB k A` whose
tensor product is the tensor product over `A`, `X ⊗ Y = X ⊗_A Y`, whose unit object is `A`
itself, and whose associativity and unit isomorphisms are `[[x ⊗ y] ⊗ z] ↦ [x ⊗ [y ⊗ z]]`,
`[a ⊗ x] ↦ a x` and `[x ⊗ a] ↦ x a`.

See more: egno-tensor-categories p.46
Convention: a bimodule is a module over the enveloping algebra of A over a commutative ring k, so k acts alike on both sides; over the integers these are all bimodules over the ring A. -/
instance BimodCatB.monoidal : MonoidalCategory (BimodCatB k A) where
  tensorObj X Y := bimodTensor (A := A) (B := A) (C := A) X Y
  whiskerLeft X _ _ f := bimodTensor.map (A := A) (B := A) (C := A) (𝟙 X) f
  whiskerRight f Y := bimodTensor.map (A := A) (B := A) (C := A) f (𝟙 Y)
  tensorHom f g := bimodTensor.map (A := A) (B := A) (C := A) f g
  tensorUnit := regularBimod k A
  associator X Y Z := bimodTensor.assocIso (A := A) (B := A) (C := A) (D := A) X Y Z
  leftUnitor X := bimodTensor.leftUnitorIso (A := A) (B := A) X
  rightUnitor X := bimodTensor.rightUnitorIso (A := A) (B := A) X
  tensorHom_def f g := bimodTensor.map_eq_comp (A := A) (B := A) (C := A) f g
  id_tensorHom_id X Y := bimodTensor.map_id (A := A) (B := A) (C := A) X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    bimodTensor.map_comp (A := A) (B := A) (C := A) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := bimodTensor.map_id (A := A) (B := A) (C := A) X Y
  id_whiskerRight X Y := bimodTensor.map_id (A := A) (B := A) (C := A) X Y
  associator_naturality f g h :=
    bimodTensor.assocHom_naturality (A := A) (B := A) (C := A) (D := A) f g h
  leftUnitor_naturality f := bimodTensor.leftUnitorHom_naturality (A := A) (B := A) f
  rightUnitor_naturality f := bimodTensor.rightUnitorHom_naturality (A := A) (B := A) f
  pentagon W X Y Z :=
    bimodTensor.pentagon (A := A) (B := A) (C := A) (D := A) (E := A) W X Y Z
  triangle X Y := bimodTensor.triangle (A := A) (B := A) (C := A) X Y

open MonoidalCategory

theorem BimodCatB.tensorObj_def (X Y : BimodCatB k A) :
    X ⊗ Y = bimodTensor (A := A) (B := A) (C := A) X Y := rfl

theorem BimodCatB.tensorUnit_def : 𝟙_ (BimodCatB k A) = regularBimod k A := rfl

theorem BimodCatB.tensorHom_def {X X' Y Y' : BimodCatB k A} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = bimodTensor.map (A := A) (B := A) (C := A) f g := rfl

theorem BimodCatB.whiskerLeft_def (X : BimodCatB k A) {Y Y' : BimodCatB k A} (g : Y ⟶ Y') :
    X ◁ g = bimodTensor.map (A := A) (B := A) (C := A) (𝟙 X) g := rfl

theorem BimodCatB.whiskerRight_def {X X' : BimodCatB k A} (f : X ⟶ X') (Y : BimodCatB k A) :
    f ▷ Y = bimodTensor.map (A := A) (B := A) (C := A) f (𝟙 Y) := rfl

theorem BimodCatB.associator_def (X Y Z : BimodCatB k A) :
    α_ X Y Z = bimodTensor.assocIso (A := A) (B := A) (C := A) (D := A) X Y Z := rfl

theorem BimodCatB.leftUnitor_def (X : BimodCatB k A) :
    λ_ X = bimodTensor.leftUnitorIso (A := A) (B := A) X := rfl

theorem BimodCatB.rightUnitor_def (X : BimodCatB k A) :
    ρ_ X = bimodTensor.rightUnitorIso (A := A) (B := A) X := rfl

variable {k A}

/-- The tensor product of two morphisms of bimodules on the class of a pure tensor. -/
theorem BimodCatB.tensorHom_tmul {X X' Y Y' : BimodCatB k A} (f : X ⟶ X') (g : Y ⟶ Y') (x : X)
    (y : Y) : (f ⊗ₘ g).hom (bimodTensor.tmul x y) = bimodTensor.tmul (f.hom x) (g.hom y) :=
  bimodTensor.map_tmul (X := X.toModuleCat) (X' := X'.toModuleCat) (Y := Y.toModuleCat)
    (Y' := Y'.toModuleCat) f g x y

/-- The associativity isomorphism of bimodules on the class of a pure tensor. -/
theorem BimodCatB.associator_hom_tmul (X Y Z : BimodCatB k A) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.hom (bimodTensor.tmul (bimodTensor.tmul x y) z) =
      bimodTensor.tmul x (bimodTensor.tmul y z) :=
  bimodTensor.assocHom_tmul X.toModuleCat Y.toModuleCat Z.toModuleCat x y z

/-- The left unit isomorphism of bimodules sends the class of `a ⊗ x` to `a x`. -/
theorem BimodCatB.leftUnitor_hom_tmul (X : BimodCatB k A) (a : A) (x : X) :
    (λ_ X).hom.hom (bimodTensor.tmul (regularBimod.equiv k A a) x) =
      (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x :=
  (bimodTensor.leftUnitorHom_tmul X.toModuleCat (regularBimod.equiv k A a) x).trans
    (by rw [AddEquiv.symm_apply_apply])

/-- The right unit isomorphism of bimodules sends the class of `x ⊗ a` to `x a`. -/
theorem BimodCatB.rightUnitor_hom_tmul (X : BimodCatB k A) (x : X) (a : A) :
    (ρ_ X).hom.hom (bimodTensor.tmul x (regularBimod.equiv k A a)) =
      ((1 : A) ⊗ₜ[k] op a) • x :=
  (bimodTensor.rightUnitorHom_tmul X.toModuleCat x (regularBimod.equiv k A a)).trans
    (by rw [AddEquiv.symm_apply_apply])

variable (k A)

/-- The tensor product of bimodule maps is additive in each variable. -/
theorem BimodCatB.monoidalPreadditiveB : MonoidalPreadditive (BimodCatB k A) where
  whiskerLeft_zero := fun {X _ _} =>
    bimodTensor.map_zero_right (A := A) (B := A) (C := A) (𝟙 X)
  zero_whiskerRight := fun {Y _ _} =>
    bimodTensor.map_zero_left (A := A) (B := A) (C := A) (𝟙 Y)
  whiskerLeft_add := fun {X _ _} f g =>
    bimodTensor.map_add_right (A := A) (B := A) (C := A) (𝟙 X) f g
  add_whiskerRight := fun {Y _ _} f g =>
    bimodTensor.map_add_left (A := A) (B := A) (C := A) f g (𝟙 Y)

instance : MonoidalPreadditive (BimodCatB k A) :=
  BimodCatB.monoidalPreadditiveB k A

/-- The tensor product of bimodule maps is `k`-linear in each variable. -/
theorem BimodCatB.monoidalLinear : MonoidalLinear k (BimodCatB k A) where
  whiskerLeft_smul := fun X _ _ c f =>
    bimodTensor.map_smul_right (A := A) (B := A) (C := A) c (𝟙 X) f
  smul_whiskerRight := fun c _ _ f Y =>
    bimodTensor.map_smul_left (A := A) (B := A) (C := A) c f (𝟙 Y)

instance : MonoidalLinear k (BimodCatB k A) :=
  BimodCatB.monoidalLinear k A

end Category

end Subfactor
