/-
Central algebras: tensor categories with a central structure over a pair of braided tensor
categories, the 1-morphisms of the Morita theory of braided tensor categories.
-/
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# Central algebras

In the Morita theory of braided tensor categories of Brochier, Jordan and Snyder, a
1-morphism between braided tensor categories `A` and `B` is an `A`–`B`-central algebra: a
tensor category `C` with a braided tensor functor from `A ⊠ Bᵇᵒᵖ` to the Drinfeld centre of
`C`. Here the Drinfeld centre is Mathlib's `CategoryTheory.Center`, whose objects are pairs
of an object `z` and a half-braiding `z ⊗ x ≅ x ⊗ z`.

* `PrTensor.CentralAlg A B`: an `A`–`B`-central algebra.
* `PrTensor.CentralAlg.Regular A`: a central algebra structure on `A` itself given by its
  braiding; the identity 1-morphism of `A`.
* `PrTensor.CentralAlg.Composite C D E`: a presentation of `E` as the composite of `C` and
  `D`, their relative Deligne–Kelly tensor product over the middle braided tensor category
  with its induced tensor product and central structure.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section UnitSection

variable (C : Type*) [Category C] [MonoidalCategory C] (D : Type*) [Category D]
  [MonoidalCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- The functor `c ↦ (c, 𝟙)` into a product of monoidal categories is monoidal. -/
@[instance_reducible]
def sectLMonoidal : (Prod.sectL C (𝟙_ D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ D))
      μIso_hom_natural_left := by
        intro X Y f Z
        ext <;> simp [Prod.sectL]
      μIso_hom_natural_right := by
        intro X Y Z f
        ext <;> simp [Prod.sectL]
      associativity := by
        intro X Y Z
        ext
        · simp [Prod.sectL]
        · simp [Prod.sectL]
          monoidal_coherence
      left_unitality := by
        intro X
        ext <;> simp [Prod.sectL]
      right_unitality := by
        intro X
        ext
        · simp [Prod.sectL]
        · simp [Prod.sectL]
          monoidal_coherence }

set_option backward.isDefEq.respectTransparency false in
/-- The functor `d ↦ (𝟙, d)` into a product of monoidal categories is monoidal. -/
@[instance_reducible]
def sectRMonoidal : (Prod.sectR (𝟙_ C) D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (λ_ (𝟙_ C)) (Iso.refl (X ⊗ Y))
      μIso_hom_natural_left := by
        intro X Y f Z
        ext <;> simp [Prod.sectR]
      μIso_hom_natural_right := by
        intro X Y Z f
        ext <;> simp [Prod.sectR]
      associativity := by
        intro X Y Z
        ext
        · simp [Prod.sectR]
          monoidal_coherence
        · simp [Prod.sectR]
      left_unitality := by
        intro X
        ext <;> simp [Prod.sectR]
      right_unitality := by
        intro X
        ext
        · simp [Prod.sectR]
          monoidal_coherence
        · simp [Prod.sectR] }

end UnitSection

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- An `A`–`B`-central algebra, for braided tensor categories `A` and `B` in the presentable
setting: a tensor category `C` with an `A ⊠ Bᵇᵒᵖ`-central structure, that is a functor
`(a, b) ↦ F (a ⊠ b)` from `A × B` to the Drinfeld centre of `C` that is cocontinuous and
linear in each variable, monoidal for the componentwise tensor product, and braided for the
braiding of `A` and the reversed braiding of `B`. Each `F (a ⊠ b)` is an object of `C`
with a half-braiding `F (a ⊠ b) ⊗ x ≅ x ⊗ F (a ⊠ b)`. These are the 1-morphisms of the
Morita theory of braided tensor categories.

The Drinfeld centre of the source has half-braidings `x ⊗ z ≅ z ⊗ x`, and it is this one with the
reversed braiding. So an `A`–`B`-central algebra here is an `Aᵇᵒᵖ`–`Bᵇᵒᵖ`-central algebra of the
source, with the same `C`. It is also an `A`–`B`-central algebra of the source with the opposite
tensor product on `C` (`FurtherNotions.RightCentre.CentralAlgebra.equivCentralAlg`).

Convention: the braided tensor functor out of the Deligne–Kelly product `A ⊠ Bᵇᵒᵖ` is given by its restriction to pairs, a functor out of `A × B` cocontinuous and linear in each variable, the same datum by the universal property; half-braidings move the central object from the left to the right, in the source's Drinfeld centre from the right to the left, which reverses the braiding of the centre.

See more: brochier-jordan-snyder-dualizability p.34
See more: brochier-jordan-snyder-dualizability p.35 -/
structure CentralAlg (A B : BrTensCat k) where
  /-- The underlying tensor category. -/
  toTensCat : TensCat k
  /-- The central functor `(a, b) ↦ F (a ⊠ b)`. -/
  functor : A.carrier × B.bop.carrier ⥤ Center toTensCat.carrier
  /-- The central functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The central functor is braided, for the reversed braiding on the second factor. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The central functor is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear :
    IsCocontinuousBilinear k (Functor.curry.obj (functor ⋙ Center.forget toTensCat.carrier))

namespace CentralAlg

variable {A B : BrTensCat k}

/-- The type of objects of the underlying tensor category of a central algebra. -/
abbrev carrier (C : CentralAlg A B) : Type (u + 1) :=
  C.toTensCat.carrier

instance instMonoidal (C : CentralAlg A B) : C.functor.Monoidal :=
  C.monoidal

/-- The restriction `a ↦ F (a ⊠ 𝟙)` of the central functor of an `A`–`B`-central algebra to
`A`, a monoidal functor to the Drinfeld centre. -/
abbrev left (C : CentralAlg A B) : A.carrier ⥤ Center C.carrier :=
  Prod.sectL A.carrier (𝟙_ B.bop.carrier) ⋙ C.functor

/-- The restriction `b ↦ F (𝟙 ⊠ b)` of the central functor of an `A`–`B`-central algebra to
`B`, a monoidal functor to the Drinfeld centre. -/
abbrev right (C : CentralAlg A B) : B.bop.carrier ⥤ Center C.carrier :=
  Prod.sectR (𝟙_ A.carrier) B.bop.carrier ⋙ C.functor

attribute [local instance] endofunctorMonoidalCategory

/-- The left action of `A` on an `A`–`B`-central algebra `C` through its central functor:
`a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c`. -/
@[instance_reducible]
noncomputable def leftAction (C : CentralAlg A B) : MonoidalLeftAction A.carrier C.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((C.left ⋙ Center.forget C.carrier) ⋙
      MonoidalLeftAction.curriedActionMop C.carrier C.carrier)

/-- The right action of `B` on an `A`–`B`-central algebra `C` through its central functor:
`c ⊙ᵣ b = c ⊗ F (𝟙 ⊠ b)`. -/
@[instance_reducible]
noncomputable def rightAction (C : CentralAlg A B) : MonoidalRightAction B.carrier C.carrier :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    ((C.right ⋙ Center.forget C.carrier) ⋙
      MonoidalRightAction.curriedAction C.carrier C.carrier)

/-- A regular central algebra structure on a braided tensor category `A`: a central functor
`(a, b) ↦ F (a ⊠ b)` from `A × A` to the Drinfeld centre of `A` itself whose restrictions
to the two factors are, up to monoidal isomorphism, the canonical functors given by the
braiding `β` of `A`: `a ↦ (a, β_{a,-})` on the first factor and `b ↦ (b, β_{-,b}⁻¹)` on
the second. With it `A` is an `A`–`A`-central algebra, the identity 1-morphism of `A`.

Convention: in Mathlib's Drinfeld centre the central object stands on the left of its half-braiding, so the two canonical functors are `a ↦ (a, β_{a,-})` and `b ↦ (b, β_{-,b}⁻¹)`, the second being Mathlib's canonical functor of the braiding reverse.

See more: brochier-jordan-snyder-dualizability p.35
See more: brochier-jordan-snyder-dualizability p.29 -/
structure Regular (A : BrTensCat k) where
  /-- The central functor `(a, b) ↦ F (a ⊠ b)`. -/
  functor : A.carrier × A.bop.carrier ⥤ Center A.carrier
  /-- The central functor is monoidal for the componentwise tensor product. -/
  [monoidal : functor.Monoidal]
  /-- The central functor is braided, for the reversed braiding on the second factor. -/
  isProdBraided : TensorCat.IsProdBraided functor
  /-- The central functor is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear :
    IsCocontinuousBilinear k (Functor.curry.obj (functor ⋙ Center.forget A.carrier))
  /-- On the first factor the central functor is `a ↦ (a, β_{a,-})`. -/
  leftIso : Prod.sectL A.carrier (𝟙_ A.bop.carrier) ⋙ functor ≅ Center.ofBraided A.carrier
  /-- The isomorphism on the first factor is monoidal. -/
  leftIso_isMonoidal : NatTrans.IsMonoidal leftIso.hom
  /-- On the second factor the central functor is `b ↦ (b, β_{-,b}⁻¹)`. -/
  rightIso :
    Prod.sectR (𝟙_ A.carrier) A.bop.carrier ⋙ functor ≅ Center.ofBraided A.bop.carrier
  /-- The isomorphism on the second factor is monoidal. -/
  rightIso_isMonoidal : NatTrans.IsMonoidal rightIso.hom

/-- The `A`–`A`-central algebra `A` of a regular central algebra structure. -/
def Regular.toCentralAlg {A : BrTensCat k} (R : Regular A) : CentralAlg A A where
  toTensCat := A.toTensCat
  functor := R.functor
  monoidal := R.monoidal
  isProdBraided := R.isProdBraided
  isCocontinuousBilinear := R.isCocontinuousBilinear

section Composite

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {A₁ A₂ A₃ : BrTensCat k}

/-- A presentation of the `A₁`–`A₃`-central algebra `E` as the composite of the
`A₁`–`A₂`-central algebra `C` and the `A₂`–`A₃`-central algebra `D`. The braided tensor
category `A₂` acts on `C` from the right by `c ⊗ F_C (𝟙 ⊠ a)` and on `D` from the left by
`F_D (a ⊠ 𝟙) ⊗ d`. The presentation consists of
* an `A₂`-balanced functor `(c, d) ↦ c ⊠ d` from `C × D` to `E` that exhibits `E` as the
  relative Deligne–Kelly tensor product of `C` and `D` over `A₂`;
* a monoidal structure on this functor for the componentwise tensor product, compatible
  with the balancing: moving `a` from `c₁` to `d₁` inside `(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂)` is
  moving it inside `(c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)` after passing it across `c₂` with the
  half-braiding of `C`, and likewise for `c₂` and `d₂` with the half-braiding of `D`;
* a monoidal isomorphism `F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃) ≅ F_E (a₁ ⊠ a₃)` under which the
  half-braiding of `F_E (a₁ ⊠ a₃)` with `c ⊠ d` is the pair of the half-braidings of
  `F_C (a₁ ⊠ 𝟙)` with `c` and of `F_D (𝟙 ⊠ a₃)` with `d`.

This is the composition of 1-morphisms of the Morita theory of braided tensor categories.
Every relative Deligne–Kelly tensor product of `C` and `D` over `A₂` has such a presentation,
and any two differ by a monoidal equivalence compatible with the central functors.

Convention: `C ⊠_{A₂} D` is known up to equivalence, so it is given by a presentation: the universal balanced functor, monoidal through the two half-braidings. Proved: every relative product has one (`exists_of_isRelativeDeligneKellyProduct`), unique (`exists_monoidal_equivalence_centralAlg`).

See more: brochier-jordan-snyder-dualizability p.37
See more: brochier-jordan-snyder-dualizability p.38 -/
structure Composite (C : CentralAlg A₁ A₂) (D : CentralAlg A₂ A₃) (E : CentralAlg A₁ A₃) where
  /-- The balanced functor `(c, d) ↦ c ⊠ d`. -/
  balanced : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier
  /-- The balanced functor is universal. -/
  isRelativeDeligneKellyProduct : IsRelativeDeligneKellyProduct k balanced
  /-- The functor `(c, d) ↦ c ⊠ d` is monoidal for the componentwise tensor product. -/
  [monoidal : (Functor.uncurry.obj balanced.functor).Monoidal]
  /-- The balancing in the first pair of variables is compatible with the tensor product,
  through the half-braiding of `C`. -/
  balancing_tensor_left (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier) :
    ((balanced.balancing c₁ a d₁).hom ▷ (Functor.uncurry.obj balanced.functor).obj (c₂, d₂)) ≫
        μ (Functor.uncurry.obj balanced.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj balanced.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom ((α_ c₁ (C.right.obj a).1 c₂).hom ≫
            (c₁ ◁ ((C.right.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (C.right.obj a).1).inv)
            (𝟙 (d₁ ⊗ d₂))) ≫
          (balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)
  /-- The balancing in the second pair of variables is compatible with the tensor product,
  through the half-braiding of `D`. -/
  balancing_tensor_right (c₁ c₂ : C.carrier) (a : A₂.carrier) (d₁ d₂ : D.carrier) :
    ((Functor.uncurry.obj balanced.functor).obj (c₁, d₁) ◁ (balanced.balancing c₂ a d₂).hom) ≫
        μ (Functor.uncurry.obj balanced.functor) (c₁, d₁) (c₂, a ⊙ₗ d₂) =
      μ (Functor.uncurry.obj balanced.functor) (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
          (balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (D.left.obj a).1 d₁ d₂).inv ≫
                (((D.left.obj a).2.β d₁).hom ▷ d₂) ≫ (α_ d₁ (D.left.obj a).1 d₂).hom))
  /-- The isomorphism `F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃) ≅ F_E (a₁ ⊠ a₃)`. -/
  centralIso :
    ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
        Functor.uncurry.obj balanced.functor ≅
      E.functor ⋙ Center.forget E.carrier
  /-- The isomorphism of central functors is monoidal. -/
  centralIso_isMonoidal : NatTrans.IsMonoidal centralIso.hom
  /-- The half-braiding of `F_E (a₁ ⊠ a₃)` with `c ⊠ d` is the pair of half-braidings. -/
  centralIso_halfBraiding (p : A₁.carrier × A₃.bop.carrier) (c : C.carrier) (d : D.carrier) :
    (centralIso.hom.app p ▷ (Functor.uncurry.obj balanced.functor).obj (c, d)) ≫
        ((E.functor.obj p).2.β ((Functor.uncurry.obj balanced.functor).obj (c, d))).hom =
      μ (Functor.uncurry.obj balanced.functor) ((C.left.obj p.1).1, (D.right.obj p.2).1) (c, d) ≫
        (Functor.uncurry.obj balanced.functor).map
          (Prod.mkHom ((C.left.obj p.1).2.β c).hom ((D.right.obj p.2).2.β d).hom) ≫
          δ (Functor.uncurry.obj balanced.functor) (c, d)
            ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫
            ((Functor.uncurry.obj balanced.functor).obj (c, d) ◁ centralIso.hom.app p)

end Composite

end CentralAlg

end PrTensor
