/-
Formal deformations of a linear tensor category, with or without a unit object.
-/
import Canon.Lemmas.TensorCat.FormalScalar
import Mathlib.CategoryTheory.Functor.Trifunctor

/-!
# Formal deformations of a tensor category

Let `K` be a field and `C` a `K`-linear category with a tensor product `T : C ⥤ C ⥤ C`, an
associativity isomorphism `α` and, possibly, a unit object `I` with unit isomorphisms `λ` and
`ρ`. A formal deformation of `C` is a tensor category `C~` that is linear over the ring
`K[[x]]` of formal power series, in which

* the objects are those of `C`;
* the morphisms are the power series `∑ fₙ xⁿ` of morphisms of `C`, on which a power series of
  scalars acts by the Cauchy product;
* composition is the Cauchy product;
* the tensor product of objects is that of `C` (and the unit object is `I`), and the tensor
  product of morphisms is the extension of that of `C` to power series;
* modulo `x`, the associativity isomorphism is `α` (and the unit isomorphisms are `λ` and `ρ`).

The first three points are the formal extension `TensorCat.FormalExt C`, which is shown here to
be `K[[x]]`-linear. A deformation is then the remaining structure on it.

## Main definitions

* `TensorCat.FormalExt.preadditive`, `TensorCat.FormalExt.linear`: the formal extension of a
  `K`-linear category is `K[[x]]`-linear.
* `TensorCat.FormalExt.tensorSeries`: the tensor product of two power series of morphisms.
* `TensorCat.TensorUnit`: a unit object for a tensor product, with its unit isomorphisms.
* `TensorCat.FormalSeriesDeformation`: a formal deformation of a tensor category with or
  without a unit object.
-/

namespace TensorCat

open CategoryTheory

universe w v u

namespace FormalExt

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Power series of morphisms are added coefficientwise, and the Cauchy product is additive in
each argument. -/
instance preadditive : Preadditive (FormalExt C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ℕ → (X.as ⟶ Y.as)))
  add_comp X Y Z f f' g := by
    apply hom_ext
    intro n
    change ∑ p ∈ Finset.antidiagonal n, (f p.1 + f' p.1) ≫ g p.2 =
      ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 + ∑ p ∈ Finset.antidiagonal n, f' p.1 ≫ g p.2
    simp only [Preadditive.add_comp, Finset.sum_add_distrib]
  comp_add X Y Z f g g' := by
    apply hom_ext
    intro n
    change ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ (g p.2 + g' p.2) =
      ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g p.2 + ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ g' p.2
    simp only [Preadditive.comp_add, Finset.sum_add_distrib]

/-- The tensor product of two power series of morphisms, for a tensor product `T` of `C`: the
extension of the tensor product of morphisms of `C` to power series,
`(f ⊗ g)ₙ = ∑_{i + j = n} fᵢ ⊗ gⱼ`, where `f ⊗ g = (f ⊗ 𝟙) ≫ (𝟙 ⊗ g)` in `C`. -/
def tensorSeries (T : C ⥤ C ⥤ C) {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁) (g : of X₂ ⟶ of Y₂) :
    of ((T.obj X₁).obj X₂) ⟶ of ((T.obj Y₁).obj Y₂) :=
  fun n => ∑ p ∈ Finset.antidiagonal n, (T.map (f p.1)).app X₂ ≫ (T.obj Y₁).map (g p.2)

variable (K : Type w) [Field K] [Linear K C]

/-- A power series `a = ∑ aₙ xⁿ` over `K` multiplies a power series of morphisms by the Cauchy
product: `(a • f)ₙ = ∑_{i + j = n} aᵢ • fⱼ`. -/
noncomputable instance homModule (X Y : FormalExt C) : Module (PowerSeries K) (X ⟶ Y) where
  smul a f := fun n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a • f p.2
  one_smul f := by
    have h := hom_ext (scalar_comp_apply (1 : PowerSeries K) f)
    rw [scalar_one, Category.id_comp] at h
    exact h.symm
  mul_smul a b f := by
    have h : ∀ (c : PowerSeries K) (g : X ⟶ Y),
        (fun n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 c • g p.2) =
          scalar K c X ≫ g := fun c g => (hom_ext (scalar_comp_apply c g)).symm
    change (fun n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (a * b) • f p.2) =
      fun n => ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 a •
        (fun m => ∑ q ∈ Finset.antidiagonal m, PowerSeries.coeff q.1 b • f q.2) p.2
    rw [h, h b f, h a, scalar_mul, Category.assoc]
  smul_zero a := by
    funext n
    exact Finset.sum_eq_zero fun p _ => smul_zero _
  smul_add a f g := by
    funext n
    exact (Finset.sum_congr rfl fun p _ => smul_add _ (f p.2) (g p.2)).trans
      Finset.sum_add_distrib
  add_smul a b f := by
    funext n
    exact (Finset.sum_congr rfl fun p _ => by rw [map_add, add_smul]).trans
      Finset.sum_add_distrib
  zero_smul f := by
    funext n
    exact Finset.sum_eq_zero fun p _ => by rw [map_zero, zero_smul]

variable {K} in
/-- Multiplying a power series of morphisms by a power series of scalars is composing it with
the scalar series. -/
theorem smul_eq_scalar_comp (a : PowerSeries K) {X Y : FormalExt C} (f : X ⟶ Y) :
    a • f = scalar K a X ≫ f :=
  (hom_ext (scalar_comp_apply a f)).symm

/-- The formal extension of a `K`-linear category is linear over the ring `K[[x]]` of formal
power series: the Cauchy product of series of morphisms is bilinear for the action of power
series of scalars. -/
noncomputable instance linear : Linear (PowerSeries K) (FormalExt C) where
  smul_comp X Y Z a f g := by
    rw [smul_eq_scalar_comp, smul_eq_scalar_comp, Category.assoc]
  comp_smul X Y Z f a g := by
    rw [smul_eq_scalar_comp, smul_eq_scalar_comp, ← Category.assoc, ← scalar_comp,
      Category.assoc]

end FormalExt

/-- A unit for a tensor product `T` of a category `C`: a triple `(I, λ, ρ)` of a unit object `I`
and isomorphisms `λ_X : I ⊗ X ≅ X` and `ρ_X : X ⊗ I ≅ X` that are natural in `X`. -/
def TensorUnit {C : Type u} [Category.{v} C] (T : C ⥤ C ⥤ C) : Type (max u v) :=
  (I : C) × (T.obj I ≅ 𝟭 C) × (T.flip.obj I ≅ 𝟭 C)

open FormalExt

/-- A formal deformation of a tensor category. Here `C` is a category that is linear over a
field `K`, with a tensor product `T`, an associativity isomorphism `α` that is natural in its
three arguments and, in the unital case `U = some (I, λ, ρ)`, a unit object `I` with unit
isomorphisms `λ` and `ρ`; in the case `U = none` no unit is given.

The deformation is a tensor category `C~` that is linear over the ring `K[[x]]` of formal power
series. Its objects are those of `C`; its morphisms are the power series `∑ fₙ xⁿ` of morphisms
of `C`, composed by the Cauchy product, on which power series of scalars act by the Cauchy
product (the formal extension of `C`). Its tensor product of objects is `T` and, in the unital
case, its unit object is `I`; its tensor product of morphisms is the extension
`(f ⊗ g)ₙ = ∑_{i + j = n} fᵢ ⊗ gⱼ` of that of `C`, which is asked to be linear over `K[[x]]` in
each argument. What is chosen is

* an associativity isomorphism `assoc`, natural for power series of morphisms, which satisfies
  the pentagon identity and whose constant term is `α`;
* in the unital case, unit isomorphisms `leftUnitor` and `rightUnitor`, natural for power
  series of morphisms, which satisfy the triangle identity with `assoc` and whose constant
  terms are `λ` and `ρ`.

See more: crane-yetter-deformations-tensor-categories p.2
Convention: the base ring is `K⟦x⟧`, reduction modulo `x` is the constant term; `U = none` is the case without unit, `U = some (I, λ, ρ)` the unital case; `C` need not be abelian and `T` is any functor of two arguments, bilinearity being asked of the tensor product of series. -/
structure FormalSeriesDeformation (K : Type w) [Field K] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear K C] (T : C ⥤ C ⥤ C)
    (α : bifunctorComp₁₂ T T ≅ bifunctorComp₂₃ T T) (U : Option (TensorUnit T)) where
  /-- The associativity isomorphism of `C~`. -/
  assoc (X Y Z : C) :
    of ((T.obj ((T.obj X).obj Y)).obj Z) ≅ of ((T.obj X).obj ((T.obj Y).obj Z))
  /-- Modulo `x`, the associativity isomorphism of `C~` is that of `C`. -/
  assoc_zero : ∀ X Y Z : C, (assoc X Y Z).hom 0 = ((α.hom.app X).app Y).app Z
  /-- The pentagon identity. -/
  pentagon : ∀ W X Y Z : C,
    tensorSeries T (assoc W X Y).hom (𝟙 (of Z)) ≫ (assoc W ((T.obj X).obj Y) Z).hom ≫
        tensorSeries T (𝟙 (of W)) (assoc X Y Z).hom =
      (assoc ((T.obj W).obj X) Y Z).hom ≫ (assoc W X ((T.obj Y).obj Z)).hom
  /-- The associativity isomorphism is natural for power series of morphisms. -/
  assoc_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : of X₁ ⟶ of Y₁) (f₂ : of X₂ ⟶ of Y₂)
    (f₃ : of X₃ ⟶ of Y₃),
    tensorSeries T (tensorSeries T f₁ f₂) f₃ ≫ (assoc Y₁ Y₂ Y₃).hom =
      (assoc X₁ X₂ X₃).hom ≫ tensorSeries T f₁ (tensorSeries T f₂ f₃)
  /-- The tensor product of power series of morphisms is `K[[x]]`-linear in the first
  argument. -/
  tensor_linear_left : ∀ (a : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C} (f f' : of X₁ ⟶ of Y₁)
    (g : of X₂ ⟶ of Y₂),
    tensorSeries T (a • f + f') g = a • tensorSeries T f g + tensorSeries T f' g
  /-- The tensor product of power series of morphisms is `K[[x]]`-linear in the second
  argument. -/
  tensor_linear_right : ∀ (a : PowerSeries K) {X₁ Y₁ X₂ Y₂ : C} (f : of X₁ ⟶ of Y₁)
    (g g' : of X₂ ⟶ of Y₂),
    tensorSeries T f (a • g + g') = a • tensorSeries T f g + tensorSeries T f g'
  /-- In the unital case, the left unit isomorphism of `C~`. -/
  leftUnitor : ∀ u ∈ U, ∀ X : C, of ((T.obj u.1).obj X) ≅ of X
  /-- Modulo `x`, the left unit isomorphism of `C~` is that of `C`. -/
  leftUnitor_zero : ∀ (u : TensorUnit T) (hu : u ∈ U) (X : C),
    (leftUnitor u hu X).hom 0 = u.2.1.hom.app X
  /-- The left unit isomorphism is natural for power series of morphisms. -/
  leftUnitor_naturality : ∀ (u : TensorUnit T) (hu : u ∈ U) {X Y : C} (f : of X ⟶ of Y),
    tensorSeries T (𝟙 (of u.1)) f ≫ (leftUnitor u hu Y).hom = (leftUnitor u hu X).hom ≫ f
  /-- In the unital case, the right unit isomorphism of `C~`. -/
  rightUnitor : ∀ u ∈ U, ∀ X : C, of ((T.obj X).obj u.1) ≅ of X
  /-- Modulo `x`, the right unit isomorphism of `C~` is that of `C`. -/
  rightUnitor_zero : ∀ (u : TensorUnit T) (hu : u ∈ U) (X : C),
    (rightUnitor u hu X).hom 0 = u.2.2.hom.app X
  /-- The right unit isomorphism is natural for power series of morphisms. -/
  rightUnitor_naturality : ∀ (u : TensorUnit T) (hu : u ∈ U) {X Y : C} (f : of X ⟶ of Y),
    tensorSeries T f (𝟙 (of u.1)) ≫ (rightUnitor u hu Y).hom = (rightUnitor u hu X).hom ≫ f
  /-- The triangle identity. -/
  triangle : ∀ (u : TensorUnit T) (hu : u ∈ U) (X Y : C),
    (assoc X u.1 Y).hom ≫ tensorSeries T (𝟙 (of X)) (leftUnitor u hu Y).hom =
      tensorSeries T (rightUnitor u hu X).hom (𝟙 (of Y))

end TensorCat
