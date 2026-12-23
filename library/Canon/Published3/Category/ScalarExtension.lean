/-
Extension of the scalars of a linear category.
-/
import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of the scalars of a linear category

The scalars of a linear category over `k` can be extended to a commutative algebra `K` by tensoring
its spaces of morphisms with `K`.

## Main definitions

* `Published3.ScalarExtension k K C`: the `K`-linear category with the objects of `C` and the
  morphism spaces `K ⊗ Hom(X, Y)`.
* `Published3.ScalarExtension.functor`: the functor from `C` that sends `f` to `1 ⊗ f`.
-/

namespace Published3

open CategoryTheory TensorProduct

universe w w' v u

namespace ScalarExtension

section Composition

variable (k : Type w) [CommRing k] (K : Type w') [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The space `K ⊗ Hom(X, Y)` of morphisms in the extension of scalars. -/
abbrev HomSpace (X Y : C) : Type (max w' v) :=
  K ⊗[k] (X ⟶ Y)

/-- The composition of the extension of scalars: the composite of `a ⊗ f` and `b ⊗ g` is
`a b ⊗ (f ≫ g)`. -/
noncomputable def compHom (X Y Z : C) :
    HomSpace k K X Y →ₗ[k] HomSpace k K Y Z →ₗ[k] HomSpace k K X Z :=
  TensorProduct.map₂ (LinearMap.mul k K) (Linear.comp X Y Z)

variable {k K}

theorem id_compHom {X Y : C} (f : HomSpace k K X Y) : compHom k K X X Y (1 ⊗ₜ 𝟙 X) f = f := by
  induction f using TensorProduct.induction_on <;> simp_all [compHom]

theorem compHom_id {X Y : C} (f : HomSpace k K X Y) : compHom k K X Y Y f (1 ⊗ₜ 𝟙 Y) = f := by
  induction f using TensorProduct.induction_on <;> simp_all [compHom]

theorem compHom_assoc {W X Y Z : C} (f : HomSpace k K W X) (g : HomSpace k K X Y)
    (h : HomSpace k K Y Z) :
    compHom k K W Y Z (compHom k K W X Y f g) h = compHom k K W X Z f (compHom k K X Y Z g h) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | tmul a f =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add g g' hg hg' => simp [hg, hg']
    | tmul b g => induction h using TensorProduct.induction_on <;> simp_all [compHom, mul_assoc]

theorem smul_compHom {X Y Z : C} (c : K) (f : HomSpace k K X Y) (g : HomSpace k K Y Z) :
    compHom k K X Y Z (c • f) g = c • compHom k K X Y Z f g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | tmul a f => induction g using TensorProduct.induction_on <;>
      simp_all [compHom, TensorProduct.smul_tmul', mul_assoc]

theorem compHom_smul {X Y Z : C} (f : HomSpace k K X Y) (c : K) (g : HomSpace k K Y Z) :
    compHom k K X Y Z f (c • g) = c • compHom k K X Y Z f g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add f f' hf hf' => simp [hf, hf']
  | tmul a f => induction g using TensorProduct.induction_on <;>
      simp_all [compHom, TensorProduct.smul_tmul', mul_left_comm]

end Composition

/-- The objects of the extension of scalars are those of `C`. -/
def Object (_k : Type w) (_K : Type w') (C : Type u) : Type u :=
  C

variable {k : Type w} [CommRing k] {K : Type w'} [CommRing K] [Algebra k K] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C]

noncomputable instance : Category.{max w' v} (Object k K C) where
  Hom (X Y : C) := HomSpace k K X Y
  id (X : C) := 1 ⊗ₜ 𝟙 X
  comp {X Y Z : C} f g := compHom k K X Y Z f g
  id_comp := id_compHom
  comp_id := compHom_id
  assoc := compHom_assoc

noncomputable instance : Preadditive (Object k K C) where
  homGroup (X Y : C) := inferInstanceAs (AddCommGroup (HomSpace k K X Y))
  add_comp (X Y Z : C) f f' g := LinearMap.congr_fun ((compHom k K X Y Z).map_add f f') g
  comp_add (X Y Z : C) f g g' := (compHom k K X Y Z f).map_add g g'

noncomputable instance : Linear K (Object k K C) where
  homModule (X Y : C) := inferInstanceAs (Module K (HomSpace k K X Y))
  smul_comp _ _ _ := smul_compHom
  comp_smul _ _ _ := compHom_smul

end ScalarExtension

variable (k : Type w) [CommRing k] (K : Type w') [CommRing K] [Algebra k K] (C : Type u)
  [Category.{v} C] [Preadditive C] [Linear k C]

/-- The **extension of scalars** from `k` to `K` of a linear category `C` over `k`: the linear
category over `K` with the objects of `C` and the spaces `K ⊗ Hom(X, Y)` of morphisms, in which the
composite of `a ⊗ f` and `b ⊗ g` is `a b ⊗ (f ≫ g)`.

See more: dsps-dualizable-tensor-categories p.54
Convention: the source has a semisimple category over a field and a field extension, and writes `[L_l]` for this category and `L_l` for its idempotent completion; here `k` is any commutative ring and `K` a commutative algebra. -/
noncomputable def ScalarExtension : LinearCat.{w', max w' v, u} K :=
  ⟨ScalarExtension.Object k K C⟩

/-- The functor from `C` to its extension of scalars that keeps the objects and sends a morphism `f`
to `1 ⊗ f`. -/
noncomputable def ScalarExtension.functor : C ⥤ ScalarExtension k K C where
  obj X := X
  map {X Y} f := (1 ⊗ₜ f : HomSpace k K X Y)
  map_comp f g := congrArg (· ⊗ₜ[k] (f ≫ g)) (one_mul _).symm

end Published3
