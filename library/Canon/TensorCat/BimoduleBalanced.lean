/-
Balanced functors out of a product of two bimodule categories that commute with the outer
actions.
-/
import Canon.Lemmas.TensorCat.LineatorLaws
import Canon.TensorCat.Balanced
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Balanced functors of bimodule categories

Let `M` be an `A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `P` an
`A`–`C`-bimodule category. A `B`-balanced functor `F : M × N → P` in the sense of
`TensorCat.BalancedFunctor` only sees the two actions of `B`. That `F` also commutes with
the outer actions is recorded in Mathlib's terms, on the functors of one variable: for every
`n` the functor `F (-, n) : M ⥤ P` carries a left `A`-linear structure
(`CategoryTheory.Functor.LeftLinear`), with lineators `F (a ⊙ₗ m, n) ⟶ a ⊙ₗ F (m, n)`, and
for every `m` the functor `F (m, -) : N ⥤ P` carries a right `C`-linear structure
(`CategoryTheory.Functor.RightLinear`), with lineators `F (m, n ⊙ᵣ c) ⟶ F (m, n) ⊙ᵣ c`.

* `TensorCat.BalancedFunctor.IsBimoduleBalanced F A C`: these linear structures fit together
  and with the balancing of `F`.
* `TensorCat.BalancedFunctor.BimoduleStructure F A C`: the type of such linear structures.
* `TensorCat.leftLinearOfLineator`, `TensorCat.rightLinearOfLineator`: a linear structure on
  a functor from a coherent family of isomorphisms.

When `F` is a relative Deligne tensor product (`TensorCat.IsRelativeDeligneProduct`), this
says that the bimodule structure of `P` is the one that the product inherits from the outer
actions on `M` and `N`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- A `B`-balanced functor `F : M × N → P`, where `M` is an `A`–`B`-bimodule category, `N` a
`B`–`C`-bimodule category and `P` an `A`–`C`-bimodule category, whose functors of one
variable `F (-, n)` are left `A`-linear and `F (m, -)` are right `C`-linear, is a balanced
functor of bimodule categories when
* the left lineators `F (a ⊙ₗ m, n) ⟶ a ⊙ₗ F (m, n)` are natural in `n`;
* the right lineators `F (m, n ⊙ᵣ c) ⟶ F (m, n) ⊙ᵣ c` are natural in `m`;
* the two lineators commute with each other up to the middle associator of `P`;
* the left lineators commute with the balancing up to the middle associator of `M`;
* the right lineators commute with the balancing up to the middle associator of `N`. -/
def BalancedFunctor.IsBimoduleBalanced {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (F : BalancedFunctor k B M N P) (A C : Type u) [Category.{v} A] [MonoidalCategory A]
    [Category.{v} C] [MonoidalCategory C] [MonoidalLeftAction A M] [BimoduleCategory A B M]
    [MonoidalRightAction C N] [BimoduleCategory B C N] [MonoidalLeftAction A P]
    [MonoidalRightAction C P] [BimoduleCategory A C P]
    [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (F.functor.obj m) C] : Prop :=
  (∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
    (F.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (F.functor.flip.obj n') a m =
      δₗ (F.functor.flip.obj n) a m ≫ a ⊴ₗ (F.functor.obj m).map g) ∧
  (∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
    (F.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (F.functor.obj m') n c =
      δᵣ (F.functor.obj m) n c ≫ (F.functor.map f).app n ⊵ᵣ c) ∧
  (∀ (a : A) (m : M) (n : N) (c : C),
    δₗ (F.functor.flip.obj (n ⊙ᵣ c)) a m ≫ a ⊴ₗ δᵣ (F.functor.obj m) n c =
      δᵣ (F.functor.obj (a ⊙ₗ m)) n c ≫ δₗ (F.functor.flip.obj n) a m ⊵ᵣ c ≫
        (BimoduleCategory.middleAssocIso a ((F.functor.obj m).obj n) c).hom) ∧
  (∀ (a : A) (m : M) (β : B) (n : N),
    (F.balancing (a ⊙ₗ m) β n).hom ≫ δₗ (F.functor.flip.obj (β ⊙ₗ n)) a m =
      (F.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        δₗ (F.functor.flip.obj n) a (m ⊙ᵣ β) ≫ a ⊴ₗ (F.balancing m β n).hom) ∧
  ∀ (m : M) (β : B) (n : N) (c : C),
    (F.balancing m β (n ⊙ᵣ c)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso β n c).inv ≫
          δᵣ (F.functor.obj m) (β ⊙ₗ n) c =
      δᵣ (F.functor.obj (m ⊙ᵣ β)) n c ≫ (F.balancing m β n).hom ⊵ᵣ c

/-- A bimodule structure on a `B`-balanced functor `F : M × N → P`, where `M` is an
`A`–`B`-bimodule category, `N` a `B`–`C`-bimodule category and `P` an `A`–`C`-bimodule
category: left `A`-linear structures on the functors `F (-, n)` and right `C`-linear
structures on the functors `F (m, -)`, in the sense of Mathlib, with which `F` is a balanced
functor of bimodule categories. -/
def BalancedFunctor.BimoduleStructure {k : Type w} [Field k] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (F : BalancedFunctor k B M N P) (A C : Type u) [Category.{v} A] [MonoidalCategory A]
    [Category.{v} C] [MonoidalCategory C] [MonoidalLeftAction A M] [BimoduleCategory A B M]
    [MonoidalRightAction C N] [BimoduleCategory B C N] [MonoidalLeftAction A P]
    [MonoidalRightAction C P] [BimoduleCategory A C P] : Type (max u v) :=
  { s : (∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) A) ×
      (∀ m : M, Functor.RightLinear (F.functor.obj m) C) //
    letI := s.1
    letI := s.2
    F.IsBimoduleBalanced A C }

section OfLineator

variable {C : Type*} [Category C] [MonoidalCategory C] {M N : Type*} [Category M]
  [Category N]

/-- A left linear structure on a functor `F` from isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` that
are natural in both variables and compatible with the associators and the unitors of the
two actions. The isomorphisms are the lineators `δₗ`, and their inverses are `μₗ`. -/
@[reducible]
def leftLinearOfLineator [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (e : ∀ (c : C) (m : M), F.obj (c ⊙ₗ m) ≅ c ⊙ₗ F.obj m)
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      F.map (f ⊵ₗ m) ≫ (e c' m).hom = (e c m).hom ≫ f ⊵ₗ F.obj m)
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      F.map (c ⊴ₗ f) ≫ (e c m').hom = (e c m).hom ≫ c ⊴ₗ F.map f)
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ (αₗ c c' (F.obj m)).hom =
        F.map (αₗ c c' m).hom ≫ (e c (c' ⊙ₗ m)).hom ≫ c ⊴ₗ (e c' m).hom)
    (unitality : ∀ m : M, (e (𝟙_ C) m).hom ≫ (λₗ (F.obj m)).hom = F.map (λₗ m).hom) :
    F.LeftLinear C :=
  have h := leftLineator_inv_laws F e naturality_left naturality_right associativity unitality
  { μₗ := fun c m => (e c m).inv
    δₗ := fun c m => (e c m).hom
    δₗ_naturality_left := naturality_left
    δₗ_naturality_right := naturality_right
    δₗ_associativity := associativity
    δₗ_unitality_inv := h.1
    μₗ_naturality_left := h.2.1
    μₗ_naturality_right := h.2.2.1
    μₗ_associativity := h.2.2.2.1
    μₗ_unitality := h.2.2.2.2
    μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
    δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ }

/-- A right linear structure on a functor `F` from isomorphisms `F (m ⊙ᵣ c) ≅ F m ⊙ᵣ c` that
are natural in both variables and compatible with the associators and the unitors of the
two actions. The isomorphisms are the lineators `δᵣ`, and their inverses are `μᵣ`. -/
@[reducible]
def rightLinearOfLineator [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    (e : ∀ (m : M) (c : C), F.obj (m ⊙ᵣ c) ≅ F.obj m ⊙ᵣ c)
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.map (m ⊴ᵣ f) ≫ (e m c').hom = (e m c).hom ≫ F.obj m ⊴ᵣ f)
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map (f ⊵ᵣ c) ≫ (e m' c).hom = (e m c).hom ≫ F.map f ⊵ᵣ c)
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ (αᵣ (F.obj m) c c').hom =
        F.map (αᵣ m c c').hom ≫ (e (m ⊙ᵣ c) c').hom ≫ (e m c).hom ⊵ᵣ c')
    (unitality : ∀ m : M, (e m (𝟙_ C)).hom ≫ (ρᵣ (F.obj m)).hom = F.map (ρᵣ m).hom) :
    F.RightLinear C :=
  have h := rightLineator_inv_laws F e naturality_right naturality_left associativity unitality
  { μᵣ := fun m c => (e m c).inv
    δᵣ := fun m c => (e m c).hom
    δᵣ_naturality_right := naturality_right
    δᵣ_naturality_left := naturality_left
    δᵣ_associativity := associativity
    δᵣ_unitality_inv := h.1
    μᵣ_naturality_right := h.2.1
    μᵣ_naturality_left := h.2.2.1
    μᵣ_associativity := h.2.2.2.1
    μᵣ_unitality := h.2.2.2.2
    μᵣ_comp_δᵣ := fun _ _ => Iso.inv_hom_id _
    δᵣ_comp_μᵣ := fun _ _ => Iso.hom_inv_id _ }

end OfLineator

end TensorCat
