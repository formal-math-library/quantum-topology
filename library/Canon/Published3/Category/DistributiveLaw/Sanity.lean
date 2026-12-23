/-
Tests for distributive laws between algebras.
-/
import Canon.Published3.Category.DistributiveLaw
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for distributive laws between algebras

* A morphism `B ⊗ A ⟶ A ⊗ B` is a distributive law exactly if it makes `A ⊗ B` an algebra
  (`isDistributiveLaw_iff`).
* In a braided category the braiding is a distributive law, and all the braidings between the
  algebras of a family are compatible (`isDistributiveLaw_braiding`,
  `isDistributiveFamily_braiding`).
* For three algebras with compatible laws the third moves past the twisted tensor product of the
  first two (`isDistributiveLaw_tensor`).
* An action of a monoid on another one gives their semidirect product (`isDistributiveLaw_action`,
  `twistedMul_action`).
* The identity of `A ⊗ A` is in general no distributive law (`not_isDistributiveLaw_id`), and
  distributive laws between three algebras need not be compatible (`not_isDistributiveFamily_conj`).
-/

namespace Published3.IsDistributiveLaw.Sanity

open CategoryTheory MonoidalCategory MonObj

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### The algebra `A ⊗ B` -/

section

variable {A B : C} [MonObj A] [MonObj B] {Ω : B ⊗ A ⟶ A ⊗ B}

variable (Ω) in
theorem twistedMul_eq :
    twistedMul Ω = 𝟙 _ ⊗≫ A ◁ Ω ▷ B ⊗≫ μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by
  rw [twistedMul, tensorHom_def]
  monoidal

variable (Ω) in
/-- The product with an element of `A` on the right. -/
theorem whiskerLeft_twistedMul : (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ twistedMul Ω =
    (α_ A B A).hom ≫ A ◁ Ω ≫ (α_ A A B).inv ≫ μ[A] ▷ B := by
  rw [twistedMul_eq]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ ((B ⊗ A) ◁ η[B] ≫ Ω ▷ B) ⊗≫ μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Ω ⊗≫ ((A ⊗ A) ◁ (B ◁ η[B]) ≫ μ[A] ▷ (B ⊗ B)) ⊗≫ A ◁ μ[B] := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Ω ⊗≫ μ[A] ▷ (B ⊗ 𝟙_ C) ⊗≫ A ◁ (B ◁ η[B] ≫ μ[B]) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [mul_one]; monoidal

variable (Ω) in
/-- The product with an element of `B` on the left. -/
theorem whiskerRight_twistedMul : ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫ twistedMul Ω =
    (α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] := by
  rw [twistedMul_eq]
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ▷ (B ⊗ A) ≫ A ◁ Ω) ▷ B ⊗≫ μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by monoidal
    _ = 𝟙 _ ⊗≫ Ω ▷ B ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [one_mul]; monoidal

variable (Ω) in
/-- The product with `1 ⊗ 1` on the left. -/
theorem unit_twistedMul :
    ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ (A ⊗ B) ≫ twistedMul Ω =
      𝟙 _ ⊗≫ (η[B] ▷ A ≫ Ω) ▷ B ⊗≫ A ◁ μ[B] := by
  calc
    _ = 𝟙 _ ⊗≫ η[B] ▷ A ▷ B ⊗≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫ twistedMul Ω := by
      rw [tensorHom_def']; monoidal
    _ = _ := by rw [whiskerRight_twistedMul]; monoidal

variable (Ω) in
/-- The product with `1 ⊗ 1` on the right. -/
theorem twistedMul_unit :
    (A ⊗ B) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ≫ twistedMul Ω =
      𝟙 _ ⊗≫ A ◁ (B ◁ η[A] ≫ Ω) ⊗≫ μ[A] ▷ B := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ η[A] ⊗≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ twistedMul Ω := by
      rw [tensorHom_def]; monoidal
    _ = _ := by rw [whiskerLeft_twistedMul]; monoidal

theorem twistedMul_mul_left (h : IsDistributiveLaw A B Ω) :
    twistedMul Ω ▷ (A ⊗ B) ≫ twistedMul Ω =
      𝟙 _ ⊗≫ A ◁ Ω ▷ B ▷ A ▷ B ⊗≫ A ◁ A ◁ B ◁ Ω ▷ B ⊗≫ A ◁ A ◁ Ω ▷ B ▷ B ⊗≫
        (μ[A] ▷ A ≫ μ[A]) ▷ (B ⊗ B ⊗ B) ⊗≫ A ◁ (μ[B] ▷ B ≫ μ[B]) := by
  rw [twistedMul_eq]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ Ω ▷ B ▷ A ▷ B ⊗≫ μ[A] ▷ (B ⊗ B ⊗ A ⊗ B) ⊗≫
          A ◁ (μ[B] ▷ A ≫ Ω) ▷ B ⊗≫ μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Ω ▷ B ▷ A ▷ B ⊗≫ (μ[A] ▷ (((B ⊗ B) ⊗ A) ⊗ B) ≫
          A ◁ (((α_ B B A).hom ≫ B ◁ Ω ≫ (α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom) ▷ B)) ⊗≫
          ((A ⊗ A) ◁ (μ[B] ▷ B) ≫ μ[A] ▷ (B ⊗ B)) ⊗≫ A ◁ μ[B] := by
      rw [h.mul_right]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Ω ▷ B ▷ A ▷ B ⊗≫
          (A ⊗ A) ◁ (((α_ B B A).hom ≫ B ◁ Ω ≫ (α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom) ▷ B) ⊗≫
          μ[A] ▷ ((A ⊗ B ⊗ B) ⊗ B) ⊗≫ μ[A] ▷ ((B ⊗ B) ⊗ B) ⊗≫ A ◁ μ[B] ▷ B ⊗≫ A ◁ μ[B] := by
      rw [whisker_exchange, ← whisker_exchange]; monoidal
    _ = _ := by monoidal

theorem twistedMul_mul_right (h : IsDistributiveLaw A B Ω) :
    (A ⊗ B) ◁ twistedMul Ω ≫ twistedMul Ω =
      𝟙 _ ⊗≫ A ◁ B ◁ A ◁ Ω ▷ B ⊗≫ A ◁ Ω ▷ A ▷ B ▷ B ⊗≫ A ◁ A ◁ Ω ▷ B ▷ B ⊗≫
        (A ◁ μ[A] ≫ μ[A]) ▷ (B ⊗ B ⊗ B) ⊗≫ A ◁ (B ◁ μ[B] ≫ μ[B]) := by
  rw [twistedMul_eq]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ A ◁ Ω ▷ B ⊗≫ A ◁ B ◁ (μ[A] ▷ (B ⊗ B) ≫ A ◁ μ[B]) ⊗≫
          A ◁ Ω ▷ B ⊗≫ μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ A ◁ Ω ▷ B ⊗≫ A ◁ ((B ⊗ (A ⊗ A)) ◁ μ[B] ≫ (B ◁ μ[A] ≫ Ω) ▷ B) ⊗≫
          μ[A] ▷ (B ⊗ B) ⊗≫ A ◁ μ[B] := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ A ◁ Ω ▷ B ⊗≫ A ◁ ((α_ B A A).inv ≫ Ω ▷ A ≫ (α_ A B A).hom ≫ A ◁ Ω ≫
          (α_ A A B).inv ≫ μ[A] ▷ B) ▷ (B ⊗ B) ⊗≫ ((A ⊗ A) ◁ (B ◁ μ[B]) ≫ μ[A] ▷ (B ⊗ B)) ⊗≫
          A ◁ μ[B] := by
      rw [← h.mul_left, whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem twistedMul_assoc (h : IsDistributiveLaw A B Ω) :
    twistedMul Ω ▷ (A ⊗ B) ≫ twistedMul Ω =
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ (A ⊗ B) ◁ twistedMul Ω ≫ twistedMul Ω := by
  rw [twistedMul_mul_left h, twistedMul_mul_right h, mul_assoc, mul_assoc]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (Ω ▷ (B ⊗ A) ≫ (A ⊗ B) ◁ Ω) ▷ B ⊗≫ A ◁ A ◁ Ω ▷ B ▷ B ⊗≫
          (A ◁ μ[A] ≫ μ[A]) ▷ (B ⊗ B ⊗ B) ⊗≫ A ◁ (B ◁ μ[B] ≫ μ[B]) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

theorem one_twistedMul (h : IsDistributiveLaw A B Ω) :
    ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ (A ⊗ B) ≫ twistedMul Ω = (λ_ (A ⊗ B)).hom := by
  rw [unit_twistedMul, h.one_right]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η[B] ▷ B ≫ μ[B]) := by monoidal
    _ = _ := by rw [one_mul]; monoidal

theorem twistedMul_one (h : IsDistributiveLaw A B Ω) :
    (A ⊗ B) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ≫ twistedMul Ω = (ρ_ (A ⊗ B)).hom := by
  rw [twistedMul_unit, h.one_left]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ B := by monoidal
    _ = _ := by rw [mul_one]; monoidal

theorem one_right_of_unit
    (h : ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ (A ⊗ B) ≫ twistedMul Ω = (λ_ (A ⊗ B)).hom) :
    η[B] ▷ A ≫ Ω = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[B] := by
  rw [unit_twistedMul] at h
  calc
    _ = 𝟙 _ ⊗≫ (η[B] ▷ A ≫ Ω) ⊗≫ A ◁ (B ◁ η[B] ≫ μ[B]) := by rw [mul_one]; monoidal
    _ = 𝟙 _ ⊗≫ (((𝟙_ C ⊗ A) ◁ η[B]) ≫ (η[B] ▷ A ≫ Ω) ▷ B) ⊗≫ A ◁ μ[B] := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙_ C ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ (𝟙 _ ⊗≫ (η[B] ▷ A ≫ Ω) ▷ B ⊗≫ A ◁ μ[B]) := by monoidal
    _ = _ := by rw [h]; monoidal

theorem one_left_of_unit
    (h : (A ⊗ B) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ≫ twistedMul Ω = (ρ_ (A ⊗ B)).hom) :
    B ◁ η[A] ≫ Ω = (ρ_ B).hom ≫ (λ_ B).inv ≫ η[A] ▷ B := by
  rw [twistedMul_unit] at h
  calc
    _ = 𝟙 _ ⊗≫ (B ◁ η[A] ≫ Ω) ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ B := by rw [one_mul]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ▷ (B ⊗ 𝟙_ C) ≫ A ◁ (B ◁ η[A] ≫ Ω)) ⊗≫ μ[A] ▷ B := by
      rw [← whisker_exchange]; monoidal
    _ = ((λ_ B).inv ≫ η[A] ▷ B) ▷ 𝟙_ C ≫ (𝟙 _ ⊗≫ A ◁ (B ◁ η[A] ≫ Ω) ⊗≫ μ[A] ▷ B) := by monoidal
    _ = _ := by rw [h]; monoidal

theorem mul_left_of_assoc
    (h : twistedMul Ω ▷ (A ⊗ B) ≫ twistedMul Ω =
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ (A ⊗ B) ◁ twistedMul Ω ≫ twistedMul Ω)
    (h1 : η[B] ▷ A ≫ Ω = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[B]) :
    B ◁ μ[A] ≫ Ω =
      (α_ B A A).inv ≫ Ω ▷ A ≫ (α_ A B A).hom ≫ A ◁ Ω ≫ (α_ A A B).inv ≫ μ[A] ▷ B := by
  have hi : ((ρ_ A).inv ≫ A ◁ η[B]) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ twistedMul Ω =
      μ[A] ≫ (ρ_ A).inv ≫ A ◁ η[B] := by
    rw [whiskerLeft_twistedMul]
    calc
      _ = 𝟙 _ ⊗≫ A ◁ (η[B] ▷ A ≫ Ω) ⊗≫ μ[A] ▷ B := by monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ η[B] ≫ μ[A] ▷ B) := by rw [h1]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hj : ((λ_ B).inv ≫ η[A] ▷ B) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫
      twistedMul Ω = Ω := by
    rw [whiskerLeft_twistedMul]
    calc
      _ = 𝟙 _ ⊗≫ (η[A] ▷ (B ⊗ A) ≫ A ◁ Ω) ⊗≫ μ[A] ▷ B := by monoidal
      _ = 𝟙 _ ⊗≫ Ω ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ B := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [one_mul]; monoidal
  calc
    _ = B ◁ μ[A] ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫
          twistedMul Ω := by rw [hj]
    _ = ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ A) ≫ (A ⊗ B) ◁ (μ[A] ≫ (ρ_ A).inv ≫ A ◁ η[B]) ≫
          twistedMul Ω := by
      rw [whisker_exchange_assoc]; simp
    _ = ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ A) ≫ (A ⊗ B) ◁ (((ρ_ A).inv ≫ A ◁ η[B]) ▷ A ≫
          (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B])) ≫ (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).inv ≫
          ((α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ (A ⊗ B) ◁ twistedMul Ω ≫ twistedMul Ω) := by
      rw [← hi]; simp
    _ = 𝟙 _ ⊗≫ (((λ_ B).inv ≫ η[A] ▷ B) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B])) ▷ A ⊗≫
          (((A ⊗ B) ⊗ (A ⊗ B)) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ twistedMul Ω ▷ (A ⊗ B)) ≫
          twistedMul Ω := by
      rw [← h]; monoidal
    _ = (α_ B A A).inv ≫ (((λ_ B).inv ≫ η[A] ▷ B) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫
          twistedMul Ω) ▷ A ≫ (A ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ twistedMul Ω := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hj, whiskerLeft_twistedMul]

theorem mul_right_of_assoc
    (h : twistedMul Ω ▷ (A ⊗ B) ≫ twistedMul Ω =
      (α_ (A ⊗ B) (A ⊗ B) (A ⊗ B)).hom ≫ (A ⊗ B) ◁ twistedMul Ω ≫ twistedMul Ω)
    (h1 : B ◁ η[A] ≫ Ω = (ρ_ B).hom ≫ (λ_ B).inv ≫ η[A] ▷ B) :
    μ[B] ▷ A ≫ Ω =
      (α_ B B A).hom ≫ B ◁ Ω ≫ (α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B] := by
  have hj : B ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫ twistedMul Ω =
      μ[B] ≫ (λ_ B).inv ≫ η[A] ▷ B := by
    rw [whiskerRight_twistedMul]
    calc
      _ = 𝟙 _ ⊗≫ (B ◁ η[A] ≫ Ω) ▷ B ⊗≫ A ◁ μ[B] := by monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ▷ (B ⊗ B) ≫ A ◁ μ[B]) := by rw [h1]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hi : B ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫
      twistedMul Ω = Ω := by
    rw [whiskerRight_twistedMul]
    calc
      _ = 𝟙 _ ⊗≫ ((B ⊗ A) ◁ η[B] ≫ Ω ▷ B) ⊗≫ A ◁ μ[B] := by monoidal
      _ = 𝟙 _ ⊗≫ Ω ⊗≫ A ◁ (B ◁ η[B] ≫ μ[B]) := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [mul_one]; monoidal
  calc
    _ = μ[B] ▷ A ≫ B ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫
          twistedMul Ω := by rw [hi]
    _ = (B ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ (μ[B] ≫ (λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫
          twistedMul Ω := by
      rw [← whisker_exchange_assoc]; simp
    _ = (B ⊗ B) ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ (B ◁ ((λ_ B).inv ≫ η[A] ▷ B) ≫
          ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B)) ▷ (A ⊗ B) ≫
          (twistedMul Ω ▷ (A ⊗ B) ≫ twistedMul Ω) := by
      rw [← hj]; simp
    _ = 𝟙 _ ⊗≫ B ◁ (B ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B)) ⊗≫
          (((λ_ B).inv ≫ η[A] ▷ B) ▷ ((A ⊗ B) ⊗ (A ⊗ B)) ≫ (A ⊗ B) ◁ twistedMul Ω) ≫
          twistedMul Ω := by
      rw [h]; monoidal
    _ = (α_ B B A).hom ≫ B ◁ (B ◁ ((ρ_ A).inv ≫ A ◁ η[B]) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫
          twistedMul Ω) ≫ ((λ_ B).inv ≫ η[A] ▷ B) ▷ (A ⊗ B) ≫ twistedMul Ω := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hi, whiskerRight_twistedMul]

end

/-- A morphism is a distributive law exactly if `A ⊗ B` is an algebra with the product that it gives
and the unit `1 ⊗ 1`. -/
theorem isDistributiveLaw_iff (A B : C) [MonObj A] [MonObj B] (Ω : B ⊗ A ⟶ A ⊗ B) :
    IsDistributiveLaw A B Ω ↔ ∃ M : MonObj (A ⊗ B),
      M.mul = twistedMul Ω ∧ M.one = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) := by
  refine ⟨fun h => ⟨⟨(λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]), twistedMul Ω, one_twistedMul h,
    twistedMul_one h, twistedMul_assoc h⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨M, hmul, hone⟩
  have h := M.mul_assoc
  have h1 := M.one_mul
  have h2 := M.mul_one
  rw [hmul] at h h1 h2
  rw [hone] at h1 h2
  have h3 := one_right_of_unit h1
  have h4 := one_left_of_unit h2
  exact ⟨h4, h3, mul_left_of_assoc h h3, mul_right_of_assoc h h4⟩

/-! ### Braidings -/

/-- A braiding is a distributive law. -/
theorem isDistributiveLaw_braiding [BraidedCategory C] (A B : C) [MonObj A] [MonObj B] :
    IsDistributiveLaw A B (β_ B A).hom where
  mul_left := by
    rw [BraidedCategory.braiding_naturality_right]; simp
  one_left := by
    rw [BraidedCategory.braiding_naturality_right]; simp
  mul_right := by
    rw [BraidedCategory.braiding_naturality_left]; simp
  one_right := by
    rw [BraidedCategory.braiding_naturality_left]; simp

/-- The braidings between the algebras of a family are compatible. -/
theorem isDistributiveFamily_braiding [BraidedCategory C] {ι : Type w} [Preorder ι] (A : ι → C)
    [∀ i, MonObj (A i)] : IsDistributiveFamily A fun i j _ => (β_ (A j) (A i)).hom where
  isDistributiveLaw i j _ := isDistributiveLaw_braiding (A i) (A j)
  braid i j k _ _ := by
    rw [← BraidedCategory.yang_baxter, Iso.hom_inv_id_assoc]

/-! ### Three algebras -/

theorem twistedMul_step {A B D : C} [MonObj A] [MonObj B] [MonObj D] {R : B ⊗ A ⟶ A ⊗ B}
    {S : D ⊗ A ⟶ A ⊗ D} {T : D ⊗ B ⟶ B ⊗ D} (hS : IsDistributiveLaw A D S)
    (hT : IsDistributiveLaw B D T)
    (h : (α_ D B A).hom ≫ D ◁ R ≫ (α_ D A B).inv ≫ S ▷ B ≫ (α_ A D B).hom ≫ A ◁ T =
      T ▷ A ≫ (α_ B D A).hom ≫ B ◁ S ≫ (α_ B A D).inv ≫ R ▷ D ≫ (α_ A B D).hom) :
    D ◁ twistedMul R ≫ (α_ D A B).inv ≫ S ▷ B ≫ (α_ A D B).hom ≫ A ◁ T ≫ (α_ A B D).inv =
      (α_ D (A ⊗ B) (A ⊗ B)).inv ≫
        ((α_ D A B).inv ≫ S ▷ B ≫ (α_ A D B).hom ≫ A ◁ T ≫ (α_ A B D).inv) ▷ (A ⊗ B) ≫
        (α_ (A ⊗ B) D (A ⊗ B)).hom ≫
        (A ⊗ B) ◁ ((α_ D A B).inv ≫ S ▷ B ≫ (α_ A D B).hom ≫ A ◁ T ≫ (α_ A B D).inv) ≫
        (α_ (A ⊗ B) (A ⊗ B) D).inv ≫ twistedMul R ▷ D := by
  rw [twistedMul_eq]
  calc
    _ = 𝟙 _ ⊗≫ D ◁ A ◁ R ▷ B ⊗≫ D ◁ μ[A] ▷ (B ⊗ B) ⊗≫ ((D ⊗ A) ◁ μ[B] ≫ S ▷ B) ⊗≫ A ◁ T ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ D ◁ A ◁ R ▷ B ⊗≫ (D ◁ μ[A] ≫ S) ▷ (B ⊗ B) ⊗≫ A ◁ (D ◁ μ[B] ≫ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ D ◁ A ◁ R ▷ B ⊗≫ S ▷ A ▷ (B ⊗ B) ⊗≫ A ◁ S ▷ (B ⊗ B) ⊗≫
          (μ[A] ▷ (D ⊗ B ⊗ B) ≫ A ◁ ((α_ D B B).inv ≫ T ▷ B ≫ (α_ B D B).hom ≫ B ◁ T ≫
            (α_ B B D).inv ≫ μ[B] ▷ D)) ⊗≫ 𝟙 _ := by
      rw [hS.mul_left, hT.mul_left]; monoidal
    _ = 𝟙 _ ⊗≫ ((D ⊗ A) ◁ R ≫ S ▷ (A ⊗ B)) ▷ B ⊗≫ A ◁ S ▷ (B ⊗ B) ⊗≫
          A ◁ A ◁ T ▷ B ⊗≫ A ◁ A ◁ B ◁ T ⊗≫ ((A ⊗ A) ◁ (μ[B] ▷ D) ≫ μ[A] ▷ (B ⊗ D)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ▷ (B ⊗ A) ▷ B ⊗≫ A ◁ ((α_ D B A).hom ≫ D ◁ R ≫ (α_ D A B).inv ≫ S ▷ B ≫
          (α_ A D B).hom ≫ A ◁ T) ▷ B ⊗≫ A ◁ A ◁ B ◁ T ⊗≫ μ[A] ▷ ((B ⊗ B) ⊗ D) ⊗≫
          A ◁ μ[B] ▷ D ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ S ▷ (B ⊗ A) ▷ B ⊗≫ A ◁ T ▷ A ▷ B ⊗≫ A ◁ B ◁ S ▷ B ⊗≫
          A ◁ (R ▷ (D ⊗ B) ≫ (A ⊗ B) ◁ T) ⊗≫ μ[A] ▷ ((B ⊗ B) ⊗ D) ⊗≫ A ◁ μ[B] ▷ D ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- For compatible laws between three algebras the third algebra moves past the twisted tensor
product of the first two by a distributive law. -/
theorem isDistributiveLaw_tensor {ι : Type w} [Preorder ι] (A : ι → C) [∀ i, MonObj (A i)]
    (Ω : ∀ i j : ι, i < j → (A j ⊗ A i ⟶ A i ⊗ A j)) (h : IsDistributiveFamily A Ω) (i j k : ι)
    (hij : i < j) (hjk : j < k) (M : MonObj (A i ⊗ A j)) (hmul : M.mul = twistedMul (Ω i j hij))
    (hone : M.one = (λ_ (𝟙_ C)).inv ≫ (η[A i] ⊗ₘ η[A j])) :
    IsDistributiveLaw (A i ⊗ A j) (A k) ((α_ (A k) (A i) (A j)).inv ≫
      Ω i k (hij.trans hjk) ▷ A j ≫ (α_ (A i) (A k) (A j)).hom ≫ A i ◁ Ω j k hjk ≫
        (α_ (A i) (A j) (A k)).inv) := by
  have hS := h.isDistributiveLaw i k (hij.trans hjk)
  have hT := h.isDistributiveLaw j k hjk
  have hR := h.braid i j k hij hjk
  revert hS hT hR
  generalize Ω i k (hij.trans hjk) = S, Ω j k hjk = T
  intro hS hT hR
  constructor
  · rw [hone, tensorHom_def]
    calc
      _ = 𝟙 _ ⊗≫ A k ◁ η[A i] ⊗≫ ((A k ⊗ A i) ◁ η[A j] ≫ S ▷ A j) ⊗≫ A i ◁ T ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A k ◁ η[A i] ≫ S) ⊗≫ A i ◁ (A k ◁ η[A j] ≫ T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (η[A i] ▷ A k ≫ A i ◁ ((λ_ (A k)).inv ≫ η[A j] ▷ A k)) ⊗≫ 𝟙 _ := by
        rw [hS.one_left, hT.one_left]; monoidal
      _ = _ := by monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (η[A k] ▷ A i ≫ S) ▷ A j ⊗≫ A i ◁ T ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A i ◁ (η[A k] ▷ A j ≫ T) ⊗≫ 𝟙 _ := by rw [hS.one_right]; monoidal
      _ = _ := by rw [hT.one_right]; monoidal
  · rw [hmul]
    exact twistedMul_step hS hT hR
  · calc
      _ = 𝟙 _ ⊗≫ (μ[A k] ▷ A i ≫ S) ▷ A j ⊗≫ A i ◁ T ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A k ◁ S ▷ A j ⊗≫ S ▷ A k ▷ A j ⊗≫ A i ◁ (μ[A k] ▷ A j ≫ T) ⊗≫ 𝟙 _ := by
        rw [hS.mul_right]; monoidal
      _ = 𝟙 _ ⊗≫ A k ◁ S ▷ A j ⊗≫ (S ▷ (A k ⊗ A j) ≫ (A i ⊗ A k) ◁ T) ⊗≫ A i ◁ T ▷ A k ⊗≫
            A i ◁ A j ◁ μ[A k] ⊗≫ 𝟙 _ := by
        rw [hT.mul_right]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-! ### Monoids -/

/-- A monoid as an algebra of the category of types. -/
noncomputable local instance (M : Type) [Monoid M] : MonObj M :=
  (MonTypeEquivalenceMon.inverse.obj (MonCat.of M)).mon

/-- Moving elements of `H` past those of `N`, on which they act. -/
def actionLaw (N H : Type) [SMul H N] : H ⊗ N ⟶ N ⊗ H :=
  ↾fun x => (x.1 • x.2, x.1)

/-- An action of a monoid by endomorphisms of another one is a distributive law. -/
theorem isDistributiveLaw_action (N H : Type) [Monoid N] [Monoid H] [MulDistribMulAction H N] :
    IsDistributiveLaw N H (actionLaw N H) where
  mul_left := by
    ext ⟨h, n, n'⟩
    · exact smul_mul' h n n'
    · rfl
  one_left := by
    ext ⟨h, _⟩
    · exact smul_one h
    · rfl
  mul_right := by
    ext ⟨⟨h, h'⟩, n⟩
    · exact mul_smul h h' n
    · rfl
  one_right := by
    ext ⟨_, n⟩
    · exact one_smul H n
    · rfl

/-- The product that it gives is that of the semidirect product. -/
theorem twistedMul_action (N H : Type) [Monoid N] [Monoid H] [MulDistribMulAction H N] (n n' : N)
    (h h' : H) : twistedMul (actionLaw N H) ((n, h), (n', h')) = (n * h • n', h * h') :=
  rfl

/-- Leaving the factors where they are is no distributive law. -/
theorem not_isDistributiveLaw_id :
    ¬ IsDistributiveLaw (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (𝟙 _) := by
  intro h
  have h1 := congrArg (fun f => (f (PUnit.unit, Multiplicative.ofAdd 1)).1) h.one_right
  revert h1
  change ¬ (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1
  decide

/-- A group acting on itself by conjugation. -/
abbrev conjAction (G : Type) [Group G] : MulDistribMulAction G G :=
  MulDistribMulAction.compHom G (MulAut.conj : G →* MulAut G)

/-- Of three copies of a group the last two conjugate the first, and commute with each other. -/
noncomputable def conjLaw (G : Type) [Group G] (i : Fin 3) : G ⊗ G ⟶ G ⊗ G :=
  if i = 0 then @actionLaw G G (conjAction G).toSMul else (β_ G G).hom

theorem isDistributiveLaw_conjLaw (G : Type) [Group G] (i : Fin 3) :
    IsDistributiveLaw G G (conjLaw G i) := by
  rw [conjLaw]
  split_ifs
  · exact @isDistributiveLaw_action G G _ _ (conjAction G)
  · exact isDistributiveLaw_braiding G G

/-- These laws are not compatible if the group is not commutative. -/
theorem not_isDistributiveFamily_conj :
    ¬ IsDistributiveFamily (fun _ : Fin 3 => Equiv.Perm (Fin 3)) fun i _ _ => conjLaw _ i := by
  intro h
  have h1 := congrArg (fun f => (f ((Equiv.swap 0 1, Equiv.swap 1 2), Equiv.swap 0 1)).1)
    (h.braid 0 1 2 (by decide) (by decide))
  revert h1
  change ¬ (Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹) *
    (Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 3)) =
    Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 0 1 * (Equiv.swap 0 1)⁻¹) * (Equiv.swap 1 2)⁻¹
  decide

end Published3.IsDistributiveLaw.Sanity
