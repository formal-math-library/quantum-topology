import Canon.Braid.Perm
import Canon.CategoryTheory.Monoidal.YangBaxterEquation
import Canon.Published2.SetYangBaxter
import Canon.YangBaxter.QuantumEquation
import Mathlib.Algebra.Quandle
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tests for set-theoretical solutions of the Yang–Baxter equation

The entries of the new tuples, the flip and its action by permutations, racks, a bijection that is
no solution, the Yang–Baxter equation in the monoidal category of types, and the solution of the
quantum Yang–Baxter equation on a vector space with a basis.
-/

namespace Published2.SetYangBaxter.Sanity

universe u

open Braid CategoryTheory TensorProduct Quandles

variable {X : Type*}

/-- The action on an `n`-tuple changes the entries in the places `a = i` and `b = i + 1`. -/
theorem act_apply (r : X × X ≃ X × X) {n : ℕ} (i : Fin (n - 1)) (x : Fin n → X) {a b : Fin n}
    (ha : a.1 = i) (hb : b.1 = i + 1) (c : Fin n) :
    act r i x c = if c = a then (r (x a, x b)).1 else if c = b then (r (x a, x b)).2 else x c := by
  obtain ⟨a, ha'⟩ := a
  obtain ⟨b, hb'⟩ := b
  obtain rfl : a = i := ha
  obtain rfl : b = i + 1 := hb
  refine (Function.update_apply _ _ _ _).trans ?_
  rw [Function.update_apply]
  have hne : (⟨i, ha'⟩ : Fin n) ≠ ⟨i + 1, hb'⟩ := by simp
  by_cases h1 : c = ⟨i, ha'⟩
  · subst h1
    rw [if_pos rfl]
    exact (if_neg hne).trans (if_pos rfl)
  · rw [if_neg h1]
    exact if_congr Iff.rfl rfl (if_neg h1)

/-- The action in the first two places of a triple. -/
theorem act_zero (r : X × X ≃ X × X) (x y z : X) :
    act (n := 3) r 0 ![x, y, z] = ![(r (x, y)).1, (r (x, y)).2, z] := by
  funext a
  fin_cases a <;> rfl

/-- The action in the last two places of a triple. -/
theorem act_one (r : X × X ≃ X × X) (x y z : X) :
    act (n := 3) r 1 ![x, y, z] = ![x, (r (y, z)).1, (r (y, z)).2] := by
  funext a
  fin_cases a <;> rfl

private theorem isSolution_of {r : X × X ≃ X × X}
    (h : ∀ x y z, act (n := 3) r 0 (act r 1 (act r 0 ![x, y, z])) =
      act (n := 3) r 1 (act r 0 (act r 1 ![x, y, z]))) : IsSolution r :=
  Equiv.ext fun x => by
    rw [show x = ![x 0, x 1, x 2] by funext a; fin_cases a <;> rfl]
    exact h _ _ _

/-- The flip is a solution. -/
theorem isSolution_flip : IsSolution (Equiv.prodComm X X) :=
  isSolution_of fun x y z => by
    simp only [act_zero, act_one]
    rfl

/-- The Artin generators act by the solution in neighbouring places. -/
theorem braidAction_σ {r : X × X ≃ X × X} (hr : IsSolution r) {n : ℕ} (i : Fin (n - 1)) :
    braidAction hr n (.σ i) = act r i :=
  BraidGroup.lift_σ _ _ _ _

/-- The braids act by the flip as their permutations do. -/
theorem braidAction_flip {n : ℕ} (β : BraidGroup n) (x : Fin n → X) :
    braidAction isSolution_flip n β x = x ∘ (BraidGroup.toPerm n β).symm := by
  let ψ : BraidGroup n →* Equiv.Perm (Fin n → X) :=
    MonoidHom.mk' (fun β => (BraidGroup.toPerm n β).arrowCongr (Equiv.refl X)) fun β γ => by
      rw [map_mul]
      rfl
  have h : braidAction isSolution_flip n = ψ := BraidGroup.hom_ext fun i =>
    Equiv.ext fun x => funext fun c => by
      rw [braidAction_σ, act_apply _ i x (a := ⟨i, by omega⟩) (b := ⟨i + 1, by omega⟩) rfl rfl]
      change _ = x ((BraidGroup.toPerm n (.σ i)).symm c)
      rw [BraidGroup.toPerm, BraidGroup.lift_σ, BraidGroup.adjSwap, Equiv.symm_swap,
        Equiv.swap_apply_def]
      split_ifs <;> rfl
  exact Equiv.congr_fun (DFunLike.congr_fun h β) x

/-- A rack gives a solution. -/
theorem isSolution_rack [Rack X] {r : X × X ≃ X × X} (hr : ∀ p, r p = (p.1 ◃ p.2, p.1)) :
    IsSolution r :=
  isSolution_of fun x y z => by
    simp only [act_zero, act_one, hr]
    rw [← Shelf.self_distrib]

/-- The bijection `(x, y) ↦ (x, x + y)` of pairs is no solution. -/
theorem not_isSolution {r : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2} (hr : ∀ p, r p = (p.1, p.1 + p.2)) :
    ¬IsSolution r := fun h => by
  have h1 := Equiv.congr_fun h ![1, 0, 0]
  simp only [Equiv.Perm.mul_apply, act_zero, act_one, hr] at h1
  exact absurd (congrFun h1 1) (by decide)

/-- The solutions are those of the Yang–Baxter equation in the monoidal category of types, with one
label. -/
theorem isSolution_iff_yangBaxterEquation {X : Type u} (r : X × X ≃ X × X) : IsSolution r ↔
    MonoidalCategory.YangBaxterEquation (fun _ : Unit => X) fun _ _ => r.toIso.hom := by
  constructor
  · refine fun h a b c => ConcreteCategory.hom_ext _ _ fun w => ?_
    have h1 := Equiv.congr_fun h ![w.1, w.2.1, w.2.2]
    simp only [Equiv.Perm.mul_apply, act_zero, act_one] at h1
    exact congrArg (fun w : Fin 3 → X => (w 0, w 1, w 2)) h1
  · refine fun h => isSolution_of fun x y z => ?_
    simp only [act_zero, act_one]
    exact congrArg (fun f => (fun w : X × X × X => ![w.1, w.2.1, w.2.2]) (f.hom (x, y, z)))
      (h () () ())

/-- On a vector space with a basis, a solution gives a solution of the quantum Yang–Baxter equation.
-/
theorem isQuantumYangBaxter {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (b : Module.Basis X k V) {r : X × X ≃ X × X} (hr : IsSolution r) {R : Module.End k (V ⊗[k] V)}
    (hR : ∀ x y, R (b x ⊗ₜ b y) = b (r (y, x)).1 ⊗ₜ b (r (y, x)).2) : IsQuantumYangBaxter R := by
  refine ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨x, y⟩, z⟩ => ?_
  have h := Equiv.congr_fun hr ![z, y, x]
  simp only [Equiv.Perm.mul_apply, act_zero, act_one] at h
  simpa [hR, LinearEquiv.conj_apply] using
    congrArg (fun w : Fin 3 → X => (b (w 0) ⊗ₜ[k] b (w 1)) ⊗ₜ[k] b (w 2)) h

end Published2.SetYangBaxter.Sanity
