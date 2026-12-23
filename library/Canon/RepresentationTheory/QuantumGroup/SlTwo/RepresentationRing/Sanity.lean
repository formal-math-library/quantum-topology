import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Canon.Lemmas.Chebyshev.SMulS
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Tests for the representation ring of quantum `sl₂`

Consequences of the definition (`V 0` is the unit, the ring is commutative, first products, every
`V n` is the Chebyshev polynomial `S_n` in `V 1`), the example `A[X]` with the polynomials `S_n`,
which are the library's classes `QuantumSl2.repClass`, uniqueness up to a unique isomorphism, the
rank homomorphism `V n ↦ n + 1`, and the monomials `X ^ n`, which do not form a representation
ring.
-/

namespace QuantumSl2

namespace IsRepresentationRing

universe u v w

section Properties

variable {A : Type u} {R : Type v} [CommRing A] [Ring R] [Algebra A R] {V : ℕ → R}

/-- Two linear maps out of a representation ring that agree on the `V n` are equal. -/
theorem linearMap_ext (h : IsRepresentationRing A V) {M : Type w} [AddCommMonoid M] [Module A M]
    {f g : R →ₗ[A] M} (e : ∀ n, f (V n) = g (V n)) : f = g :=
  (Module.Basis.mk h.linearIndependent h.span_range.ge).ext fun n => by
    rw [Module.Basis.mk_apply]
    exact e n

/-- The class `V 0` of the trivial representation is the unit. -/
theorem V_zero (h : IsRepresentationRing A V) : V 0 = 1 := by
  have e : LinearMap.mulLeft A (V 0) = LinearMap.id := h.linearMap_ext fun n => by
    rw [LinearMap.mulLeft_apply, LinearMap.id_apply, h.mul, Nat.zero_min, Finset.sum_range_one,
      Nat.dist_zero_left, mul_zero, add_zero]
  simpa using LinearMap.congr_fun e 1

/-- A representation ring is commutative. -/
theorem mul_comm' (h : IsRepresentationRing A V) (x y : R) : x * y = y * x := by
  have e : LinearMap.mul A R = (LinearMap.mul A R).flip := h.linearMap_ext fun m =>
    h.linearMap_ext fun n => by
      simp only [LinearMap.mul_apply', LinearMap.flip_apply]
      rw [h.mul, h.mul, min_comm, Nat.dist_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y

/-- Value: `V₁ V₁ = V₀ + V₂`. -/
theorem V_one_mul_V_one (h : IsRepresentationRing A V) : V 1 * V 1 = V 0 + V 2 := by
  rw [h.mul]
  simp [Finset.sum_range_succ, Nat.dist]

/-- Value: `V₂ V₃ = V₁ + V₃ + V₅`. -/
theorem V_two_mul_V_three (h : IsRepresentationRing A V) : V 2 * V 3 = V 1 + V 3 + V 5 := by
  rw [h.mul]
  simp [Finset.sum_range_succ, Nat.dist]

/-- Tensoring with the fundamental representation: `V₁ V_{n+1} = V_n + V_{n+2}`. -/
theorem V_one_mul (h : IsRepresentationRing A V) (n : ℕ) : V 1 * V (n + 1) = V n + V (n + 2) := by
  rw [h.mul, show min 1 (n + 1) = 1 by omega, Finset.sum_range_succ, Finset.sum_range_one,
    show Nat.dist 1 (n + 1) = n by simp [Nat.dist]]
  rfl

/-- Every `V n` is a polynomial in `V 1`, the Chebyshev polynomial `S_n`: `R_A = A[V₁]`. -/
theorem V_eq_aeval (h : IsRepresentationRing A V) (n : ℕ) :
    V n = Polynomial.aeval (V 1) (Polynomial.Chebyshev.S A n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.V_zero]
  | one => simp
  | more n ih0 ih1 =>
    have e : Polynomial.Chebyshev.S A ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S A ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S A (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.S_add_two A n
    rw [e, map_sub, map_mul, Polynomial.aeval_X, ← ih0, ← ih1, h.V_one_mul]
    abel

end Properties

section Examples

/-- Example: the polynomial ring `A[X]` with the Chebyshev polynomials `S_n`, for every
commutative ring `A`. -/
theorem chebyshev (A : Type u) [CommRing A] :
    IsRepresentationRing A fun n : ℕ => Polynomial.Chebyshev.S A n where
  linearIndependent := Polynomial.Chebyshev.linearIndependent_S A
  span_range := Polynomial.Chebyshev.span_range_S A
  mul := fun m n => Polynomial.Chebyshev.S_mul_S A m n

/-- Agreement with the library's classes `[V_n] = QuantumSl2.repClass A n` in `A[X]`. -/
theorem repClass (A : Type u) [CommRing A] : IsRepresentationRing A (QuantumSl2.repClass A) :=
  chebyshev A

/-- Non-example: the monomials `X ^ n` are a basis of `ℚ[X]` but do not multiply by the
Clebsch–Gordan rule: `X · X ≠ 1 + X ^ 2`. -/
theorem not_monomial :
    ¬ IsRepresentationRing ℚ fun n : ℕ => (Polynomial.X : Polynomial ℚ) ^ n := fun h => by
  have e := h.V_one_mul_V_one
  have e' := congrArg (Polynomial.eval 0) e
  simp at e'

/-- Non-example: the polynomials `S_{n+1}` satisfy no such rule: their first member is not the
unit. -/
theorem not_shift :
    ¬ IsRepresentationRing ℚ fun n : ℕ => Polynomial.Chebyshev.S ℚ (n + 1 : ℕ) := fun h => by
  have e := h.V_zero
  have e' := congrArg (Polynomial.eval 0) e
  simp at e'

end Examples

section Uniqueness

variable {A : Type u} {R : Type v} {R' : Type w} [CommRing A] [Ring R] [Algebra A R] [Ring R']
  [Algebra A R'] {V : ℕ → R} {V' : ℕ → R'}

/-- The representation ring is unique: two of them are isomorphic as `A`-algebras by a unique
isomorphism that matches the classes `V n`. -/
theorem existsUnique_algEquiv (h : IsRepresentationRing A V) (h' : IsRepresentationRing A V') :
    ∃! e : R ≃ₐ[A] R', ∀ n, e (V n) = V' n := by
  let φ : R ≃ₗ[A] R' := (Module.Basis.mk h.linearIndependent h.span_range.ge).equiv
    (Module.Basis.mk h'.linearIndependent h'.span_range.ge) (Equiv.refl ℕ)
  have hφ : ∀ n, φ (V n) = V' n := fun n => by
    have e := (Module.Basis.mk h.linearIndependent h.span_range.ge).equiv_apply n
      (Module.Basis.mk h'.linearIndependent h'.span_range.ge) (Equiv.refl ℕ)
    rwa [Module.Basis.mk_apply, Equiv.refl_apply, Module.Basis.mk_apply] at e
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    have e : (LinearMap.mul A R).compr₂ φ.toLinearMap =
        (LinearMap.mul A R').compl₁₂ φ.toLinearMap φ.toLinearMap :=
      h.linearMap_ext fun m => h.linearMap_ext fun n => by
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          LinearEquiv.coe_coe]
        rw [h.mul, map_sum, hφ, hφ, h'.mul]
        exact Finset.sum_congr rfl fun j _ => hφ _
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun e x) y
  have hone : φ 1 = 1 := by rw [← h.V_zero, hφ, h'.V_zero]
  refine ⟨AlgEquiv.ofLinearEquiv φ hone hmul, fun n => hφ n, fun e he => ?_⟩
  have e1 : e.toLinearMap = φ.toLinearMap := h.linearMap_ext fun n => by
    rw [AlgEquiv.toLinearMap_apply, he, LinearEquiv.coe_coe, hφ]
  exact AlgEquiv.ext fun x => LinearMap.congr_fun e1 x

/-- The rank: there is an algebra homomorphism `R_A → A` sending `V n`, the class of the
representation of rank `n + 1`, to `n + 1`. -/
theorem exists_rank (h : IsRepresentationRing A V) :
    ∃ f : R →ₐ[A] A, ∀ n : ℕ, f (V n) = n + 1 := by
  obtain ⟨e, he, -⟩ := existsUnique_algEquiv h (chebyshev A)
  refine ⟨(Polynomial.aeval (2 : A)).comp e.toAlgHom, fun n => ?_⟩
  have e1 : (e : R →ₐ[A] Polynomial A) (V n) = Polynomial.Chebyshev.S A n := he n
  rw [AlgHom.comp_apply, e1, Polynomial.coe_aeval_eq_eval, Polynomial.Chebyshev.S_eval_two]
  push_cast
  rfl

end Uniqueness

end IsRepresentationRing

end QuantumSl2
