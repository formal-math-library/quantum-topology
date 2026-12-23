/-
The Poisson bracket on a tensor product of Poisson algebras.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The tensor product of two Poisson algebras

The tensor product of two Poisson algebras has the bracket
`{a ⊗ b, c ⊗ d} = {a, c} ⊗ b d + a c ⊗ {b, d}`.  It is the coordinate ring of the product of
two affine Poisson schemes.

## Main definitions

* `PoissonAlgebra.tensorProduct`: the Poisson algebra on `A ⊗ B`.
-/

noncomputable section

open TensorProduct

namespace PoissonAlgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- A bracket is skew-symmetric and a derivation in its first argument. -/
theorem bracket_skew_and_leibniz {S : Type*} [CommRing S] [Algebra R S] (P : PoissonAlgebra R S) :
    (∀ u v, P.bracket v u = -P.bracket u v) ∧
      ∀ u v w, P.bracket (u * v) w = u * P.bracket v w + v * P.bracket u w := by
  have anti : ∀ u v, P.bracket v u = -P.bracket u v := fun u v ↦ by
    have := P.bracket_self (u + v)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
    linear_combination this
  refine ⟨anti, fun u v w ↦ ?_⟩
  rw [anti w, P.leibniz, anti u w, anti v w]
  ring

/-- The bilinear map underlying the bracket on a tensor product. -/
def tensorProductBracket (P : PoissonAlgebra R A) (Q : PoissonAlgebra R B) :
    A ⊗[R] B →ₗ[R] A ⊗[R] B →ₗ[R] A ⊗[R] B :=
  TensorProduct.curry <|
    (TensorProduct.map (TensorProduct.lift P.bracket) (LinearMap.mul' R B) +
        TensorProduct.map (LinearMap.mul' R A) (TensorProduct.lift Q.bracket)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A B A B).toLinearMap

/-- The bracket on pure tensors. -/
theorem tensorProductBracket_tmul (P : PoissonAlgebra R A) (Q : PoissonAlgebra R B) (a c : A)
    (b d : B) : tensorProductBracket P Q (a ⊗ₜ b) (c ⊗ₜ d) =
      P.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ Q.bracket b d := by
  simp [tensorProductBracket]

/-- The tensor product of the Poisson algebras `(A, P)` and `(B, Q)`: the algebra `A ⊗ B` with
the bracket determined on pure tensors by `{a ⊗ b, c ⊗ d} = {a, c} ⊗ b d + a c ⊗ {b, d}`, so
that the two factors are Poisson subalgebras that commute with each other.

See more: standard textbooks -/
def tensorProduct (P : PoissonAlgebra R A) (Q : PoissonAlgebra R B) :
    PoissonAlgebra R (A ⊗[R] B) where
  bracket := tensorProductBracket P Q
  bracket_self := by
    have swapA := P.bracket_skew_and_leibniz.1
    have swapB := Q.bracket_skew_and_leibniz.1
    have swap : ∀ x y, tensorProductBracket P Q y x = -tensorProductBracket P Q x y := fun x y ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', neg_add]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy', neg_add]
        | tmul c d =>
          simp only [tensorProductBracket_tmul, swapA a c, swapB b d, mul_comm c a, mul_comm d b,
            neg_tmul, tmul_neg, neg_add]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorProductBracket_tmul, P.bracket_self, Q.bracket_self]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy, zero_add, add_zero, swap x y]
      exact neg_add_cancel _
  jacobi x y z := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']; abel
      | tmul c d =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, hz, hz']; abel
        | tmul e f =>
          have hA := P.bracket_skew_and_leibniz.2
          have hB := Q.bracket_skew_and_leibniz.2
          simp only [tensorProductBracket_tmul, map_add, LinearMap.add_apply, P.leibniz,
            Q.leibniz, P.jacobi a c e, Q.jacobi b d f, hA, hB, add_tmul, tmul_add]
          simp only [P.bracket_skew_and_leibniz.1 a c, Q.bracket_skew_and_leibniz.1 b d, mul_neg,
            neg_tmul, tmul_neg, mul_comm, mul_left_comm]
          abel
  leibniz x y z := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul, mul_add]; abel
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']; abel
      | tmul c d =>
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']; abel
        | tmul e f =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorProductBracket_tmul, P.leibniz,
            Q.leibniz, add_tmul, tmul_add, add_mul, mul_add]
          simp only [mul_comm, mul_left_comm]
          abel

end PoissonAlgebra
