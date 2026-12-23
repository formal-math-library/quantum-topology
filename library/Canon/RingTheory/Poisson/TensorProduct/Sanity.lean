/-
Tests for the tensor product of Poisson algebras.
-/
import Canon.RingTheory.Poisson.TensorProduct
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Tests for the tensor product of Poisson algebras

The bracket on pure tensors, the two factors as commuting Poisson subalgebras, the universal
property and the uniqueness it gives, the exchange of the factors, the agreement with the bracket
on a tensor square of a Poisson algebra, and values on the product of two symplectic planes.
-/

noncomputable section

open TensorProduct MvPolynomial

namespace PoissonAlgebra.TensorProductSanity

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  (P : PoissonAlgebra R A) (Q : PoissonAlgebra R B)

/-- Property: the bracket of two pure tensors. -/
theorem bracket_tmul (a c : A) (b d : B) :
    (P.tensorProduct Q).bracket (a ⊗ₜ b) (c ⊗ₜ d) =
      P.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ Q.bracket b d :=
  tensorProductBracket_tmul P Q a c b d

/-- Property: each factor is a Poisson subalgebra. -/
theorem bracket_factors (a c : A) (b d : B) :
    (P.tensorProduct Q).bracket (a ⊗ₜ 1) (c ⊗ₜ 1) = P.bracket a c ⊗ₜ 1 ∧
      (P.tensorProduct Q).bracket (1 ⊗ₜ b) (1 ⊗ₜ d) = 1 ⊗ₜ Q.bracket b d := by
  rw [bracket_tmul, bracket_tmul]
  simp [P.bracket_self, Q.bracket_self]

/-- Property: the two factors commute with each other. -/
theorem bracket_factors_commute (a : A) (d : B) :
    (P.tensorProduct Q).bracket (a ⊗ₜ 1) (1 ⊗ₜ d) = 0 := by
  rw [bracket_tmul]
  have hA : P.bracket a 1 = 0 := by
    have h := P.leibniz a 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.1 h
  have hB : Q.bracket 1 d = 0 := by
    have h := Q.bracket_skew_and_leibniz.2 1 1 d
    simp only [mul_one, one_mul] at h
    exact left_eq_add.1 h
  simp [hA, hB]

/-- Property: universal property. Two maps of Poisson algebras `f : A → C` and `g : B → C` whose
values commute with each other for the bracket of `C` give a map of Poisson algebras
`a ⊗ b ↦ f a * g b`. -/
theorem productMap_bracket {C : Type*} [CommRing C] [Algebra R C] (S : PoissonAlgebra R C)
    (f : A →ₐ[R] C) (g : B →ₐ[R] C) (hf : ∀ a c, f (P.bracket a c) = S.bracket (f a) (f c))
    (hg : ∀ b d, g (Q.bracket b d) = S.bracket (g b) (g d))
    (hfg : ∀ a b, S.bracket (f a) (g b) = 0) (x y : A ⊗[R] B) :
    Algebra.TensorProduct.productMap f g ((P.tensorProduct Q).bracket x y) =
      S.bracket (Algebra.TensorProduct.productMap f g x)
        (Algebra.TensorProduct.productMap f g y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul c d =>
      have hgf : S.bracket (g b) (f c) = 0 := by rw [S.bracket_skew_and_leibniz.1, hfg, neg_zero]
      rw [bracket_tmul, map_add]
      simp only [Algebra.TensorProduct.productMap_apply_tmul, map_mul, hf, hg, S.leibniz,
        S.bracket_skew_and_leibniz.2, hfg, hgf]
      ring

/-- Property: uniqueness. A Poisson bracket on `A ⊗ B` for which the two factors are Poisson
subalgebras that commute with each other is that of the tensor product. -/
theorem bracket_eq_of_factors (S : PoissonAlgebra R (A ⊗[R] B))
    (hA : ∀ a c, S.bracket (a ⊗ₜ 1) (c ⊗ₜ 1) = P.bracket a c ⊗ₜ 1)
    (hB : ∀ b d, S.bracket (1 ⊗ₜ b) (1 ⊗ₜ d) = 1 ⊗ₜ Q.bracket b d)
    (hAB : ∀ a b, S.bracket (a ⊗ₜ 1) (1 ⊗ₜ b) = 0) :
    S.bracket = (P.tensorProduct Q).bracket := by
  have h := productMap_bracket P Q S Algebra.TensorProduct.includeLeft
    Algebra.TensorProduct.includeRight (fun a c => (hA a c).symm) (fun b d => (hB b d).symm) hAB
  have hid : Algebra.TensorProduct.productMap
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
      Algebra.TensorProduct.includeRight = AlgHom.id R _ :=
    Algebra.TensorProduct.ext' fun a b => by simp
  simp only [hid, AlgHom.id_apply] at h
  exact LinearMap.ext₂ fun x y => (h x y).symm

/-- Property: the exchange of the factors carries `P ⊗ Q` to `Q ⊗ P`. -/
theorem bracket_comm (x y : A ⊗[R] B) :
    Algebra.TensorProduct.comm R A B ((P.tensorProduct Q).bracket x y) =
      (Q.tensorProduct P).bracket (Algebra.TensorProduct.comm R A B x)
        (Algebra.TensorProduct.comm R A B y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul c d =>
      simp only [bracket_tmul, map_add, Algebra.TensorProduct.comm_tmul]
      exact add_comm _ _

/-- Link: on the tensor square of one Poisson algebra it is `PoissonAlgebra.tensorBracket`. -/
theorem bracket_eq_tensorBracket (x y : A ⊗[R] A) :
    (P.tensorProduct P).bracket x y = P.tensorBracket x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul c d =>
      rw [bracket_tmul]
      simp [PoissonAlgebra.tensorBracket, add_comm]

/-- Value: on two symplectic planes `{x ⊗ x, y ⊗ y} = 1 ⊗ x y + x y ⊗ 1`. -/
theorem bracket_planes :
    ((PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℚ)).tensorProduct
        (PoissonPlane.planeBracket 1)).bracket ((X 0) ⊗ₜ (X 0)) ((X 1) ⊗ₜ (X 1)) =
      (1 : PoissonPlane.Plane ℚ) ⊗ₜ[ℚ] (X 0 * X 1 : PoissonPlane.Plane ℚ) +
        (X 0 * X 1 : PoissonPlane.Plane ℚ) ⊗ₜ (1 : PoissonPlane.Plane ℚ) := by
  rw [bracket_tmul, PoissonPlane.planeBracket_apply]
  simp [pderiv_X]

/-- Value: the second factor keeps its bracket, `{1 ⊗ x, 1 ⊗ y} = 1 ⊗ 1`, which is not zero. -/
theorem bracket_second_plane :
    ((PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℚ)).tensorProduct
        (PoissonPlane.planeBracket 1)).bracket ((1 : PoissonPlane.Plane ℚ) ⊗ₜ (X 0))
        ((1 : PoissonPlane.Plane ℚ) ⊗ₜ (X 1)) =
      (1 : PoissonPlane.Plane ℚ) ⊗ₜ[ℚ] (1 : PoissonPlane.Plane ℚ) := by
  rw [bracket_tmul, PoissonPlane.planeBracket_apply, PoissonPlane.planeBracket_apply]
  simp [pderiv_X]

end PoissonAlgebra.TensorProductSanity

end
