import Canon.Lemmas.Soergel.Demazure
import Canon.Published3.Soergel.BottSamelsonSplitting

/-!
# Tests for the splittings of the bimodule `B_i`

The coordinates of a pure tensor are given by the divided difference operator. The two isomorphisms
respect the action from their side, and neither respects the action from the other side. The basis
elements have the degrees `-1` and `1`.
-/

namespace Published3.Soergel.BottSamelsonSplittingSanity

open TensorProduct MvPolynomial _root_.Soergel

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

theorem leftSplitting_apply (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    (leftSplitting k n i).1 u = u.1 ⊗ₜ 1 + u.2 ⊗ₜ X (lo n i) :=
  rfl

theorem rightSplitting_apply (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    (rightSplitting k n i).1 u = 1 ⊗ₜ u.1 + X (lo n i) ⊗ₜ u.2 :=
  rfl

/-- The coordinates of `f ⊗ g` as an element of a left module: `g` is written as `p + q x_i` with
invariant polynomials `p` and `q`, where `q` is the divided difference of `g`. -/
theorem leftSplitting_symm_tmul (f g : MvPolynomial (Fin n) k) :
    (leftSplitting k n i).1.symm (f ⊗ₜ g) =
      (f * (g - demazure (lo n i) (hi n i) g * X (lo n i)), f * demazure (lo n i) (hi n i) g) := by
  let p : invariants k n i := ⟨g - demazure (lo n i) (hi n i) g * X (lo n i),
    (mem_invariants k n i _).mpr (rename_swap_sub_demazure_mul_X (lo_ne_hi n i) g)⟩
  let q : invariants k n i := ⟨demazure (lo n i) (hi n i) g,
    (mem_invariants k n i _).mpr (rename_swap_demazure (lo_ne_hi n i) g)⟩
  rw [LinearEquiv.symm_apply_eq]
  change _ = (f * (p : MvPolynomial (Fin n) k)) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) +
    (f * (q : MvPolynomial (Fin n) k)) ⊗ₜ X (lo n i)
  have hp : f * (p : MvPolynomial (Fin n) k) = p • f := mul_comm _ _
  have hq : f * (q : MvPolynomial (Fin n) k) = q • f := mul_comm _ _
  have h1 : (p • (1 : MvPolynomial (Fin n) k)) = g - demazure (lo n i) (hi n i) g * X (lo n i) :=
    mul_one _
  have h2 : (q • (X (lo n i) : MvPolynomial (Fin n) k)) =
      demazure (lo n i) (hi n i) g * X (lo n i) := rfl
  rw [hp, hq, smul_tmul, smul_tmul, h1, h2, ← tmul_add, sub_add_cancel]

/-- The coordinates of `f ⊗ g` as an element of a right module. -/
theorem rightSplitting_symm_tmul (f g : MvPolynomial (Fin n) k) :
    (rightSplitting k n i).1.symm (f ⊗ₜ g) =
      ((f - demazure (lo n i) (hi n i) f * X (lo n i)) * g, demazure (lo n i) (hi n i) f * g) := by
  have h := leftSplitting_symm_tmul k n i g f
  rw [LinearEquiv.symm_apply_eq] at h ⊢
  have h1 := congrArg (TensorProduct.comm (invariants k n i) (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k)) h
  rw [TensorProduct.comm_tmul] at h1
  rw [mul_comm _ g, mul_comm _ g]
  exact h1

/-- The second isomorphism is one of right modules. -/
theorem rightSplitting_smul (p : MvPolynomial (Fin n) k)
    (u : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) :
    (rightSplitting k n i).1 (p • u) = (1 ⊗ₜ p) * (rightSplitting k n i).1 u :=
  letI := rightModule k n i
  (rightSplitting k n i).1.map_smul' p u

/-- The first isomorphism is not one of right modules: `x_i ⊗ 1` and `1 ⊗ x_i` are different. -/
theorem leftSplitting_smul_ne [Nontrivial k] :
    (leftSplitting k n i).1 ((X (lo n i) : MvPolynomial (Fin n) k) • (1, 0)) ≠
      (1 ⊗ₜ X (lo n i)) * (leftSplitting k n i).1 (1, 0) := by
  have h : (1 ⊗ₜ X (lo n i)) * (leftSplitting k n i).1 (1, 0) = (leftSplitting k n i).1 (0, 1) := by
    rw [leftSplitting_apply, leftSplitting_apply, zero_tmul, add_zero, zero_tmul, zero_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [h, (leftSplitting k n i).1.injective.ne_iff, Prod.smul_mk, smul_zero]
  exact fun h => zero_ne_one (congrArg Prod.snd h)

/-- The second isomorphism is not one of left modules. -/
theorem rightSplitting_smul_ne [Nontrivial k] :
    (rightSplitting k n i).1 ((X (lo n i) : MvPolynomial (Fin n) k) • (1, 0)) ≠
      (X (lo n i) ⊗ₜ 1) * (rightSplitting k n i).1 (1, 0) := by
  have h : (X (lo n i) ⊗ₜ 1) * (rightSplitting k n i).1 (1, 0) =
      (rightSplitting k n i).1 (0, 1) := by
    rw [rightSplitting_apply, rightSplitting_apply, tmul_zero, add_zero, tmul_zero, zero_add,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [h, (rightSplitting k n i).1.injective.ne_iff, Prod.smul_mk, smul_zero]
  exact fun h => zero_ne_one (congrArg Prod.snd h)

/-- The element `1 ⊗ 1` has degree `-1`. -/
theorem one_mem_piece : (1 : MvPolynomial (Fin n) k) ⊗ₜ 1 ∈ (soergel k n i).piece (-1) 0 := by
  have h := ((leftSplitting k n i).2 (-1) (1, 0)).2
    ⟨by simpa using one_mem_polyPiece k n, zero_mem _⟩
  rwa [leftSplitting_apply, zero_tmul, add_zero] at h

/-- The elements `1 ⊗ x_i` and `x_i ⊗ 1` have degree `1`. -/
theorem X_mem_piece :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ X (lo n i) ∈ (soergel k n i).piece 1 0 ∧
      (X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ 1 ∈ (soergel k n i).piece 1 0 := by
  have h := ((leftSplitting k n i).2 1 (0, 1)).2 ⟨zero_mem _, by simpa using one_mem_polyPiece k n⟩
  have h' := ((rightSplitting k n i).2 1 (0, 1)).2
    ⟨zero_mem _, by simpa using one_mem_polyPiece k n⟩
  rw [leftSplitting_apply, zero_tmul, zero_add] at h
  rw [rightSplitting_apply, tmul_zero, zero_add] at h'
  exact ⟨h, h'⟩

end Published3.Soergel.BottSamelsonSplittingSanity
