/-
Tests of the weight monomials of the small quantum group.
-/
import Canon.Lemmas.Links2.SmallSlTwo.WeightIdempotent
import Canon.Published2.SmallSlTwo.WeightMonomial
import Canon.Published2.SmallSlTwo.WeightIdempotent.Sanity
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Integral
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Published2.SmallSlTwoTest

open QuantumGroup QuantumGroup.SmallSlTwo Published2.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The monomials with exponents below `ℓ` are a basis of the small quantum group. -/
theorem exists_weightMonomial_basis :
    ∃ b : Module.Basis (Fin ℓ × Fin ℓ × Fin ℓ) k (SmallSlTwo ζ ℓ),
      ∀ a j c, b (a, j, c) = weightMonomial ζ ℓ a j c := by
  have hs : ⊤ ≤ Submodule.span k (Set.range fun σ : Fin ℓ × Fin ℓ × Fin ℓ =>
      weightMonomial ζ ℓ σ.1 σ.2.1 σ.2.2) := by
    rw [← (pbwBasis ζ ℓ).span_eq, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    rw [pbwBasis_apply, K_pow_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(σ.1, ⟨j, Finset.mem_range.1 hj⟩, σ.2.2), rfl⟩)
  have hc : Fintype.card (Fin ℓ × Fin ℓ × Fin ℓ) = Module.finrank k (SmallSlTwo ζ ℓ) := by
    rw [finrank_eq]
    simp [pow_succ, mul_assoc]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ hs hc, fun a j c => by simp⟩

omit hodd in
/-- The monomials are weight vectors for the multiplication by `K` on the left. -/
theorem K_mul_weightMonomial (a : ℕ) (j : ℤ) (c : ℕ) :
    K ζ ℓ * weightMonomial ζ ℓ a j c =
      (ζ : k) ^ (-(2 * (a + j)) : ℤ) • weightMonomial ζ ℓ a j c := by
  have hF : ∀ n : ℕ, K ζ ℓ * F ζ ℓ ^ n = (ζ : k) ^ (-(2 * n) : ℤ) • (F ζ ℓ ^ n * K ζ ℓ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
        ← mul_assoc, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ ζ.ne_zero]
      congr 2
      push_cast
      ring
  rw [weightMonomial, ← mul_assoc, ← mul_assoc, hF, smul_mul_assoc, smul_mul_assoc,
    mul_assoc (F ζ ℓ ^ a) (K ζ ℓ), K_mul_weightIdempotent, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← zpow_add₀ ζ.ne_zero]
  congr 2
  ring

omit hodd hζ in
/-- In the representation of dimension two the monomial `F π₁ E` is a projection; here `ℓ = 3` and
`ζ = 2` in the field with seven elements. -/
theorem map_weightMonomial_three [Fact (Nat.Prime 7)] (ζ : (ZMod 7)ˣ) (hζ : (ζ : ZMod 7) = 2)
    (φ : SmallSlTwo ζ 3 →ₐ[ZMod 7] Matrix (Fin 2) (Fin 2) (ZMod 7))
    (hE : φ (E ζ 3) = !![0, 1; 0, 0]) (hF : φ (F ζ 3) = !![0, 0; 1, 0])
    (hK : φ (K ζ 3) = Matrix.diagonal ![2, 4]) :
    φ (weightMonomial ζ 3 1 1 1) = !![0, 0; 0, 1] := by
  have h : Matrix.diagonal ![1, 0] = !![(1 : ZMod 7), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [weightMonomial, map_mul, map_mul, map_pow, map_pow, hE, hF,
    (map_weightIdempotent_three ζ hζ φ hK).2.1, h, pow_one, pow_one, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp

omit hodd hζ in
/-- Without powers of `F` and `E` the monomial is the weight idempotent. -/
theorem weightMonomial_zero_zero (j : ℤ) :
    weightMonomial ζ ℓ 0 j 0 = weightIdempotent ζ ℓ j := by
  simp [weightMonomial]

end Published2.SmallSlTwoTest
