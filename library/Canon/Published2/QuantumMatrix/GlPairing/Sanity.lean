/-
Tests for the pairing of the quantum matrix algebra with U_q(gl_n).
-/
import Canon.Lemmas.Links2.QuantumMatrix.SlPairing
import Canon.Published2.QuantumMatrix.GlPairing

/-!
# Tests for the pairing of `O_q(M_n)` with `U_q(gl_n)`

The values on the generators, which determine the pairing, the rules for products and units on both
sides, and the values of the quantum determinant.
-/

namespace Published2.QuantumMatrix.GlPairingSanity

open QuantumGroup
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- Value. The value at `u` and the generator in row `i` and column `j` is the `i`-th coordinate of
`u • v_j` in the vector representation. -/
theorem glPairing_gen_apply (i j : Fin n) (u : Uq k q (glLattice n)) :
    glPairing q n hq (FRTBialgebra.gen _ i j) u = glVectorRep q n hq u (Pi.single j 1) i := by
  rw [glPairing_gen]
  rfl

/-- Property. The values on the generators determine the pairing. -/
theorem eq_glPairing (f : OqM k q n →ₐ[k] WithConv (Uq k q (glLattice n) →ₗ[k] k))
    (hf : ∀ i j u, f (FRTBialgebra.gen _ i j) u = glVectorRep q n hq u (Pi.single j 1) i) :
    f = glPairing q n hq :=
  FRTBialgebra.hom_ext fun i j => WithConv.ofConv_injective (LinearMap.ext fun u =>
    (hf i j u).trans (glPairing_gen_apply hq i j u).symm)

/-- Property. A product in `O_q(M_n)` is paired with the comultiplication of `U_q(gl_n)`, and the
unit with the counit. -/
theorem glPairing_mul_apply (a b : OqM k q n) (u : Uq k q (glLattice n)) :
    glPairing q n hq (a * b) u = LinearMap.mul' k k (TensorProduct.map
        (glPairing q n hq a).ofConv (glPairing q n hq b).ofConv (Coalgebra.comul u)) ∧
      glPairing q n hq 1 u = Coalgebra.counit (R := k) u := by
  rw [map_mul, map_one]
  exact ⟨rfl, rfl⟩

/-- Property. A product in `U_q(gl_n)` is paired with the comultiplication of `O_q(M_n)`, and the
unit with the counit. -/
theorem glPairing_apply_mul (a : OqM k q n) (u v : Uq k q (glLattice n)) :
    glPairing q n hq a (u * v) = LinearMap.mul' k k (TensorProduct.map
        (glForm hq u) (glForm hq v) (Coalgebra.comul a)) ∧
      glPairing q n hq a 1 = Coalgebra.counit (R := k) a :=
  ⟨(isDualPairing_glForm hq).map_comul ⟨FRTBialgebra.comul_gen _, FRTBialgebra.counit_gen _⟩
    FRTBialgebra.adjoin_range_gen u v a,
   (isDualPairing_glForm hq).map_one ⟨FRTBialgebra.comul_gen _, FRTBialgebra.counit_gen _⟩
    FRTBialgebra.adjoin_range_gen a⟩

/-- Value. The quantum determinant has the value `q ^ (μ 1 + ⋯ + μ n)` at `K μ`, and it vanishes at
the generators `E i` and `F i`. -/
theorem glPairing_det (μ : Fin n → ℤ) (i : Fin (n - 1)) :
    glPairing q n hq (det k q n) (Uq.K k q (glLattice n) μ) = ∏ a, ((q ^ μ a : kˣ) : k) ∧
      glPairing q n hq (det k q n) (Uq.E k q (glLattice n) i) = 0 ∧
      glPairing q n hq (det k q n) (Uq.F k q (glLattice n) i) = 0 := by
  refine ⟨glPairing_det_K hq μ, map_E_F_eq_zero (detCharacter hq) (μ := (glLattice n).root i) ?_⟩
  rw [LatticeDatum.pairing_root]
  simpa [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A] using hq

end Published2.QuantumMatrix.GlPairingSanity
