import Canon.Skein.ChekhovFock.Fraction
import Canon.Lemmas.Skein.BalancedFraction

/-!
# Tests for the square root fraction algebra

The square root fraction algebra `Skein.ChekhovFock.balancedFraction ω side` is tested for an
arbitrary labelling of the sides of triangles and on the ideal triangle. The tests establish
which elements of the Chekhov–Fock algebra it contains (exactly the balanced ones, so that no
generator of the triangle algebra lies in it), that it contains the fractions of the
Chekhov–Fock algebra with parameter `ω ^ 4` and the inverse of `1 + Z i ^ 2`, that a balanced
monomial with odd exponents is in it without being a fraction of squares, that it is closed
under inverses, that denominators may be taken balanced instead of squares, and that the left
fractions with the same numerators and denominators give the same algebra.
-/

namespace Skein.BalancedFractionSanity

open QuantumTorus

/-- One triangle with its three sides on three different edges: the ideal triangle. -/
def triSide : Unit → Fin 3 → Fin 3 := fun _ k => k

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R]

/-! ### Which elements of the Chekhov–Fock algebra it contains -/

/-- An element of the Chekhov–Fock algebra lies in the square root fraction algebra exactly when
it is balanced. -/
theorem toFractionField_mem_iff (ω : Rˣ) (side : F → Fin 3 → E) (P : ChekhovFock R ω side) :
    toFractionField ω (Surface.edgeForm side) P ∈ ChekhovFock.balancedFraction ω side ↔
      P ∈ ChekhovFock.balanced ω side :=
  ChekhovFock.toFractionField_mem_balancedFraction_iff ω side

/-- A monomial lies in the square root fraction algebra exactly when, in every triangle, the
exponents of the three sides add up to an even number. -/
theorem monomial_mem_iff (ω : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side k) ∈
        ChekhovFock.balancedFraction ω side ↔
      ∀ f, Even (k (side f 0) + k (side f 1) + k (side f 2)) := by
  rw [ChekhovFock.toFractionField_mem_balancedFraction_iff, ChekhovFock.monomial_mem_balanced_iff]
  rfl

/-- In the triangle algebra the balanced monomial `[Z 0 * Z 1]` lies in the square root fraction
algebra. -/
theorem triangle_monomial_mem (ω : Rˣ) :
    toFractionField ω (Surface.edgeForm triSide)
        (ChekhovFock.monomial (R := R) ω triSide (Pi.single 0 1 + Pi.single 1 1)) ∈
      ChekhovFock.balancedFraction ω triSide :=
  (monomial_mem_iff ω triSide _).mpr (by decide)

/-- In the triangle algebra no generator lies in the square root fraction algebra. -/
theorem triangle_gen_notMem (ω : Rˣ) (i : Fin 3) :
    toFractionField ω (Surface.edgeForm triSide)
        (ChekhovFock.gen (R := R) ω triSide i : ChekhovFock R ω triSide) ∉
      ChekhovFock.balancedFraction ω triSide := by
  rw [ChekhovFock.coe_gen, monomial_mem_iff]
  intro h
  have h' := h ()
  revert h'
  fin_cases i <;> decide

/-- The square root fraction algebra of the ideal triangle is not the whole skew field of
fractions of the triangle algebra. -/
theorem triangle_ne_top (ω : Rˣ) :
    ChekhovFock.balancedFraction (R := R) ω triSide ≠ ⊤ := by
  intro h
  have h0 := triangle_gen_notMem (R := R) ω 0
  rw [h] at h0
  exact h0 trivial

/-! ### Fractions -/

/-- The elements of the square root fraction algebra are the fractions `P * Q⁻¹` of a balanced
element `P` by a non-zero element `Q` of the image of the algebra with parameter `ω ^ 4`. -/
theorem mem_iff (ω : Rˣ) (side : F → Fin 3 → E)
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) :
    x ∈ ChekhovFock.balancedFraction ω side ↔
      ∃ P ∈ ChekhovFock.balanced ω side, ∃ Q ∈ (ChekhovFock.squareHom ω side).range, Q ≠ 0 ∧
        x = toFractionField ω (Surface.edgeForm side) P *
          (toFractionField ω (Surface.edgeForm side) Q)⁻¹ :=
  Iff.rfl

/-- For finitely many edges the left fractions `Q⁻¹ * P`, with `P` balanced and `Q ≠ 0` in the
image of the algebra with parameter `ω ^ 4`, form the same algebra. -/
theorem mem_iff_left_fraction [Finite E] (ω : Rˣ) (side : F → Fin 3 → E)
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) :
    x ∈ ChekhovFock.balancedFraction ω side ↔
      ∃ P ∈ ChekhovFock.balanced ω side, ∃ Q ∈ (ChekhovFock.squareHom ω side).range, Q ≠ 0 ∧
        x = (toFractionField ω (Surface.edgeForm side) Q)⁻¹ *
          toFractionField ω (Surface.edgeForm side) P :=
  ChekhovFock.mem_balancedFraction_iff_exists_inv_mul ω side x

/-- The square root fraction algebra contains the fractions of the Chekhov–Fock algebra with
parameter `ω ^ 4`, embedded by sending every generator to the square of a generator. -/
theorem squareFraction_mem (ω : Rˣ) (side : F → Fin 3 → E)
    (A B : ChekhovFock R (ω ^ 4) side) :
    toFractionField ω (Surface.edgeForm side) (ChekhovFock.squareHom ω side A) *
        (toFractionField ω (Surface.edgeForm side) (ChekhovFock.squareHom ω side B))⁻¹ ∈
      ChekhovFock.balancedFraction ω side := by
  by_cases hB : B = 0
  · rw [hB, map_zero, map_zero, inv_zero, mul_zero]
    exact Subalgebra.zero_mem _
  · exact ⟨_, ChekhovFock.squareHom_mem_balanced ω side A, _, ⟨B, rfl⟩,
      fun h => hB (ChekhovFock.squareHom_injective ω side (h.trans (map_zero _).symm)), rfl⟩

/-- Every homomorphism from the skew field of fractions of the Chekhov–Fock algebra with
parameter `ω ^ 4` that extends the embedding of that algebra takes its values in the square root
fraction algebra. -/
theorem algHom_apply_mem (ω : Rˣ) (side : F → Fin 3 → E)
    (f : QuantumTorus.FractionField R (ω ^ 4) (Surface.edgeForm side) →ₐ[R]
      QuantumTorus.FractionField R ω (Surface.edgeForm side))
    (hf : ∀ A : ChekhovFock R (ω ^ 4) side,
      f (toFractionField (ω ^ 4) (Surface.edgeForm side) A) =
        toFractionField ω (Surface.edgeForm side) (ChekhovFock.squareHom ω side A))
    (y : QuantumTorus.FractionField R (ω ^ 4) (Surface.edgeForm side)) :
    f y ∈ ChekhovFock.balancedFraction ω side := by
  obtain ⟨A, B, -, rfl⟩ := FractionField.exists_eq_mul_inv y
  rw [map_mul, map_inv₀, hf, hf]
  exact squareFraction_mem ω side A B

/-- The inverse of `1 + Z i ^ 2`, which is not a monomial, lies in the square root fraction
algebra. -/
theorem one_add_sq_inv_mem [DecidableEq E] (ω : Rˣ) (side : F → Fin 3 → E) (i : E) :
    (toFractionField ω (Surface.edgeForm side)
        ((1 : ChekhovFock R ω side) + ChekhovFock.monomial ω side (2 • Pi.single i 1)))⁻¹ ∈
      ChekhovFock.balancedFraction ω side := by
  have h := squareFraction_mem ω side (1 : ChekhovFock R (ω ^ 4) side)
    (1 + ChekhovFock.monomial (ω ^ 4) side (Pi.single i 1))
  rw [map_one, map_one, one_mul, map_add, map_one, ChekhovFock.squareHom_monomial] at h
  exact h

/-- For finitely many edges the square root fraction algebra is closed under inverses. -/
theorem inv_mem [Finite E] (ω : Rˣ) (side : F → Fin 3 → E)
    (x : QuantumTorus.FractionField R ω (Surface.edgeForm side))
    (hx : x ∈ ChekhovFock.balancedFraction ω side) :
    x⁻¹ ∈ ChekhovFock.balancedFraction ω side :=
  ChekhovFock.inv_mem_balancedFraction ω side hx

/-- For finitely many edges a fraction of two balanced elements lies in the square root fraction
algebra even when the denominator is not in the image of the algebra with parameter `ω ^ 4`. -/
theorem mul_inv_mem_of_balanced [Finite E] (ω : Rˣ) (side : F → Fin 3 → E)
    (P Q : ChekhovFock R ω side) (hP : P ∈ ChekhovFock.balanced ω side)
    (hQ : Q ∈ ChekhovFock.balanced ω side) :
    toFractionField ω (Surface.edgeForm side) P *
        (toFractionField ω (Surface.edgeForm side) Q)⁻¹ ∈
      ChekhovFock.balancedFraction ω side :=
  ChekhovFock.toFractionField_mul_inv_mem_balancedFraction ω side hP hQ

end Skein.BalancedFractionSanity
