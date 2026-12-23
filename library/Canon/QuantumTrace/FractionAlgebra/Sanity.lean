import Canon.QuantumTrace.FractionAlgebra
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Tests for the fraction algebra of an ideal triangulation

The fraction algebra `Surface.IdealTriangulation.balancedFractionAlgebra lam ω` is tested for an
arbitrary ideal triangulation, on the once-punctured torus with its two triangles and three
edges, and on the ideal triangle. The tests establish which elements of the Chekhov–Fock algebra
it contains (exactly the balanced ones: on the torus the monomials whose three exponents have an
even sum, so that no generator lies in it), that it contains the fractions of the Chekhov–Fock
algebra with parameter `ω ^ 4` and the inverse of `1 + Z i ^ 2`, that it is closed under
inverses, that left fractions give the same algebra, and that it is not the whole division
algebra.
-/

namespace Surface.BalancedFractionAlgebraSanity

open Skein Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]

/-! ### Every ideal triangulation -/

/-- The fraction algebra of an ideal triangulation is the square root fraction algebra of the
labelling of the sides of its faces by its edges. -/
theorem balancedFractionAlgebra_eq (lam : IdealTriangulation S F E) (ω : ℂˣ) :
    lam.balancedFractionAlgebra ω = ChekhovFock.balancedFraction ω lam.side :=
  rfl

/-- The elements of the fraction algebra are the fractions `P * Q⁻¹` of a balanced element `P`
of the Chekhov–Fock algebra by a non-zero element `Q` of the image of the Chekhov–Fock algebra
with parameter `ω ^ 4`. -/
theorem mem_iff (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (x : FractionField ℂ ω (edgeForm lam.side)) :
    x ∈ lam.balancedFractionAlgebra ω ↔
      ∃ P ∈ ChekhovFock.balanced ω lam.side, ∃ Q ∈ (ChekhovFock.squareHom ω lam.side).range,
        Q ≠ 0 ∧ x = toFractionField ω (edgeForm lam.side) P *
          (toFractionField ω (edgeForm lam.side) Q)⁻¹ :=
  Iff.rfl

/-- For finitely many edges the left fractions `Q⁻¹ * P`, with the same numerators and
denominators, form the same algebra. -/
theorem mem_iff_left_fraction [Finite E] (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (x : FractionField ℂ ω (edgeForm lam.side)) :
    x ∈ lam.balancedFractionAlgebra ω ↔
      ∃ P ∈ ChekhovFock.balanced ω lam.side, ∃ Q ∈ (ChekhovFock.squareHom ω lam.side).range,
        Q ≠ 0 ∧ x = (toFractionField ω (edgeForm lam.side) Q)⁻¹ *
          toFractionField ω (edgeForm lam.side) P :=
  ChekhovFock.mem_balancedFraction_iff_exists_inv_mul ω lam.side x

/-- An element of the Chekhov–Fock algebra, seen as a fraction with denominator `1`, lies in the
fraction algebra exactly when it is balanced. -/
theorem toFractionField_mem_iff (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (P : ChekhovFock ℂ ω lam.side) :
    toFractionField ω (edgeForm lam.side) P ∈ lam.balancedFractionAlgebra ω ↔
      P ∈ ChekhovFock.balanced ω lam.side :=
  ChekhovFock.toFractionField_mem_balancedFraction_iff ω lam.side

/-- A monomial lies in the fraction algebra exactly when, in every face, the exponents of the
three sides add up to an even number. -/
theorem monomial_mem_iff (lam : IdealTriangulation S F E) (ω : ℂˣ) (k : E → ℤ) :
    toFractionField ω (edgeForm lam.side) (ChekhovFock.monomial ω lam.side k) ∈
        lam.balancedFractionAlgebra ω ↔
      ∀ f, Even (k (lam.side f 0) + k (lam.side f 1) + k (lam.side f 2)) := by
  rw [toFractionField_mem_iff, ChekhovFock.monomial_mem_balanced_iff]
  rfl

/-- The fraction algebra contains the fractions of the Chekhov–Fock algebra with parameter
`ω ^ 4`, embedded by sending every generator to the square of a generator. -/
theorem squareFraction_mem (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (A B : ChekhovFock ℂ (ω ^ 4) lam.side) :
    toFractionField ω (edgeForm lam.side) (ChekhovFock.squareHom ω lam.side A) *
        (toFractionField ω (edgeForm lam.side) (ChekhovFock.squareHom ω lam.side B))⁻¹ ∈
      lam.balancedFractionAlgebra ω := by
  by_cases hB : B = 0
  · rw [hB, map_zero, map_zero, inv_zero, mul_zero]
    exact Subalgebra.zero_mem _
  · exact ⟨_, ChekhovFock.squareHom_mem_balanced ω lam.side A, _, ⟨B, rfl⟩,
      fun h => hB (ChekhovFock.squareHom_injective ω lam.side (h.trans (map_zero _).symm)), rfl⟩

/-- The inverse of `1 + Z i ^ 2`, which is not a Laurent polynomial, lies in the fraction
algebra. -/
theorem one_add_sq_inv_mem [DecidableEq E] (lam : IdealTriangulation S F E) (ω : ℂˣ) (i : E) :
    (toFractionField ω (edgeForm lam.side)
        ((1 : ChekhovFock ℂ ω lam.side) + ChekhovFock.monomial ω lam.side (2 • Pi.single i 1)))⁻¹ ∈
      lam.balancedFractionAlgebra ω := by
  have h := squareFraction_mem lam ω (1 : ChekhovFock ℂ (ω ^ 4) lam.side)
    (1 + ChekhovFock.monomial (ω ^ 4) lam.side (Pi.single i 1))
  rw [map_one, map_one, one_mul, map_add, map_one, ChekhovFock.squareHom_monomial] at h
  exact h

/-- For finitely many edges the fraction algebra is closed under inverses. -/
theorem inv_mem [Finite E] (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (x : FractionField ℂ ω (edgeForm lam.side)) (hx : x ∈ lam.balancedFractionAlgebra ω) :
    x⁻¹ ∈ lam.balancedFractionAlgebra ω :=
  ChekhovFock.inv_mem_balancedFraction ω lam.side hx

/-- For finitely many edges a fraction of two balanced elements lies in the fraction algebra,
also when its denominator is not in the image of the algebra with parameter `ω ^ 4`. -/
theorem mul_inv_mem_of_balanced [Finite E] (lam : IdealTriangulation S F E) (ω : ℂˣ)
    (P Q : ChekhovFock ℂ ω lam.side) (hP : P ∈ ChekhovFock.balanced ω lam.side)
    (hQ : Q ∈ ChekhovFock.balanced ω lam.side) :
    toFractionField ω (edgeForm lam.side) P * (toFractionField ω (edgeForm lam.side) Q)⁻¹ ∈
      lam.balancedFractionAlgebra ω :=
  ChekhovFock.toFractionField_mul_inv_mem_balancedFraction ω lam.side hP hQ

/-! ### The once-punctured torus -/

/-- The sides of the two triangles of the once-punctured torus: both have their sides `0`, `1`,
`2` on the edges `0`, `1`, `2`. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, triangulated by two ideal triangles glued along three edges. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  IdealTriangulation.ofSide torusSide (by decide) (by unfold SideLeTwo; decide)

/-- On the once-punctured torus a monomial lies in the fraction algebra exactly when the sum of
its three exponents is even. -/
theorem torus_monomial_mem_iff (ω : ℂˣ) (k : Fin 3 → ℤ) :
    toFractionField ω (edgeForm torus.side) (ChekhovFock.monomial ω torus.side k) ∈
        torus.balancedFractionAlgebra ω ↔ Even (k 0 + k 1 + k 2) := by
  rw [monomial_mem_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- On the once-punctured torus the monomial `[Z 0 * Z 1]`, which is not a polynomial in the
squares of the generators, lies in the fraction algebra. -/
theorem torus_monomial_mem (ω : ℂˣ) :
    toFractionField ω (edgeForm torus.side)
        (ChekhovFock.monomial ω torus.side (Pi.single 0 1 + Pi.single 1 1)) ∈
      torus.balancedFractionAlgebra ω :=
  (torus_monomial_mem_iff ω _).mpr (by decide)

/-- On the once-punctured torus no generator `Z i` lies in the fraction algebra. -/
theorem torus_gen_notMem (ω : ℂˣ) (i : Fin 3) :
    toFractionField ω (edgeForm torus.side)
        (ChekhovFock.gen ω torus.side i : ChekhovFock ℂ ω torus.side) ∉
      torus.balancedFractionAlgebra ω := by
  rw [ChekhovFock.coe_gen, torus_monomial_mem_iff]
  fin_cases i <;> decide

/-- On the once-punctured torus the square of every generator lies in the fraction algebra. -/
theorem torus_gen_sq_mem (ω : ℂˣ) (i : Fin 3) :
    toFractionField ω (edgeForm torus.side)
        (ChekhovFock.monomial ω torus.side (Pi.single i 2)) ∈
      torus.balancedFractionAlgebra ω := by
  rw [torus_monomial_mem_iff]
  fin_cases i <;> decide

/-- The fraction algebra of the once-punctured torus is not the whole division algebra of
fractions of its Chekhov–Fock algebra. -/
theorem torus_ne_top (ω : ℂˣ) : torus.balancedFractionAlgebra ω ≠ ⊤ := by
  intro h
  have h0 := torus_gen_notMem ω 0
  rw [h] at h0
  exact h0 trivial

/-- On the once-punctured torus the inverse of `1 + Z 0 ^ 2` lies in the fraction algebra. -/
theorem torus_one_add_sq_inv_mem (ω : ℂˣ) :
    (toFractionField ω (edgeForm torus.side)
        ((1 : ChekhovFock ℂ ω torus.side) +
          ChekhovFock.monomial ω torus.side (2 • Pi.single 0 1)))⁻¹ ∈
      torus.balancedFractionAlgebra ω :=
  one_add_sq_inv_mem torus ω 0

/-! ### The ideal triangle -/

/-- The sides of one triangle on three different edges. -/
def triangleSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The ideal triangle, a disc with three punctures on its boundary, triangulated by itself. -/
def triangle : IdealTriangulation (IdealRealization triangleSide) Unit (Fin 3) :=
  IdealTriangulation.ofSide triangleSide (by decide) (by unfold SideLeTwo; decide)

/-- In the triangle algebra the monomial `[Z 0 * Z 1 * Z 2 ^ 2]` lies in the fraction algebra and
the monomial `[Z 0 * Z 1 * Z 2]` does not. -/
theorem triangle_monomial_mem (ω : ℂˣ) :
    toFractionField ω (edgeForm triangle.side)
          (ChekhovFock.monomial ω triangle.side ![1, 1, 2]) ∈
        triangle.balancedFractionAlgebra ω ∧
      toFractionField ω (edgeForm triangle.side)
          (ChekhovFock.monomial ω triangle.side ![1, 1, 1]) ∉
        triangle.balancedFractionAlgebra ω := by
  rw [monomial_mem_iff, monomial_mem_iff]
  constructor
  · rintro ⟨⟩
    decide
  · intro h
    exact absurd (h ()) (by decide)

end Surface.BalancedFractionAlgebraSanity
