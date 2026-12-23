import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Biangle
import Canon.Other.Proofs.Skein.BasedQuantumTorus
import Mathlib.Tactic.Module

/-!
# The corner matrices of an ideal triangle

In the torus of an ideal triangle with sides `0, 1, 2` numbered anticlockwise, the arc at the
corner between the sides `n` and `n + 1` has a value for each pair of signs, `p` on the side
`n + 1` and `q` on the side `n`. These form a matrix, zero for `(p, q) = (-, +)`.

The identities proved here are those behind the moves of Bonahon and Wong that pass a maximum, a
minimum or a crossing through a triangle: two parallel corner arcs keep both biangle forms, two
corner arcs joined on their common side give the third corner, and exchanging the elevations of
two corner arcs is undone by a crossing on their common side.
-/

noncomputable section

namespace Canon.QuantumTrace

open BasedQuantumTorus Finset

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The skew adjacency matrix of a single triangle with sides numbered anticlockwise. -/
def faceMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (if i = j + 1 then 1 else 0) - if j = i + 1 then 1 else 0

/-- The exponent vector of the corner arc after side `n` with signs `p` on side `n + 1` and `q` on
side `n`. -/
def cornerExponent (n : Fin 3) (p q : ℤˣ) : Fin 3 → ℤ :=
  fun k => (if k = n + 1 then (p : ℤ) else 0) + if k = n then (q : ℤ) else 0

/-- The value of the corner arc between the sides `n` and `n + 1` with sign `p` on side `n + 1`
and `q` on side `n`: zero for `(-, +)`, otherwise the Weyl ordered monomial. -/
def cornerMatrix (n : Fin 3) (p q : ℤˣ) : BasedQuantumTorus ω faceMatrix :=
  if p = -1 ∧ q = 1 then 0 else monomial ω faceMatrix (cornerExponent n p q)

/-- The form of a single triangle on exponents written out. -/
theorem faceMatrix_form (a b : Fin 3 → ℤ) :
    a ⬝ᵥ faceMatrix.mulVec b =
      a 1 * b 0 - a 0 * b 1 + (a 2 * b 1 - a 1 * b 2) + (a 0 * b 2 - a 2 * b 0) := by
  simp [faceMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- The exponents of the corner after side `0`, written out. -/
theorem cornerExponent_zero (p q : ℤˣ) : cornerExponent 0 p q = ![(q : ℤ), p, 0] := by
  simp [cornerExponent, funext_iff, Fin.forall_fin_succ]

/-- The exponents of the corner after side `1`, written out. -/
theorem cornerExponent_one (p q : ℤˣ) : cornerExponent 1 p q = ![0, (q : ℤ), p] := by
  simp [cornerExponent, funext_iff, Fin.forall_fin_succ]

/-- The exponents of the corner after side `2`, written out. -/
theorem cornerExponent_two (p q : ℤˣ) : cornerExponent 2 p q = ![(p : ℤ), 0, q] := by
  simp [cornerExponent, funext_iff, Fin.forall_fin_succ]

/-- The exponent vector is the sum of two basis vectors with the signs as coefficients. -/
theorem cornerExponent_eq_single_add (n : Fin 3) (p q : ℤˣ) :
    cornerExponent n p q = Pi.single (n + 1) (p : ℤ) + Pi.single n (q : ℤ) := by
  funext k
  simp [cornerExponent, Pi.single_apply]

/-- The monomial with all three exponents zero is the unit. -/
theorem monomial_vec_zero : monomial ω faceMatrix ![0, 0, 0] = 1 := by
  rw [show (![0, 0, 0] : Fin 3 → ℤ) = 0 by decide, monomial_zero]

/-- Two arcs at one corner carry the form of the biangle at one side to that at the other: the
lower arc gives the first factor. -/
theorem sum_cupWeight_cornerMatrix_right (n : Fin 3) (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • (cornerMatrix ω n p a * cornerMatrix ω n q b) =
      cupWeight ω p q • (1 : BasedQuantumTorus ω faceMatrix) := by
  have h := ω.mul_inv
  fin_cases n <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
    rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [cornerMatrix, cupWeight, monomial_mul_monomial, faceMatrix_form, cornerExponent_zero,
      cornerExponent_one, cornerExponent_two, monomial_vec_zero, smul_smul]
  all_goals match_scalars
  all_goals grind

/-- Two arcs at one corner carry the form of the biangle on their first side to that on their
second: the lower arc gives the first factor. -/
theorem sum_cupWeight_cornerMatrix_left (n : Fin 3) (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • (cornerMatrix ω n a p * cornerMatrix ω n b q) =
      cupWeight ω p q • (1 : BasedQuantumTorus ω faceMatrix) := by
  have h := ω.mul_inv
  fin_cases n <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
    rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [cornerMatrix, cupWeight, monomial_mul_monomial, faceMatrix_form, cornerExponent_zero,
      cornerExponent_one, cornerExponent_two, monomial_vec_zero, smul_smul]
  all_goals match_scalars
  all_goals grind

/-- Two corner arcs joined beyond their common side `n + 1` by a turn at the top edge, the arc at
the corner after `n` being the lower one, give the arc at the third corner. -/
theorem sum_cupWeight_cornerMatrix_turn (n : Fin 3) (p q : ℤˣ) :
    ∑ a, ∑ b, cupWeight ω a b • (cornerMatrix ω n a p * cornerMatrix ω (n + 1) q b) =
      cornerMatrix ω (n + 2) p q := by
  have h := ω.mul_inv
  fin_cases n <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
    rcases Int.units_eq_one_or q with rfl | rfl <;>
    simp [cornerMatrix, cupWeight, monomial_mul_monomial, faceMatrix_form, cornerExponent_zero,
      cornerExponent_one, cornerExponent_two, smul_smul]
  all_goals match_scalars
  all_goals grind

/-- Exchanging the elevations of two corner arcs with a common side `n` is undone by a crossing on
that side: the arc at the corner after `n + 2` below that at the corner after `n`, against the
other order. -/
theorem cornerMatrix_mul_cornerMatrix (n : Fin 3) (p q x y : ℤˣ) :
    cornerMatrix ω (n + 2) p x * cornerMatrix ω n y q =
      ∑ a, ∑ b, crossWeight ω true a b p q •
        (cornerMatrix ω n y a * cornerMatrix ω (n + 2) b x) := by
  have h := ω.mul_inv
  fin_cases n <;> rcases Int.units_eq_one_or p with rfl | rfl <;>
    rcases Int.units_eq_one_or q with rfl | rfl <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp [cornerMatrix, crossWeight, cupWeight, capWeight, smoothingWeight, monomial_mul_monomial,
      faceMatrix_form, cornerExponent_zero, cornerExponent_one, cornerExponent_two,
      smul_smul]
  all_goals match_scalars
  all_goals grind

end Canon.QuantumTrace
