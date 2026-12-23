/-
Tests for the linking matrix of a Hopf chain and the integrand of surgery on it.
-/
import Canon.Aarhus.LensPairing.Sanity
import Canon.Aarhus.SeriesPairing
import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Lemmas.Jacobi.Wheeling.StrutSquare
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse
import Canon.Lemmas.LieSuper.SlTwoPairing.StrutFree
import Canon.Lemmas.Links2.HopfChain.ClosedFormula
import Canon.Lemmas.Links2.HopfChain.Plumbing
import Canon.Published2.HopfChain

/-!
# Tests for Hopf chains

The linking matrix is compared with the displayed one for three components, and its determinant is
computed for two.  The integrand is Gaussian for the linking matrix, its first terms are computed,
and its integral over the chain of two components with framing zero is the pairing of two wheels
elements.

The integral enters a formula of Bar-Natan and Lawrence. The right-hand side of this formula has the
right values for the framed unknots and Hopf links: surgery on the Hopf link with the framings zero
gives the three-sphere, with the framings `2` and `3` the lens space `L(5, 2)`, whose value is not
that of `L(5, 1)`, and a component with the framing `±1` at the end of the link is blown down.
Divided by the values of the unknots it is the value of a plumbed rational homology sphere.
-/

noncomputable section

namespace Published2.HopfChainTests

open HopfChain Jacobi Jacobi.GaussianParts GradedCompletion

section LinkingMatrix

variable {R : Type*} [CommRing R]

/-- The linking matrix of a chain of three components. -/
theorem linkingMatrix_three (a b c : R) :
    linkingMatrix ![a, b, c] = !![a, 1, 0; 1, b, 1; 0, 1, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linkingMatrix]

/-- The linking matrix is symmetric. -/
theorem isSymm_linkingMatrix {m : ℕ} (a : Fin m → R) : (linkingMatrix a).IsSymm := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [linkingMatrix]
  · simp [linkingMatrix, h, h.symm, or_comm]

/-- The determinant for two components: surgery on a Hopf link with the framings `a` and `b` has
homology of order `a * b - 1`. -/
theorem det_linkingMatrix_two (a b : R) : (linkingMatrix ![a, b]).det = a * b - 1 := by
  simp [Matrix.det_fin_two, linkingMatrix]

end LinkingMatrix

variable {k : Type*} [Field k] [CharZero k]

/-- The wheels element at a colour has no term of degree one. -/
theorem component_one_wheelsColour {q : ℕ} (c : Colour q) :
    component _ 1 (wheelsColour k c) = 0 := by
  rw [component_wheelsColour, component_one_wheelsElement, union_one_eq_atColour, map_zero]

/-- The term of degree two of the wheels element at a colour. -/
theorem component_two_wheelsColour {q : ℕ} (c : Colour q) :
    component _ 2 (wheelsColour k c) = (1 / 48 : k) • atColour k c (wheel k 2) := by
  rw [component_wheelsColour, component_two_wheelsElement_eq, union_one_eq_atColour, map_smul]

/-- The integrand is Gaussian, and its quadratic part is given by the linking matrix. -/
theorem isGaussian_integrand {m : ℕ} (a : Fin (m + 1) → k) :
    IsGaussian (linkingMatrix a) (integrand a) := by
  refine ⟨isSymm_linkingMatrix a, ?_⟩
  rw [integrand, mul_assoc, gaussianPerturbation_quadraticExp_mul]
  exact isStrutFreeSeries_mul (isStrutFreeSeries_wheelsColour _) (isStrutFreeSeries_wheelsColour _)

/-- The term of degree one for a chain of two components with the framings `a` and `b`. -/
theorem component_one_integrand (a b : k) :
    component _ 1 (integrand ![a, b]) =
      (a / 2) • colouredStrut k (0 : Colour 2) 0 + colouredStrut k (0 : Colour 2) 1 +
        (b / 2) • colouredStrut k (1 : Colour 2) 1 := by
  have h : colouredStrut k (1 : Colour 2) 0 = colouredStrut k (0 : Colour 2) 1 :=
    TangleSpace.of_iso (colouredOpenAlgebra.iso_strandChord_comm _ _)
  simp only [integrand, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero, zero_add,
    component_one_wheelsColour, Jacobi.component_zero_wheelsColour, component_quadraticExp,
    Fin.last, mul_zero, mul_one, pow_one, Nat.factorial, Nat.cast_one, inv_one, one_mul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h]
  simp only [linkingMatrix, Matrix.of_apply]
  simp
  module

/-- The term of degree two for a chain of two components with the framing zero: one half of the
square of the strut between them, and a wheel with two legs at each of them. -/
theorem component_two_integrand :
    component _ 2 (integrand (k := k) ![0, 0]) =
      (1 / 2 : k) • colouredStrut k (0 : Colour 2) 1 ^ 2 +
        (1 / 48 : k) • (atColour k 0 (wheel k 2) + atColour k 1 (wheel k 2)) := by
  have h : (∑ x : Colour 2, ∑ y, linkingMatrix ![(0 : k), 0] x y • colouredStrut k x y) =
      (2 : k) • colouredStrut k (0 : Colour 2) 1 := by
    have h : colouredStrut k (1 : Colour 2) 0 = colouredStrut k (0 : Colour 2) 1 :=
      TangleSpace.of_iso (colouredOpenAlgebra.iso_strandChord_comm _ _)
    simp [linkingMatrix, h, two_smul]
  simp only [integrand, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
    component_one_wheelsColour, Jacobi.component_zero_wheelsColour, component_quadraticExp, h,
    zero_add, add_zero, pow_zero, pow_one, mul_zero, Nat.factorial, Nat.cast_one, inv_one, one_smul,
    one_mul, mul_one, component_two_wheelsColour, smul_pow]
  change (1 / 48 : k) • atColour k (1 : Colour 2) (wheel k 2) + _ = _
  push_cast
  module

/-- The integral of the chain of two components with the framing zero is the pairing of two wheels
elements. -/
theorem gaussianIntegral_integrand :
    gaussianIntegral (linkingMatrix ![0, 0]) (integrand ![0, 0]) = wheelsPairing k 1 := by
  have h : (linkingMatrix ![(0 : k), 0])⁻¹ = !![0, 1; 1, 0] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [linkingMatrix, Matrix.mul_apply]
  rw [gaussianIntegral_eq_pairingSeries, h, integrand, mul_assoc,
    gaussianPerturbation_quadraticExp_mul]
  rfl

/-! ### The formula of Bar-Natan and Lawrence -/

section Value

open Aarhus

/-- The right-hand side of the formula of Bar-Natan and Lawrence for the Århus integral of the Hopf
chain with the framings `a i`, before it is divided by the values of the unknots. -/
def surgeryValue {m : ℕ} (a : Fin (m + 1) → ℤ) : Space.Completed ℂ :=
  Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) ^ (m + 2) *
    thetaExp (-(∑ i, (a i : ℂ)) / 48) *
    gaussianIntegral (linkingMatrix fun i => (a i : ℂ)) (integrand fun i => (a i : ℂ))

/-- **The integral in closed form.**  With `l` the inverse of the linking matrix, it is
`⟨Ω, Ω⟩ ^ (-(m + 2)) exp (-(∑ a_i + l 0 0 + l m m) θ / 48) ⟨Ω_x, Ω_(l 0 m x)⟩`. -/
theorem surgeryValue_eq {m : ℕ} (a : Fin (m + 1) → ℤ) {l : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hl : (linkingMatrix fun i => (a i : ℂ))⁻¹ = l) :
    surgeryValue a = Ring.inverse (wheelsPairing ℂ 1) ^ (m + 2) *
      thetaExp (-(∑ i, (a i : ℂ) + l 0 0 + l (Fin.last m) (Fin.last m)) / 48) *
        wheelsPairing ℂ (l 0 (Fin.last m)) := by
  rw [surgeryValue, seriesPairing_wheels_wheels, HopfChain.gaussianIntegral_integrand, hl,
    ← mul_assoc,
    mul_assoc (_ ^ _), ← thetaExp_add]
  congr 3
  ring

/-- The value of the unknot with the framing `p`, computed by Bar-Natan and Lawrence. -/
theorem surgeryValue_unknot (p : ℤ) : surgeryValue ![p] =
    Ring.inverse (wheelsPairing ℂ 1) * thetaExp (-(p / 48 + 1 / (24 * p))) *
    lensPairing p.natAbs := by
  have h1 : thetaExp (-(p / 48 + 1 / (24 * p))) =
      thetaExp (-(∑ i, ((![p] i : ℤ) : ℂ)) / 48) * thetaExp (-(2 / p) / 48) := by
    rw [← thetaExp_add]
    congr 1
    simp
    ring
  have h2 := Ring.inverse_mul_cancel _ (isUnit_wheelsPairing (k := ℂ) 1)
  rw [surgeryValue, gaussianIntegral_unknot, seriesPairing_wheels_wheels, wheelsPairing_inv, h1]
  linear_combination (Ring.inverse (wheelsPairing ℂ 1) *
    thetaExp (-(∑ i, ((![p] i : ℤ) : ℂ)) / 48) *
    thetaExp (-(2 / p) / 48) * lensPairing p.natAbs) * h2

/-- The value of the Hopf link with the framings `a` and `b`, surgery on which gives a lens space
with homology of order `|a b - 1|`. -/
theorem surgeryValue_hopfLink (a b : ℤ) : surgeryValue ![a, b] =
    Ring.inverse (wheelsPairing ℂ 1) ^ 2 * thetaExp (-(a + b + (a + b) / (a * b - 1)) / 48) *
      lensPairing (a * b - 1).natAbs := by
  have h1 : thetaExp (-(a + b + (a + b) / (a * b - 1)) / 48) =
      thetaExp (-(∑ i, ((![a, b] i : ℤ) : ℂ)) / 48) * thetaExp (-((a + b) / (a * b - 1)) / 48) := by
    rw [← thetaExp_add]
    congr 1
    simp
    ring
  have h2 := Ring.inverse_mul_cancel _ (isUnit_wheelsPairing (k := ℂ) 1)
  rw [surgeryValue, gaussianIntegral_hopfLink, seriesPairing_wheels_wheels, wheelsPairing_inv, h1]
  linear_combination (Ring.inverse (wheelsPairing ℂ 1) ^ 2 *
    thetaExp (-(∑ i, ((![a, b] i : ℤ) : ℂ)) / 48) * thetaExp (-((a + b) / (a * b - 1)) / 48) *
      lensPairing (a * b - 1).natAbs) * h2

/-- The values of the unknots with the framings `1` and `-1`, by powers of which the integral is
divided. -/
theorem surgeryValue_unknot_unit {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    surgeryValue ![ε] = Ring.inverse (wheelsPairing ℂ 1) * thetaExp (-ε / 16) := by
  have h1 : lensPairing 1 = 1 := LensPairingSanity.lensPairing_one
  rw [surgeryValue_unknot]
  rcases hε with rfl | rfl
  · norm_num [h1]
  · norm_num [h1]

/-- Surgery on the Hopf link with the framings zero gives the three-sphere. -/
theorem surgeryValue_zero_zero : surgeryValue ![0, 0] = surgeryValue ![1] * surgeryValue ![-1] := by
  have h := thetaExp_add (-(1 / 16)) (1 / 16)
  rw [neg_add_cancel, thetaExp_zero] at h
  rw [surgeryValue_hopfLink, surgeryValue_unknot_unit (Or.inl rfl),
    surgeryValue_unknot_unit (Or.inr rfl),
    show (0 * 0 - 1 : ℤ).natAbs = 1 from rfl, LensPairingSanity.lensPairing_one]
  norm_num [thetaExp_zero]
  linear_combination Ring.inverse (wheelsPairing ℂ 1) ^ 2 * h

/-- Surgery on the Hopf link with the framings `2` and `3` gives the lens space `L(5, 2)`, whose
Dedekind symbol is zero. -/
theorem surgeryValue_two_three : surgeryValue ![2, 3] = surgeryValue ![1] ^ 2 * lensPairing 5 := by
  rw [surgeryValue_hopfLink, surgeryValue_unknot_unit (Or.inl rfl), mul_pow, thetaExp_pow,
    show (2 * 3 - 1 : ℤ).natAbs = 5 from rfl]
  congr 3
  norm_num

/-- Surgery on the unknot with the framing `5` gives a lens space with the same homology and another
value. -/
theorem surgeryValue_five_ne :
    surgeryValue ![5] * surgeryValue ![1] ≠ surgeryValue ![2, 3] := by
  have hL : IsUnit (lensPairing 5) :=
    isUnit_of_mul_isUnit_left ((lensPairing_mul_wheelsPairing_one 5).symm ▸ isUnit_wheelsPairing _)
  have h1 : IsUnit (surgeryValue ![1]) := by
    rw [surgeryValue_unknot_unit (Or.inl rfl)]
    exact (isUnit_wheelsPairing 1).ringInverse.mul (isUnit_thetaExp _)
  have h5 : surgeryValue ![5] = thetaExp (-(1 / 20)) * lensPairing 5 * surgeryValue ![1] := by
    rw [surgeryValue_unknot, surgeryValue_unknot_unit (Or.inl rfl),
      show (5 : ℤ).natAbs = 5 from rfl,
      show -(((5 : ℤ) : ℂ) / 48 + 1 / (24 * ((5 : ℤ) : ℂ))) =
          -(1 / 20) + -((1 : ℤ) : ℂ) / 16 by norm_num,
      thetaExp_add]
    ring
  intro h
  refine LensPairingSanity.thetaExp_ne_one (c := -(1 / 20)) (by norm_num)
    ((hL.mul (h1.pow 2)).mul_right_cancel ?_)
  rw [surgeryValue_two_three, h5] at h
  linear_combination h

/-- A component with the framing `±1` at the end of the chain is blown down. -/
theorem surgeryValue_blowDown (a : ℤ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (ha : a ≠ ε) :
    surgeryValue ![a, ε] = surgeryValue ![ε] * surgeryValue ![a - ε] := by
  have h1 : (a - ε : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 ha
  have h2 : ((a : ℂ) * ε - 1) = ε * (a - ε) := by
    rcases hε with rfl | rfl <;> push_cast <;> ring
  have h3 : (a * ε - 1).natAbs = (a - ε).natAbs := by
    rcases hε with rfl | rfl <;> omega
  have h4 : (ε : ℂ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h5 : (ε : ℂ) ≠ 0 := fun h => by simp [h] at h4
  rw [surgeryValue_hopfLink, surgeryValue_unknot_unit hε, surgeryValue_unknot, h3, h2]
  rw [show -((a : ℂ) + ε + (a + ε) / (ε * (a - ε))) / 48 =
    -ε / 16 + -(((a - ε : ℤ) : ℂ) / 48 + 1 / (24 * ((a - ε : ℤ) : ℂ))) by
      push_cast
      field_simp
      linear_combination (384 * (a : ℂ) - 384 * ε) * h4, thetaExp_add]
  ring

/-- **Normalisation.** Divided by powers of the values of the unknots with the framings `1` and
`-1`, the integral is the value of the rational homology sphere plumbed along a path with the
framings as weights. -/
theorem surgeryValue_eq_mul_value {m : ℕ} (a : Fin (m + 1) → ℤ) (h : (linkingMatrix a).det ≠ 0) :
    let M := (linkingMatrix a).map (Int.cast : ℤ → ℝ)
    surgeryValue a = surgeryValue ![1] ^ M.posInertia * surgeryValue ![-1] ^ M.negInertia *
      PlumbingLMO.value ⟨SimpleGraph.pathGraph (m + 1), a⟩ := by
  intro M
  have hM : M.posInertia + M.negInertia = m + 1 := by
    refine (Matrix.posInertia_add_negInertia_eq_card_of_det_ne_zero ?_ ?_).trans
      (Fintype.card_fin _)
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_linkingMatrix a).map _
    · rw [← Int.cast_det]
      exact_mod_cast h
  have hC : (linkingMatrix a).map (Int.cast : ℤ → ℂ) = linkingMatrix fun i => (a i : ℂ) := by
    ext i j
    simp only [linkingMatrix, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [surgeryValue_unknot_unit (Or.inl rfl), surgeryValue_unknot_unit (Or.inr rfl),
    PlumbingLMO.value,
    linkingMatrix_pathGraph, treeSeries_pathGraph, hC, surgeryValue, integrand,
    seriesPairing_wheels_wheels, mul_pow, mul_pow, thetaExp_pow, thetaExp_pow,
    mul_assoc (quadraticExp _)]
  have hI : Ring.inverse (wheelsPairing ℂ 1) ^ (m + 2) =
      Ring.inverse (wheelsPairing ℂ 1) ^ M.posInertia *
      Ring.inverse (wheelsPairing ℂ 1) ^ M.negInertia * Ring.inverse (wheelsPairing ℂ 1) := by
    rw [← pow_add, hM, ← pow_succ]
  have hE : thetaExp (-(∑ i, (a i : ℂ)) / 48) =
      thetaExp (M.posInertia * (-((1 : ℤ) : ℂ) / 16)) *
      thetaExp (M.negInertia * (-((-1 : ℤ) : ℂ) / 16)) *
        thetaExp ((3 * ((M.posInertia : ℂ) - M.negInertia) - ∑ i, (a i : ℂ)) / 48) := by
    rw [← thetaExp_add, ← thetaExp_add]
    congr 1
    push_cast
    ring
  rw [hI, hE]
  dsimp only [M]
  ring

end Value

end Published2.HopfChainTests

end
