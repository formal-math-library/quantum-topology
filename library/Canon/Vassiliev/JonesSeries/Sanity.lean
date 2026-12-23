import Canon.Vassiliev.JonesSeries
import Canon.Vassiliev.JonesCoeff.Sanity
import Canon.Knot.JonesPolynomial.Sanity
import Canon.Lemmas.Vassiliev.JonesSeries

/-!
# Tests for the modified coefficients of the Jones polynomial

* The number `Vassiliev.modifiedJonesCoeff K n` is given by the coefficients of the Jones
  polynomial of `K`, can be computed from every oriented diagram of `K`, and is the number
  `Vassiliev.jonesCoeff K n` defined through the coloured Jones polynomial.
* Values: the unknot, the two trefoils and the figure-eight knot.
* Properties: `j_0 = 1` and `j_1 = 0`; invariance under isotopy; the sign `(-1)ⁿ` for the mirror
  image; the numbers `j_n` of a knot determine its Jones polynomial; and `j_n` is a Vassiliev
  invariant of order at most `n`.
-/

namespace Vassiliev.ModifiedJonesCoeffSanity

open PowerSeries LaurentPolynomial

open scoped Manifold

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### The series of the Jones polynomial -/

/-- The formula for `j_n`: if the Jones polynomial of `K` is `∑ aₖ q^{k/2}`, then
`j_n(K) = ∑ aₖ (k/2)ⁿ / n!`. -/
theorem modifiedJonesCoeff_eq_sum
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    modifiedJonesCoeff K n =
      (∑ k ∈ K.jonesPolynomial.coeff.support,
        (K.jonesPolynomial.coeff k : ℚ) * ((k : ℚ) / 2) ^ n) / (n.factorial : ℚ) := by
  rw [modifiedJonesCoeff, coeff_expExpansion_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ring

/-- The coefficients from a diagram: for every oriented diagram `(P, o)` of the knot `K`,
`j_n(K)` is the coefficient of `tⁿ` in the Jones polynomial `LinkPoly.jones P o` of the diagram,
a Laurent polynomial in `q^{1/2}`, at `q = e^t`. The diagram chosen for the Jones polynomial of
the knot does not matter. -/
theorem modifiedJonesCoeff_eq_jones {P : Diagram.PD} {o : P.Orientation}
    (hP : P.IsDiagramOf o K) (n : ℕ) :
    modifiedJonesCoeff K n =
      coeff n (rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P o))) := by
  rw [modifiedJonesCoeff, Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_jones K P o hP,
    rescale_expSubst]

/-- The coefficients from a braid word: if the braid of the word `w` has the knot `K` as a
closure, `j_n(K)` is the coefficient of `tⁿ` in the polynomial `ColoredJones.normalized 2 m w`
of the word at `T = e^{t/4}`. -/
theorem modifiedJonesCoeff_eq_of_isClosure {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) :
    modifiedJonesCoeff K n = coeff n (expExpansion (1 / 4) (ColoredJones.normalized 2 m w)) := by
  rw [modifiedJonesCoeff, Knot.Link.expExpansion_jonesPolynomial_of_isClosure h]
  norm_num

/-- The modified coefficients are the coefficients `Vassiliev.jonesCoeff` of the Jones
polynomial at `t = e^h`, which are defined through the coloured Jones polynomial of the knot for
the colour `2`. -/
theorem modifiedJonesCoeff_eq_jonesCoeff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    modifiedJonesCoeff K n = jonesCoeff K n := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  rw [modifiedJonesCoeff_eq_of_isClosure hw, JonesCoeffSanity.jonesCoeff_eq_of_isClosure hw]

/-! ### Values -/

/-- The unknot has the Jones polynomial `1`: `j_0 = 1` and `j_n = 0` for `n ≥ 1`. -/
theorem modifiedJonesCoeff_unknot (n : ℕ) :
    modifiedJonesCoeff Knot.unknot n = if n = 0 then 1 else 0 :=
  Knot.Link.coeff_expExpansion_jonesPolynomial_unknot _ n

/-- The right-handed trefoil has the Jones polynomial `q + q³ - q⁴`, so that
`j_n = (1 + 3ⁿ - 4ⁿ) / n!`. -/
theorem modifiedJonesCoeff_rightTrefoil (n : ℕ) :
    modifiedJonesCoeff Knot.rightTrefoil n = (1 + 3 ^ n - 4 ^ n) / (n.factorial : ℚ) := by
  rw [modifiedJonesCoeff, Knot.Link.coeff_expExpansion_jonesPolynomial_rightTrefoil]
  norm_num

/-- The first coefficients of the right-handed trefoil: `J(e^t) = 1 - 3 t² - 6 t³ + …`. -/
theorem modifiedJonesCoeff_rightTrefoil_low :
    modifiedJonesCoeff Knot.rightTrefoil 0 = 1 ∧ modifiedJonesCoeff Knot.rightTrefoil 1 = 0 ∧
      modifiedJonesCoeff Knot.rightTrefoil 2 = -3 ∧
      modifiedJonesCoeff Knot.rightTrefoil 3 = -6 := by
  simp only [modifiedJonesCoeff_rightTrefoil]
  norm_num [Nat.factorial]

/-- The left-handed trefoil has the Jones polynomial `q⁻¹ + q⁻³ - q⁻⁴`:
`J(e^t) = 1 - 3 t² + 6 t³ + …`, so the coefficient `j_3` tells the two trefoils apart. -/
theorem modifiedJonesCoeff_leftTrefoil_low :
    modifiedJonesCoeff Knot.leftTrefoil 2 = -3 ∧ modifiedJonesCoeff Knot.leftTrefoil 3 = 6 := by
  simp only [modifiedJonesCoeff,
    Knot.Link.JonesPolynomialSanity.jonesPolynomial_leftTrefoil, map_add, map_neg,
    expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  norm_num [Nat.factorial]

/-- The figure-eight knot has the Jones polynomial `q⁻² - q⁻¹ + 1 - q + q²`:
`J(e^t) = 1 + 3 t² + …` without a term in `t³`. -/
theorem modifiedJonesCoeff_figureEight_low :
    modifiedJonesCoeff Knot.figureEight 2 = 3 ∧ modifiedJonesCoeff Knot.figureEight 3 = 0 := by
  simp only [modifiedJonesCoeff,
    Knot.Link.JonesPolynomialSanity.jonesPolynomial_figureEight, map_add, map_sub, map_one,
    coeff_one, expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  norm_num [Nat.factorial]

/-! ### Properties -/

/-- Every knot has `j_0 = 1` and `j_1 = 0`. -/
theorem modifiedJonesCoeff_zero_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    modifiedJonesCoeff K 0 = 1 ∧ modifiedJonesCoeff K 1 = 0 := by
  rw [modifiedJonesCoeff_eq_jonesCoeff, modifiedJonesCoeff_eq_jonesCoeff]
  exact JonesCoeffSanity.jonesCoeff_zero_one K

/-- Each `j_n` is an invariant of knots: isotopic knots have the same modified coefficients. -/
theorem modifiedJonesCoeff_eq_of_isotopic (h : K.IsotopicB K') (n : ℕ) :
    modifiedJonesCoeff K n = modifiedJonesCoeff K' n := by
  rw [modifiedJonesCoeff,
    Knot.Link.JonesPolynomialSanity.jonesPolynomial_eq_of_isotopic K K' h, modifiedJonesCoeff]

/-- The modified coefficients of the mirror image: `j_n` changes by the sign `(-1)ⁿ`. -/
theorem modifiedJonesCoeff_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    modifiedJonesCoeff K.mirror n = (-1) ^ n * modifiedJonesCoeff K n := by
  rw [modifiedJonesCoeff_eq_jonesCoeff, modifiedJonesCoeff_eq_jonesCoeff]
  exact JonesCoeffSanity.jonesCoeff_mirror K n

/-- The modified coefficients of a knot determine its Jones polynomial: two knots with the same
numbers `j_n` for all `n` have the same Jones polynomial. -/
theorem jonesPolynomial_eq_of_modifiedJonesCoeff_eq
    (h : ∀ n, modifiedJonesCoeff K n = modifiedJonesCoeff K' n) :
    K.jonesPolynomial = K'.jonesPolynomial :=
  expExpansion_injective (c := 1 / 2) (by norm_num) (PowerSeries.ext h)

/-- The modified coefficient `j_n` is a Vassiliev invariant of order at most `n`. -/
theorem isVassilievOfOrderLE_modifiedJonesCoeff (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n fun K => modifiedJonesCoeff K n := by
  have h : (fun K => modifiedJonesCoeff K n) = fun K => jonesCoeff K n :=
    funext fun K => modifiedJonesCoeff_eq_jonesCoeff K n
  rw [h]
  exact JonesCoeffSanity.isVassilievOfOrderLE_jonesCoeff n

end Vassiliev.ModifiedJonesCoeffSanity
