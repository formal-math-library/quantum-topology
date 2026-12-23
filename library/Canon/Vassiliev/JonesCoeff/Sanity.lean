import Canon.Vassiliev.JonesCoeff
import Canon.ColoredJones.OfLink.Sanity
import Canon.MelvinMorton.Knot.Sanity
import Canon.LinkPoly.Jones
import Canon.Knot.FiniteType
import Canon.Lemmas.Vassiliev.JonesExpansion
import Canon.Lemmas.Vassiliev.BirmanLin
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.ColoredJones.BraidingValues

/-!
# Tests for the coefficients `j_n` of the Jones polynomial

* The numbers `Vassiliev.jonesCoeff K n` are the coefficients of the expansion at `t = e^h` of
  the Jones polynomial of every oriented diagram of the knot `K` (`LinkPoly.jones`), and can be
  read off any braid word whose closed braid is `K`.
* Values: the unknot, the two trefoils, with the Jones polynomials `t + t³ - t⁴` and
  `t⁻¹ + t⁻³ - t⁻⁴`, and the figure-eight knot.
* Properties: `j_0 = 1` and `j_1 = 0` for every knot; isotopic knots have the same coefficients;
  the mirror image changes `j_n` by the sign `(-1)ⁿ`; and `j_n` is a Vassiliev invariant of order
  at most `n`.
-/

namespace Vassiliev.JonesCoeffSanity

open Finset PowerSeries LaurentPolynomial

open scoped Manifold

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-! ### The series of the Jones polynomial -/

/-- The coefficients from a braid word: if the braid of the word `w` has the knot `K` as a
closure, `j_n(K)` is the coefficient of `hⁿ` in the polynomial `ColoredJones.normalized 2 m w` of
the word at `T = e^{h/4}`. -/
theorem jonesCoeff_eq_of_isClosure {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) :
    jonesCoeff K n = coeff n (expExpansion (1 / 4) (ColoredJones.normalized 2 m w)) := by
  rw [jonesCoeff, ColoredJones.expExpansion_ofLink_toSphere h]
  norm_num

/-- The coefficients from a diagram: for every oriented diagram `(P, o)` of the knot `K`,
`j_n(K)` is the coefficient of `hⁿ` in the Jones polynomial `LinkPoly.jones P o` of the diagram,
a Laurent polynomial in `t^{1/2}`, at `t = e^h`. -/
theorem jonesCoeff_eq_jones {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOf o K)
    (n : ℕ) :
    jonesCoeff K n = coeff n (rescale (1 / 2 : ℚ) (expSubstB (LinkPoly.jones P o))) := by
  rw [jonesCoeff, ColoredJones.OfLinkSanity.ofLink_two_eq_jones (Knot.Link.IsotopicB.refl _) hP,
    expExpansion_eval₂_T, rescale_expSubst]
  norm_num

/-! ### Values -/

/-- The unknot has the Jones polynomial `1`: `j_0 = 1` and `j_n = 0` for `n ≥ 1`. -/
theorem jonesCoeff_unknot (n : ℕ) : jonesCoeff Knot.unknot n = if n = 0 then 1 else 0 :=
  ColoredJones.coeff_expExpansion_ofLink_unknot _ 2 one_le_two n

/-- The right-handed trefoil has the Jones polynomial `t + t³ - t⁴`, so that
`j_n = (1 + 3ⁿ - 4ⁿ) / n!`. -/
theorem jonesCoeff_rightTrefoil (n : ℕ) :
    jonesCoeff Knot.rightTrefoil n = (1 + 3 ^ n - 4 ^ n) / (n.factorial : ℚ) := by
  rw [jonesCoeff, ColoredJones.coeff_expExpansion_ofLink_rightTrefoil_two]
  norm_num

/-- The first coefficients of the right-handed trefoil: `J = 1 - 3 h² - 6 h³ + …`. -/
theorem jonesCoeff_rightTrefoil_low :
    jonesCoeff Knot.rightTrefoil 0 = 1 ∧ jonesCoeff Knot.rightTrefoil 1 = 0 ∧
      jonesCoeff Knot.rightTrefoil 2 = -3 ∧ jonesCoeff Knot.rightTrefoil 3 = -6 := by
  simp only [jonesCoeff_rightTrefoil]
  norm_num [Nat.factorial]

/-- The left-handed trefoil has the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴`: `J = 1 - 3 h² + 6 h³ + …`,
so the coefficient `j_3` tells the two trefoils apart. -/
theorem jonesCoeff_leftTrefoil_low :
    jonesCoeff Knot.leftTrefoil 2 = -3 ∧ jonesCoeff Knot.leftTrefoil 3 = 6 := by
  simp only [jonesCoeff, ColoredJones.OfLinkSanity.ofLink_leftTrefoil_two, map_add, map_sub,
    expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  norm_num [Nat.factorial]

/-- The figure-eight knot has the Jones polynomial `t² - t + 1 - t⁻¹ + t⁻²`:
`J = 1 + 3 h² + …` without a term in `h³`. -/
theorem jonesCoeff_figureEight_low :
    jonesCoeff Knot.figureEight 2 = 3 ∧ jonesCoeff Knot.figureEight 3 = 0 := by
  simp only [jonesCoeff, ColoredJones.OfLinkSanity.ofLink_figureEight_two, map_add, map_sub,
    map_one, coeff_one, expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  norm_num [Nat.factorial]

/-! ### Properties -/

/-- Isotopic knots have the same coefficients `j_n`. -/
theorem jonesCoeff_eq_of_isotopic (h : K.IsotopicB K') (n : ℕ) :
    jonesCoeff K n = jonesCoeff K' n := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  rw [jonesCoeff_eq_of_isClosure hw, jonesCoeff_eq_of_isClosure (hw.of_isotopic h)]

/-- The coefficients of the mirror image: `j_n` changes by the sign `(-1)ⁿ`, as the Jones
polynomial of the mirror image is the polynomial of the knot at `t⁻¹`. -/
theorem jonesCoeff_mirror
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    jonesCoeff K.mirror n = (-1) ^ n * jonesCoeff K n := by
  rw [jonesCoeff, jonesCoeff, ColoredJones.OfLinkSanity.ofLink_mirror, expExpansion_invert_eq,
    ← coeff_rescale, rescale_expExpansion]
  norm_num

/-- The expansion at `T = e^{c h}` of the quantum integer `[2] = T² + T⁻²` begins with `2` and
has no term in `h`. -/
theorem coeff_expExpansion_qInt_two (c : ℚ) :
    coeff 0 (expExpansion c (QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ))) = 2 ∧
      coeff 1 (expExpansion c (QuantumGroup.qInt ColoredJones.v ((2 : ℕ) : ℤ))) = 0 := by
  rw [Nat.cast_ofNat, QuantumGroup.qInt_two, ColoredJones.val_v, ColoredJones.val_v_inv]
  simp only [map_add, expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  norm_num

/-- Every knot has `j_0 = 1` and `j_1 = 0`: the Jones polynomial of a knot is `1` at `t = 1` and
its derivative vanishes there. The coefficient of `hⁿ` in `[2] J(K)`, divided by `2`, is the
value at the colour `2` of the polynomial with the coefficients `MelvinMorton.expansionCoeff`;
for `n = 0` it is `1`, and for `n = 1` it is `0`, since the Melvin–Morton series is even. -/
theorem jonesCoeff_zero_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    jonesCoeff K 0 = 1 ∧ jonesCoeff K 1 = 0 := by
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K
  have hm : m ≠ 0 := Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw)
  obtain ⟨q0, q1⟩ := coeff_expExpansion_qInt_two (-1 / 4)
  have h0 := MelvinMorton.KnotSanity.spec hw 0 2 one_le_two
  have h1 := MelvinMorton.KnotSanity.spec hw 1 2 one_le_two
  have s1 := MelvinMorton.KnotSanity.sum_eq K 1
  have e1 : MelvinMorton.expansionCoeff K 1 1 = 0 := by
    have h := MelvinMorton.KnotSanity.rescale_neg_one_series K
    have h' := congrArg (coeff 1) h
    rw [coeff_rescale, MelvinMorton.series, coeff_mk] at h'
    linarith
  rw [ColoredJones.unnormalized_of_ne_zero 2 hm, map_mul, coeff_mul] at h0 h1
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, q0] at h0
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, q0,
    q1] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, add_zero, pow_zero,
    mul_one, pow_one, MelvinMorton.KnotSanity.zero_zero, e1] at h0 h1 s1
  rw [Nat.cast_ofNat] at h0 h1
  rw [if_neg one_ne_zero] at s1
  have a0 : coeff 0 (expExpansion (-1 / 4) (ColoredJones.normalized 2 m w)) = 1 := by
    linarith
  have a1 : coeff 1 (expExpansion (-1 / 4) (ColoredJones.normalized 2 m w)) = 0 := by
    linarith
  have hr : ∀ n, jonesCoeff K n =
      (-1) ^ n * coeff n (expExpansion (-1 / 4) (ColoredJones.normalized 2 m w)) := by
    intro n
    rw [jonesCoeff_eq_of_isClosure hw, ← coeff_rescale, rescale_expExpansion]
    norm_num
  rw [hr, hr, a0, a1]
  norm_num

/-- The coefficient `j_n` is a Vassiliev invariant of order at most `n`. -/
theorem isVassilievOfOrderLE_jonesCoeff (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n fun K => jonesCoeff K n := by
  obtain ⟨S, hS, hV⟩ := exists_isVassilievOfOrderLE_coeff_jones ℚ
  have h : (fun K => jonesCoeff K n) = fun K => algebraMap ℚ ℚ (coeff n (S K)) := by
    funext K
    obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOf_link K
    rw [jonesCoeff_eq_jones hP, rescale_expSubst, hS K P o hP]
    rfl
  rw [h]
  exact hV n

end Vassiliev.JonesCoeffSanity
