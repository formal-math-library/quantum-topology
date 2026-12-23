import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Limit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetryPrinciple
import Canon.Other.Proofs.Lemmas.NumberTheory.QuadraticExpSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# The `SO(3)` surgery value of a framed knot

For odd `r ≥ 3` and `a = exp (πi / r)` the value `⟨·⟩'_r` of a framed knot is a sum over all
colours `n + 1 < r` of squared sines, twist powers and reduced coloured Jones values: the symmetry
`n ↔ r - n` turns the sum over even colours into half the sum over all, and the phase of the
Gauss sum gives the factor of the signature.

## Main results

* `Canon.SpatialFramedLink.isSO3RTValue_iff_of_isKnot`
-/

noncomputable section

open Finset LaurentPolynomial
open Complex (exp I)
open scoped Real

namespace Canon

variable {r : ℕ} {a : ℂˣ}

/-- The summand of colour `n` in the value of a knot of framing `w` with reduced values `p`. -/
def surgerySummand (a : ℂˣ) (w : ℤ) (p : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((a : ℂ) ^ (2 * ((n : ℤ) + 1)) - (a : ℂ) ^ (-(2 * ((n : ℤ) + 1)))) ^ 2 *
    (-(a : ℂ)) ^ (w * ((n : ℤ) ^ 2 + 2 * n)) * p n

/-- `(a² - a⁻²) [n+1]` in the powers of `a`. -/
theorem sq_sub_inv_mul_qInt (a : ℂˣ) (n : ℕ) :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) * qInt (a ^ 2) ((n : ℤ) + 1) =
      (a : ℂ) ^ (2 * ((n : ℤ) + 1)) - (a : ℂ) ^ (-(2 * ((n : ℤ) + 1))) := by
  have h := sub_inv_mul_qNat (a ^ 2) (n + 1)
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast]
  simp only [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] at h
  rw [h, show -(2 * ((n + 1 : ℕ) : ℤ)) = 2 * -((n + 1 : ℕ) : ℤ) by ring, zpow_mul, zpow_mul,
    zpow_ofNat]

namespace LinkDiagram

variable {D : LinkDiagram}

/-- The weighted bracket of an even colour on a knot diagram is a summand over `(A² - A⁻²)²`. -/
theorem sq_mul_bracketEval_coloredBracket {i : ℕ} {P : ℤ[T;T⁻¹]}
    (hP : D.coloredJones ((2 * i + 1 : ℕ) : ℤ) = bracketQInt ((2 * i + 1 : ℕ) : ℤ) * P)
    (a : ℂˣ) (p : ℕ → ℂ) (hp : bracketEval a P = p (2 * i)) :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 *
        bracketEval a (unknotColourValue (2 * i) * D.coloredBracket fun _ => 2 * (i : ℤ)) =
      surgerySummand a D.writhe p (2 * i) := by
  have hU : bracketEval a (unknotColourValue (2 * i)) = qInt (a ^ 2) ((2 * i + 1 : ℕ) : ℤ) := by
    rw [bracketEval_unknotColourValue,
      show -(a : ℂ) ^ (2 : ℤ) - (a : ℂ) ^ (-2 : ℤ) =
        -(((a ^ 2 : ℂˣ) : ℂ) + (((a ^ 2)⁻¹ : ℂˣ) : ℂ)) by simp [zpow_neg, zpow_ofNat]; ring,
      chebyshevS_eval_neg_eq_qInt, (even_two_mul i).neg_one_pow, one_mul]
  have hQ : ∀ N : ℕ, bracketEval a (bracketQInt (N : ℤ)) = qInt (a ^ 2) (N : ℤ) := fun N => by
    rw [bracketQInt, qInt_natCast, map_qNat, qInt_natCast]
    congr 1
    refine Units.ext ?_
    show bracketEval a ((isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]) = _
    rw [IsUnit.unit_spec, bracketEval_T, Units.val_pow_eq_pow_val, zpow_ofNat]
  rw [coloredJones, show ((2 * i + 1 : ℕ) : ℤ) - 1 = 2 * (i : ℤ) by push_cast; ring] at hP
  have h := congrArg (bracketEval a) hP
  rw [map_mul, map_mul, map_mul, bracketEval_T, hQ, hp,
    Int.negOnePow_even _ ((even_two_mul (i : ℤ)).mul_right _), Units.val_one, map_one, map_one,
    one_mul] at h
  set e := (((2 * i + 1 : ℕ) : ℤ) ^ 2 - 1) * D.writhe with he
  have h' : bracketEval a (D.coloredBracket fun _ => 2 * (i : ℤ)) =
      (a : ℂ) ^ e * (qInt (a ^ 2) ((2 * i + 1 : ℕ) : ℤ) * p (2 * i)) := by
    rw [← h, ← mul_assoc, ← zpow_add₀ a.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  have hs := sq_sub_inv_mul_qInt a (2 * i)
  rw [show ((2 * i : ℕ) : ℤ) + 1 = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring] at hs
  rw [map_mul, hU, h', surgerySummand,
    show ((2 * i : ℕ) : ℤ) + 1 = ((2 * i + 1 : ℕ) : ℤ) by push_cast; ring, ← hs,
    show D.writhe * (((2 * i : ℕ) : ℤ) ^ 2 + 2 * (2 * i : ℕ)) = e by rw [he]; push_cast; ring,
    Even.neg_zpow ⟨(2 * (i : ℤ) ^ 2 + 2 * i) * D.writhe, by rw [he]; push_cast; ring⟩]
  ring

/-- The even Kirby bracket of a knot diagram as a sum of summands. -/
theorem sq_mul_bracketEval_evenKirbyBracket (hD : D.IsKnotDiagram) {P : ℕ → ℤ[T;T⁻¹]}
    (hP : ∀ n : ℕ, 1 ≤ n → D.coloredJones n = bracketQInt n * P n) (a : ℂˣ) (r : ℕ) :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 * bracketEval a (D.evenKirbyBracket r) =
      ∑ i ∈ range ((r - 1) / 2),
        surgerySummand a D.writhe (fun n => bracketEval a (P (n + 1))) (2 * i) := by
  have hc : Fintype.card D.Component = 1 :=
    (UnorientedDiagram.card_component_eq_numComponents _).trans hD
  have : Subsingleton D.Component := Fintype.card_le_one_iff_subsingleton.mp hc.le
  obtain ⟨x⟩ := Fintype.card_pos_iff.1 (hc.symm ▸ one_pos : 0 < Fintype.card D.Component)
  let _ : Unique D.Component := uniqueOfSubsingleton x
  rw [evenKirbyBracket, ← (Equiv.funUnique D.Component (Fin ((r - 1) / 2))).symm.sum_comp,
    map_sum, mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [← sq_mul_bracketEval_coloredBracket (hP _ (Nat.le_add_left 1 (2 * i))) a
    (fun n => bracketEval a (P (n + 1))) rfl]
  simp

end LinkDiagram

/-- Twice the sum over the even colours below `r - 1` is the sum over all colours, for a summand
with the symmetry `n ↔ r - 2 - n`. -/
theorem two_mul_sum_even (hr : Odd r) {f : ℕ → ℂ}
    (hf : ∀ n, n + 2 ≤ r → f (r - 2 - n) = f n) :
    2 * ∑ i ∈ range ((r - 1) / 2), f (2 * i) = ∑ n ∈ range (r - 1), f n := by
  obtain ⟨m, rfl⟩ := hr
  have hsum : ∀ n : ℕ, ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, add_assoc]
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega, hsum, sum_add_distrib,
    two_mul]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [← hf (2 * (m - 1 - i)) (by omega)]
  congr 1
  omega

section Root

variable (hr : 3 ≤ r) (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
include hr hodd ha

/-- The summand is unchanged by `n ↦ r - 2 - n`. -/
theorem surgerySummand_reflect (w : ℤ) {p : ℕ → ℂ} (hp : ∀ n, n + 2 ≤ r → p (r - 2 - n) = p n)
    {n : ℕ} (hn : n + 2 ≤ r) : surgerySummand a w p (r - 2 - n) = surgerySummand a w p n := by
  have h2r : (a : ℂ) ^ (2 * (r : ℤ)) = 1 := by
    rw [show 2 * (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ha.pow_eq_one]
  have hneg : (-(a : ℂ)) ^ (r : ℤ) = 1 := by
    have h := primitiveRoot_zpow_half ha (by omega)
    rw [← neg_one_mul (a : ℂ), mul_zpow, h, Odd.neg_one_zpow (by exact_mod_cast hodd)]
    norm_num
  set j : ℤ := (n : ℤ) + 1
  have hn' : ((r - 2 - n : ℕ) : ℤ) = (r : ℤ) - j - 1 := by omega
  unfold surgerySummand
  rw [hp n hn, hn', show (r : ℤ) - j - 1 + 1 = r - j by ring,
    show -(2 * ((r : ℤ) - j)) = 2 * j + 2 * r * (-1) by ring,
    show 2 * ((r : ℤ) - j) = -(2 * j) + 2 * r by ring,
    show w * (((r : ℤ) - j - 1) ^ 2 + 2 * ((r : ℤ) - j - 1)) =
      w * ((n : ℤ) ^ 2 + 2 * n) + r * (w * ((r : ℤ) - 2 * j)) by simp only [j]; ring,
    zpow_add₀ a.ne_zero, zpow_add₀ a.ne_zero, zpow_add₀ (neg_ne_zero.2 a.ne_zero),
    zpow_mul _ (2 * (r : ℤ)), zpow_mul _ (r : ℤ), h2r, hneg, one_zpow, one_zpow, mul_one, mul_one,
    mul_one]
  ring

omit hodd in
/-- The summands of the unknot framed `+1` add up to a multiple of the Gauss sum. -/
theorem sum_surgerySummand_curl :
    ∑ n ∈ range (r - 1), surgerySummand a 1 (fun _ => 1) n =
      (-(a : ℂ))⁻¹ * (2 * ((a : ℂ) ^ (-4 : ℤ) - 1) * gaussPeriodSum (-a) r) := by
  have h0 : -(a : ℂ) ≠ 0 := neg_ne_zero.2 a.ne_zero
  rw [← sum_kinkTerm ha (by omega),
    show range r = range (r - 1 + 1) by rw [Nat.sub_add_cancel (by omega)], sum_range_succ']
  simp only [Nat.cast_zero, show kinkTerm a 0 = 0 by simp [kinkTerm], add_zero, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [kinkTerm, surgerySummand, mul_one, Nat.cast_succ,
    show ((n : ℤ) + 1) ^ 2 = 1 * ((n : ℤ) ^ 2 + 2 * n) + 1 by ring, zpow_add_one₀ h0]
  field_simp

end Root

namespace LinkDiagram

variable (hr : 3 ≤ r) (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
include hr hodd ha

/-- `(A² - A⁻²) ⟨ω'_r⟩` of the positive curl is `A⁻³` times the Gauss sum of `-A`. -/
theorem sq_sub_inv_sq_mul_bracketEval_curl :
    ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) * bracketEval a (curl.evenKirbyBracket r) =
      ((a : ℂ) ^ 3)⁻¹ * gaussPeriodSum (-a) r := by
  have hK : curl.IsKnotDiagram := by
    unfold UnorientedDiagram.IsKnotDiagram
    decide +kernel
  have hP : ∀ n : ℕ, 1 ≤ n → curl.coloredJones n = bracketQInt n * (fun _ => 1 : ℕ → ℤ[T;T⁻¹]) n :=
    fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [mul_one, coloredJones_eq_of_isIsotopic KnotExample.curl_represents_unlink
        (KnotExample.circles_isProjectionOf_unlink 1).represents (Link.isIsotopic_refl _) hK,
        coloredJones_circle]
  have h := sq_mul_bracketEval_evenKirbyBracket hK hP a r
  rw [show curl.writhe = 1 by decide] at h
  simp only [map_one] at h
  have h2 := two_mul_sum_even hodd (f := surgerySummand a 1 fun _ => 1)
    fun n hn => surgerySummand_reflect hr hodd ha 1 (fun _ _ => rfl) hn
  rw [← h, sum_surgerySummand_curl hr ha] at h2
  set s := (a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ with hs
  have hs0 : s ≠ 0 := sq_sub_inv_sq_ne_zero ha hr
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) ?_
  have ha0 := a.ne_zero
  have h4 : (a : ℂ) ^ (-4 : ℤ) - 1 = -(((a : ℂ) ^ 2)⁻¹ * s) := by
    rw [hs, zpow_neg, zpow_ofNat]
    field_simp
    ring
  rw [h4] at h2
  field_simp at h2 ⊢
  linear_combination h2

/-- The factors `η'_r ⟨ω'_r⟩` of the two curls are inverse to each other, so adding a split
unknot framed `±1` keeps the value `⟨·⟩'_r`. -/
theorem so3Eta_sq_mul_curls :
    so3Eta r a * bracketEval a (curl.evenKirbyBracket r) *
      (so3Eta r a * bracketEval a (curl.mirror.evenKirbyBracket r)) = 1 := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs0 := sq_sub_inv_sq_ne_zero ha hr
  have hm : bracketEval a (curl.mirror.evenKirbyBracket r) =
      bracketEval a⁻¹ (curl.evenKirbyBracket r) := by
    rw [evenKirbyBracket_mirror]
    generalize curl.evenKirbyBracket r = P
    induction P using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T n c => simp [bracketEval]
  have hp := sq_sub_inv_sq_mul_bracketEval_curl hr hodd ha
  have hn := sq_sub_inv_sq_mul_bracketEval_curl (a := a⁻¹) hr hodd
    (by simpa using ha.inv)
  have hG := gaussPeriodSum_mul_inv ha (by omega)
  rw [show (-a)⁻¹ = -a⁻¹ from inv_neg] at hG
  rw [← hm, Units.val_inv_eq_inv_val] at hn
  have hη : so3Eta r a ^ 2 = ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 / (-(r : ℂ)) := by
    rw [so3Eta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast, neg_one_mul]
  simp only [inv_pow, inv_inv] at hn
  set B := bracketEval a (curl.evenKirbyBracket r)
  set B' := bracketEval a (curl.mirror.evenKirbyBracket r)
  set G := gaussPeriodSum (-a) r
  set G' := gaussPeriodSum (-a⁻¹) r
  set s := (a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ with hs
  have hA3 : (a : ℂ) ^ 3 ≠ 0 := pow_ne_zero _ a.ne_zero
  have hprod : s * B * (-s * B') = (r : ℂ) := by
    rw [hp, show -s = ((a : ℂ) ^ 2)⁻¹ - (a : ℂ) ^ 2 by rw [hs]; ring, hn, ← hG]
    field_simp
  calc so3Eta r a * B * (so3Eta r a * B') = so3Eta r a ^ 2 * (B * B') := by ring
    _ = _ := by
      rw [hη]
      field_simp
      linear_combination hprod

end LinkDiagram

open LinkDiagram in
/-- `η'_r ⟨ω'_r⟩` of the unknot framed `+1` at `a = exp (πi/r)` is
`exp ((-3/r - (r+1)/4) πi)`. -/
theorem so3Eta_mul_curl (hr : 3 ≤ r) (hodd : Odd r) (ha : (a : ℂ) = exp (π * I / r)) :
    so3Eta r a * bracketEval a (curl.evenKirbyBracket r) =
      exp ((-3 / (r : ℂ) - ((r : ℂ) + 1) / 4) * π * I) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * r) := by
    rw [ha]
    convert Complex.isPrimitiveRoot_exp (2 * r) (by omega) using 2
    push_cast
    field_simp
  have key := sq_sub_inv_sq_mul_bracketEval_curl hr hodd hprim
  have hG : gaussPeriodSum (-a) r = (Real.sqrt r : ℂ) * exp (π * I * (1 - r) / 4) := by
    simpa [gaussPeriodSum] using sum_neg_exp_zpow_sq hodd ha
  have hsr : (Real.sqrt r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))).ne'
  have hI : exp (-(π * I / 2)) = I⁻¹ := by
    rw [Complex.exp_neg, show (π : ℂ) * I / 2 = (π : ℂ) / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [so3Eta, div_mul_eq_mul_div, key, hG, ha, ← Complex.exp_nat_mul, ← Complex.exp_neg,
    show (-3 / (r : ℂ) - ((r : ℂ) + 1) / 4) * π * I =
      -((3 : ℕ) * (π * I / r)) + π * I * (1 - r) / 4 + -(π * I / 2) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, hI]
  field_simp

open LinkDiagram in
/-- Every diagram of a framed knot gives the sum over all colours as its value `⟨·⟩'_r`. -/
theorem LinkDiagram.RepresentsFramed.so3RTValue_eq_sum (hr : 3 ≤ r) (hodd : Odd r)
    (ha : (a : ℂ) = exp (π * I / r)) {L : SpatialFramedLink} (hL : L.numComponents = 1)
    (i : Fin L.numComponents) {D E : LinkDiagram} (hD : D.Represents L.toLink)
    (hE : E.RepresentsFramed L) :
    E.so3RTValue r a = (2 / r : ℂ) *
      exp (-((L.framingNumber i).sign : ℂ) * (-3 / r - (r + 1) / 4) * π * I) *
      ∑ n ∈ range (r - 1),
        ((Real.sin (2 * (n + 1) * π / r) ^ 2 : ℝ) : ℂ) *
          (-exp (π * I / r)) ^ (L.framingNumber i * (n ^ 2 + 2 * n : ℕ)) *
          D.reducedColoredJonesValue ((n : ℤ) + 1) (4 * π * I / r) := by
  have hKD : D.IsKnotDiagram := hD.numComponents_eq.trans hL
  have hKE : E.IsKnotDiagram := hE.represents.numComponents_eq.trans hL
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * r) := by
    rw [ha]
    convert Complex.isPrimitiveRoot_exp (2 * r) (by omega) using 2
    push_cast
    field_simp
  obtain ⟨P, hP, hsym⟩ := exists_coloredJones_eq_mul_symmetric hD hKD
  have hPE : ∀ n : ℕ, 1 ≤ n → E.coloredJones n = bracketQInt n * P n := fun n hn =>
    (coloredJones_eq_of_isIsotopic hE.represents hD (Link.isIsotopic_refl _) hKE n).trans (hP n hn)
  set p : ℕ → ℂ := fun n => bracketEval a (P (n + 1)) with hpdef
  have hw : E.writhe = L.framingNumber i := (hE.framingNumber_eq_writhe hL i).symm
  set w := L.framingNumber i
  have h := sq_mul_bracketEval_evenKirbyBracket hKE hPE a r
  rw [hw] at h
  have h2 := two_mul_sum_even hodd (f := surgerySummand a w p) fun n hn =>
    surgerySummand_reflect hr hodd hprim w (fun n hn => by
      simp only [hpdef, show r - 2 - n + 1 = r - (n + 1) by omega]
      exact hsym r a hodd hprim (n + 1) (by omega) (by omega)) hn
  rw [← h] at h2
  -- the value of the reduced polynomial
  have hval : ∀ n : ℕ, D.reducedColoredJonesValue ((n : ℤ) + 1) (4 * π * I / r) = p n := by
    intro n
    have hq : intLaurentToRatFunc (bracketQInt ((n + 1 : ℕ) : ℤ)) ≠ 0 := by
      rw [MelvinMorton.intLaurentToRatFunc_bracketQInt, qInt_natCast]
      intro h0
      have h' := sub_inv_mul_qNat (QHolonomicity.bracketUnit ^ 2) (n + 1)
      rw [h0, mul_zero, eq_comm, sub_eq_zero] at h'
      have h1 : (QHolonomicity.bracketUnit ^ 2) ^ (2 * ((n + 1 : ℕ) : ℤ)) = 1 := by
        rw [two_mul, zpow_add]
        nth_rw 2 [Units.ext h']
        rw [← zpow_add, add_neg_cancel, zpow_zero]
      rw [← zpow_natCast, ← zpow_mul] at h1
      have := QHolonomicity.bracketUnit_zpow_inj _ h1
      omega
    rw [reducedColoredJonesValue, reducedColoredJones, show (D.numComponents : ℤ) - 1 = 0 by
        rw [show D.numComponents = 1 from hKD]; norm_num, mul_zero, Int.negOnePow_zero,
      Units.val_one, Int.cast_one, one_mul,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, hP _ (by omega), map_mul,
      mul_div_cancel_left₀ _ hq,
      show exp (4 * π * I / r / 4) = (a : ℂ) by rw [ha]; congr 1; ring,
      MelvinMorton.eval_intLaurentToRatFunc]
    rfl
  -- the summands
  have hterm : ∀ n : ℕ, ((Real.sin (2 * (n + 1) * π / r) ^ 2 : ℝ) : ℂ) *
      (-exp (π * I / r)) ^ (w * (n ^ 2 + 2 * n : ℕ)) *
      D.reducedColoredJonesValue ((n : ℤ) + 1) (4 * π * I / r) =
        -(surgerySummand a w p n) / 4 := by
    intro n
    have hsin : (a : ℂ) ^ (2 * ((n : ℤ) + 1)) - (a : ℂ) ^ (-(2 * ((n : ℤ) + 1))) =
        2 * I * ((Real.sin (2 * (n + 1) * π / r) : ℝ) : ℂ) := by
      rw [ha, ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.ofReal_sin]
      set x : ℂ := ((2 * ((n : ℝ) + 1) * π / r : ℝ) : ℂ) with hx
      rw [show ((2 * ((n : ℤ) + 1) : ℤ) : ℂ) * (π * I / r) = x * I by
          rw [hx]; push_cast; ring,
        show ((-(2 * ((n : ℤ) + 1)) : ℤ) : ℂ) * (π * I / r) = -x * I by rw [hx]; push_cast; ring,
        Complex.sin]
      linear_combination (exp (x * I) - exp (-x * I)) * Complex.I_mul_I
    rw [hval, surgerySummand, hsin, ← ha]
    push_cast
    linear_combination (Complex.sin (2 * ((n : ℂ) + 1) * π / r) ^ 2 *
      (-(a : ℂ)) ^ (w * ((n : ℤ) ^ 2 + 2 * n)) * p n) * Complex.I_sq
  obtain ⟨hpos, hneg⟩ := IsKnotDiagram.indices hKE
  have hsign : (E.positiveIndex : ℤ) - E.negativeIndex = w.sign := by
    rw [hpos, hneg, hw]
    rcases lt_trichotomy w 0 with hlt | heq | hgt
    · rw [if_neg (by omega), if_pos hlt, Int.sign_eq_neg_one_of_neg hlt]; rfl
    · simp [heq]
    · rw [if_pos hgt, if_neg (by omega), Int.sign_eq_one_of_pos hgt]; rfl
  rw [sum_congr rfl fun n _ => hterm n, so3RTValue, hsign, so3Eta_mul_curl hr hodd ha,
    show E.numComponents = 1 from hKE, ← Complex.exp_int_mul, ← sum_div, sum_neg_distrib, ← h2,
    show -(w.sign : ℂ) * (-3 / r - (r + 1) / 4) * π * I =
      ((-w.sign : ℤ) : ℂ) * ((-3 / (r : ℂ) - ((r : ℂ) + 1) / 4) * π * I) by push_cast; ring]
  have hη : so3Eta r a ^ 2 = ((a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹) ^ 2 / (-(r : ℂ)) := by
    rw [so3Eta, div_pow, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast, neg_one_mul]
  rw [show (1 + 1 : ℕ) = 2 from rfl, hη]
  field_simp
  ring

/-- A framed knot has one value `⟨·⟩'_r` at `a = exp (πi/r)`, the sum over all colours of the
reduced coloured Jones values of any diagram of it. -/
theorem SpatialFramedLink.isSO3RTValue_iff_of_isKnot (hr : 3 ≤ r) (hodd : Odd r)
    (ha : (a : ℂ) = exp (π * I / r)) {L : SpatialFramedLink} (hL : L.numComponents = 1)
    (i : Fin L.numComponents) {D : LinkDiagram} (hD : D.Represents L.toLink) (x : ℂ) :
    L.IsSO3RTValue r a x ↔ x = (2 / r : ℂ) *
      exp (-((L.framingNumber i).sign : ℂ) * (-3 / r - (r + 1) / 4) * π * I) *
      ∑ n ∈ range (r - 1),
        ((Real.sin (2 * (n + 1) * π / r) ^ 2 : ℝ) : ℂ) *
          (-exp (π * I / r)) ^ (L.framingNumber i * (n ^ 2 + 2 * n : ℕ)) *
          D.reducedColoredJonesValue ((n : ℤ) + 1) (4 * π * I / r) := by
  refine ⟨fun ⟨E, hE, h⟩ => h.trans (hE.so3RTValue_eq_sum hr hodd ha hL i hD), fun h => ?_⟩
  obtain ⟨E, hE⟩ := L.exists_representsFramed
  exact ⟨E, hE, h.trans (hE.so3RTValue_eq_sum hr hodd ha hL i hD).symm⟩

end Canon

end
