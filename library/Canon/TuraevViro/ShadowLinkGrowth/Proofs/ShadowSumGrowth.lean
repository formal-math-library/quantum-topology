/-
The growth of the sums of squares of the tetrahedral coefficients over a fundamental shadow link.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.LoopBasic
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Proofs.Growth
import Canon.Lemmas.VolumeConjecture.ShadowLinkGrowth
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity

/-!
# The growth of the shadow sum at `e^{2πi/r}`

At `q = e^{2πi/r}`, `r` odd, the summand of a colouring of the components is nonnegative: the
trihedral coefficients pair up along the edges of the graph, and the tetrahedral coefficients are
real.  At a vertex it is `ζ²` times the square of the symbol in products of sines, so it is at most
the exponential of `(r/π) v₈` up to a power of `r`; at the colours next to `r/2` all summands of
the symbol have one sign, and the one at `7r/8` attains the bound.

## Main results

* `TuraevViro.ShadowLink.shadowSum_eq_sum_norm`: the sum is real and nonnegative.
* `TuraevViro.ShadowLink.tendsto_log_norm_shadowSum`: its growth rate is `2 g v₈`.
-/

noncomputable section

open Finset Filter Topology Real
open QuantumGroup VolumeConjecture
open Canon.RobertsDouble (Colour triangleInv tetrahedronTerm triangleInv_perm)

namespace TuraevViro.ShadowLink

/-- The product `2 sin (2π/r) ⋯ 2 sin (2πn/r)`. -/
def sineFactorial (r n : ℕ) : ℝ :=
  ∏ i ∈ range n, 2 * sin (((i : ℝ) + 1) * (2 * π / r))

/-- Its absolute value is the product of the absolute values. -/
theorem abs_sineFactorial (r n : ℕ) : |sineFactorial r n| = absSineFactorial r n :=
  abs_prod _ _

/-- Below the level the product of sines does not vanish. -/
theorem absSineFactorial_ne_zero {r n : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) (hn : n < r) :
    absSineFactorial r n ≠ 0 := by
  rw [absSineFactorial_eq_exp hr hr3 hn]
  exact (exp_pos _).ne'

/-- The quantum factorial at `e^{2πi/r}` is the product of sines over a power of `ζ`. -/
theorem qFactorial_turaevViroRoot {r : ℕ} (hr3 : 3 ≤ r) (n : ℕ) :
    Canon.qFactorial (turaevViroRoot r) n =
      ((sineFactorial r n / turaevViroZeta r ^ n : ℝ) : ℂ) := by
  have hζ : (turaevViroZeta r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr3).ne'
  push_cast
  rw [eq_div_iff (pow_ne_zero _ hζ), sineFactorial, Complex.ofReal_prod, Canon.qFactorial,
    ← card_range n, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have e : Canon.qInt (turaevViroRoot r) ((i + 1 : ℕ) : ℤ) =
      balancedInt (turaevViroRoot r) ((i + 1 : ℕ) : ℤ) := by
    rw [Canon.qInt, if_pos (Int.natCast_nonneg _), balancedInt,
      Int.sign_natCast_of_ne_zero (Nat.succ_ne_zero i), Int.cast_one, one_mul, Canon.qNat,
      Int.natAbs_natCast]
  rw [e, mul_comm, turaevViroZeta_mul_balancedInt_eq_two_sin]
  push_cast
  ring_nf

/-- The absolute value of the quantum factorial. -/
theorem norm_qFactorial_turaevViroRoot {r : ℕ} (hr3 : 3 ≤ r) (n : ℕ) :
    ‖Canon.qFactorial (turaevViroRoot r) n‖ = absSineFactorial r n / turaevViroZeta r ^ n := by
  rw [qFactorial_turaevViroRoot hr3, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_sineFactorial, abs_of_pos (pow_pos (turaevViroZeta_pos_of_three_le r hr3) n)]

/-- The sum of a symbol in products of sines. -/
def sineRacahSum (r : ℕ) (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) : ℝ :=
  ∑ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
    (-1) ^ z * sineFactorial r (z + 1) /
      ((∏ a, sineFactorial r (z - T a)) * ∏ b, sineFactorial r (Q b - z))

/-- Racah's sum in products of sines is real. -/
theorem racahSum_sineFactorial (r i j k l m n : ℕ) :
    racahSum (fun n => (sineFactorial r n : ℂ)) i j k l m n =
      (sineRacahSum r (racahFaceSum i j k l m n) (racahQuadSum i j k l m n) : ℂ) := by
  simp only [racahSum, sineRacahSum]
  push_cast
  rfl

/-- The quantum `6j`-symbol at `e^{2πi/r}` is the sum in products of sines over `ζ`. -/
theorem quantumSixJ_turaevViroRoot {r : ℕ} (hr3 : 3 ≤ r) (i j k l m n : ℕ)
    (hsum : (i + j + k) / 2 + (i + m + n) / 2 + (j + l + n) / 2 + (k + l + m) / 2 =
      (i + j + l + m) / 2 + (i + k + l + n) / 2 + (j + k + m + n) / 2) :
    Canon.quantumSixJ (turaevViroRoot r) i j k l m n =
      ((sineRacahSum r (racahFaceSum i j k l m n) (racahQuadSum i j k l m n) /
        turaevViroZeta r : ℝ) : ℂ) := by
  have hζ := (turaevViroZeta_pos_of_three_le r hr3).ne'
  rw [Canon.quantumSixJ, sineRacahSum, sum_div, Complex.ofReal_sum,
    show Canon.faceSums i j k l m n = racahFaceSum i j k l m n from rfl,
    show Canon.quadSums i j k l m n = racahQuadSum i j k l m n from rfl]
  have hsum' : ∑ a, racahFaceSum i j k l m n a = ∑ b, racahQuadSum i j k l m n b := by
    simpa [racahFaceSum, racahQuadSum, Fin.sum_univ_four, Fin.sum_univ_three] using hsum
  generalize racahFaceSum i j k l m n = T, racahQuadSum i j k l m n = Q at hsum'
  refine sum_congr (Finset.ext fun z => by
    simp only [mem_Icc, Finset.sup_le_iff, Finset.le_inf'_iff, max_le_iff, le_min_iff, mem_univ,
      forall_const, Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, and_true, Fin.reduceSucc]
    tauto) fun z hz => ?_
  simp only [mem_Icc, max_le_iff, le_min_iff] at hz
  have hTz : ∀ a, T a ≤ z := fun a => by fin_cases a <;> simp <;> tauto
  have hzQ : ∀ b, z ≤ Q b := fun b => by fin_cases b <;> simp <;> tauto
  have hexp : z + 1 = (∑ a, (z - T a)) + (∑ b, (Q b - z)) + 1 := by
    have e₁ : ∑ a, (z - T a) + ∑ a, T a = 4 * z := by
      rw [← sum_add_distrib, sum_congr rfl fun a _ => Nat.sub_add_cancel (hTz a)]
      simp
    have e₂ : ∑ b, (Q b - z) + 3 * z = ∑ b, Q b := by
      rw [← sum_congr rfl fun b _ => Nat.sub_add_cancel (hzQ b), sum_add_distrib]
      simp
    omega
  simp only [qFactorial_turaevViroRoot hr3, prod_div_distrib, ← Complex.ofReal_prod,
    prod_pow_eq_pow_sum]
  norm_cast
  rw [hexp]
  generalize (∑ a, (z - T a)) = u, (∑ b, (Q b - z)) = v
  rw [pow_add, pow_add, pow_one]
  field_simp

/-- The reciprocal trihedral coefficient at a corner of a block. -/
def cornerInv (r : ℕ) (q : ℂˣ) (z : Fin 6 → ℕ) (i : Fin 4) : ℂ :=
  triangleInv r q (z (FundamentalShadowLink.cornerStrands i).1)
    (z (FundamentalShadowLink.cornerStrands i).2.1)
    (z (FundamentalShadowLink.cornerStrands i).2.2)

variable {r : ℕ}

/-- The square at a vertex in the order of the corners. -/
theorem tetraSquare_eq (q : ℂˣ) (z : Fin 6 → Colour r) :
    tetraSquare q z = (∏ i, cornerInv r q (fun j => (z j).1) i) *
      tetrahedronTerm r q (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 ^ 2 := by
  have p1 := triangleInv_perm (r := r) q ![(z 0).1, (z 4).1, (z 5).1] (Equiv.swap 1 2)
  have p2 := triangleInv_perm (r := r) q ![(z 1).1, (z 3).1, (z 5).1] (finRotate 3).symm
  have p3 := triangleInv_perm (r := r) q ![(z 2).1, (z 3).1, (z 4).1] (finRotate 3).symm
  simp [Equiv.swap_apply_def, Fin.ext_iff, -Equiv.Perm.coe_one] at p1 p2 p3
  simp only [tetraSquare, cornerInv, FundamentalShadowLink.cornerStrands, Fin.prod_univ_four,
    Matrix.cons_val]
  rw [p1, p2, p3]
  ring

/-- A sextuple admissible in the integers is admissible in the halved colours. -/
theorem isAdmissibleSixTuple_half (hr3 : 3 ≤ r) {a : Fin 6 → ℕ}
    (h : Canon.IsAdmissibleSextuple r (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)) :
    TuraevViro.HalfInteger.IsAdmissibleSixTuple r
      (a 0 / 2) (a 1 / 2) (a 2 / 2) (a 3 / 2) (a 4 / 2) (a 5 / 2) := by
  have key : ∀ x y w : ℕ, Canon.IsAdmissibleTriple r x y w →
      TuraevViro.HalfInteger.IsAdmissibleTriple r ((x : ℚ) / 2) ((y : ℚ) / 2) ((w : ℚ) / 2) := by
    rintro x y w ⟨⟨hx, hy, hw⟩, ⟨t1, t2, t3⟩, ⟨s, hs⟩, hle⟩
    refine ⟨⟨x, y, w, ⟨by omega, by omega, by omega⟩, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ⟨s, ?_⟩, ?_⟩
    · have : (w : ℚ) ≤ x + y := mod_cast t1
      linarith
    · have : (x : ℚ) ≤ y + w := mod_cast t2
      linarith
    · have : (y : ℚ) ≤ w + x := mod_cast t3
      linarith
    · have : ((x + y + w : ℕ) : ℚ) = ((s + s : ℕ) : ℚ) := by rw [hs]
      push_cast at this ⊢
      linarith
    · have : ((x + y + w + 4 : ℕ) : ℚ) ≤ ((2 * r : ℕ) : ℚ) := mod_cast (by omega)
      push_cast at this
      linarith
  exact ⟨key _ _ _ h.1, key _ _ _ h.2.1, key _ _ _ h.2.2.1, key _ _ _ h.2.2.2⟩

/-- The absolute value of a reciprocal trihedral coefficient. -/
theorem norm_inv_thetaCoefficient (hr3 : 3 ≤ r) (x y w : ℕ) :
    ‖(Canon.thetaCoefficient (turaevViroRoot r) x y w)⁻¹‖ =
      ‖Canon.qFactorial (turaevViroRoot r) x‖ * ‖Canon.qFactorial (turaevViroRoot r) y‖ *
          ‖Canon.qFactorial (turaevViroRoot r) w‖ /
        (absSineFactorial r ((x + y - w) / 2) / turaevViroZeta r ^ ((x + y - w) / 2) *
          (absSineFactorial r ((y + w - x) / 2) / turaevViroZeta r ^ ((y + w - x) / 2)) *
          (absSineFactorial r ((x + w - y) / 2) / turaevViroZeta r ^ ((x + w - y) / 2)) *
          (absSineFactorial r ((x + y + w) / 2 + 1) /
            turaevViroZeta r ^ ((x + y + w) / 2 + 1))) := by
  simp only [Canon.thetaCoefficient, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, inv_div, norm_qFactorial_turaevViroRoot hr3, Nat.add_comm w x]

/-- The square of the factor of a face. -/
theorem sineTriangle_sq (r a b c : ℕ) :
    sineTriangle r a b c ^ 2 = absSineFactorial r ((a + b - c) / 2) *
      absSineFactorial r ((b + c - a) / 2) * absSineFactorial r ((a + c - b) / 2) /
        absSineFactorial r ((a + b + c) / 2 + 1) := by
  refine sq_sqrt (div_nonneg ?_ ?_) <;>
  · simp only [absSineFactorial]
    positivity

/-- The excesses of a face over its sum are `ζ` times the square of its factor. -/
theorem faceTerm_eq (hr3 : 3 ≤ r) {x y w : ℕ}
    (h : (w ≤ x + y ∧ x ≤ y + w ∧ y ≤ x + w) ∧ (x + y + w) % 2 = 0) :
    absSineFactorial r ((x + y - w) / 2) / turaevViroZeta r ^ ((x + y - w) / 2) *
          (absSineFactorial r ((y + w - x) / 2) / turaevViroZeta r ^ ((y + w - x) / 2)) *
          (absSineFactorial r ((x + w - y) / 2) / turaevViroZeta r ^ ((x + w - y) / 2)) /
        (absSineFactorial r ((x + y + w) / 2 + 1) / turaevViroZeta r ^ ((x + y + w) / 2 + 1)) =
      turaevViroZeta r * sineTriangle r x y w ^ 2 := by
  have hζ := (turaevViroZeta_pos_of_three_le r hr3).ne'
  rw [sineTriangle_sq, show (x + y + w) / 2 + 1 =
    (x + y - w) / 2 + (y + w - x) / 2 + (x + w - y) / 2 + 1 by omega, pow_succ, pow_add, pow_add]
  field_simp

/-- The absolute value of the square at a vertex, in products of sines. -/
theorem norm_tetraSquare_eq (hr : Odd r) (hr3 : 3 ≤ r) (z : Fin 6 → Colour r)
    (h : Canon.IsAdmissibleSextuple r (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1) :
    ‖tetraSquare (turaevViroRoot r) z‖ = turaevViroZeta r ^ 2 *
      (sineTriangle r (z 0).1 (z 1).1 (z 2).1 * sineTriangle r (z 0).1 (z 4).1 (z 5).1 *
        sineTriangle r (z 1).1 (z 3).1 (z 5).1 * sineTriangle r (z 2).1 (z 3).1 (z 4).1 *
        ‖racahSum (fun n => (sineFactorial r n : ℂ))
          (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1‖) ^ 2 := by
  have hζ := turaevViroZeta_pos_of_three_le r hr3
  obtain ⟨hijk, hjln, himn, hklm⟩ := id h
  have face : ∀ {x y w : ℕ}, Canon.IsAdmissibleTriple r x y w →
      (w ≤ x + y ∧ x ≤ y + w ∧ y ≤ x + w) ∧ (x + y + w) % 2 = 0 := by
    rintro x y w ⟨-, ⟨t1, t2, t3⟩, he, -⟩
    exact ⟨⟨t1, t2, by omega⟩, Nat.even_iff.1 he⟩
  obtain ⟨g0, e0⟩ := face hijk
  obtain ⟨g1, e1⟩ := face hjln
  obtain ⟨g2, e2⟩ := face himn
  obtain ⟨g3, e3⟩ := face hklm
  have hn : ∀ n, n ≤ r - 2 → ‖Canon.qFactorial (turaevViroRoot r) n‖ ≠ 0 := fun n hn => by
    rw [norm_qFactorial_turaevViroRoot hr3]
    exact div_ne_zero (absSineFactorial_ne_zero hr hr3 (by omega)) (by positivity)
  have hcol : ∀ j, (z j).1 ≤ r - 2 := fun j => Finset.mem_Iic.1 (Finset.mem_filter.1 (z j).2).1
  have hsum : ((z 0).1 + (z 1).1 + (z 2).1) / 2 + ((z 0).1 + (z 4).1 + (z 5).1) / 2 +
      ((z 1).1 + (z 3).1 + (z 5).1) / 2 + ((z 2).1 + (z 3).1 + (z 4).1) / 2 =
      ((z 0).1 + (z 1).1 + (z 3).1 + (z 4).1) / 2 + ((z 0).1 + (z 2).1 + (z 3).1 + (z 5).1) / 2 +
        ((z 1).1 + (z 2).1 + (z 4).1 + (z 5).1) / 2 := by omega
  obtain ⟨⟨A1, A2, A3⟩, ⟨B1, B2, B3⟩, ⟨C1, C2, C3⟩, D1, D2, D3⟩ :=
    racahQuadSum_sub_racahFaceSum g0 e0 g2 e2 g1 e1 g3 e3
  rw [tetraSquare_eq]
  simp only [cornerInv, FundamentalShadowLink.cornerStrands, Fin.prod_univ_four, Matrix.cons_val,
    triangleInv,
    show tetrahedronTerm r (turaevViroRoot r) (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 =
      Canon.tetrahedralCoefficient (turaevViroRoot r) (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1
        (z 5).1 from if_pos h]
  simp only [hijk, himn, hjln, hklm, if_true]
  simp only [norm_mul, norm_pow, norm_inv_thetaCoefficient hr3, Canon.tetrahedralCoefficient,
    norm_div, norm_prod, quantumSixJ_turaevViroRoot hr3 _ _ _ _ _ _ hsum, racahSum_sineFactorial,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hζ]
  generalize |sineRacahSum r _ _| = R
  simp only [Canon.quadSums, Canon.faceSums, Fin.prod_univ_four, Fin.prod_univ_three,
    Matrix.cons_val]
  rw [← A1, ← A2, ← A3, ← B1, ← B2, ← B3, ← C1, ← C2, ← C3, ← D1, ← D2, ← D3]
  simp only [norm_qFactorial_turaevViroRoot hr3 (_ / 2)]
  have E0 := faceTerm_eq (r := r) hr3 ⟨g0, e0⟩
  have E1 := faceTerm_eq (r := r) hr3 ⟨g1, e1⟩
  have E2 := faceTerm_eq (r := r) hr3 ⟨g2, e2⟩
  have E3 := faceTerm_eq (r := r) hr3 ⟨g3, e3⟩
  have key : ∀ p₀ p₁ p₂ p₃ p₄ p₅ e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃ : ℝ, p₀ * p₁ * p₂ * p₃ * p₄ * p₅ ≠ 0 →
      p₀ * p₁ * p₂ / (e₀ * t₀) * (p₀ * p₄ * p₅ / (e₁ * t₁)) * (p₁ * p₃ * p₅ / (e₂ * t₂)) *
          (p₂ * p₃ * p₄ / (e₃ * t₃)) *
          (e₀ * e₁ * e₂ * e₃ / (p₀ * p₁ * p₂ * p₃ * p₄ * p₅) * (R / turaevViroZeta r)) ^ 2 =
        e₀ / t₀ * (e₁ / t₁) * (e₂ / t₂) * (e₃ / t₃) * (R / turaevViroZeta r) ^ 2 := by
    intro p₀ p₁ p₂ p₃ p₄ p₅ e₀ e₁ e₂ e₃ t₀ t₁ t₂ t₃ hp
    calc _ = ((p₀ * p₁ * p₂ * p₃ * p₄ * p₅) * (p₀ * p₁ * p₂ * p₃ * p₄ * p₅)) /
          ((p₀ * p₁ * p₂ * p₃ * p₄ * p₅) * (p₀ * p₁ * p₂ * p₃ * p₄ * p₅)) *
          (e₀ * e₀ * e₀⁻¹ / t₀ * (e₁ * e₁ * e₁⁻¹ / t₁) * (e₂ * e₂ * e₂⁻¹ / t₂) *
            (e₃ * e₃ * e₃⁻¹ / t₃)) * (R / turaevViroZeta r) ^ 2 := by ring
      _ = _ := by simp only [mul_self_mul_inv, div_self (mul_ne_zero hp hp), one_mul]
  have hp : ‖Canon.qFactorial (turaevViroRoot r) (z 0).1‖ *
      ‖Canon.qFactorial (turaevViroRoot r) (z 1).1‖ *
      ‖Canon.qFactorial (turaevViroRoot r) (z 2).1‖ *
      ‖Canon.qFactorial (turaevViroRoot r) (z 3).1‖ *
      ‖Canon.qFactorial (turaevViroRoot r) (z 4).1‖ *
      ‖Canon.qFactorial (turaevViroRoot r) (z 5).1‖ ≠ 0 := by
    simp [hn _ (hcol _)]
  have := (key _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp).trans
    (congrArg (· * (R / turaevViroZeta r) ^ 2)
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) E0 E2) E1) E3))
  refine Eq.trans ?_ (this.trans ?_)
  · ring
  · field_simp

/-- Off the admissible sextuples the square vanishes. -/
theorem tetraSquare_eq_zero_of_not_sextuple (q : ℂˣ) {z : Fin 6 → Colour r}
    (h : ¬Canon.IsAdmissibleSextuple r (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1) :
    tetraSquare q z = 0 := by
  rw [tetraSquare_eq, show tetrahedronTerm r q _ _ _ _ _ _ = 0 from if_neg h]
  ring

/-- At every colouring of a vertex the square is at most `(2 r exp E)²`. -/
theorem norm_tetraSquare_le (hr : Odd r) (hr3 : 3 ≤ r) (z : Fin 6 → Colour r) :
    ‖tetraSquare (turaevViroRoot r) z‖ ≤
      (2 * r * exp (r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 515 * log r)) ^ 2 := by
  by_cases h : Canon.IsAdmissibleSextuple r (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1
  · rw [norm_tetraSquare_eq hr hr3 z h, mul_assoc 2, mul_pow 2]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by unfold sineTriangle; positivity) ?_ 2) (sq_nonneg _)
      (sq_nonneg _)
    · refine pow_le_pow_left₀ (turaevViroZeta_pos_of_three_le r hr3).le ?_ 2
      unfold turaevViroZeta
      linarith [sin_le_one (2 * π / r)]
    · refine faces_mul_norm_racahSum_le hr hr3 (a := fun j => (z j).1)
        (isAdmissibleSixTuple_half (a := fun j => (z j).1) hr3 h) _ fun n => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_sineFactorial]
  · rw [tetraSquare_eq_zero_of_not_sextuple _ h, norm_zero]
    exact sq_nonneg _

/-- The sign of the product of sines up to `r - 1`. -/
theorem neg_one_pow_mul_sineFactorial_pos (m : ℕ) : ∀ n, n ≤ 2 * m →
    0 < (-1 : ℝ) ^ (n - m) * sineFactorial (2 * m + 1) n
  | 0, _ => by simp [sineFactorial]
  | n + 1, h => by
    have ih := neg_one_pow_mul_sineFactorial_pos m n (by omega)
    rw [sineFactorial, prod_range_succ, ← sineFactorial]
    set θ : ℝ := 2 * π / ((2 * m + 1 : ℕ) : ℝ) with hθ
    have hθ0 : 0 < θ := by positivity
    have hmθ : (2 * (m : ℝ) + 1) * θ = 2 * π := by rw [hθ]; push_cast; field_simp
    have hn : ((n + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast h
    push_cast at hn
    rcases le_or_gt (n + 1) m with hm | hm
    · rw [show n + 1 - m = n - m by omega, ← mul_assoc]
      have hm' : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at hm'
      refine mul_pos ih (mul_pos two_pos (sin_pos_of_pos_of_lt_pi (by positivity) ?_))
      nlinarith
    · rw [show n + 1 - m = n - m + 1 by omega, pow_succ]
      have hm' : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm
      push_cast at hm'
      have hs := sin_pos_of_pos_of_lt_pi (x := ((n : ℝ) + 1) * θ - π) (by nlinarith) (by nlinarith)
      rw [sin_sub_pi] at hs
      nlinarith [mul_pos ih hs]

/-- From the level on the product of sines vanishes. -/
theorem sineFactorial_eq_zero {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) : sineFactorial r n = 0 := by
  rw [← abs_eq_zero, abs_sineFactorial, absSineFactorial_eq_zero hr hn]

/-- **The sign of the summands at equal colours `2k`**: `(-1)^(m+1)`. -/
theorem neg_one_pow_mul_summand_nonneg {m k z : ℕ} (hk : k ≤ m) (hm : m ≤ 3 * k + 1)
    (hz : 3 * k ≤ z) (hz' : z ≤ 4 * k) :
    0 ≤ (-1 : ℝ) ^ (m + 1) * ((-1) ^ z * sineFactorial (2 * m + 1) (z + 1) /
      ((∏ _a : Fin 4, sineFactorial (2 * m + 1) (z - 3 * k)) *
        ∏ _b : Fin 3, sineFactorial (2 * m + 1) (4 * k - z))) := by
  rcases le_or_gt (2 * m + 1) (z + 1) with h | h
  · simp [sineFactorial_eq_zero (show 0 < 2 * m + 1 by omega) h]
  have h1 := neg_one_pow_mul_sineFactorial_pos m (z + 1) (by omega)
  have h2 := neg_one_pow_mul_sineFactorial_pos m (4 * k - z) (by omega)
  rw [show 4 * k - z - m = 0 by omega, pow_zero, one_mul] at h2
  have e : (-1 : ℝ) ^ (m + 1) * (-1) ^ z = (-1) ^ (z + 1 - m) := by
    rw [← pow_add, show m + 1 + z = z + 1 - m + 2 * m by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [← mul_div_assoc, ← mul_assoc, e]
  refine div_nonneg h1.le ?_
  simp only [prod_const, card_univ, Fintype.card_fin]
  exact mul_nonneg (Even.pow_nonneg (by decide) _) (pow_nonneg h2.le 3)

/-- The combination of values of `Λ` that the summand at `7r/8` of the colours next to `r/2`
follows. -/
def middlePhase (r : ℕ) : ℝ :=
  -Hyperbolic.lobachevsky (((3 * (r / 4) + r / 8 + 1 : ℕ) : ℝ) * (2 * π / r)) +
    4 * Hyperbolic.lobachevsky (((r / 8 : ℕ) : ℝ) * (2 * π / r)) +
    3 * Hyperbolic.lobachevsky (((r / 4 - r / 8 : ℕ) : ℝ) * (2 * π / r)) -
    6 * Hyperbolic.lobachevsky (((r / 4 : ℕ) : ℝ) * (2 * π / r)) +
    2 * Hyperbolic.lobachevsky (((3 * (r / 4) + 1 : ℕ) : ℝ) * (2 * π / r))

/-- At the colours next to `r/2` a vertex has at least `exp ((r/π) middlePhase - 1026 log r)`. -/
theorem le_norm_tetraSquare_middle (hr : Odd r) (hr9 : 9 ≤ r) (z : Fin 6 → Colour r)
    (hzc : ∀ j, (z j).1 = 2 * (r / 4)) :
    exp (r / π * middlePhase r - 1026 * log r) ≤ ‖tetraSquare (turaevViroRoot r) z‖ := by
  obtain ⟨m, hm⟩ := id hr
  set k := r / 4 with hk
  have hr3 : 3 ≤ r := by omega
  have hadm : Canon.IsAdmissibleSextuple r (z 0).1 (z 1).1 (z 2).1 (z 3).1 (z 4).1 (z 5).1 := by
    simp only [hzc, Canon.IsAdmissibleSextuple, Canon.IsAdmissibleTriple, Nat.even_iff]
    omega
  rw [norm_tetraSquare_eq hr hr3 z hadm]
  simp only [hzc, racahSum_sineFactorial, Complex.norm_real, Real.norm_eq_abs]
  set L := oddRootLogFactorial r with hL
  have hP : ∀ {n}, n < r → absSineFactorial r n = exp (L n) := fun {n} hn =>
    absSineFactorial_eq_exp hr hr3 hn
  have htri : sineTriangle r (2 * k) (2 * k) (2 * k) = exp ((3 * L k - L (3 * k + 1)) / 2) := by
    rw [sineTriangle, show (2 * k + 2 * k - 2 * k) / 2 = k by omega,
      show (2 * k + 2 * k + 2 * k) / 2 + 1 = 3 * k + 1 by omega, hP (show k < r by omega),
      hP (show 3 * k + 1 < r by omega), ← exp_add, ← exp_add, ← exp_sub, ← exp_half]
    ring_nf
  set s := 3 * k + r / 8 with hs
  have hterm : |sineFactorial r (s + 1)| /
      (|sineFactorial r (s - 3 * k)| ^ 4 * |sineFactorial r (4 * k - s)| ^ 3) =
      exp (L (s + 1) - (4 * L (r / 8) + 3 * L (k - r / 8))) := by
    simp only [abs_sineFactorial]
    rw [show s - 3 * k = r / 8 by omega, show 4 * k - s = k - r / 8 by omega,
      hP (show s + 1 < r by omega), hP (show r / 8 < r by omega),
      hP (show k - r / 8 < r by omega), ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_sub]
    norm_num
  have hR : exp (L (s + 1) - (4 * L (r / 8) + 3 * L (k - r / 8))) ≤
      |sineRacahSum r (racahFaceSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k))
        (racahQuadSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k))| := by
    rw [← hterm]
    have hT : racahFaceSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) = fun _ => 3 * k :=
      funext fun a => by fin_cases a <;> simp [racahFaceSum] <;> omega
    have hQ : racahQuadSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) = fun _ => 4 * k :=
      funext fun a => by fin_cases a <;> simp [racahQuadSum] <;> omega
    simp only [sineRacahSum, hT, hQ, max_self, min_self]
    refine le_trans ?_ (le_of_eq_of_le (mul_sum _ _ ((-1 : ℝ) ^ (m + 1))).symm
      ((le_abs_self _).trans (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])))
    have hnn : ∀ y ∈ Icc (3 * k) (4 * k), 0 ≤ (-1 : ℝ) ^ (m + 1) *
        ((-1) ^ y * sineFactorial r (y + 1) / ((∏ _a : Fin 4, sineFactorial r (y - 3 * k)) *
          ∏ _b : Fin 3, sineFactorial r (4 * k - y))) := fun y hy => by
      rw [mem_Icc] at hy
      rw [hm]
      exact neg_one_pow_mul_summand_nonneg (by omega) (by omega) hy.1 hy.2
    refine le_trans ?_ (single_le_sum hnn (mem_Icc.2 ⟨by omega, by omega⟩ : s ∈ _))
    rw [← abs_of_nonneg (hnn s (mem_Icc.2 ⟨by omega, by omega⟩))]
    simp [abs_mul, abs_div]
  set X := L (s + 1) - 4 * L (r / 8) - 3 * L (k - r / 8) + 6 * L k - 2 * L (3 * k + 1) with hX
  have hX' : exp X ≤ sineTriangle r (2 * k) (2 * k) (2 * k) *
      sineTriangle r (2 * k) (2 * k) (2 * k) * sineTriangle r (2 * k) (2 * k) (2 * k) *
      sineTriangle r (2 * k) (2 * k) (2 * k) *
      |sineRacahSum r (racahFaceSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k))
        (racahQuadSum (2 * k) (2 * k) (2 * k) (2 * k) (2 * k) (2 * k))| := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hR (by rw [htri]; positivity))
    rw [htri, ← exp_add, ← exp_add, ← exp_add, ← exp_add, hX]
    ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hX' 2)
    (sq_nonneg _))
  have hζ := turaevViroZeta_pos_of_three_le r hr3
  rw [← exp_log (pow_pos hζ 2), ← exp_nat_mul, ← exp_add, exp_le_exp, log_pow, hX]
  have hz1 := abs_log_abs_two_mul_sin_odd_le hr (k := 1) one_pos (by omega)
  rw [Nat.cast_one, one_mul] at hz1
  replace hz1 := (abs_le.1 hz1).1
  rw [show 2 * sin (2 * π / r) = turaevViroZeta r from rfl, abs_of_pos hζ] at hz1
  have est : ∀ n, n < r → _ := fun n hn => abs_le.1 (abs_oddRootLogFactorial_add_le hr hr3 hn)
  have b1 := est (s + 1) (by omega)
  have b2 := est (r / 8) (by omega)
  have b3 := est (k - r / 8) (by omega)
  have b4 := est k (by omega)
  have b5 := est (3 * k + 1) (by omega)
  rw [show r / π = 2 * (r / (2 * π)) by ring]
  simp only [middlePhase, ← hk, ← hs, ← hL] at b1 b2 b3 b4 b5 ⊢
  push_cast at b1 b2 b3 b4 b5 ⊢
  linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2]

/-- The phase tends to `8 Λ(π/4)`. -/
theorem tendsto_middlePhase :
    Tendsto middlePhase atTop (𝓝 (8 * Hyperbolic.lobachevsky (π / 4))) := by
  set h : ℕ → ℝ := fun r => 2 * π / r with hh
  have hh0 : Tendsto h atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hdiv : ∀ c : ℕ, 0 < c →
      Tendsto (fun r : ℕ => ((r / c : ℕ) : ℝ) * h r) atTop (𝓝 (2 * π / c)) := fun c hc => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun r => 2 * π / c - h r) atTop _ by simpa using hh0.const_sub (2 * π / c))
      tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_ge_atTop 1] with r hr
    all_goals
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hrc : (c : ℝ)⁻¹ * ((r : ℝ) * h r) = 2 * π / c := by simp only [hh]; field_simp
      have hpos : 0 ≤ h r := by positivity
    · have : ((r : ℕ) : ℝ) ≤ ((c * (r / c) + c : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ r hc).le.trans (by rw [mul_add, mul_one])
      push_cast at this
      rw [← hrc, ← mul_le_mul_iff_of_pos_left hc']
      field_simp
      nlinarith
    · have : (((r / c) * c : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.div_mul_le_self r c
      push_cast at this
      rw [← hrc, ← mul_le_mul_iff_of_pos_left hc']
      field_simp
      nlinarith
  have h4 := hdiv 4 (by norm_num)
  have h8 := hdiv 8 (by norm_num)
  have hΛ := Hyperbolic.lobachevsky_continuous
  have t1 := (hΛ.tendsto _).comp (((h4.const_mul 3).add h8).add hh0)
  have t2 := (hΛ.tendsto _).comp h8
  have t3 := (hΛ.tendsto _).comp (h4.sub h8)
  have t4 := (hΛ.tendsto _).comp h4
  have t5 := (hΛ.tendsto _).comp ((h4.const_mul 3).add hh0)
  have := ((((t1.neg).add (t2.const_mul 4)).add (t3.const_mul 3)).sub (t4.const_mul 6)).add
    (t5.const_mul 2)
  simp only [Nat.cast_ofNat, add_zero] at this
  rw [show 3 * (2 * π / 4) + 2 * π / 8 = π - π / 4 + π by ring,
    show 2 * π / 4 - 2 * π / 8 = π / 4 by ring, show 3 * (2 * π / 4) = π / 2 + π by ring,
    show 2 * π / 8 = π / 4 by ring, show 2 * π / 4 = π / 2 by ring,
    Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_pi_sub, Hyperbolic.lobachevsky_add_pi,
    Hyperbolic.lobachevsky_pi_div_two] at this
  refine (this.congr fun r => ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
  simp only [middlePhase, Function.comp_apply, hh]
  rw [Nat.cast_sub (show r / 8 ≤ r / 4 by omega)]
  push_cast
  ring_nf

/-- A triangle's coefficient depends only on the multiset of its colours. -/
theorem triangleInv_congr_multiset (q : ℂˣ) {x y w x' y' w' : ℕ}
    (h : ({x, y, w} : Multiset ℕ) = {x', y', w'}) :
    triangleInv r q x y w = triangleInv r q x' y' w' := by
  have hp : [x', y', w'] ∈ [x, y, w].permutations' :=
    List.mem_permutations'.2 (Multiset.coe_eq_coe.1 (show ((↑[x', y', w'] : Multiset ℕ)) =
      ↑[x, y, w] from h.symm))
  have s01 := triangleInv_perm (r := r) q ![x', y', w'] (Equiv.swap 0 1)
  have s12 := triangleInv_perm (r := r) q ![x', y', w'] (Equiv.swap 1 2)
  have s02 := triangleInv_perm (r := r) q ![x', y', w'] (Equiv.swap 0 2)
  have c := triangleInv_perm (r := r) q ![x', y', w'] (finRotate 3)
  have c' := triangleInv_perm (r := r) q ![x', y', w'] (finRotate 3).symm
  simp [Equiv.swap_apply_def, Fin.ext_iff] at s01 s12 s02 c c'
  simp only [List.permutations', List.permutations'Aux, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [*]

/-- The reciprocal trihedral coefficient is real. -/
theorem triangleInv_mem_fieldRange (hr3 : 3 ≤ r) (x y w : ℕ) :
    triangleInv r (turaevViroRoot r) x y w ∈ Complex.ofRealHom.fieldRange := by
  have hF : ∀ n, Canon.qFactorial (turaevViroRoot r) n ∈ Complex.ofRealHom.fieldRange :=
    fun n => ⟨_, (qFactorial_turaevViroRoot hr3 n).symm⟩
  rw [triangleInv]
  split_ifs
  · simp only [Canon.thetaCoefficient]
    apply_rules [inv_mem, div_mem, mul_mem, pow_mem, neg_mem, one_mem]
  · exact zero_mem _

/-- The tetrahedral coefficient is real. -/
theorem tetrahedronTerm_mem_fieldRange (hr3 : 3 ≤ r) (a b c d e f : ℕ) :
    tetrahedronTerm r (turaevViroRoot r) a b c d e f ∈ Complex.ofRealHom.fieldRange := by
  have hF : ∀ n, Canon.qFactorial (turaevViroRoot r) n ∈ Complex.ofRealHom.fieldRange :=
    fun n => ⟨_, (qFactorial_turaevViroRoot hr3 n).symm⟩
  rw [tetrahedronTerm]
  split_ifs
  · refine mul_mem (div_mem (prod_mem fun _ _ => prod_mem fun _ _ => hF _) ?_)
      (sum_mem fun z _ => div_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (hF _))
        (mul_mem (prod_mem fun _ _ => hF _) (prod_mem fun _ _ => hF _)))
    apply_rules [mul_mem]
  · exact zero_mem _

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The summand of a colouring of the components is real and nonnegative. -/
theorem prod_tetraSquare_eq_norm (hr3 : 3 ≤ r) (z : ConnectedComponents D.link → Colour r) :
    ∏ v, tetraSquare (turaevViroRoot r) (fun j => z (D.strand v j)) =
      ((∏ v, ‖tetraSquare (turaevViroRoot r) fun j => z (D.strand v j)‖ : ℝ) : ℂ) := by
  set a : Fin g × Fin 4 → ℂ := fun e =>
    cornerInv r (turaevViroRoot r) (fun j => (z (D.strand e.1 j)).1) e.2 with ha
  have hsym : ∀ e, a (D.partner e) = a e := fun e => by
    refine triangleInv_congr_multiset _ ?_
    have h := congrArg (Multiset.map fun c => (z c).1) (D.endComponents_partner e)
    simpa only [D.endComponents_eq, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton] using h
  have hreal : ∏ v, tetraSquare (turaevViroRoot r) (fun j => z (D.strand v j)) =
      (∏ e ∈ univ.filter fun e => toLex e < toLex (D.partner e), a e) ^ 2 *
        (∏ v, tetrahedronTerm r (turaevViroRoot r) (z (D.strand v 0)).1 (z (D.strand v 1)).1
          (z (D.strand v 2)).1 (z (D.strand v 3)).1 (z (D.strand v 4)).1
          (z (D.strand v 5)).1) ^ 2 := by
    rw [← prod_pow, ← prod_pow, ← D.prod_ends_eq_prod_edges_sq hsym, Fintype.prod_prod_type,
      ← prod_mul_distrib]
    exact prod_congr rfl fun v _ => tetraSquare_eq _ _
  rw [← norm_prod, hreal]
  obtain ⟨x, hx⟩ : _ ∈ Complex.ofRealHom.fieldRange := mul_mem
    (prod_mem fun e (_ : e ∈ univ.filter fun e => toLex e < toLex (D.partner e)) =>
      show a e ∈ _ from triangleInv_mem_fieldRange hr3 _ _ _)
    (prod_mem fun v (_ : v ∈ (univ : Finset (Fin g))) =>
      tetrahedronTerm_mem_fieldRange hr3 (z (D.strand v 0)).1 (z (D.strand v 1)).1
        (z (D.strand v 2)).1 (z (D.strand v 3)).1 (z (D.strand v 4)).1 (z (D.strand v 5)).1)
  rw [← mul_pow, ← hx, Complex.ofRealHom_eq_coe, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]

variable [Fintype (ConnectedComponents D.link)] [DecidableEq (ConnectedComponents D.link)]

/-- The shadow sum is the sum of the absolute values of its summands. -/
theorem shadowSum_eq_sum_norm (hr3 : 3 ≤ r) :
    shadowSum r (turaevViroRoot r) D =
      ((∑ z : ConnectedComponents D.link → Colour r,
        ∏ v, ‖tetraSquare (turaevViroRoot r) fun j => z (D.strand v j)‖ : ℝ) : ℂ) := by
  rw [shadowSum, Complex.ofReal_sum]
  exact sum_congr rfl fun z _ => prod_tetraSquare_eq_norm D hr3 z

/-- **The growth of the shadow sum**: at `q = e^{2πi/r}`, `r` odd, `(2π/r) log ‖shadowSum‖` tends
to `2 g v₈`, the volume of the `2 g` regular ideal octahedra of the complement. -/
theorem tendsto_log_norm_shadowSum :
    (∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, shadowSum r (turaevViroRoot r) D ≠ 0) ∧
      Tendsto (fun r : ℕ => 2 * π / r * log ‖shadowSum r (turaevViroRoot r) D‖)
        (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 (2 * g * UpperHalfSpace.volRegularIdealOctahedron)) := by
  set c := Fintype.card (ConnectedComponents D.link)
  have key : ∀ᶠ r : ℕ in atTop ⊓ 𝓟 {r : ℕ | Odd r}, shadowSum r (turaevViroRoot r) D ≠ 0 ∧
      2 * g * middlePhase r - 2 * π * (1026 * g) * (log r / r) ≤
          2 * π / r * log ‖shadowSum r (turaevViroRoot r) D‖ ∧
        2 * π / r * log ‖shadowSum r (turaevViroRoot r) D‖ ≤
          2 * g * (8 * Hyperbolic.lobachevsky (π / 4)) +
            2 * π * (c + 1034 * g) * (log r / r) := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop 9] with r hr9 hr
    have hr3 : 3 ≤ r := by omega
    have hr' : (9 : ℝ) ≤ r := by exact_mod_cast hr9
    have hlog : 0 ≤ log (r : ℝ) := log_natCast_nonneg r
    set E := r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 515 * log r with hE
    set N : (ConnectedComponents D.link → Colour r) → ℝ := fun z =>
      ∏ v, ‖tetraSquare (turaevViroRoot r) fun j => z (D.strand v j)‖
    have hnorm : ‖shadowSum r (turaevViroRoot r) D‖ = ∑ z, N z := by
      rw [shadowSum_eq_sum_norm D hr3, Complex.norm_real,
        Real.norm_of_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)]
    set mid : ConnectedComponents D.link → Colour r := fun _ => ⟨2 * (r / 4),
      Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (by omega), even_two_mul _⟩⟩
    have hlow : exp ((g : ℝ) * (r / π * middlePhase r - 1026 * log r)) ≤ ∑ z, N z := by
      refine le_trans ?_ (single_le_sum (fun z _ => prod_nonneg fun _ _ => norm_nonneg _)
        (mem_univ mid))
      rw [exp_nat_mul, show exp (r / π * middlePhase r - 1026 * log r) ^ g =
        ∏ _v : Fin g, exp (r / π * middlePhase r - 1026 * log r) by simp]
      exact prod_le_prod (fun _ _ => (exp_pos _).le) fun v _ =>
        le_norm_tetraSquare_middle hr hr9 _ fun _ => rfl
    have hup : ∑ z, N z ≤ (r : ℝ) ^ c * ((2 * r * exp E) ^ 2) ^ g := by
      refine (sum_le_card_nsmul _ _ (((2 * r * exp E) ^ 2) ^ g) fun z _ => ?_).trans ?_
      · refine (prod_le_prod (fun _ _ => norm_nonneg _) fun v _ =>
          norm_tetraSquare_le hr hr3 _).trans_eq ?_
        simp [hE]
      · rw [nsmul_eq_mul, card_univ, Fintype.card_fun]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 ?_) c
        rw [Fintype.card_coe]
        exact (card_filter_le _ _).trans (by simp; omega)
    have hpos : 0 < ∑ z, N z := (exp_pos _).trans_le hlow
    refine ⟨norm_ne_zero_iff.1 (by rw [hnorm]; exact hpos.ne'), ?_, ?_⟩
    · rw [hnorm]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        ((le_log_iff_exp_le hpos).2 hlow) (by positivity))
      field_simp
    · rw [hnorm]
      have h2 : log 2 ≤ log (r : ℝ) := log_le_log two_pos (by linarith)
      have hl : log (∑ z, N z) ≤ c * log r + g * (2 * (log r + log r + E)) := by
        refine (log_le_log hpos hup).trans ?_
        rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
          log_mul (by positivity) (exp_pos _).ne', log_mul two_ne_zero (by positivity), log_exp]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) g)]
      refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq ?_)
      rw [hE]
      field_simp
      ring
  refine ⟨key.mono fun r h => h.1, ?_⟩
  have hlogr : Tendsto (fun r : ℕ => log r / (r : ℝ)) atTop (𝓝 0) :=
    ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun r => by simp
  rw [UpperHalfSpace.volRegularIdealOctahedron_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (key.mono fun r h => h.2.1)
    (key.mono fun r h => h.2.2)
  · refine Tendsto.mono_left ?_ inf_le_left
    simpa using (tendsto_middlePhase.const_mul (2 * (g : ℝ))).sub
      (hlogr.const_mul (2 * π * (1026 * g)))
  · refine Tendsto.mono_left ?_ inf_le_left
    simpa using (hlogr.const_mul (2 * π * (c + 1034 * g))).const_add
      (2 * (g : ℝ) * (8 * Hyperbolic.lobachevsky (π / 4)))

end TuraevViro.ShadowLink

end
