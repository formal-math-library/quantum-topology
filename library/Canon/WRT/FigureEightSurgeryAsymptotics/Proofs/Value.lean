/-
The quantum invariants of surgeries on the figure-eight knot as double sums.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.DiagramOfLink
import Canon.Bridge.Proofs.WRT.SO3Value
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.VolumeConjecture.FigureEightValue
import Canon.WRT.FigureEightSurgeryAsymptotics.Statements
import Canon.WRT.SO3.Proofs

/-!
# The double sum for surgeries on the figure-eight knot

The surgery formula of Chen and Yang and Habiro's formula for the coloured Jones polynomials of
the figure-eight knot make the `SO(3)` invariant of an integral surgery on the knot a double sum
of products of sines.

## Main definitions

* `WRT.FigureEightAsymptotics.valueSum`: the double sum.
* `WRT.FigureEightAsymptotics.surgeryValue`: the value of the invariant.

## Main results

* `WRT.FigureEightAsymptotics.isSO3Value_surgeryValue`: it is a value of the invariant.
* `WRT.FigureEightAsymptotics.eq_surgeryValue`: the invariant has no other value.
-/

noncomputable section

open Finset Complex
open scoped Real Manifold ContDiff LaurentPolynomial

namespace WRT.FigureEightAsymptotics

/-- The double sum over the colour `N` and the index `k` of Habiro's formula: the summand is
`sin (2πN/r) (-e^(πi/r))^(p (N² - 1)) (-4)^k ∏_{i=N-k}^{N+k} sin (2πi/r)`. -/
def valueSum (p : ℤ) (r : ℕ) : ℂ :=
  ∑ N ∈ range r, (Real.sin (2 * π * N / r) : ℂ) *
    (-cexp (π * I / r)) ^ (p * ((N : ℤ) ^ 2 - 1)) *
    ((∑ k ∈ range N, (-4 : ℝ) ^ k *
      ∏ i ∈ Icc (N - k) (N + k), Real.sin (2 * π * i / r) : ℝ) : ℂ)

/-- The `SO(3)` invariant at level `r` of the surgery with slope `p` on the figure-eight knot. -/
def surgeryValue (p : ℤ) (r : ℕ) : ℂ :=
  2 / r * cexp (-(Int.sign p : ℂ) * (-3 / r - (r + 1) / 4) * π * I) * valueSum p r

/-- The sine of the colour times a product of Habiro's factors is a product of consecutive sines. -/
theorem sin_mul_figureEightProd (r N k : ℕ) (hk : k ≤ N) (hN : N ≠ 0) :
    Real.sin (2 * π * N / r) * VolumeConjecture.figureEightProd (2 * N / r) N k =
      (-4) ^ k * ∏ i ∈ Icc (N - k) (N + k), Real.sin (2 * π * i / r) := by
  induction k with
  | zero => simp [VolumeConjecture.figureEightProd]
  | succ k ih =>
    have hfac : VolumeConjecture.figureEightFactor (2 * N / r) N (k + 1) =
        -4 * (Real.sin (2 * π * ((N + (k + 1) : ℕ) : ℝ) / r) *
          Real.sin (2 * π * ((N - (k + 1) : ℕ) : ℝ) / r)) := by
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      rw [VolumeConjecture.figureEightFactor, ← mul_sub, Real.cos_sub_cos, Nat.cast_sub hk]
      push_cast
      field_simp
      ring_nf
    have hset : Icc (N - (k + 1)) (N + (k + 1)) =
        insert (N - (k + 1)) (insert (N + (k + 1)) (Icc (N - k) (N + k))) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [VolumeConjecture.figureEightProd, Finset.prod_range_succ, ← mul_assoc,
      ← VolumeConjecture.figureEightProd, ih (by omega), hfac, hset,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), pow_succ]
    ring

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The reduced coloured Jones polynomial of a diagram of the figure-eight knot at `exp (πi/r)`,
times the sine of the colour, is the inner sum. -/
theorem sin_mul_eval_coloredJonesRatio (hK : K.IsotopicB Knot.figureEight.toSphere)
    {P : Diagram.PD} {op : P.Orientation} (hP : P.IsDiagramOfSphere op K) {r N : ℕ} (hN : N ≠ 0)
    (hNr : N < r) :
    (Real.sin (2 * π * N / r) : ℂ) * RatFunc.eval (algebraMap ℚ ℂ) (cexp (π * I / r))
        (LinkPoly.coloredJonesRatio P op N) =
      ((∑ k ∈ range N, (-4 : ℝ) ^ k *
        ∏ i ∈ Icc (N - k) (N + k), Real.sin (2 * π * i / r) : ℝ) : ℂ) := by
  set A : ℂˣ := Units.mk0 (cexp (π * I / r)) (Complex.exp_ne_zero _) with hA
  set J := ColoredJones.ofLink K N
  have hq : LinkPoly.toRatFunc (Canon.bracketQInt N) ≠ 0 := by
    rw [LinkPoly.bracketQInt_eq_coloredJones_roundCircle, LinkPoly.coloredJones_roundCircle]
    exact (LinkPoly.qDegree_toRatFunc_sum_range_T N (Nat.pos_of_ne_zero hN)).1
  have hratio : LinkPoly.coloredJonesRatio P op N =
      LinkPoly.toRatFunc J / LinkPoly.toRatFunc 1 := by
    rw [LinkPoly.coloredJonesRatio,
      ColoredJones.coloredJones_eq_bracketQInt_mul_ofLink_of_isDiagramOfSphere hP,
      ← LinkPoly.bracketQInt_eq_coloredJones_roundCircle, map_mul, map_one, div_one,
      mul_div_cancel_left₀ _ hq]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hv := VolumeConjecture.eval₂_ofLink_figureEight hK (a := 2 * N / r)
    (div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hN)) hr0) hN
  have he : A = Units.mk0 (cexp (2 * π * I / (((N : ℝ) / (2 * N / r) : ℝ) : ℂ) / 4))
      (Complex.exp_ne_zero _) := by
    refine Units.ext (congrArg cexp ?_)
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    norm_num
  rw [hratio, show cexp (π * I / r) = (A : ℂ) from rfl,
    LinkPoly.eval_toRatFunc_div A _ _ (by rw [map_one]; exact one_ne_zero), map_one, div_one, he,
    hv, ← Complex.ofReal_mul, VolumeConjecture.figureEightSum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  exact sin_mul_figureEightProd r N k (Finset.mem_range.1 hk).le hN

variable {p : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {r : ℕ}

/-- The double sum is a value of the invariant of the surgery. -/
theorem isSO3Value_surgeryValue (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hr : Odd r) (h3 : 3 ≤ r) :
    IsSO3Value r M oM (surgeryValue p r) := by
  obtain ⟨P, op, hP⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have h := isSO3Value_surgery_knot_proved K p M oM hM r hr h3 P op hP
  convert h using 1
  rw [surgeryValue]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [valueSum, Finset.sum_range_succ', Nat.add_sub_cancel]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, Complex.ofReal_zero, zero_mul,
    add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← sin_mul_eval_coloredJonesRatio hK hP n.succ_ne_zero
    (by have := Finset.mem_range.1 hn; omega),
    show (((n + 1 : ℕ) : ℤ) ^ 2 - 1) = (n : ℤ) ^ 2 + 2 * n by push_cast; ring,
    show (2 * π * ((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
      2 * ((n : ℝ) + 1) * π / ((m + 1 : ℕ) : ℝ) by push_cast; ring]
  ring

/-- The invariant of the surgery has no other value than the double sum. -/
theorem eq_surgeryValue (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) {z : ℂ} (h : IsSO3Value r M oM z) :
    z = surgeryValue p r := by
  obtain ⟨-, T, -, hT⟩ := hM.exists_presented_areOrientedHomeomorphic
  exact (h.isSO3RTInvariant hT).eq
    ((isSO3Value_surgeryValue hK hM h.1 h.2.1).isSO3RTInvariant hT)

end WRT.FigureEightAsymptotics

end
