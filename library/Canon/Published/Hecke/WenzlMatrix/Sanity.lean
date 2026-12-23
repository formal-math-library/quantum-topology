import Canon.Lemmas.Links.Hecke.WenzlPathModel
import Canon.Published.Hecke.WenzlMatrix
import Canon.Published.Young.AdmissibleTableau.Sanity
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.QuantumInteger.Sanity
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the matrices of Wenzl's representations

* The diagonal coefficients: values, and their form in terms of quantum integers.
* The matrices are symmetric and satisfy the relations of the idempotent generators of the Hecke
  algebra; the columns of tableaux with two consecutive numbers in one row or one column.
* The matrices of the diagram with two rows of `2` and `1` cells for `r = 6`.
* For `k = 2` the matrices are those of the path model of the Jones representation, divided by
  `[2]`.
-/

namespace Published.Hecke.WenzlMatrixSanity

open Real Young

variable {k r : ℕ} {μ : YoungDiagram} {n : ℕ}

/-- Two numbers at the distance `1` or `-1` have the coefficients `1` and `0`. -/
theorem wenzlCoefficient_one_neg_one (hr : 2 < r) :
    wenzlCoefficient r 1 = 1 ∧ wenzlCoefficient r (-1) = 0 :=
  wenzlCoefficient_one hr

/-- The values of the diagonal coefficient for `r = 6` at the distances `2` and `-2`. -/
theorem wenzlCoefficient_six : wenzlCoefficient 6 2 = 2 / 3 ∧ wenzlCoefficient 6 (-2) = 1 / 3 := by
  have h : wenzlCoefficient 6 2 = 2 / 3 := by
    have h3 : sin ((2 + 1) * π / 6) = 1 := by
      convert sin_pi_div_two using 2
      ring
    have h2 : sin (2 * π / 6) = √3 / 2 := by
      convert sin_pi_div_three using 2
      ring
    rw [wenzlCoefficient]
    push_cast
    rw [h3, h2, cos_pi_div_six]
    field_simp
    norm_num
  have h' := wenzlCoefficient_add_neg (r := 6) (by norm_num) (d := 2) (by decide)
  exact ⟨h, by linarith⟩

/-- The diagonal coefficient in terms of the quantum integers at `q^{1/2} = e^{πi/r}`. -/
theorem wenzlCoefficient_eq_quantumInt (hr : 2 < r) (d : ℤ) :
    (wenzlCoefficient r d : ℂ) =
      Complex.quantumInt (Complex.exp (π * Complex.I / r)) (d + 1) /
        (Complex.quantumInt (Complex.exp (π * Complex.I / r)) 2 *
          Complex.quantumInt (Complex.exp (π * Complex.I / r)) d) := by
  have hs : sin (π / r) ≠ 0 := by
    simpa using sin_mul_pi_div_ne_zero hr (d := 1) fun h => by
      have := Int.le_of_dvd one_pos h
      omega
  have key (m : ℤ) : Complex.quantumInt (Complex.exp (π * Complex.I / r)) m =
      (sin (m * π / r) / sin (π / r) : ℝ) := by
    have h := Complex.QuantumIntegerSanity.quantumInt_exp_mul_I (π / r) m
    rwa [← mul_div_assoc, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_eq_mul_div] at h
  rw [key, key, key]
  norm_cast
  rw [wenzlCoefficient]
  push_cast
  rw [show (2 * π / r : ℝ) = 2 * (π / r) by ring, sin_two_mul]
  field_simp

/-- If `i` and `i + 1` are in the same row of `t`, then the idempotent sends `v_t` to `0`. -/
theorem wenzlMatrix_row (i : Fin (n - 1)) (s t : AdmissibleTableau k r μ n)
    (h : (t.1.1.symm ⟨i, by omega⟩).1.1 = (t.1.1.symm ⟨i + 1, by omega⟩).1.1) :
    wenzlMatrix k r μ n i s t = 0 :=
  wenzlMatrix_of_row i s t h

/-- If `i` and `i + 1` are in the same column of `t`, then the idempotent fixes `v_t`. -/
theorem wenzlMatrix_column (hr : 2 < r) (i : Fin (n - 1)) (s t : AdmissibleTableau k r μ n)
    (h : (t.1.1.symm ⟨i, by omega⟩).1.2 = (t.1.1.symm ⟨i + 1, by omega⟩).1.2) :
    wenzlMatrix k r μ n i s t = if s = t then 1 else 0 :=
  wenzlMatrix_of_column hr i s t h

/-- The relations of the idempotent generators of the Hecke algebra, with `[2] = 2 cos (π/r)`. -/
theorem wenzlMatrix_relations (hr : 2 < r) :
    (∀ i, wenzlMatrix k r μ n i * wenzlMatrix k r μ n i = wenzlMatrix k r μ n i) ∧
      (∀ i j : Fin (n - 1), j.val = i.val + 1 →
        wenzlMatrix k r μ n i * wenzlMatrix k r μ n j * wenzlMatrix k r μ n i -
            ((2 * cos (π / r)) ^ 2)⁻¹ • wenzlMatrix k r μ n i =
          wenzlMatrix k r μ n j * wenzlMatrix k r μ n i * wenzlMatrix k r μ n j -
            ((2 * cos (π / r)) ^ 2)⁻¹ • wenzlMatrix k r μ n j) ∧
      ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → wenzlMatrix k r μ n i * wenzlMatrix k r μ n j =
        wenzlMatrix k r μ n j * wenzlMatrix k r μ n i := by
  refine ⟨wenzlMatrix_mul_self hr, fun i j h => ?_, fun i j h => wenzlMatrix_comm hr h⟩
  convert wenzlMatrix_braid (k := k) (μ := μ) hr h using 3 <;> ring

/-- For `k = 2` the admissible standard tableaux are walks on the line graph with the vertices
`1, …, r - 1`, and the matrices are those of the path model of the Jones representation, divided by
`[2] = 2 cos (π/r)`. -/
theorem wenzlMatrix_eq_tl (hr : 2 < r) :
    ∃ e : AdmissibleTableau 2 r μ n → JonesRep.Path r n (μ.rowLen 0 - μ.rowLen 1 + 1),
      e.Injective ∧ ∀ i s t,
        wenzlMatrix 2 r μ n i s t = JonesRep.tl r n _ i (e s) (e t) / (2 * cos (π / r)) :=
  wenzlMatrix_two hr

/-- The matrices are symmetric. -/
theorem wenzlMatrix_symmetric (hr : 2 < r) (i : Fin (n - 1)) :
    (wenzlMatrix k r μ n i).transpose = wenzlMatrix k r μ n i :=
  transpose_wenzlMatrix hr i

/-- The diagram with the rows of `2` and `1` cells for `r = 6`: the idempotents on the span of its
two standard tableaux. -/
theorem wenzlMatrix_hook :
    ∃ s t : AdmissibleTableau 2 6 (.ofRowLens [2, 1] (by decide)) 3, (∀ u, u = s ∨ u = t) ∧
      (wenzlMatrix 2 6 _ 3 0 s s = 0 ∧ wenzlMatrix 2 6 _ 3 0 s t = 0 ∧
        wenzlMatrix 2 6 _ 3 0 t s = 0 ∧ wenzlMatrix 2 6 _ 3 0 t t = 1) ∧
      wenzlMatrix 2 6 _ 3 1 s s = 2 / 3 ∧ wenzlMatrix 2 6 _ 3 1 s t = √2 / 3 ∧
        wenzlMatrix 2 6 _ 3 1 t s = √2 / 3 ∧ wenzlMatrix 2 6 _ 3 1 t t = 1 / 3 := by
  have key : ∃ s t : StandardTableau (YoungDiagram.ofRowLens [2, 1] (by decide)).cells 3,
      (∀ u, u = s ∨ u = t) ∧ t.1 = s.1.trans (Equiv.swap 1 2) ∧
        (∀ j, (s.1.symm j : ℕ × ℕ) = ![(0, 0), (0, 1), (1, 0)] j) ∧
        ∀ j, (t.1.symm j : ℕ × ℕ) = ![(0, 0), (1, 0), (0, 1)] j := by
    decide +kernel
  obtain ⟨s, t, hu, hst, hs, ht⟩ := key
  have ha (u : StandardTableau (YoungDiagram.ofRowLens [2, 1] (by decide)).cells 3) :
      IsAdmissible 2 6 u := by
    refine AdmissibleTableauSanity.isAdmissible_of_le (by norm_num) ?_ u
    rw [YoungDiagram.colLen_eq_card]
    decide
  have hne : s ≠ t := fun h => by simpa [h, ht] using hs 1
  have hrow := wenzlMatrix_of_row (k := 2) (r := 6) (0 : Fin 2) (t := ⟨s, ha s⟩)
    (h := by change (s.1.symm 0).1.1 = (s.1.symm 1).1.1; rw [hs, hs]; rfl)
  have hcol := wenzlMatrix_of_column (k := 2) (r := 6) (by norm_num) (0 : Fin 2) (t := ⟨t, ha t⟩)
    (h := by change (t.1.symm 0).1.2 = (t.1.symm 1).1.2; rw [ht, ht]; rfl)
  have es : content (s.1.symm 1) - content (s.1.symm 2) = 2 := by rw [hs, hs]; rfl
  have et : content (t.1.symm 1) - content (t.1.symm 2) = -2 := by rw [ht, ht]; rfl
  have hst' : s.1 = t.1.trans (Equiv.swap 1 2) := by rw [hst]; ext; simp
  have hβ : √(2 / 9) = √2 / 3 := by
    rw [sqrt_div two_pos.le, show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨⟨s, ha s⟩, ⟨t, ha t⟩, fun u => (hu u.1).imp Subtype.ext Subtype.ext,
    ⟨hrow _, (hcol _).trans (if_neg ?_), hrow _, (hcol _).trans (if_pos rfl)⟩, ?_, ?_, ?_, ?_⟩
  · exact fun h => hne (congrArg Subtype.val h)
  · refine (if_pos rfl).trans ?_
    change wenzlCoefficient 6 (content (s.1.symm 1) - content (s.1.symm 2)) = _
    rw [es, wenzlCoefficient_six.1]
  · refine (if_neg fun h => hne (congrArg Subtype.val h)).trans ((if_pos hst').trans ?_)
    change √(wenzlCoefficient 6 (content (t.1.symm 1) - content (t.1.symm 2)) *
      (1 - wenzlCoefficient 6 (content (t.1.symm 1) - content (t.1.symm 2)))) = _
    rw [et, wenzlCoefficient_six.2, ← hβ]
    norm_num
  · refine (if_neg fun h => hne (congrArg Subtype.val h).symm).trans ((if_pos hst).trans ?_)
    change √(wenzlCoefficient 6 (content (s.1.symm 1) - content (s.1.symm 2)) *
      (1 - wenzlCoefficient 6 (content (s.1.symm 1) - content (s.1.symm 2)))) = _
    rw [es, wenzlCoefficient_six.1, ← hβ]
    norm_num
  · refine (if_pos rfl).trans ?_
    change wenzlCoefficient 6 (content (t.1.symm 1) - content (t.1.symm 2)) = _
    rw [et, wenzlCoefficient_six.2]

end Published.Hecke.WenzlMatrixSanity
