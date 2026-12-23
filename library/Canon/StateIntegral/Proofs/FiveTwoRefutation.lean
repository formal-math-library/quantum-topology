import Canon.Lemmas.FurtherNotions.StateIntegral.PrintedFiveTwo
import Canon.StateIntegral.Statements

/-!
# Lean contradicts our formal reading of the printed evaluation of the state integral of the knot 5₂

Garoufalidis and Kashaev evaluate the state integral of the knot `5₂` at `b = √(M/N)` by a sum over
the solutions `w` of `z ^ 2 = (1 - z) ^ 3`, `z = exp (2πsw)`, in a band `0 < s Im w - l < 1` of any
generic height `l`. Here the formula is written out as we read it, with principal logarithms, and
this formal reading fails in Lean.

The witness is `M = N = 1`. The equation has a solution `z` in the lower half-plane, and no other
solution, up to translations by `i`, has the same height as its lift `w`. Let `l` pass the height of
`w` from below: then the term of `w` leaves the sum and that of `w + i` enters. The second is the
first times `exp (-3/2 log (1 - z))`, which is not `1`, so the sum changes. The integral does not
depend on `l`, so our reading of the formula fails in Lean for one of the two heights. For `M = N = 1` our reading fails in Lean at every
height near zero too: `FurtherNotions.FiveTwo.value_ne_evaluation_one_one`.

## Main results

* `StateIntegral.FiveTwoRefutation.not_forall_integral_eq_printed`: the claim, as we formalise it, fails in Lean.
* `StateIntegral.value_two_three_rational_refuted`: the negation of the statement
  `StateIntegral.value_two_three_rational`.
-/

noncomputable section

open Complex MeasureTheory FurtherNotions.FiveTwo

namespace StateIntegral.FiveTwoRefutation

/-- **Our reading of the printed evaluation of the state integral of the knot `5₂`, with principal logarithms, fails in Lean.** Our reading says that
for all coprime positive `M` and `N`, all integers `P` and `Q` with `MP + NQ = 1`, every generic
height `l` between `-(M + N)/2` and `0` and every line in the strip the integral is the printed sum;
in Lean this reading fails for `M = N = 1`. -/
theorem not_forall_integral_eq_printed :
    ¬ ∀ M N : ℕ, 0 < M → 0 < N → M.Coprime N → ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 →
      let b : ℝ := √((M : ℝ) / N)
      let s : ℝ := √((M : ℝ) * N)
      let qp : ℂ := exp (2 * Real.pi * I * M / N)
      let qm : ℂ := exp (2 * Real.pi * I * N / M)
      let g : ℕ → ℂ → ℂ → ℂ := fun k x q =>
        q ^ (k * (k + 1)) * x ^ (2 * k) / ∏ j ∈ Finset.Icc 1 k, (1 - q ^ j * x) ^ 3
      let G : ℂ → ℂ → ℂ := fun x y => ∑ k ∈ Finset.range (M * N),
        g ((k * P) % (N : ℤ)).toNat x qp * g ((k * Q) % (M : ℤ)).toNat y qm
      let D : ℕ → ℂ → ℂ → ℂ := fun n x q =>
        ∏ k ∈ Finset.Icc 1 n, exp ((k : ℂ) / n * log (1 - x * q ^ k))
      ∀ l : ℝ, -(((M : ℝ) + N) / 2) < l → l < 0 →
        (∀ w : ℂ, exp (2 * Real.pi * s * w) ^ 2 = (1 - exp (2 * Real.pi * s * w)) ^ 3 →
          ∀ k : ℤ, s * w.im - l ≠ k) →
        ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
          ∫ t : ℝ, faddeevPhi b (t + ε * I) ^ 3 * exp (-2 * Real.pi * I * (t + ε * I) ^ 2) =
            exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
              (s : ℂ)⁻¹ *
              ∑ᶠ w ∈ {w : ℂ | exp (2 * Real.pi * s * w) ^ 2 = (1 - exp (2 * Real.pi * s * w)) ^ 3 ∧
                  0 < s * w.im - l ∧ s * w.im - l < 1},
                let z : ℂ := exp (2 * Real.pi * s * w)
                let θp : ℂ := exp (2 * Real.pi * b * w)
                let θm : ℂ := exp (2 * Real.pi * w / b)
                let R : ℂ := dilog z + 1 / 2 * (2 * Real.pi * s * w) * log (1 - z) -
                  (Real.pi : ℂ) ^ 2 / 6
                exp (3 * I * R / (2 * Real.pi * M * N)) *
                    exp (3 * (2 * (M : ℂ) + 1) * (2 * N + 1) / (4 * M * N) * log (1 - z)) *
                    G θp θm / ((2 + 3 * z / (1 - z)) * D N θp qp ^ 3 * D M θm qm ^ 3) := by
  intro H
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_ne_evaluation_one_one 1 0 (value 2 3 (ratB 1 1) (1 / 2))
  simp only [gluingFunction_two_three_eq_one_iff] at h3
  have H' := H 1 1 one_pos one_pos (Nat.coprime_one_right 1) 1 0 (by norm_num) l
    (by norm_num; exact h1) h2 h3 (1 / 2) (by norm_num) (by norm_num)
  refine h4 (Eq.trans ?_ (H'.trans ?_))
  · simp [value, integrand, ratB]
  · rw [evaluation]
    refine congrArg₂ (· * ·) (by simp [ratS]) (finsum_congr fun w => finsum_congr_Prop ?_ ?_)
    · simp [saddles, gluingFunction_two_three_eq_one_iff, ratS]
    · intro hw
      have hz : 1 - exp (2 * Real.pi * w) ≠ 0 := sub_ne_zero.2 (by
        simpa [ratS] using (ne_one_of_gluingFunction_eq_one three_pos hw.1).symm)
      simp [printedTerm, residueSum, rogersDilogAt, cyclicDilogFull, rootOfUnity, ratS, ratB,
        cpow_def, hz]

end StateIntegral.FiveTwoRefutation

-- The statements are elaborated with the instances of `ℂ` that come from `NormedField`.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace StateIntegral

/-- **Lean contradicts our formal reading of the printed evaluation of the state integral of the knot `5₂`, read with principal logarithms**: the negation of
`StateIntegral.value_two_three_rational`. Our reading of the formula fails in Lean for `M = N = 1`, at a height on one of
the two sides of the solution of `z ^ 2 = (1 - z) ^ 3` in the lower half-plane. With a further
factor of each term it is true: `StateIntegral.value_two_three_eq_finsum_saddles`.

Route: the printed sum changes when the height passes a solution, and the integral does not
(`FurtherNotions.FiveTwo.exists_ne_evaluation_one_one`). -/
theorem value_two_three_rational_refuted :
    ¬ ∀ (M N : ℕ) (_ : 0 < M) (_ : 0 < N) (_ : M.Coprime N),
      let b : ℝ := √((M : ℝ) / N)
      let s : ℝ := √((M : ℝ) * N)
      (∀ β : ℝ, 0 < β → ∀ ε ε' : ℝ, 0 < ε → ε < (β + β⁻¹) / 2 → 0 < ε' → ε' < (β + β⁻¹) / 2 →
        Integrable (integrand 2 3 β ε) ∧ value 2 3 β ε = value 2 3 β ε') ∧
      ∀ P Q : ℤ, (M : ℤ) * P + N * Q = 1 →
        ∀ h : ℝ, -(((M : ℝ) + N) / 2) < h → h < 0 →
          (∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * s * w)) = 1 →
            ∀ k : ℤ, s * w.im - h ≠ k) →
          (saddles 2 3 s h).Finite ∧
          (∀ w ∈ saddles 2 3 s h,
            let θp : ℂ := exp (2 * Real.pi * b * w)
            let θm : ℂ := exp (2 * Real.pi * w / b)
            let qp : ℂ := rootOfUnity M N
            let qm : ℂ := rootOfUnity N M
            stateSum 2 3 M N P Q θp θm =
              ∑ k ∈ Finset.range (M * N),
                let i : ℕ := ((k * P) % (N : ℤ)).toNat
                let j : ℕ := ((k * Q) % (M : ℤ)).toNat
                qp ^ (i * (i + 1)) * θp ^ (2 * i) / (∏ l ∈ Finset.Icc 1 i, (1 - qp ^ l * θp) ^ 3) *
                  (qm ^ (j * (j + 1)) * θm ^ (2 * j) /
                    ∏ l ∈ Finset.Icc 1 j, (1 - qm ^ l * θm) ^ 3)) ∧
          ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 →
            value 2 3 b ε =
              exp (Real.pi * I * (3 + 6 * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) / (12 * M * N)) *
                (s : ℂ)⁻¹ *
                ∑ᶠ w ∈ saddles 2 3 s h,
                  let z : ℂ := exp (2 * Real.pi * s * w)
                  let θp : ℂ := exp (2 * Real.pi * b * w)
                  let θm : ℂ := exp (2 * Real.pi * w / b)
                  exp (3 * I * rogersDilogAt z (2 * Real.pi * s * w) / (2 * Real.pi * M * N)) *
                      exp (3 * (2 * (M : ℂ) + 1) * (2 * N + 1) / (4 * M * N) * log (1 - z)) *
                      stateSum 2 3 M N P Q θp θm /
                    ((2 + 3 * z / (1 - z)) * cyclicDilogFull N θp (rootOfUnity M N) ^ 3 *
                      cyclicDilogFull M θm (rootOfUnity N M) ^ 3) := by
  intro H
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_ne_evaluation_one_one 1 0 (value 2 3 (ratB 1 1) (1 / 2))
  obtain ⟨-, hsum, hvalue⟩ := (H 1 1 one_pos one_pos (Nat.coprime_one_right 1)).2 1 0
    (by norm_num) h (by norm_num; exact h1) h2 h3
  refine h4 ((hvalue (1 / 2) (by norm_num) (by norm_num)).trans ?_)
  refine congrArg₂ (· * ·) rfl (finsum_mem_congr rfl fun w hw => ?_)
  have h5 : stateSum 2 3 1 1 1 0 (exp (2 * Real.pi * ratB 1 1 * w))
      (exp (2 * Real.pi * w / ratB 1 1)) = residueSum 1 1 1 0 (exp (2 * Real.pi * ratB 1 1 * w))
        (exp (2 * Real.pi * w / ratB 1 1)) := hsum w hw
  simp only [printedTerm, ← h5, one_mul]
  rfl

end StateIntegral

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
