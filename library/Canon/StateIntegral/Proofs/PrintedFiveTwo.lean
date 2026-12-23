import Canon.Lemmas.FurtherNotions.StateIntegral.PrintedFiveTwo
import Canon.StateIntegral.Proofs.FiveTwo

/-!
# The state integral of the knot 5₂ as the printed sum with a branch factor

With the branch factor the sum `FurtherNotions.FiveTwo.evaluation` is the right-hand side of
`StateIntegral.value_two_three_rational`. For the printed sum, which has none, see
`FurtherNotions.FiveTwo.not_forall_value_eq_printed`.
-/

noncomputable section

open Complex StateIntegral

-- The statement of the evaluation is elaborated with the instances of `ℂ` from `NormedField`.
attribute [local instance 10000] NormedField.toNormedCommRing

namespace FurtherNotions.FiveTwo

variable {M N : ℕ} {P Q : ℤ} {ε h : ℝ}

/-- **The formula**: with the branch factor the sum is the state integral. -/
theorem value_eq_evaluation (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (h1 : -(((M : ℝ) + N) / 2) < h) (h2 : h < 0)
    (hgen : ∀ w : ℂ, gluingFunction 2 3 (exp (2 * Real.pi * ratS M N * w)) = 1 →
      ∀ k : ℤ, ratS M N * w.im - h ≠ k)
    (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value 2 3 (ratB M N) ε = evaluation M N P Q (branchFactor M N) h := by
  obtain ⟨-, hterm, hvalue⟩ :=
    (value_two_three_eq_finsum_saddles M N hM hN hMN).2 P Q hPQ h h1 h2 hgen
  refine (hvalue ε hε hε').trans ?_
  refine congrArg₂ (· * ·) rfl (finsum_mem_congr rfl fun w hw => ?_)
  have hsum : stateSum 2 3 M N P Q (exp (2 * Real.pi * ratB M N * w))
      (exp (2 * Real.pi * w / ratB M N)) = residueSum M N P Q (exp (2 * Real.pi * ratB M N * w))
        (exp (2 * Real.pi * w / ratB M N)) := (hterm w hw).2
  simp only [branchFactor, printedTerm, ← hsum]
  simp only [ratS, ratB]
  ring

end FurtherNotions.FiveTwo

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
