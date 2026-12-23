import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Published2.Paragroup.StringTrace

/-!
# Tests of the trace and the Jones projections

The trace is a faithful positive trace with value one at one, and the Jones projections are
projections with the Markov property.
-/

namespace Published2.Paragroup.StringGraph.TraceSanity

open Matrix

variable {V : Type} (Γ : StringGraph V)

/-! ### The trace -/

open Classical in
/-- The trace of a string is zero unless its two paths agree. -/
theorem levelTrace_string {n : ℕ} {v : V} (p q : Γ.Path n v) :
    Γ.levelTrace n (string p q) = if p = q then
      ((Γ.weight v / (Γ.eigenvalue ^ n * ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1) : ℝ) : ℂ) else 0 :=
  StringGraph.levelTrace_string Γ p q

theorem levelTrace_one (n : ℕ) : Γ.levelTrace n 1 = 1 :=
  StringGraph.levelTrace_one Γ n

theorem levelTrace_incl (n : ℕ) (x : Γ.Level n) :
    Γ.levelTrace (n + 1) (Γ.incl n x) = Γ.levelTrace n x :=
  StringGraph.levelTrace_incl Γ n x

theorem tr_ofLevel (n : ℕ) (x : Γ.Level n) : Γ.tr (Γ.ofLevel n x) = Γ.levelTrace n x :=
  rfl

/-- The trace of the string algebra does not depend on the order of two factors. -/
theorem tr_mul_comm (x y : Γ.Alg) : Γ.tr (x * y) = Γ.tr (y * x) := by
  induction x, y using DirectLimit.induction₂ with | _ n x y
  change Γ.tr (Γ.ofLevel n x * Γ.ofLevel n y) = Γ.tr (Γ.ofLevel n y * Γ.ofLevel n x)
  rw [← map_mul, ← map_mul]
  exact StringGraph.levelTrace_mul_comm Γ x y

/-- The trace of the string algebra is positive and faithful. -/
theorem tr_star_mul_self (x : Γ.Alg) :
    ∃ r : ℝ, Γ.tr (star x * x) = r ∧ 0 ≤ r ∧ (r = 0 → x = 0) := by
  induction x using DirectLimit.induction with | _ n x
  obtain ⟨r, h1, h2, h3⟩ := StringGraph.levelTrace_star_mul_self Γ x
  change ∃ r : ℝ, Γ.tr (star (Γ.ofLevel n x) * Γ.ofLevel n x) = r ∧ 0 ≤ r ∧
    (r = 0 → Γ.ofLevel n x = 0)
  rw [← map_star, ← map_mul]
  exact ⟨r, h1, h2, fun h => by rw [h3 h, map_zero]⟩

/-! ### The Jones projections -/

theorem star_jonesProj (n : ℕ) : star (Γ.jonesProj n) = Γ.jonesProj n :=
  StringGraph.star_jonesProj Γ n

theorem jonesProj_mul_self (n : ℕ) : Γ.jonesProj n * Γ.jonesProj n = Γ.jonesProj n :=
  StringGraph.jonesProj_mul_self Γ n

/-- The Markov property. -/
theorem levelTrace_incl_mul_jonesProj (n : ℕ) (x : Γ.Level (n + 1)) :
    Γ.levelTrace (n + 2) (Γ.incl (n + 1) x * Γ.jonesProj n) =
      Γ.levelTrace (n + 1) x / (Γ.eigenvalue : ℂ) ^ 2 :=
  StringGraph.levelTrace_incl_mul_jonesProj Γ n x

end Published2.Paragroup.StringGraph.TraceSanity
