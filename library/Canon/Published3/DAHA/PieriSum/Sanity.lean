/-
Tests of the right side of the genus two Pieri rule.
-/
import Canon.DAHA.GenusTwo.Macdonald.Sanity
import Canon.Published3.DAHA.PieriSum

/-!
# Tests for the genus two Pieri sum
-/

namespace Published3

namespace GenusTwoPieriSumTests

open GenusTwoDAHA

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {u w : Kˣ}

/-- The three Pieri rules of the genus two Macdonald polynomials, as the source writes them: the sum
at `(j₁, j₂, j₃)` for `x₁₂`, at `(j₁, j₃, j₂)` for `x₁₃` and at `(j₂, j₃, j₁)` for `x₂₃`. -/
theorem pieri_rules {Ψ : (Fin 3 → ℤ) → RatFun K} (h : IsMacdonaldFamily u w Ψ) {j₁ j₂ j₃ : ℤ}
    (hj : IsAdmissible ![j₁, j₂, j₃]) :
    (X 2 + (X 2)⁻¹) * Ψ ![j₁, j₂, j₃] =
        genusTwoPieriSum u w (fun a b c => Ψ ![a, b, c]) j₁ j₂ j₃ ∧
      (X 1 + (X 1)⁻¹) * Ψ ![j₁, j₂, j₃] =
        genusTwoPieriSum u w (fun a c b => Ψ ![a, b, c]) j₁ j₃ j₂ ∧
      (X 0 + (X 0)⁻¹) * Ψ ![j₁, j₂, j₃] =
        genusTwoPieriSum u w (fun b c a => Ψ ![a, b, c]) j₂ j₃ j₁ := by
  have hv : ∀ x y z x' y' z' : ℤ, ![x, y, z] + ![x', y', z'] = ![x + x', y + y', z + z'] := by
    simp
  have e₀ : ∀ a : ℤ, (Pi.single 0 a : Fin 3 → ℤ) = ![a, 0, 0] := fun a => by
    ext i; fin_cases i <;> rfl
  have e₁ : ∀ a : ℤ, (Pi.single 1 a : Fin 3 → ℤ) = ![0, a, 0] := fun a => by
    ext i; fin_cases i <;> rfl
  have e₂ : ∀ a : ℤ, (Pi.single 2 a : Fin 3 → ℤ) = ![0, 0, a] := fun a => by
    ext i; fin_cases i <;> rfl
  refine ⟨(h.2.2.1 _ hj 2).trans ?_, (h.2.2.1 _ hj 1).trans ?_, (h.2.2.1 _ hj 0).trans ?_⟩
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl, e₀, e₁, hv, hv]
    simp
  · rw [pieriRightSide, Finset.sum_comm, genusTwoPieriSum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl, e₀, e₂, hv, hv,
      MacdonaldTests.pieriCoefficient_comm]
    simp
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show (0 + 1 : Fin 3) = 1 from rfl, show (0 + 2 : Fin 3) = 2 from rfl, e₁, e₂, hv, hv]
    simp

/-- A linear map may be applied to the members of the family. -/
theorem map_genusTwoPieriSum {W : Type*} [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (Ψ : ℤ → ℤ → ℤ → V) (a b c : ℤ) :
    f (genusTwoPieriSum u w Ψ a b c) = genusTwoPieriSum u w (fun a b c => f (Ψ a b c)) a b c := by
  simp [genusTwoPieriSum]

/-- The coefficients at the triple `(3, 2, 1)` for `q = 16` and `t = 81`, read off from a family of
independent vectors: of the four neighbours the triple `(4, 1, 1)`, which is not admissible, does
not occur. -/
theorem genusTwoPieriSum_value :
    genusTwoPieriSum (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero)
        (fun a b c => Finsupp.single (a, b, c) (1 : ℚ)) 3 2 1 =
      Finsupp.single (4, 3, 1) (37323 / 335923) + Finsupp.single (2, 3, 1) (110592 / 275174185) +
        Finsupp.single (2, 1, 1) (35609135 / 3968679) := by
  simp only [genusTwoPieriSum, pieriCoefficient, bracket]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [zpow_neg, add_assoc]

/-- At the triple `(0, 0, 0)` and for a family that is zero off the admissible triples, one term
is left: for `q = 16` and `t = 81` it is `9 / 82` times the member at `(1, 1, 0)`. -/
theorem genusTwoPieriSum_zero (Ψ : ℤ → ℤ → ℤ → ℚ)
    (h : ∀ a b c, a < 0 ∨ b < 0 → Ψ a b c = 0) :
    genusTwoPieriSum (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) Ψ 0 0 0 =
      9 / 82 * Ψ 1 1 0 := by
  simp only [genusTwoPieriSum, pieriCoefficient, bracket]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_singleton,
    h (0 + 1) (0 + -1) 0 (by omega), h (0 + -1) (0 + 1) 0 (by omega),
    h (0 + -1) (0 + -1) 0 (by omega)]
  norm_num [zpow_neg]

end GenusTwoPieriSumTests

end Published3
