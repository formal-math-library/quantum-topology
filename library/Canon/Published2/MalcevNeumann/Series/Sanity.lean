import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.HahnSeries.Basic
import Canon.Lemmas.Links2.MalcevNeumann.Support
import Canon.Published2.MalcevNeumann.Series

/-!
# Tests for the Malcev–Neumann series

For a commutative ordered group they are the Hahn series of Mathlib. For the integers the sum of
all nonnegative powers is a series, the sum of all negative powers is none.
-/

namespace Published2.MalcevNeumannTests

open Published2.MalcevNeumann

/-- The infinite sum of the powers `t ^ n` with `n` nonnegative is a series for the usual order of
the integers. -/
theorem exists_coeff_eq_one_of_nonneg : ∃ x : Series (isBiOrdering_lt (Multiplicative ℤ)) ℚ,
    ∀ n : ℤ, x.coeff (.ofAdd n) = if 0 ≤ n then 1 else 0 := by
  have wf : Set.WellFoundedOn {n : ℤ | 0 ≤ n} (· < ·) := BddBelow.wellFoundedOn_lt ⟨0, fun _ h => h⟩
  exact ⟨⟨fun g => if 0 ≤ g.toAdd then 1 else 0, wf.subset fun g hg =>
    by_contra fun hg' => hg (if_neg hg')⟩, fun _ => rfl⟩

/-- No series for the usual order of the integers has infinitely many terms `t ^ n` with `n`
negative. -/
theorem not_exists_coeff_eq_one_of_nonpos : ¬ ∃ x : Series (isBiOrdering_lt (Multiplicative ℤ)) ℚ,
    ∀ n : ℤ, n ≤ 0 → x.coeff (.ofAdd n) = 1 := by
  rintro ⟨x, hx⟩
  have (n : ℕ) : Multiplicative.ofAdd (-n : ℤ) ∈ Function.support x.coeff := by
    rw [Function.mem_support, hx (-n) (by simp)]
    exact one_ne_zero
  obtain ⟨⟨g, hg⟩, ⟨n, hn⟩, hmin⟩ := x.wellFoundedOn_support.has_min
    (Set.range fun n : ℕ => ⟨Multiplicative.ofAdd (-n : ℤ), this n⟩) ⟨_, 0, rfl⟩
  refine hmin _ ⟨n + 1, rfl⟩ ?_
  rw [← hn]
  change -((n + 1 : ℕ) : ℤ) < -n
  simp

/-- The series of a commutative ordered group are its Hahn series. -/
theorem exists_equiv_hahnSeries (Γ k : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [Zero k] :
    ∃ e : Series (isBiOrdering_lt (Multiplicative Γ)) k ≃ HahnSeries Γ k,
      ∀ x g, (e x).coeff g = x.coeff (.ofAdd g) :=
  ⟨{  toFun := fun x => ⟨fun g => x.coeff (.ofAdd g), Set.isPWO_iff_isWF.2 x.2⟩
      invFun := fun x => ⟨fun g => x.coeff g.toAdd, x.isWF_support⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ _ => rfl⟩

end Published2.MalcevNeumannTests
