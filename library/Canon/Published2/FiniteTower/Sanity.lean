import Canon.Lemmas.Links2.FiniteTower.Matrices
import Canon.Published2.FiniteTower
import Canon.Published2.LimitTrace

/-!
# Tests for towers of finite-dimensional C*-algebras

* The algebras of `k ^ n × k ^ n` matrices with their normalised traces are a tower.
* The inclusions of a tower are injective, and its algebras have no element with `a* a = 0` but
  zero.
* On a matrix algebra of a tower the trace is the normalised one.
* The traces of a tower are a tracial state on its inductive limit.
-/

namespace Published2.FiniteTower.Sanity

open scoped ComplexOrder

/-- The algebras of `k ^ n × k ^ n` matrices with their normalised traces are a tower. -/
theorem exists_matrix_tower (ι : Type) [Fintype ι] [Nonempty ι] : ∃ T : FiniteTower.{0}, ∀ n,
    Nonempty (T.Level n ≃⋆ₐ[ℂ] Matrix (Fin n → ι) (Fin n → ι) ℂ) := by
  classical exact ⟨matrices ι, fun n => ⟨StarAlgEquiv.refl ..⟩⟩

/-- The algebras have no element with `a* a = 0` but zero, as in a C*-algebra. -/
theorem eq_zero_of_star_mul_self_eq_zero (T : FiniteTower) (n : ℕ) (a : T.Level n)
    (h : star a * a = 0) : a = 0 := by
  by_contra ha
  simpa [h] using (T.isFaithfulTracialState n).2.2.2 a ha

/-- The inclusions are injective. -/
theorem injective_incl (T : FiniteTower) (n : ℕ) : Function.Injective (T.incl n) := by
  refine (injective_iff_map_eq_zero _).2 fun a h => ?_
  by_contra ha
  have := (T.isFaithfulTracialState n).2.2.2 a ha
  rw [← T.tr_incl, map_mul, h, mul_zero, map_zero] at this
  exact this.false

/-- On a matrix algebra of the tower the trace is the normalised one. -/
theorem tr_eq_trace_div (T : FiniteTower) (n k : ℕ)
    (e : Matrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] T.Level n) (a : Matrix (Fin k) (Fin k) ℂ) :
    T.tr n (e a) = (k : ℂ)⁻¹ * a.trace := by
  obtain ⟨h1, hc, -, -⟩ := T.isFaithfulTracialState n
  let f : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] ℂ := T.tr n ∘ₗ e.toAlgEquiv.toLinearMap
  simpa [f, h1] using MatrixTower.eq_trace (f := f) (by simp [f, hc]) a

/-- The traces are a tracial state on the inductive limit of the tower. -/
theorem isTracialState (T : FiniteTower) : LimitTrace.IsTracialState T.incl T.tr where
  nonneg n a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact ((T.isFaithfulTracialState n).2.2.2 a ha).le
  map_one n := (T.isFaithfulTracialState n).1
  map_mul_comm n := (T.isFaithfulTracialState n).2.1
  map_next := T.tr_incl

end Published2.FiniteTower.Sanity
