import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Group.Prod
import Mathlib.SetTheory.Cardinal.ENat
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

universe u

namespace TriplyGraded

noncomputable def grk (X : ℤ × ℤ × ℤ → Type u) [∀ d, AddCommGroup (X d)] : ℤ × ℤ × ℤ → ℕ∞ :=
  fun d => Cardinal.toENat (Module.rank ℤ (X d))

theorem grk_eq_finrank (X : ℤ × ℤ × ℤ → Type u) [∀ d, AddCommGroup (X d)] (d : ℤ × ℤ × ℤ)
    [Module.Finite ℤ (X d)] : grk X d = Module.finrank ℤ (X d) := by
  show Cardinal.toENat (Module.rank ℤ (X d)) = _
  rw [← Module.finrank_eq_rank, Cardinal.toENat_nat]

namespace HogancampMellit

def q : ℤ × ℤ × ℤ := (2, 0, 0)

def t : ℤ × ℤ × ℤ := (-2, 0, 2)

def a : ℤ × ℤ × ℤ := (-2, 1, 0)

end HogancampMellit

def qatDeg (i j k : ℤ) : ℤ × ℤ × ℤ := (2 * i - 2 * j - 2 * k, j, 2 * k)

end TriplyGraded
