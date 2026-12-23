/-
Tests for the square cycle of the torus of dimension two.
-/
import Canon.Lemmas.Links2.FlatTorus.AffineSimplex
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Published2.FlatTorus.Orientation
import Canon.Published2.FlatTorus.SquareCycle
import Mathlib.Tactic.NormNum

/-!
# Tests for the square cycle of the torus

The coefficient of the upper triangle; the chain is a cycle, and a fundamental cycle for the
standard orientation, which none of its other multiples is.
-/

namespace Published2.FlatTorus.SquareCycleSanity

open AlgebraicTopology Manifold

/-- Link. It is the chain that the lemmas of the library use. -/
theorem squareCycle_eq : squareCycle = Manifold.FlatTorus.fundamentalCycle :=
  rfl

/-- The lower and the upper triangle are different singular simplices of the torus: they differ at
the midpoints of the edges from the first vertex to the second. -/
private theorem lower_ne_upper :
    SingularSimplex.tri (Manifold.FlatTorus.projMap 2) !₂[0, 0] !₂[1, 0] !₂[1, 1] ≠
      SingularSimplex.tri (Manifold.FlatTorus.projMap 2) !₂[0, 0] !₂[0, 1] !₂[1, 1] := by
  intro h
  obtain ⟨m, hm⟩ := exists_int_of_affineSimplex_eq h (s := ![1 / 2, 1 / 2, 0])
    (fun i => by fin_cases i <;> simp) (by norm_num [Fin.sum_univ_succ]) 1
  have h₁ : (1 : ℝ) = 2 * m := by
    simp [Fin.sum_univ_three] at hm
    linarith
  have h₂ : (1 : ℤ) = 2 * m := by exact_mod_cast h₁
  omega

/-- Value. The upper triangle has the coefficient `-1`. -/
theorem squareCycle_upper :
    squareCycle (SingularSimplex.tri (Manifold.FlatTorus.projMap 2) !₂[0, 0] !₂[0, 1] !₂[1, 1]) =
      -1 := by
  refine (Finsupp.sub_apply _ _ _).trans ?_
  exact (congrArg₂ _ (Finsupp.single_eq_of_ne lower_ne_upper.symm) Finsupp.single_eq_same).trans
    (zero_sub 1)

/-- Property. The square cycle is a cycle. -/
theorem singularChainBoundary_squareCycle :
    singularChainBoundary (Manifold.FlatTorus 2) 2 squareCycle = 0 :=
  Manifold.FlatTorus.singularChainBoundary_fundamentalCycle

/-- Property. The square cycle represents the fundamental class of the torus with its standard
orientation, and no other multiple of it does. -/
theorem isFundamentalCycle_zsmul_squareCycle_iff (n : ℤ) :
    IsFundamentalCycle (orientation 2) (n • squareCycle) ↔ n = 1 :=
  Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle.zsmul_iff
    (x := 0) BoundarylessManifold.isInteriorPoint

end Published2.FlatTorus.SquareCycleSanity
