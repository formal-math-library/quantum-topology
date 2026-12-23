import Canon.Skein.WRT.SolidTorus
import Canon.Skein.Algebra.Filtration
import Canon.Skein.Stated.MarkedSurface
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Germ.Basic


noncomputable section

open Set

namespace SO3Evaluation

/-- The set `U` of `SO(3)` evaluation points: the complex numbers that are primitive `2p`-th roots
of unity for some odd `p ≥ 3`. These are the numbers `e^{πis/p}` with `p > 1` odd and `s` prime to
`2p` (`SO3Evaluation.mem_points_iff_exists_exp`). -/
def points : Set ℂ := {A | ∃ p : ℕ, Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p)}

abbrev AEFunctions : Type := (Filter.cofinite : Filter points).Germ ℂ

def ratFunc (R : RatFunc ℚ) : AEFunctions :=
  ↑(fun γ : points => R.eval (algebraMap ℚ ℂ) (γ : ℂ))

def order (γ : points) : ℕ := orderOf (γ : ℂ) / 2

def orderZPow (j : ℤ) : AEFunctions := ↑(fun γ : points => (order γ : ℂ) ^ j)

end SO3Evaluation

def curveArcIntersection {F : Type*} [TopologicalSpace F] (γ : C(Circle, F))
    (e : C(Ioo (0 : ℝ) 1, F)) : ℕ∞ :=
  ⨅ (γ' : C(Circle, F)) (_ : SimpleCurveSystem.IsotopicRel ∅ (range γ) (range γ')),
    (e ⁻¹' range γ').encard

namespace FiniteTypeSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓝 : ModelWithCorners ℝ E H) (g : ℕ) (v : ClosedSurface g)
  [ChartedSpace H (FiniteTypeSurface g {v})]

def preferredHandleBlock : Fin 8 → Fin 4 → ℤ :=
  ![![1, 1, 0, 1], ![1, 0, 1, 1], ![1, 1, 2, 3], ![3, 3, 2, 1], ![3, 2, 1, 1], ![3, 3, 2, 3],
    ![2, 2, 2, 2], ![0, 0, 0, 0]]

inductive PQCurve (g : ℕ) : Type
  | a (i : Fin g) | b (i : Fin g) | c (i : Fin (g - 1)) | e (i : Fin (g - 1))
  | h (i : Fin (g - 1)) | s (i : Fin (g - 1)) | boundary
  deriving DecidableEq

def blockOrder (hg : 2 ≤ g) : List (PQCurve g) :=
  [.a ⟨0, by omega⟩, .b ⟨0, by omega⟩, .e ⟨0, by omega⟩, .s ⟨0, by omega⟩, .h ⟨0, by omega⟩] ++
    (List.finRange (g - 2)).flatMap (fun j => have := j.isLt
      [.a ⟨j + 1, by omega⟩, .b ⟨j + 1, by omega⟩, .e ⟨j + 1, by omega⟩, .s ⟨j + 1, by omega⟩,
        .h ⟨j + 1, by omega⟩, .c ⟨j, by omega⟩]) ++
    [.a ⟨g - 1, by omega⟩, .b ⟨g - 1, by omega⟩, .c ⟨g - 2, by omega⟩, .boundary]

end FiniteTypeSurface
