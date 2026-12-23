import Canon.Manifold.Morse
import Canon.Published2.BirthDeath.Singularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Framed critical points

In a framed function every critical point comes with a frame of the negative directions of the
Hessian. At a birth–death singularity one more vector orients the kernel of the Hessian, so that
frames can vary continuously when two critical points meet.

## Main definitions

* `Published2.FramedFunction.IsFramedMorsePoint`: a framed non-degenerate critical point.
* `Published2.FramedFunction.IsFramedBirthDeathPoint`: a framed birth–death singularity.
* `Published2.FramedFunction.IsFramedPoint`: one of the two, a critical point of a framed function.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published2.FramedFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (f : M → ℝ)
  (p : M)

/-- The third derivative at `p` of the function `f` along a straight line of the preferred chart,
in the direction `w`. -/
noncomputable def thirdDerivative (w : E) : ℝ :=
  iteratedDeriv 3 (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • w))) 0

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The tangent vectors `v₁, …, v_k` **frame the non-degenerate critical point** `p` of the function
`f`: this point has the index `k`, and the Hessian `D` of `f` at `p` has the values `D(vᵢ, vᵢ) = -2`
and `D(vᵢ, vⱼ) = 0` for `i ≠ j`.

See more: lurie-classification-tft-cobordism-hypothesis p.72
See more: standard textbooks -/
def IsFramedMorsePoint {k : ℕ} (v : Fin k → TangentSpace I p) : Prop :=
  IsNondegenerateCriticalPointB I f p ∧ morseIndexB I f p = k ∧
    ∀ i j, chartHessianB I f p (v i) (v j) = if i = j then -2 else 0

/-- The tangent vectors `v₁, …, vₘ₊₁` **frame the birth–death singularity** of the function `f` at
the point `p`: this singularity has the index `m`, the Hessian `D` of `f` at `p` has the values
`D(vᵢ, vᵢ) = -2` and `D(vᵢ, vⱼ) = 0` for different `i, j ≤ m`, and the last vector lies in the
kernel of `D` and points to the side on which the cubic term of `f` is positive.  The first `m`
vectors are the ones that Lurie asks for at every critical point of index `m`; the last one is the
vector `λ⁺` of Eliashberg and Mishachev.

See more: lurie-classification-tft-cobordism-hypothesis p.72
See more: eliashberg-mishachev-framed-functions p.4
See more: standard textbooks
Convention: no metric is used: the first `m` vectors are orthonormal for `-D / 2`, as in the normal form, and the length of the last one is free. The third derivative is read in the preferred chart; on the kernel of `D` every chart gives the same value. -/
def IsFramedBirthDeathPoint {m : ℕ} (v : Fin (m + 1) → TangentSpace I p) : Prop :=
  BirthDeath.IsSingularity I f p m ∧
    (∀ i j : Fin m, chartHessianB I f p (v i.castSucc) (v j.castSucc) = if i = j then -2 else 0) ∧
    (∀ w, chartHessianB I f p (v (Fin.last m)) w = 0) ∧
    0 < thirdDerivative I f p (v (Fin.last m))

/-- The tangent vectors `v₁, …, v_k` **frame the critical point** `p` of the function `f`, as they
do at every critical point of a framed function: the point is a non-degenerate critical point or a
birth–death singularity, framed by these vectors. So `k` is the index of a non-degenerate critical
point, and the larger one of the two indices that meet at a birth–death singularity.

See more: lurie-classification-tft-cobordism-hypothesis p.72
See more: eliashberg-mishachev-framed-functions p.4
See more: standard textbooks -/
def IsFramedPoint : ∀ {k : ℕ}, (Fin k → TangentSpace I p) → Prop
  | 0, v => IsFramedMorsePoint I f p v
  | _ + 1, v => IsFramedMorsePoint I f p v ∨ IsFramedBirthDeathPoint I f p v

end Published2.FramedFunction
