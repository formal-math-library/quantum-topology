import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cube and the bump of the local models of skein relations

The local models of skein relations are subsets of the open cube `(-1,1)³` of space. The arcs in
them are straight near the sides of the cube and are bent near its centre by one smooth bump.
-/

noncomputable section

open scoped ContDiff

namespace Canon.Skein

/-- The open cube `(-1,1)³`, in which the local models are compared. -/
def modelBox : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| < 1}

/-- The closed cube `[-1,1]³`, outside which the graphs of a local relation are equal. -/
def closedBox : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i, |p i| ≤ 1}

/-- A bump of the squared distance: positive below `1/4` and zero from `1/4` on. -/
def bend (s : ℝ) : ℝ := Real.smoothTransition (1 - 4 * s) / 16

lemma bend_eq_zero {s : ℝ} (hs : 1 / 4 ≤ s) : bend s = 0 := by
  simp [bend, Real.smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith)]

lemma bend_pos {s : ℝ} (hs : s < 1 / 4) : 0 < bend s :=
  div_pos (Real.smoothTransition.pos_of_pos (by linarith)) (by norm_num)

lemma bend_nonneg (s : ℝ) : 0 ≤ bend s :=
  div_nonneg (Real.smoothTransition.nonneg _) (by norm_num)

lemma bend_le (s : ℝ) : bend s ≤ 1 / 16 :=
  div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (by norm_num)

@[fun_prop]
lemma continuous_bend : Continuous bend :=
  (Real.smoothTransition.continuous.comp (by fun_prop)).div_const _

lemma contDiff_bend : ContDiff ℝ ∞ bend :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).div_const _

end Canon.Skein
