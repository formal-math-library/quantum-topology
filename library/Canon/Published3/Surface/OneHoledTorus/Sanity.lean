/-
Tests for the one-holed torus.
-/
import Canon.Published3.Surface.OneHoledTorus
import Canon.Lemmas.Links3.Surface.TorusHole
import Canon.Lemmas.Topology.LowSpheres
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Tests for `Published3.oneHoledTorus`

* It is a surface of genus one with one boundary circle and without punctures, and has no other
  type; in particular it is neither a disc nor a closed torus.
* In the angles of the two factors the hole is the square of the points with both angles between
  `-π / 3` and `π / 3`.
* It is homeomorphic to the torus with a round hole of `InstantonFloer.torusWithHole`.
-/

namespace Published3

namespace OneHoledTorusSanity

/-- Property of the source: the one-holed torus is a compact connected orientable surface of genus
one with one boundary circle.  It has no other type, so it is neither a disc nor a closed torus. -/
theorem isOfType_oneHoledTorus_iff (g n p : ℕ) :
    Surface.IsOfType oneHoledTorus g n p ↔ g = 1 ∧ n = 1 ∧ p = 0 :=
  Surface.isOfType_iff_of_isOfType isOfType_compl_ball_one

/-- Value: in angles between `-π` and `π` the hole is the square `|s| < π / 3`, `|t| < π / 3`. -/
theorem exp_mem_oneHoledTorus_iff {s t : ℝ} (hs : |s| ≤ Real.pi) (ht : |t| ≤ Real.pi) :
    (Circle.exp s, Circle.exp t) ∈ oneHoledTorus ↔ Real.pi / 3 ≤ |s| ∨ Real.pi / 3 ≤ |t| := by
  rw [oneHoledTorus, Set.mem_compl_iff, Metric.mem_ball, Prod.dist_eq, max_lt_iff, not_and_or]
  exact or_congr (not_lt.trans (one_le_dist_exp_one_iff hs))
    (not_lt.trans (one_le_dist_exp_one_iff ht))

/-- Property: the boundary of the one-holed torus in the torus is a circle. -/
theorem nonempty_frontier_homeomorph : Nonempty (frontier oneHoledTorus ≃ₜ Circle) := by
  obtain ⟨e⟩ := nonempty_frontier_ball_one_homeomorph
  rw [oneHoledTorus, frontier_compl]
  exact ⟨e.trans Circle.homeomorphSphere.symm⟩

/-- Property: removing a round disc instead of a square gives a homeomorphic surface. -/
theorem nonempty_homeomorph_torusWithHole :
    Nonempty (oneHoledTorus ≃ₜ InstantonFloer.torusWithHole) :=
  Surface.nonempty_homeomorph_of_isOfType isOfType_compl_ball_one isOfType_torusWithHole

end OneHoledTorusSanity

end Published3
