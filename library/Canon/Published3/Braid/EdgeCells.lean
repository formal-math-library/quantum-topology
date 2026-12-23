import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.SingularHomology.AffineRelativeHomotopy
import Canon.Published3.Braid.RelativeCoverHomology
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cells of pairs of points on the edges between the punctures

The `n` standard punctures `p_0 < ⋯ < p_{n-1}` of the unit disc lie on the real axis.  For
`a = 0, …, n - 2` the edge `E_a` is the open segment from `p_a` to `p_{a+1}`.  The pairs of a point
of `E_a` and a point of `E_b` form a surface in the configuration space, an open triangle for
`a = b` and an open rectangle for `a < b`.  The surface has a lift to the covering space of the
Lawrence–Krammer representation that is reached from the base point along handles in the lower
half plane, and the lift has a class in the homology modulo the configurations with a point near a
puncture or with two points near each other.

## Main definitions

* `Published3.LawrenceKrammer.edgeSurface a b`: the lifted surface.
* `Published3.LawrenceKrammer.nearEnds P ε`: the configurations near the ends of the surfaces.
* `Published3.LawrenceKrammer.edgeTriangle a ε`: the class of the triangle.
* `Published3.LawrenceKrammer.edgeRectangle a b ε`: the class of the rectangle.
-/

open Braid AlgebraicTopology Set

namespace Published3.LawrenceKrammer

variable {n : ℕ}

/-- The pairs `(x, y)` of real numbers with `x < y`, for `x` strictly between the standard punctures
`p_a` and `p_{a+1}` and `y` strictly between `p_b` and `p_{b+1}`. -/
def edgePairs (a b : Fin (n - 1)) : Set (ℝ × ℝ) :=
  (Ioo (standardCoord n a) (standardCoord n (a + 1)) ×ˢ
    Ioo (standardCoord n b) (standardCoord n (b + 1))) ∩ {z | z.1 < z.2}

/-- These pairs form a convex set. -/
theorem convex_edgePairs (a b : Fin (n - 1)) : Convex ℝ (edgePairs a b) := by
  refine ((convex_Ioo _ _).prod (convex_Ioo _ _)).inter ?_
  have h : {z : ℝ × ℝ | z.1 < z.2} =
      (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioi 0 := by
    ext z
    simp
  rw [h]
  exact (convex_Ioi _).linear_preimage _

/-- The point at the time `s` on the straight handle from the point `d` to the real point `x`. -/
noncomputable def handle (d : ℂ) (s : unitInterval) (x : ℝ) : ℂ :=
  (1 - (s : ℝ) : ℝ) * d + ((s : ℝ) * x : ℝ)

/-- A handle from a point of the lower half of the disc to a point of an edge stays in the disc and
misses the punctures. -/
theorem handle_mem (a : Fin (n - 1)) {d : ℂ} (hd : ‖d‖ = 1) (hd' : d.im < 0) (s : unitInterval)
    {x : ℝ} (hx : x ∈ Ioo (standardCoord n a) (standardCoord n (a + 1))) :
    handle d s x ∈ Metric.closedBall (0 : ℂ) 1 ∧
      handle d s x ∉ punctures (standardPunctures n) := by
  have ha : (a : ℕ) + 1 < n := by omega
  have h1 := abs_lt.1 (abs_standardCoord_lt (Nat.lt_of_succ_lt ha))
  have h2 := abs_lt.1 (abs_standardCoord_lt ha)
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩
  · have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc ‖handle d s x‖ ≤ ‖((1 - (s : ℝ) : ℝ) : ℂ) * d‖ + ‖(((s : ℝ) * x : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = (1 - (s : ℝ)) + (s : ℝ) * |x| := by
        rw [norm_mul, hd, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_mul, abs_of_nonneg s.2.1]
      _ ≤ 1 := by nlinarith [s.2.1]
  · obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 h
    have him := congrArg Complex.im hj
    have hre := congrArg Complex.re hj
    simp [handle, hd'.ne] at him hre
    have hs : (s : ℝ) = 1 := by linarith
    rw [hs] at hre
    simp only [sub_self, zero_mul, one_mul, zero_add] at hre
    rw [← hre] at hx
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨h3, h4⟩ := hx
    rw [standardCoord, standardCoord, div_lt_div_iff_of_pos_right hn] at h3 h4
    have h5 : ((a : ℕ) : ℝ) < (j : ℕ) := by linarith
    have h6 : ((j : ℕ) : ℝ) < ((a : ℕ) : ℝ) + 1 := by push_cast at h4; linarith
    norm_cast at h5 h6
    omega

/-- A handle from the western base point to the left point of a pair stays to the left of the handle
from the eastern base point to the right point. -/
theorem re_handle_lt (s : unitInterval) {x y : ℝ} (h : x < y) :
    (handle baseWest s x).re < (handle baseEast s y).re := by
  simp only [handle, baseWest, baseEast, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rcases eq_or_lt_of_le s.2.1 with h0 | h0
  · rw [← h0]
    norm_num
  · nlinarith [s.2.2]

/-- The configuration `{α(s), β(s)}` of the points at the time `s` on the handles `α` from the
western base point to `x` and `β` from the eastern base point to `y`. -/
noncomputable def handles (a b : Fin (n - 1)) :
    C(unitInterval × edgePairs a b, PairConfig (standardPunctures n)) where
  toFun w := PairConfig.mk _
    ⟨handle baseWest w.1 w.2.1.1,
      (handle_mem a norm_baseWest (by norm_num [baseWest]) _ w.2.2.1.1).1⟩
    ⟨handle baseEast w.1 w.2.1.2,
      (handle_mem b norm_baseEast (by norm_num [baseEast]) _ w.2.2.1.2).1⟩
    (handle_mem a norm_baseWest (by norm_num [baseWest]) _ w.2.2.1.1).2
    (handle_mem b norm_baseEast (by norm_num [baseEast]) _ w.2.2.1.2).2
    fun h => (re_handle_lt w.1 w.2.2.2).ne
      (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) h)
  continuous_toFun := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    unfold handle
    fun_prop

/-- The handles start at the base point. -/
theorem handles_zero (a b : Fin (n - 1)) (z : edgePairs a b) :
    handles a b (0, z) = LKCover.proj _ (LKCover.base (standardPunctures n)) := by
  have h (d : ℂ) (x : ℝ) : handle d 0 x = d := by simp [handle]
  exact congrArg (Quotient.mk (swapSetoid (standardPunctures n)))
    (Subtype.ext (Prod.ext (Subtype.ext (h _ _)) (Subtype.ext (h _ _))))

/-- The lift to the covering space of the surface of the configurations `{x, y}` with `x` on the
edge `E_a` and `y` on the edge `E_b`, as a map of the set of the pairs `x < y` of such real numbers.
The pair `(x, y)` goes to the end of the lift of the path `{α, β}` that starts at the base point,
where `α` and `β` are the straight handles from the western base point to `x` and from the eastern
base point to `y`.

See more: bigelow-homological-definition-jones p.5
Convention: the case of configurations of two points, for any number of punctures; the tine edges are the straight edges `E_a` and `E_b`, and for `a = b`, where the source has no fork diagram, the pairs `x < y` of points of one edge are lifted in the same way. -/
noncomputable def edgeSurface (a b : Fin (n - 1)) :
    C(edgePairs a b, LKCover (standardPunctures n)) :=
  ((LKCover.isCoveringMap_proj _).liftHomotopy (handles a b)
    (ContinuousMap.const _ (LKCover.base _)) (handles_zero a b)).comp
      ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))

/-- The configurations `{x, y}` with a point at distance at most `ε` from a puncture or with the two
points at distance at most `ε` from each other. -/
def nearEnds (P : Finset (Metric.ball (0 : ℂ) 1)) (ε : ℝ) : Set (PairConfig P) :=
  {c | ∃ x y hx hy hxy, c = PairConfig.mk P x y hx hy hxy ∧
    (dist x y ≤ ε ∨ ∃ p ∈ P, dist (x : ℂ) p ≤ ε ∨ dist (y : ℂ) p ≤ ε)}

/-- Neighbouring standard punctures are at distance `2 / (n + 1)`. -/
theorem standardCoord_succ (j : ℕ) :
    standardCoord n (j + 1) = standardCoord n j + 2 / ((n : ℝ) + 1) := by
  rw [standardCoord, standardCoord, ← add_div]
  push_cast
  ring_nf

variable {ε : ℝ}

/-- The vertices of the triangle of the pairs of points of one edge, cut off near its sides, are
such pairs. -/
theorem triangle_mem (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    (standardCoord n a + ε, standardCoord n a + 2 * ε) ∈ edgePairs a a ∧
      (standardCoord n (a + 1) - 2 * ε, standardCoord n (a + 1) - ε) ∈ edgePairs a a ∧
      (standardCoord n a + ε, standardCoord n (a + 1) - ε) ∈ edgePairs a a := by
  have h := standardCoord_succ (n := n) a
  have h1 := hε.1
  have h2 := (lt_div_iff₀ three_pos).1 hε.2
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    simp only [mem_ofPred_eq, h] <;> linarith

/-- Points of two edges, the first edge to the left of the second, form a pair. -/
theorem mem_edgePairs_of_lt {a b : Fin (n - 1)} (hab : a < b) {x y : ℝ}
    (hx : x ∈ Ioo (standardCoord n a) (standardCoord n (a + 1)))
    (hy : y ∈ Ioo (standardCoord n b) (standardCoord n (b + 1))) : (x, y) ∈ edgePairs a b := by
  refine ⟨⟨hx, hy⟩, hx.2.trans_le (le_trans ?_ hy.1.le)⟩
  rw [standardCoord, standardCoord]
  gcongr
  exact Fin.lt_def.1 hab

/-- The points at the distance `ε` from the ends of an edge lie on the edge. -/
theorem mem_Ioo_standardCoord (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    standardCoord n a + ε ∈ Ioo (standardCoord n a) (standardCoord n (a + 1)) ∧
      standardCoord n (a + 1) - ε ∈ Ioo (standardCoord n a) (standardCoord n (a + 1)) := by
  have h := standardCoord_succ (n := n) a
  have h1 := hε.1
  have h2 := (lt_div_iff₀ three_pos).1 hε.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The class of the lifted triangle of the pairs `{x, y}` of points `x < y` of the edge `E_a`, in
the homology of the covering space modulo the part above the configurations that have a point within
`ε` of a puncture or two points within `ε` of each other.

See more: standard textbooks
Convention: the class is that of the part of the triangle outside this neighbourhood of its ends, with the vertices `(p_a + ε, p_a + 2 ε)`, `(p_{a+1} - 2 ε, p_{a+1} - ε)`, `(p_a + ε, p_{a+1} - ε)`, oriented by the coordinates `(x, y)`; `ε` is less than a third of the distance of two punctures. -/
noncomputable def edgeTriangle (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    RelativeHomology (standardPunctures n) (nearEnds _ ε) 2 :=
  (relativeDeckAction _ _ 2).asModuleEquiv.symm
    (relativeHomology.ofTriangle ℤ (convex_edgePairs a a) univ _ (subset_univ _) (edgeSurface a a)
      ⟨_, (triangle_mem a hε).1⟩ ⟨_, (triangle_mem a hε).2.1⟩ ⟨_, (triangle_mem a hε).2.2⟩)

/-- The class of the lifted rectangle of the pairs `{x, y}` with `x` on the edge `E_a` and `y` on
the edge `E_b`, for `a < b`, in the homology of the covering space modulo the part above the
configurations that have a point within `ε` of a puncture or two points within `ε` of each other,
for `ε` less than a third of the distance of two punctures.

See more: bigelow-braid-groups-linear p.5; bigelow-homological-definition-jones p.5
Convention: the fork diagram's lifted ball for the tine edges `E_a`, `E_b`, two points and any number of punctures, cut at distance `ε` from its ends, oriented by `(x, y)`, tine edges from left to right; homology modulo points near any puncture or each other, in the first source only near ends of tine edges. -/
noncomputable def edgeRectangle {a b : Fin (n - 1)} (hab : a < b)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    RelativeHomology (standardPunctures n) (nearEnds _ ε) 2 :=
  (relativeDeckAction _ _ 2).asModuleEquiv.symm
    (relativeHomology.ofSquare ℤ (convex_edgePairs a b) univ _ (subset_univ _) (edgeSurface a b)
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).1 (mem_Ioo_standardCoord b hε).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).2 (mem_Ioo_standardCoord b hε).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).2 (mem_Ioo_standardCoord b hε).2⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).1 (mem_Ioo_standardCoord b hε).2⟩)

end Published3.LawrenceKrammer
