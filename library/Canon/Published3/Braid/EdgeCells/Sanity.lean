import Canon.Lemmas.Links3.Braid.EdgeCells
import Canon.Published3.Braid.EdgeCells

/-!
# Tests of the cells of pairs of points on the edges

* The lifted surface lies above the pairs `{x, y}`, and its logarithms are computed: for two
  punctures both are real.
* No configuration has a point at distance `0` from a puncture, and the base configuration is near
  the ends exactly for the scales `ε` from the distance of its points on.
* The classes of the triangle and of the rectangle have infinite order and do not depend on where
  the triangle and the rectangle are cut off.
-/

namespace Published3.LawrenceKrammer

open Braid AlgebraicTopology Set

variable {n : ℕ} {ε η : ℝ}

/-! ### The lifted surfaces -/

/-- Property. The lifted surface lies above the configurations `{x, y}`. -/
theorem proj_edgeSurface {a b : Fin (n - 1)} (z : edgePairs a b) {x y : Metric.closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) = z.1.1) (hy : (y : ℂ) = z.1.2) (hxP : (x : ℂ) ∉ punctures (standardPunctures n))
    (hyP : (y : ℂ) ∉ punctures (standardPunctures n)) (hxy : x ≠ y) :
    LKCover.proj _ (edgeSurface a b z) = PairConfig.mk _ x y hxP hyP hxy := by
  have h (d : ℂ) (x : ℝ) : handle d 1 x = x := by simp [handle]
  refine (congrFun ((LKCover.isCoveringMap_proj _).liftHomotopy_lifts (handles a b)
    (ContinuousMap.const _ (LKCover.base _)) (handles_zero a b)) (1, z)).trans ?_
  exact congrArg (Quotient.mk (swapSetoid (standardPunctures n))) (Subtype.ext (Prod.ext
    (Subtype.ext ((h _ _).trans hx.symm)) (Subtype.ext ((h _ _).trans hy.symm))))

/-- Value. The logarithm of `(x - y) ^ 2` on the lifted surface is `2 log (y - x)`, and the argument
of the product of the differences with the punctures is `(a + b + 2 - 2 n + 2 ⌈n / 2⌉) π`. -/
theorem edgeSurface_val {a b : Fin (n - 1)} (z : edgePairs a b) :
    (edgeSurface a b z).1.2.2 = (2 * Real.log (z.1.2 - z.1.1) : ℝ) ∧
      (edgeSurface a b z).1.2.1.im = (a + b + 2 - 2 * n + 2 * ((n + 1) / 2 : ℕ) : ℝ) * Real.pi :=
  (edgeSurface_logs z).symm

/-- Value. For two punctures both logarithms are real on the lifted surface. -/
theorem edgeSurface_two (z : edgePairs (n := 2) 0 0) :
    (edgeSurface 0 0 z).1.2.1.im = 0 ∧ (edgeSurface 0 0 z).1.2.2.im = 0 := by
  rw [(edgeSurface_val z).1, (edgeSurface_val z).2]
  norm_num

/-! ### The neighbourhood of the ends -/

/-- Value. At the scale `0` there is no configuration near the ends. -/
theorem nearEnds_zero (P : Finset (Metric.ball (0 : ℂ) 1)) : nearEnds P 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨x, y, hx, hy, hxy, rfl, h | ⟨p, hp, h | h⟩⟩
  · exact hxy (dist_le_zero.1 h)
  · exact hx ⟨p, hp, (dist_le_zero.1 h).symm⟩
  · exact hy ⟨p, hp, (dist_le_zero.1 h).symm⟩

/-- Value. Without punctures the base configuration, whose points are at distance `6 / 5`, is near
the ends at the scales from `6 / 5` on. -/
theorem base_mem_nearEnds_empty : PairConfig.base ∅ ∈ nearEnds ∅ ε ↔ 6 / 5 ≤ ε := by
  have hd : dist baseWest baseEast = 6 / 5 := by
    rw [dist_comm, Complex.dist_eq, show baseEast - baseWest = ((6 / 5 : ℝ) : ℂ) by
      apply Complex.ext <;> norm_num [baseEast, baseWest], Complex.norm_real]
    norm_num
  refine ⟨?_, fun h => ⟨_, _, _, _, _, rfl, Or.inl (hd.trans_le h)⟩⟩
  rintro ⟨x, y, hx, hy, hxy, h, hd' | ⟨p, hp, -⟩⟩
  · rcases Quotient.exact h with e | e
    · exact hd.symm.trans_le ((congrArg (fun w => dist (w.1 : ℂ) (w.2 : ℂ)) e).trans_le hd')
    · exact hd.symm.trans_le ((congrArg (fun w => dist (w.1 : ℂ) (w.2 : ℂ)) e).trans_le
        ((dist_comm _ _).trans_le hd'))
  · exact absurd hp (Finset.notMem_empty p)

/-- Property. The neighbourhood of the ends grows with the scale. -/
theorem nearEnds_mono (P : Finset (Metric.ball (0 : ℂ) 1)) (h : η ≤ ε) :
    nearEnds P η ⊆ nearEnds P ε := by
  rintro _ ⟨x, y, hx, hy, hxy, rfl, hd⟩
  exact ⟨x, y, hx, hy, hxy, rfl, hd.imp (fun hd => hd.trans h)
    fun ⟨p, hp, hd⟩ => ⟨p, hp, hd.imp (fun hd => hd.trans h) fun hd => hd.trans h⟩⟩

/-- Property. The lifted surface lies above the neighbourhood of the ends exactly at the pairs of
numbers within `ε` of each other or with a number within `ε` of a puncture. -/
theorem edgeSurface_mem_iff {a b : Fin (n - 1)} (z : edgePairs a b) :
    edgeSurface a b z ∈ above (standardPunctures n) (nearEnds _ ε) ↔ z.1.2 - z.1.1 ≤ ε ∨
      ∃ j : Fin n, |z.1.1 - standardCoord n j| ≤ ε ∨ |z.1.2 - standardCoord n j| ≤ ε :=
  ⟨fun h => realParts_edgeSurface z ▸ isNear_of_mem_above h, edgeSurface_mem_above z⟩

/-! ### The classes -/

/-- Property. The class of the triangle has infinite order. -/
theorem zsmul_edgeTriangle (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (k : ℤ) :
    k • edgeTriangle a hε = 0 ↔ k = 0 :=
  zsmul_edgeTriangle_eq_zero_iff a hε k

/-- Property. The class of the rectangle has infinite order. -/
theorem zsmul_edgeRectangle {a b : Fin (n - 1)} (hab : a < b)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (k : ℤ) : k • edgeRectangle hab hε = 0 ↔ k = 0 :=
  zsmul_edgeRectangle_eq_zero_iff hab hε k

/-- Property. The triangle may be cut off at any smaller distance `η` from its sides. -/
theorem edgeTriangle_eq (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3))
    (hη : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (h : η ≤ ε) :
    edgeTriangle a hε = relativeHomology.ofTriangle ℤ (convex_edgePairs a a) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a a)
      ⟨_, (triangle_mem a hη).1⟩ ⟨_, (triangle_mem a hη).2.1⟩ ⟨_, (triangle_mem a hη).2.2⟩ :=
  (ofTriangle_edgeSurface a hε hη h).symm

/-- Property. The rectangle may be cut off at any smaller distance `η` from its sides. -/
theorem edgeRectangle_eq {a b : Fin (n - 1)} (hab : a < b) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3))
    (hη : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (h : η ≤ ε) :
    edgeRectangle hab hε = relativeHomology.ofSquare ℤ (convex_edgePairs a b) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a b)
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).1 (mem_Ioo_standardCoord b hη).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).2 (mem_Ioo_standardCoord b hη).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).2 (mem_Ioo_standardCoord b hη).2⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).1 (mem_Ioo_standardCoord b hη).2⟩ :=
  (ofSquare_edgeSurface hab hε hη h).symm

end Published3.LawrenceKrammer
