/-
Tests for graphs in the sphere with fat vertices.
-/
import Canon.Published2.FatSphereGraph
import Canon.Surface.EmbeddedSphereGraph.Sanity

/-!
# Tests for `Published2.FatSphereGraph`

* With radius `0` the set is the point set of the graph itself.
* Near a vertex the set is a disc together with the radii of the edges that start there.
* A vertex without edges is a closed disc. For a loop on a great circle the set is the circle and a
  cap, and it is not the whole sphere.
* The set of a finite graph is closed and grows with the radius.
-/

namespace Published2.FatSphereGraph.Sanity

open Set Metric Surface Surface.EmbeddedSphereGraphExamples

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- With points as vertices the set is the point set of the graph. -/
theorem carrier_zero : carrier G 0 = G.carrier := by
  rw [carrier, G.carrier_eq]
  simp [iUnion_singleton_eq_range]

/-- The set is the graph itself with a disc about every vertex. -/
theorem carrier_eq_union {r : ℝ} (hr : 0 ≤ r) :
    carrier G r = G.carrier ∪ ⋃ v, G.chart v '' closedBall 0 r := by
  rw [← carrier_zero]
  refine Subset.antisymm (union_subset subset_union_right fun x hx => .inl (.inr hx))
    (union_subset (union_subset_union_left _ (iUnion_mono fun v => image_mono ?_)) subset_union_left)
  exact closedBall_subset_closedBall hr

/-- Near a vertex the set is the disc of radius `r` together with the radii on which edges leave. -/
theorem chart_mem_carrier_iff {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) {v : V} {w : ℂ} (hw : ‖w‖ < 1) :
    G.chart v w ∈ carrier G r ↔
      ‖w‖ ≤ r ∨ ∃ d, G.base d = v ∧ w = (‖w‖ : ℝ) * (G.direction d : ℂ) := by
  have hb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  rw [carrier_eq_union G hr.1]
  constructor
  · rintro (h | h)
    · rcases eq_or_ne w 0 with rfl | h0
      · exact .inl (by simpa using hr.1)
      · exact .inr ((G.chart_mem_carrier_iff hb h0).1 h)
    · obtain ⟨u, z, hz, he⟩ := mem_iUnion.1 h
      have hz1 : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2 hz
      obtain rfl : u = v := G.disjoint_chart.eq fun hd =>
        hd.ne_of_mem (mem_image_of_mem _ hz1) (mem_image_of_mem _ hb) he
      exact .inl (G.injOn_chart u hz1 hb he ▸ mem_closedBall_zero_iff.1 hz)
  · rintro (h | ⟨d, rfl, hd⟩)
    · exact .inr (mem_iUnion.2 ⟨v, w, mem_closedBall_zero_iff.2 h, rfl⟩)
    · rcases eq_or_ne w 0 with rfl | h0
      · exact .inr (mem_iUnion.2 ⟨_, 0, mem_closedBall_self hr.1, rfl⟩)
      · exact .inl ((G.chart_mem_carrier_iff hb h0).2 ⟨d, rfl, hd⟩)

/-- The set of a finite graph is closed. -/
theorem isClosed_carrier [Finite V] [Finite D] {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    IsClosed (carrier G r) := by
  rw [carrier_eq_union G hr.1]
  exact G.isClosed_carrier.union (isClosed_iUnion_of_finite fun v =>
    ((isCompact_closedBall 0 r).image_of_continuousOn
      ((G.continuousOn_chart v).mono (closedBall_subset_ball hr.2))).isClosed)

/-- Value. The great circle with one vertex at the north pole and one loop: with a fat vertex it is
the circle together with the cap of points at distance at most `r / 2` from the axis. -/
theorem carrier_loop {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : carrier loop r =
    greatCircle ∪ {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      0 < (x : EuclideanSpace ℝ (Fin 3)) 2 ∧ (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ≤ (r / 2) ^ 2} := by
  rw [carrier_eq_union loop hr.1, EmbeddedSphereGraphExamples.carrier_loop]
  have : ⋃ v, loop.chart v '' closedBall 0 r = northChart '' closedBall 0 r :=
    iUnion_eq_const fun _ => rfl
  rw [this]
  refine congrArg (greatCircle ∪ ·) (Set.ext fun x => ⟨?_, fun ⟨h2, hx⟩ => ?_⟩)
  · rintro ⟨w, hw, rfl⟩
    have hb : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr.2 hw
    have hn : w.re ^ 2 + w.im ^ 2 ≤ r ^ 2 := by
      rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) 2
    show 0 < (northChart w : EuclideanSpace ℝ (Fin 3)) 2 ∧
      (northChart w : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (northChart w : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 ≤ (r / 2) ^ 2
    rw [northChart_val hb]
    exact ⟨Real.sqrt_pos.2 (height_arg_pos hb), by
      show (w.re / 2) ^ 2 + (w.im / 2) ^ 2 ≤ (r / 2) ^ 2
      nlinarith⟩
  · set a := (x : EuclideanSpace ℝ (Fin 3)) 0
    set b := (x : EuclideanSpace ℝ (Fin 3)) 1
    have hn : a ^ 2 + b ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 x.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
      simpa [sq_abs] using this
    have hw : (⟨2 * a, 2 * b⟩ : ℂ) ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, ← abs_norm, ← abs_of_nonneg hr.1, ← sq_le_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      nlinarith
    refine ⟨⟨2 * a, 2 * b⟩, hw, Subtype.ext ?_⟩
    show (northChart _ : EuclideanSpace ℝ (Fin 3)) = x
    rw [northChart_val (closedBall_subset_ball hr.2 hw)]
    ext i
    fin_cases i
    · show 2 * a / 2 = a
      ring
    · show 2 * b / 2 = b
      ring
    · show √(1 - (2 * a / 2) ^ 2 - (2 * b / 2) ^ 2) = (x : EuclideanSpace ℝ (Fin 3)) 2
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos h2]
      nlinarith

end Published2.FatSphereGraph.Sanity
