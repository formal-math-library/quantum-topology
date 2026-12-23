/-
The circles of the two diagrams of the holed shell, in the plane.
-/
import Canon.Sutured.Models.HoledShell.Flow
import Canon.Sutured.Models.HoledShell.Regions

/-!
# The circles in the holed plane

The circles of a modest twist lie in the holed plane away from its ends: one is around the
origin and at distance at least `1/2` from `1`, the other around `1` within the disc of radius
`2/5`.  Without the circles every component reaches an end.  The round circle `|w| = e^b` and the
circle `|w - 1| = 1/4` are admissible together with the circles of the twist `(-2, 0, -3/10)`,
which they cross transversally.

## Main results

* `Sutured.HoledShell.exists_endZone_of_isModest`.
* `Sutured.HoledShell.isAdmissibleDiagram_planar`, `Sutured.HoledShell.transverse_planar`.
-/

open scoped Topology
open Set Complex

noncomputable section

namespace Sutured.HoledShell

open Shell (logRadius cosArg graphCircle)

/-- The coordinate about the centre of the hole, in which the small circles are graph circles. -/
def holeChart : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).trans (Homeomorph.addLeft 1)

theorem holeChart_apply (z : ℂ) : holeChart z = 1 + 1 / 4 * z := rfl

theorem norm_holeChart_sub_one (z : ℂ) : ‖holeChart z - 1‖ = ‖z‖ / 4 := by
  rw [holeChart_apply, add_sub_cancel_left, norm_mul]
  norm_num
  ring

/-- Near points in the coordinate are points of the holed plane. -/
theorem holeChart_mem_holedPlane {z : ℂ} (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ ≤ 8 / 5) :
    holeChart z ∈ holedPlane := by
  have h := norm_holeChart_sub_one z
  refine ⟨fun h0 => ?_, by linarith⟩
  rw [h0, zero_sub, norm_neg, norm_one] at h
  linarith

/-- The coordinate of a point. -/
theorem holeChart_coord (y : ℂ) :
    holeChart (4 * (y - 1)) = y ∧ ‖4 * (y - 1)‖ = 4 * ‖y - 1‖ := by
  refine ⟨by rw [holeChart_apply]; ring, ?_⟩
  rw [norm_mul]
  norm_num

/-- A twist whose circles stay in the middle of the holed plane. -/
def IsModest (T : Twist) : Prop := IsAdapted T ∧ |T.slope| + |T.const| ≤ 2

theorem circleMap_one (T : Twist) (u : Circle) :
    circleMap T 1 u = holeChart (graphCircle T.small 0 u) := by
  simp [circleMap, holeChart_apply, Complex.real_smul]

theorem mem_range_graphCircle_iff (a b : ℝ) (w : ℂ) :
    w ∈ range (graphCircle a b) ↔ w ≠ 0 ∧ offset a b w = 0 := by
  rw [Shell.range_graphCircle, mem_ofPred_eq, offset, sub_eq_zero]

theorem mem_circleSet_circleMap {T : Twist} {w : ℂ} :
    w ∈ Manifold3.circleSet (circleMap T) ↔ (w ≠ 0 ∧ offset T.slope T.const w = 0) ∨
      ∃ z : ℂ, z ≠ 0 ∧ offset T.small 0 z = 0 ∧ holeChart z = w := by
  rw [Manifold3.mem_circleSet, Fin.exists_fin_two]
  refine or_congr (mem_range_graphCircle_iff _ _ _) ?_
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, Shell.graphCircle_ne_zero _ _ u,
      ((mem_range_graphCircle_iff _ _ _).1 (mem_range_self u)).2, (circleMap_one T u).symm⟩
  · rintro ⟨z, hz, hoff, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_range_graphCircle_iff T.small 0 z).2 ⟨hz, hoff⟩
    exact ⟨u, circleMap_one T u⟩

theorem exp_two_lt_eight : Real.exp 2 < 8 ∧ (2 : ℝ) ≤ Real.exp 1 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨?_, by linarith⟩
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1]

theorem exp_three_tenths {x : ℝ} (h : |x| ≤ 3 / 10) :
    7 / 10 ≤ Real.exp x ∧ Real.exp x ≤ 10 / 7 := by
  refine ⟨by linarith [Real.add_one_le_exp x, (abs_le.1 h).1], ?_⟩
  have hn : 7 / 10 ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x), (abs_le.1 h).2]
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos x]

/-- The small circle is close to the unit circle of its coordinate. -/
theorem norm_of_small {T : Twist} (hT : IsModest T) {z : ℂ} (hz : z ≠ 0)
    (h : offset T.small 0 z = 0) : 7 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 / 7 := by
  have hl : |Real.log ‖z‖| ≤ 3 / 10 := by
    rw [offset, sub_eq_zero, add_zero, logRadius] at h
    rw [h, abs_mul]
    calc |T.small| * |cosArg z| ≤ 3 / 10 * 1 :=
          mul_le_mul hT.1.2 (Shell.abs_cosArg_le z) (abs_nonneg _) (by norm_num)
      _ = 3 / 10 := by norm_num
  have := exp_three_tenths hl
  rwa [Real.exp_log (norm_pos_iff.2 hz)] at this

/-- The circle around the origin stays away from the hole and from the ends. -/
theorem norm_of_large {T : Twist} (hT : IsModest T) {w : ℂ} (hw : w ≠ 0)
    (h : offset T.slope T.const w = 0) :
    1 / 2 ≤ ‖w - 1‖ ∧ 1 / 8 < ‖w‖ ∧ ‖w‖ < 8 := by
  obtain ⟨u, rfl⟩ := (mem_range_graphCircle_iff _ _ _).2 ⟨hw, h⟩
  refine ⟨hT.1.1 u, ?_⟩
  rw [Shell.norm_graphCircle]
  have hre : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  have hl : |T.slope * (u : ℂ).re + T.const| ≤ 2 := by
    refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans hT.2)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hre
  have h8 := exp_two_lt_eight.1
  refine ⟨lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (abs_le.1 hl).1),
    (Real.exp_le_exp.2 (abs_le.1 hl).2).trans_lt h8⟩
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 2) h8

/-- A circle avoids the hole and the ends. -/
theorem circleMap_mem_holedPlane {T : Twist} (hT : IsModest T) (i : Fin 2) (u : Circle) :
    circleMap T i u ∈ holedPlane \ endZone := by
  have hm : circleMap T i u ∈ Manifold3.circleSet (circleMap T) :=
    Manifold3.mem_circleSet.2 ⟨i, u, rfl⟩
  rcases mem_circleSet_circleMap.1 hm with ⟨hw, h⟩ | ⟨z, hz, h, he⟩
  · obtain ⟨h1, h2, h3⟩ := norm_of_large hT hw h
    exact ⟨⟨hw, by linarith⟩, fun h' => by rcases h' with h' | h' | h' <;> linarith⟩
  · obtain ⟨h1, h2⟩ := norm_of_small hT hz h
    have hn := norm_holeChart_sub_one z
    rw [← he]
    refine ⟨holeChart_mem_holedPlane (by linarith) (by linarith), fun h' => ?_⟩
    have h3 := norm_sub_norm_le (1 : ℂ) (1 - holeChart z)
    have h4 := norm_sub_norm_le (holeChart z) 1
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h3
    rw [norm_one] at h4
    rcases h' with h' | h' | h' <;> linarith

/-- The wedge of the outer circles of two twists, without the disc around the hole. -/
def outerWedge (T T' : Twist) (σ τ : ℝ) : Set ℂ :=
  wedge (T.slope, T.const) (T'.slope, T'.const) σ τ \ Metric.ball 1 (2 / 5)

/-- Points outside the disc and off the circles lie in such a wedge. -/
theorem exists_mem_outerWedge {T T' : Twist} {y : ℂ}
    (hy : y ∈ holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T')))
    (hfar : 2 / 5 ≤ ‖y - 1‖) :
    ∃ σ τ : ℝ, σ ^ 2 = 1 ∧ τ ^ 2 = 1 ∧ y ∈ outerWedge T T' σ τ ∧ (T = T' → σ = τ) := by
  classical
  set x := offset T.slope T.const y
  set x' := offset T'.slope T'.const y
  have hne : x ≠ 0 := fun h => hy.2 (Or.inl (mem_circleSet_circleMap.2 (Or.inl ⟨hy.1.1, h⟩)))
  have hne' : x' ≠ 0 := fun h => hy.2 (Or.inr (mem_circleSet_circleMap.2 (Or.inl ⟨hy.1.1, h⟩)))
  have key : ∀ r : ℝ, r ≠ 0 → ((r / |r|) ^ 2 = 1 ∧ 0 < r / |r| * r) := fun r hr => by
    refine ⟨by rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hr)], ?_⟩
    rw [div_mul_eq_mul_div, ← abs_mul_self, abs_mul, mul_div_cancel_right₀ _ (abs_ne_zero.2 hr)]
    exact abs_pos.2 hr
  refine ⟨_, _, (key x hne).1, (key x' hne').1, ⟨⟨hy.1.1, (key x hne).2, (key x' hne').2⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact not_lt.2 hfar
  · rintro rfl
    rfl

/-- The outer wedges miss the circles. -/
theorem outerWedge_subset {T T' : Twist} (hT : IsModest T) (hT' : IsModest T') (σ τ : ℝ) :
    outerWedge T T' σ τ ⊆ holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T')) := by
  rintro w ⟨⟨hw, h1, h2⟩, hball⟩
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hball
  refine ⟨⟨hw, by linarith⟩, ?_⟩
  rintro (h | h) <;> rcases mem_circleSet_circleMap.1 h with ⟨-, h0⟩ | ⟨z, hz, h0, rfl⟩
  · rw [h0, mul_zero] at h1; exact lt_irrefl _ h1
  · linarith [norm_of_small hT hz h0, norm_holeChart_sub_one z]
  · rw [h0, mul_zero] at h2; exact lt_irrefl _ h2
  · linarith [norm_of_small hT' hz h0, norm_holeChart_sub_one z]

/-- The outer wedges are connected when the wedges are. -/
theorem isPreconnected_outerWedge {T T' : Twist} (hT : IsModest T) (hT' : IsModest T') {σ τ : ℝ}
    (hW : IsPreconnected (wedge (T.slope, T.const) (T'.slope, T'.const) σ τ)) :
    IsPreconnected (outerWedge T T' σ τ) := by
  refine isPreconnected_wedge_sdiff hW (by norm_num) fun w hw => ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hw0 : w ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one] at hw
    linarith
  exact ⟨hw0, fun h => by linarith [norm_of_large hT hw0 h],
    fun h => by linarith [norm_of_large hT' hw0 h]⟩

/-- The far point and the point near the origin lie in the equal-sided outer wedges. -/
theorem exists_endZone_mem_outerWedge {T T' : Twist} (hT : IsModest T) (hT' : IsModest T') {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ∃ q ∈ endZone, q ∈ outerWedge T T' σ σ := by
  have h9 : 2 < Real.log 9 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith [exp_two_lt_eight.1])
  have hs : ∀ (S : Twist), IsModest S → ∀ c : ℝ, |c| ≤ 1 → |S.slope * c + S.const| ≤ 2 :=
    fun S hS c hc => by
      refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans hS.2)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hc
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · refine ⟨((9 : ℝ) : ℂ), Or.inr (Or.inl ?_), ⟨by norm_num, ?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real]; norm_num
    · simp only [offset, logRadius, Complex.norm_real, one_mul]
      norm_num
      linarith [le_abs_self (T.slope * cosArg (9 : ℂ) + T.const),
        hs T hT _ (Shell.abs_cosArg_le (9 : ℂ))]
    · simp only [offset, logRadius, Complex.norm_real, one_mul]
      norm_num
      linarith [le_abs_self (T'.slope * cosArg (9 : ℂ) + T'.const),
        hs T' hT' _ (Shell.abs_cosArg_le (9 : ℂ))]
    · rw [Metric.mem_ball, dist_eq_norm]
      norm_num
  · refine ⟨((1 / 9 : ℝ) : ℂ), Or.inl ?_, ⟨by norm_num, ?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real]; norm_num
    · simp only [offset, logRadius, Complex.norm_real, neg_mul, one_mul]
      norm_num
      linarith [neg_le_abs (T.slope * cosArg (1 / 9 : ℂ) + T.const),
        show Real.log (1 / 9) = -Real.log 9 by rw [one_div, Real.log_inv],
        hs T hT _ (Shell.abs_cosArg_le (1 / 9 : ℂ))]
    · simp only [offset, logRadius, Complex.norm_real, neg_mul, one_mul]
      norm_num
      linarith [neg_le_abs (T'.slope * cosArg (1 / 9 : ℂ) + T'.const),
        show Real.log (1 / 9) = -Real.log 9 by rw [one_div, Real.log_inv],
        hs T' hT' _ (Shell.abs_cosArg_le (1 / 9 : ℂ))]
    · rw [Metric.mem_ball, dist_eq_norm]
      norm_num

theorem offset_smul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (a b : ℝ) :
    offset a b (r * z) = Real.log r + offset a b z := by
  rw [offset, offset, Shell.logRadius_smul hr hz, Shell.cosArg_smul hr]
  ring

/-- Moving radially about the hole, away from both small circles, up to the radius `r`. -/
theorem exists_radial {T T' : Twist} (hT : IsModest T) (hT' : IsModest T') {z : ℂ}
    (h1 : 1 / 2 < ‖z‖) (h2 : ‖z‖ ≤ 8 / 5) {σ r : ℝ}
    (ho : 0 < σ * offset T.small 0 z) (ho' : 0 < σ * offset T'.small 0 z)
    (hr1 : 1 / 2 < r) (hr2 : r ≤ 8 / 5) (hdir : 0 ≤ σ * (r - ‖z‖)) :
    ∃ w ∈ connectedComponentIn (holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T'))) (holeChart z), ‖w - 1‖ = r / 4 := by
  have hn : 0 < ‖z‖ := by linarith
  set g : ℝ → ℂ := fun t => holeChart (((t / ‖z‖ : ℝ) : ℂ) * z)
  have hgn : ∀ t, 0 ≤ t → ‖g t - 1‖ = t / 4 := fun t ht => by
    rw [norm_holeChart_sub_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg ht hn.le), div_mul_cancel₀ _ hn.ne']
  have hsub : ∀ t ∈ uIcc ‖z‖ r, g t ∈ holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T')) := by
    intro t ht
    have ht1 : 1 / 2 < t := (lt_min h1 hr1).trans_le ht.1
    have ht2 : t ≤ 8 / 5 := ht.2.trans (max_le h2 hr2)
    have htn : ‖((t / ‖z‖ : ℝ) : ℂ) * z‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hn.le),
        div_mul_cancel₀ _ hn.ne']
    refine ⟨holeChart_mem_holedPlane (htn.symm ▸ ht1) (htn.symm ▸ ht2), ?_⟩
    have hmono : 0 ≤ σ * Real.log (t / ‖z‖) := by
      rcases le_total ‖z‖ t with hle | hle
      · rcases le_or_gt ‖z‖ r with hr | hr
        · rcases hr.lt_or_eq with hr | hr
          · exact mul_nonneg (nonneg_of_mul_nonneg_left hdir (sub_pos.2 hr))
              (Real.log_nonneg ((one_le_div hn).2 hle))
          · have : t = ‖z‖ := le_antisymm (by rw [← hr, uIcc_self] at ht; exact ht.le) hle
            simp [this, hn.ne']
        · have : t = ‖z‖ := le_antisymm (by rw [uIcc_of_ge hr.le] at ht; exact ht.2) hle
          simp [this, hn.ne']
      · rcases le_or_gt r ‖z‖ with hr | hr
        · rcases hr.lt_or_eq with hr | hr
          · exact mul_nonneg_of_nonpos_of_nonpos
              (not_lt.1 fun hp => by nlinarith)
              (Real.log_nonpos (div_nonneg (by linarith) hn.le) ((div_le_one hn).2 hle))
          · have : t = ‖z‖ := le_antisymm hle (by rw [hr, uIcc_self] at ht; exact ht.ge)
            simp [this, hn.ne']
        · have : t = ‖z‖ := le_antisymm hle (by rw [uIcc_of_le hr.le] at ht; exact ht.1)
          simp [this, hn.ne']
    have hoff : ∀ S : Twist, IsModest S → 0 < σ * offset S.small 0 z →
        g t ∉ Manifold3.circleSet (circleMap S) := by
      intro S hS hpos hmem
      rcases mem_circleSet_circleMap.1 hmem with ⟨hw, h0⟩ | ⟨z', hz', h0, he⟩
      · linarith [norm_of_large hS hw h0, hgn t (by linarith)]
      · rw [holeChart.injective he, offset_smul (div_pos (by linarith) hn)
          (norm_pos_iff.1 hn)] at h0
        have := congrArg (σ * ·) h0
        simp only [mul_add, mul_zero] at this
        linarith
    rintro (h | h)
    exacts [hoff T hT ho h, hoff T' hT' ho' h]
  refine ⟨g r, ?_, hgn r (by linarith)⟩
  have hz : g ‖z‖ = holeChart z := by simp [g, hn.ne']
  rw [← hz]
  exact (isPreconnected_uIcc.image g (by fun_prop : Continuous g).continuousOn
    ).subset_connectedComponentIn (mem_image_of_mem g left_mem_uIcc) (image_subset_iff.2 hsub)
    (mem_image_of_mem g right_mem_uIcc)

/-- Off both small circles, on the same side of them, a point near the hole is joined to the hole
or to the sphere of radius `2/5`. -/
theorem exists_radial_end {T T' : Twist} (hT : IsModest T) (hT' : IsModest T') {y : ℂ}
    (hy : y ∈ holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T')))
    (hnear : ‖y - 1‖ < 2 / 5) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (ho : 0 < σ * offset T.small 0 (4 * (y - 1)))
    (ho' : 0 < σ * offset T'.small 0 (4 * (y - 1))) :
    ∃ w ∈ connectedComponentIn (holedPlane \ (Manifold3.circleSet (circleMap T) ∪
      Manifold3.circleSet (circleMap T'))) y, w ∈ endZone ∨ 2 / 5 ≤ ‖w - 1‖ := by
  obtain ⟨he, hn⟩ := holeChart_coord y
  have h8 : 1 / 8 < ‖y - 1‖ := hy.1.2
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · obtain ⟨w, hw, hwn⟩ := exists_radial hT hT' (z := 4 * (y - 1)) (r := 8 / 5) (σ := 1)
      (by linarith) (by linarith) ho ho' (by norm_num) le_rfl (by linarith)
    exact ⟨w, he ▸ hw, Or.inr (by linarith)⟩
  · rcases le_or_gt (3 / 20) ‖y - 1‖ with h | h
    · obtain ⟨w, hw, hwn⟩ := exists_radial hT hT' (z := 4 * (y - 1)) (r := 3 / 5) (σ := -1)
        (by linarith) (by linarith) ho ho' (by norm_num) (by norm_num) (by linarith)
      exact ⟨w, he ▸ hw, Or.inl (Or.inr (Or.inr (by linarith)))⟩
    · exact ⟨y, mem_connectedComponentIn hy, Or.inl (Or.inr (Or.inr (by linarith)))⟩

/-- Without the circles of one modest twist every component reaches an end. -/
theorem exists_endZone_of_isModest {T : Twist} (hT : IsModest T) {p : ℂ}
    (hp : p ∈ holedPlane \ Manifold3.circleSet (circleMap T)) :
    ∃ q ∈ connectedComponentIn (holedPlane \ Manifold3.circleSet (circleMap T)) p,
      q ∈ endZone := by
  rw [← union_self (Manifold3.circleSet (circleMap T))] at hp ⊢
  set U := holedPlane \ (Manifold3.circleSet (circleMap T) ∪ Manifold3.circleSet (circleMap T))
  have houter : ∀ {y : ℂ}, y ∈ U → 2 / 5 ≤ ‖y - 1‖ →
      ∃ q ∈ connectedComponentIn U y, q ∈ endZone := by
    intro y hy hfar
    obtain ⟨σ, τ, hσ, -, hyW, heq⟩ := exists_mem_outerWedge hy hfar
    obtain rfl := heq rfl
    obtain ⟨q, hqe, hqW⟩ := exists_endZone_mem_outerWedge hT hT hσ
    exact ⟨q, (isPreconnected_outerWedge hT hT (isPreconnected_wedge_same _ _ hσ)
      ).subset_connectedComponentIn hyW (outerWedge_subset hT hT σ σ) hqW, hqe⟩
  rcases le_or_gt (2 / 5) ‖p - 1‖ with hfar | hnear
  · exact houter hp hfar
  obtain ⟨he, hn⟩ := holeChart_coord p
  have hz : 4 * (p - 1) ≠ 0 := norm_pos_iff.1 (by linarith [hp.1.2])
  have hne : offset T.small 0 (4 * (p - 1)) ≠ 0 := fun h =>
    hp.2 (Or.inl (mem_circleSet_circleMap.2 (Or.inr ⟨_, hz, h, he⟩)))
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * offset T.small 0 (4 * (p - 1)) := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨w, hw, hwe | hwf⟩ := exists_radial_end hT hT hp hnear hσ hpos hpos
  · exact ⟨w, hw, hwe⟩
  · obtain ⟨q, hq, hqe⟩ := houter (connectedComponentIn_subset _ _ hw) hwf
    exact ⟨q, (connectedComponentIn_eq hw) ▸ hq, hqe⟩

/-! ### The two families -/

/-- The lower twist at the height `b`: a round circle about the origin and one about `1`. -/
theorem isModest_round {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) :
    IsModest (⟨0, b, 0⟩ : Twist) := by
  refine ⟨⟨fun u => ?_, by norm_num⟩, by simp only [abs_zero, zero_add]; linarith⟩
  have h := norm_sub_norm_le (graphCircle 0 b u) 1
  have h' := norm_sub_norm_le (1 : ℂ) (graphCircle 0 b u)
  rw [norm_sub_rev (1 : ℂ)] at h'
  rw [Shell.norm_graphCircle, norm_one, zero_mul, zero_add] at h h'
  have hpos := Real.exp_pos b
  show 1 / 2 ≤ ‖graphCircle 0 b u - 1‖
  rcases le_abs'.1 hb.1 with hn | hn
  · have h3 := Real.add_one_le_exp (-b)
    have h4 : Real.exp b * Real.exp (-b) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  · linarith [Real.add_one_le_exp b]

/-- The upper twist. -/
theorem isModest_crossing : IsModest (⟨-2, 0, -3 / 10⟩ : Twist) := by
  refine ⟨⟨fun u => ?_, by norm_num⟩, by norm_num⟩
  show 1 / 2 ≤ ‖graphCircle (-2) 0 u - 1‖
  have hn : ‖graphCircle (-2) 0 u‖ = Real.exp (-2 * (u : ℂ).re) := by
    rw [Shell.norm_graphCircle, add_zero]
  have hre : (graphCircle (-2) 0 u).re = Real.exp (-2 * (u : ℂ).re) * (u : ℂ).re := by
    simp [graphCircle, -Complex.ofReal_exp]
  set c := (u : ℂ).re
  set r := Real.exp (-2 * c)
  have hc : c ≤ 1 := ((Complex.re_le_norm _).trans_eq (Circle.norm_coe u))
  have hrc : r * c ≤ 1 / 3 := by
    rcases le_or_gt c 0 with h | h
    · nlinarith [Real.exp_pos (-2 * c)]
    · have h1 : 1 + 2 * c ≤ Real.exp (2 * c) := by linarith [Real.add_one_le_exp (2 * c)]
      have h2 : r * Real.exp (2 * c) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-2 * c)]
  have hsq : ‖graphCircle (-2) 0 u - 1‖ ^ 2 = r ^ 2 - 2 * (r * c) + 1 := by
    rw [← hre, ← hn, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  nlinarith [sq_nonneg r, norm_nonneg (graphCircle (-2) 0 u - 1)]

/-- Both twists give circles of the discs. -/
theorem isAdapted_planar {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) :
    IsAdapted (⟨0, b, 0⟩ : Twist) ∧ IsAdapted (⟨-2, 0, -3 / 10⟩ : Twist) :=
  ⟨(isModest_round hb).1, isModest_crossing.1⟩

/-- Near the level of a round circle one is far from the hole. -/
theorem far_of_abs_logRadius_sub {b : ℝ} (hb : 21 / 20 ≤ |b|) {w : ℂ} (hw : w ≠ 0)
    (h : |logRadius w - b| ≤ 1 / 20) : 2 / 5 ≤ ‖w - 1‖ := by
  have h1 : 1 ≤ |logRadius w| := by
    have := abs_sub_abs_le_abs_sub b (logRadius w)
    rw [abs_sub_comm] at this
    linarith
  have hn := norm_pos_iff.2 hw
  have h2 := exp_two_lt_eight.2
  have ha := norm_sub_norm_le w 1
  have ha' := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev (1 : ℂ)] at ha'
  rw [norm_one] at ha ha'
  rcases le_abs'.1 h1 with h3 | h3
  · have h4 := Real.exp_le_exp.2 h3
    rw [logRadius, Real.exp_log hn, Real.exp_neg] at h4
    have h5 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos h2
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  · have h4 := Real.exp_le_exp.2 h3
    rw [logRadius, Real.exp_log hn] at h4
    linarith

/-- The two families are admissible relative to the ends of the holed plane. -/
theorem isAdmissibleDiagram_planar {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) :
    Manifold3.IsAdmissibleDiagram holedPlane (circleMap (⟨0, b, 0⟩ : Twist))
      (circleMap (⟨-2, 0, -3 / 10⟩ : Twist)) (holedPlane ∩ endZone) := by
  intro φ hφ h0
  set T : Twist := ⟨0, b, 0⟩
  set T' : Twist := ⟨-2, 0, -3 / 10⟩
  have hT : IsModest T := isModest_round hb
  have hT' : IsModest T' := isModest_crossing
  set A := Manifold3.circleSet (circleMap T) with hA
  set B := Manifold3.circleSet (circleMap T') with hB
  have hconst : ∀ {K : Set ℂ}, IsPreconnected K → K ⊆ holedPlane \ (A ∪ B) →
      ∀ x ∈ K, ∀ y ∈ K, φ y = φ x := fun hK hKU x hx y hy =>
    hφ.1 x (hKU hx) y (hK.subset_connectedComponentIn hx hKU hy)
  have hend : ∀ w ∈ holedPlane, w ∈ endZone → φ w = 0 := fun w h1 h2 => hφ.2.1 w ⟨h1, h2⟩
  have habs : |b| + 1 / 10 < |(-2 : ℝ)| := by
    rw [abs_neg, abs_two]
    linarith
  -- outside the disc around the hole
  have hW : ∀ {σ τ : ℝ}, σ ^ 2 = 1 → τ ^ 2 = 1 → IsPreconnected (outerWedge T T' σ τ) := by
    intro σ τ hσ hτ
    refine isPreconnected_outerWedge hT hT' ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hτ.trans hσ.symm) with rfl | rfl
    · exact isPreconnected_wedge_same _ _ hσ
    · exact isPreconnected_wedge_opposite hσ (show |b| < |(-2 : ℝ)| by rw [abs_neg, abs_two]; linarith [hb.2])
  have hsame : ∀ {σ : ℝ}, σ ^ 2 = 1 → ∀ y ∈ outerWedge T T' σ σ, φ y = 0 := by
    intro σ hσ y hy
    obtain ⟨q, hqe, hq⟩ := exists_endZone_mem_outerWedge hT hT' hσ
    rw [hconst (hW hσ hσ) (outerWedge_subset hT hT' σ σ) q hq y hy]
    exact hend q (outerWedge_subset hT hT' σ σ hq).1 hqe
  obtain ⟨p, hp, c, hc, q, hqc, q0, q1, q2, q3⟩ :=
    exists_crossingChart habs (Homeomorph.refl ℂ) (S := holedPlane) (A := A) (B := B)
      fun w hw h => by
        have hfar := far_of_abs_logRadius_sub hb.1 hw h
        have hiff : ∀ {S : Twist}, IsModest S →
            (w ∈ Manifold3.circleSet (circleMap S) ↔ offset S.slope S.const w = 0) := fun hS => by
          rw [mem_circleSet_circleMap]
          refine ⟨fun h' => ?_, fun h' => Or.inl ⟨hw, h'⟩⟩
          rcases h' with ⟨-, h'⟩ | ⟨z, hz, h', rfl⟩
          · exact h'
          · linarith [norm_of_small hS hz h', norm_holeChart_sub_one z]
        exact ⟨⟨hw, by show 1 / 8 < ‖w - 1‖; linarith⟩, hiff hT, hiff hT'⟩
  have hqW : ∀ (j : ZMod 4) (σ τ : ℝ), q j ∈ wedge (0, b) (-2, 0) σ τ →
      q j ∈ outerWedge T T' σ τ := fun j σ τ h => by
    refine ⟨h, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, not_lt]
    exact far_of_abs_logRadius_sub hb.1 h.1 (hqc j).2
  have hsum := hφ.2.2 p hp c hc q fun j => (hqc j).1
  rw [Manifold3.sum_neg_one_pow_mul_quarter, hsame (one_pow 2) _ (hqW 0 1 1 q0),
    hsame (by norm_num) _ (hqW 2 (-1) (-1) q2)] at hsum
  have hnonneg : ∀ {σ τ : ℝ}, ∀ y ∈ outerWedge T T' σ τ, 0 ≤ φ y := fun {σ τ} y hy =>
    h0 y (outerWedge_subset hT hT' σ τ hy)
  have e1 : φ (q 1) = 0 := by linarith [hnonneg _ (hqW 1 1 (-1) q1), hnonneg _ (hqW 3 (-1) 1 q3)]
  have e3 : φ (q 3) = 0 := by linarith
  have houter : ∀ y ∈ holedPlane \ (A ∪ B), 2 / 5 ≤ ‖y - 1‖ → φ y = 0 := by
    intro y hy hfar
    obtain ⟨σ, τ, hσ, hτ, hyW, -⟩ := exists_mem_outerWedge hy hfar
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> rcases sq_eq_one_iff.1 hτ with rfl | rfl
    · exact hsame hσ y hyW
    · rw [hconst (hW hσ hτ) (outerWedge_subset hT hT' _ _) _ (hqW 1 1 (-1) q1) y hyW, e1]
    · rw [hconst (hW hσ hτ) (outerWedge_subset hT hT' _ _) _ (hqW 3 (-1) 1 q3) y hyW, e3]
    · exact hsame hσ y hyW
  -- around the hole
  have hside : ∀ y ∈ holedPlane \ (A ∪ B), ‖y - 1‖ < 2 / 5 → ∀ σ : ℝ, σ ^ 2 = 1 →
      4 * (y - 1) ∈ wedge (0, 0) (-3 / 10, 0) σ σ → φ y = 0 := by
    intro y hy hnear σ hσ hz
    obtain ⟨w, hw, hwe⟩ := exists_radial_end hT hT' hy hnear hσ hz.2.1 hz.2.2
    rw [← hφ.1 y hy w hw]
    have hwU := connectedComponentIn_subset _ _ hw
    exact hwe.elim (hend w hwU.1) (houter w hwU)
  have hband : ∀ {z : ℂ}, z ≠ 0 → |logRadius z| ≤ 3 / 10 →
      7 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 / 7 := fun hz h => by
    have h' := exp_three_tenths h
    rwa [logRadius, Real.exp_log (norm_pos_iff.2 hz)] at h'
  have hiff : ∀ {z : ℂ}, z ≠ 0 → |logRadius z| ≤ 3 / 10 → holeChart z ∈ holedPlane ∧
      (holeChart z ∈ A ↔ offset 0 0 z = 0) ∧ (holeChart z ∈ B ↔ offset (-3 / 10) 0 z = 0) := by
    intro z hz h
    obtain ⟨h1, h2⟩ := hband hz h
    have hn := norm_holeChart_sub_one z
    have key : ∀ {S : Twist}, IsModest S →
        (holeChart z ∈ Manifold3.circleSet (circleMap S) ↔ offset S.small 0 z = 0) := fun hS => by
      rw [mem_circleSet_circleMap]
      refine ⟨fun h => ?_, fun h => Or.inr ⟨z, hz, h, rfl⟩⟩
      rcases h with ⟨hw, h⟩ | ⟨z', -, h, he⟩
      · linarith [norm_of_large hS hw h]
      · rwa [holeChart.injective he] at h
    exact ⟨holeChart_mem_holedPlane (by linarith) (by linarith), key hT, key hT'⟩
  obtain ⟨p', hp', c', hc', r, hrc, r0, r1, r2, r3⟩ :=
    exists_crossingChart (a := -3 / 10) (b := 0) (by norm_num [abs_of_neg]) holeChart
      (S := holedPlane) (A := A) (B := B) fun w hw h =>
        hiff hw (by rw [sub_zero] at h; linarith)
  have hr : ∀ {j : ZMod 4} {σ τ : ℝ}, r j ∈ wedge (0, 0) (-3 / 10, 0) σ τ →
      holeChart (r j) ∈ holedPlane \ (A ∪ B) ∧ ‖holeChart (r j) - 1‖ < 2 / 5 ∧
        4 * (holeChart (r j) - 1) = r j := by
    intro j σ τ h
    have hl : |logRadius (r j)| ≤ 3 / 10 := by
      have := (hrc j).2
      rw [sub_zero] at this
      linarith
    obtain ⟨h1, hA', hB'⟩ := hiff h.1 hl
    refine ⟨⟨h1, ?_⟩, ?_, by rw [holeChart_apply]; ring⟩
    · rintro (h' | h')
      · exact (right_ne_zero_of_mul h.2.1.ne') (hA'.1 h')
      · exact (right_ne_zero_of_mul h.2.2.ne') (hB'.1 h')
    · linarith [norm_holeChart_sub_one (r j), hband h.1 hl]
  have hsum' := hφ.2.2 p' hp' c' hc' (fun j => holeChart (r j)) fun j => (hrc j).1
  rw [Manifold3.sum_neg_one_pow_mul_quarter] at hsum'
  have f0 : φ (holeChart (r 0)) = 0 := by
    obtain ⟨h1, h2, h3⟩ := hr r0
    exact hside _ h1 h2 1 (one_pow 2) (h3.symm ▸ r0)
  have f2 : φ (holeChart (r 2)) = 0 := by
    obtain ⟨h1, h2, h3⟩ := hr r2
    exact hside _ h1 h2 (-1) (by norm_num) (h3.symm ▸ r2)
  have f1 : φ (holeChart (r 1)) = 0 := by
    linarith [h0 _ (hr r1).1, h0 _ (hr r3).1]
  have f3 : φ (holeChart (r 3)) = 0 := by linarith
  -- the bigons around the hole
  have hbigon : ∀ σ : ℝ, σ ^ 2 = 1 → IsPreconnected (holeChart '' wedge (0, 0) (-3 / 10, 0) σ (-σ)) ∧
      holeChart '' wedge (0, 0) (-3 / 10, 0) σ (-σ) ⊆ holedPlane \ (A ∪ B) := by
    intro σ hσ
    refine ⟨(isPreconnected_wedge_opposite hσ (by norm_num)).image _
      holeChart.continuous.continuousOn, ?_⟩
    rintro _ ⟨z, ⟨hz, h1, h2⟩, rfl⟩
    have hl : |logRadius z| ≤ 3 / 10 := by
      have hc := abs_le.1 (Shell.abs_cosArg_le z)
      simp only [offset, add_zero, zero_mul, sub_zero] at h1 h2
      rw [abs_le]
      rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> constructor <;> linarith [hc.1, hc.2]
    obtain ⟨g1, gA, gB⟩ := hiff hz hl
    refine ⟨g1, ?_⟩
    rintro (h' | h')
    · exact (right_ne_zero_of_mul h1.ne') (gA.1 h')
    · exact (right_ne_zero_of_mul h2.ne') (gB.1 h')
  intro y hy
  rcases le_or_gt (2 / 5) ‖y - 1‖ with hfar | hnear
  · exact houter y hy hfar
  obtain ⟨he, hn⟩ := holeChart_coord y
  set z := 4 * (y - 1)
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith [hy.1.2])
  have ha : offset 0 0 z ≠ 0 := fun h =>
    hy.2 (Or.inl (mem_circleSet_circleMap.2 (Or.inr ⟨z, hz, h, he⟩)))
  have ha' : offset (-3 / 10) 0 z ≠ 0 := fun h =>
    hy.2 (Or.inr (mem_circleSet_circleMap.2 (Or.inr ⟨z, hz, h, he⟩)))
  rcases ha.lt_or_gt with g | g <;> rcases ha'.lt_or_gt with g' | g'
  · exact hside y hy hnear (-1) (by norm_num)
      ⟨hz, show 0 < (-1 : ℝ) * offset 0 0 z by linarith,
        show 0 < (-1 : ℝ) * offset (-3 / 10) 0 z by linarith⟩
  · obtain ⟨hK, hKU⟩ := hbigon (-1) (by norm_num)
    rw [neg_neg] at hK hKU
    rw [hconst hK hKU _ (mem_image_of_mem _ r3) y (he ▸ mem_image_of_mem _
      ⟨hz, show 0 < (-1 : ℝ) * offset 0 0 z by linarith,
        show 0 < (1 : ℝ) * offset (-3 / 10) 0 z by linarith⟩), f3]
  · obtain ⟨hK, hKU⟩ := hbigon 1 (one_pow 2)
    rw [hconst hK hKU _ (mem_image_of_mem _ r1) y (he ▸ mem_image_of_mem _
      ⟨hz, show 0 < (1 : ℝ) * offset 0 0 z by linarith,
        show 0 < (-1 : ℝ) * offset (-3 / 10) 0 z by linarith⟩), f1]
  · exact hside y hy hnear 1 (one_pow 2)
      ⟨hz, show 0 < (1 : ℝ) * offset 0 0 z by linarith,
        show 0 < (1 : ℝ) * offset (-3 / 10) 0 z by linarith⟩

/-! ### Transversality -/

theorem hasDerivAt_circleMap (T : Twist) (u : Circle) :
    HasDerivAt (fun θ : ℝ => circleMap T 0 (u * Circle.exp θ))
        (graphCircle T.slope T.const u * (((-(T.slope * (u : ℂ).im) : ℝ) : ℂ) + I)) 0 ∧
      HasDerivAt (fun θ : ℝ => circleMap T 1 (u * Circle.exp θ))
        (1 / 4 * (graphCircle T.small 0 u * (((-(T.small * (u : ℂ).im) : ℝ) : ℂ) + I))) 0 := by
  refine ⟨Shell.hasDerivAt_graphCircle _ _ u, ?_⟩
  simp only [circleMap_one, holeChart_apply]
  exact ((Shell.hasDerivAt_graphCircle _ _ u).const_mul _).const_add _

/-- Graph circles through one point at one parameter cross unless their slopes agree there. -/
theorem im_conj_mul_velocity (w : ℂ) (k k' : ℝ) :
    ((starRingEnd ℂ) (w * ((k : ℂ) + I)) * (w * ((k' : ℂ) + I))).im =
      Complex.normSq w * (k - k') := by
  simp [Complex.normSq_apply]
  ring

/-- A round and a graph circle meet with the same parameter. -/
theorem eq_of_graphCircle_eq {a b a' b' : ℝ} {s t : Circle}
    (h : graphCircle a b s = graphCircle a' b' t) :
    s = t ∧ a * (s : ℂ).re + b = a' * (s : ℂ).re + b' := by
  have hn := congrArg (fun w : ℂ => ‖w‖) h
  simp only [Shell.norm_graphCircle] at hn
  have hl := Real.exp_injective hn
  have hst : (s : ℂ) = t := by
    simp only [graphCircle, hl] at h
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h
  exact ⟨Circle.ext hst, hl.trans (by rw [hst])⟩

theorem im_ne_zero_of_abs_re_lt {s : Circle} (h : |(s : ℂ).re| < 1) : (s : ℂ).im ≠ 0 := by
  intro h0
  have := Complex.sq_norm (s : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply, h0] at this
  nlinarith [abs_lt.1 h]

/-- The two families cross transversally. -/
theorem transverse_planar {b : ℝ} (hb : 21 / 20 ≤ |b| ∧ |b| ≤ 3 / 2) (i j : Fin 2) (s t : Circle)
    (h : circleMap (⟨0, b, 0⟩ : Twist) i s = circleMap (⟨-2, 0, -3 / 10⟩ : Twist) j t) :
    ((starRingEnd ℂ)
        (deriv (fun θ : ℝ => circleMap (⟨0, b, 0⟩ : Twist) i (s * Circle.exp θ)) 0) *
      deriv (fun θ : ℝ => circleMap (⟨-2, 0, -3 / 10⟩ : Twist) j (t * Circle.exp θ)) 0).im
        ≠ 0 := by
  have hout : ∀ {S : Twist}, IsModest S → ∀ u, 1 / 2 ≤ ‖circleMap S 0 u - 1‖ :=
    fun hS u => hS.1.1 u
  have hin : ∀ {S : Twist}, IsModest S → ∀ u, ‖circleMap S 1 u - 1‖ ≤ 5 / 14 := fun hS u => by
    rw [circleMap_one, norm_holeChart_sub_one]
    linarith [norm_of_small hS (Shell.graphCircle_ne_zero _ _ u)
      ((mem_range_graphCircle_iff _ _ _).1 (mem_range_self u)).2]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h ⊢
  · obtain ⟨rfl, hl⟩ := eq_of_graphCircle_eq
      (show graphCircle 0 b s = graphCircle (-2) 0 t from h)
    rw [(hasDerivAt_circleMap _ s).1.deriv, (hasDerivAt_circleMap _ s).1.deriv,
      show graphCircle (-2) 0 s = graphCircle 0 b s from h.symm, im_conj_mul_velocity]
    refine mul_ne_zero (Complex.normSq_pos.2 (Shell.graphCircle_ne_zero _ _ s)).ne' ?_
    have hre : |(s : ℂ).re| < 1 := by
      rw [zero_mul, zero_add, add_zero] at hl
      have := congrArg abs hl
      rw [abs_mul, abs_neg, abs_two] at this
      linarith
    simpa using im_ne_zero_of_abs_re_lt hre
  · linarith [h ▸ hout (isModest_round hb) s, hin isModest_crossing t]
  · linarith [h ▸ hin (isModest_round hb) s, hout isModest_crossing t]
  · obtain ⟨rfl, hl⟩ := eq_of_graphCircle_eq (holeChart.injective
      (by simpa [circleMap_one] using h) : graphCircle 0 0 s = graphCircle (-3 / 10) 0 t)
    rw [(hasDerivAt_circleMap _ s).2.deriv, (hasDerivAt_circleMap _ s).2.deriv]
    have hre : (s : ℂ).re = 0 := by
      rw [zero_mul, add_zero] at hl
      linarith
    have hg : graphCircle (-3 / 10) 0 s = graphCircle 0 0 s := by
      simp [graphCircle, hre]
    rw [show (⟨-2, 0, -3 / 10⟩ : Twist).small = -3 / 10 from rfl,
      show (⟨0, b, 0⟩ : Twist).small = 0 from rfl, hg, ← mul_assoc (1 / 4 : ℂ),
      ← mul_assoc (1 / 4 : ℂ), im_conj_mul_velocity]
    refine mul_ne_zero (Complex.normSq_pos.2 ?_).ne' ?_
    · exact mul_ne_zero (by norm_num) (Shell.graphCircle_ne_zero _ _ s)
    · simpa using im_ne_zero_of_abs_re_lt (show |(s : ℂ).re| < 1 by rw [hre, abs_zero]; norm_num)

end Sutured.HoledShell
