/-
Tests for the planar tangles cut out of planar networks.
-/
import Canon.Skein.Planar.BoxTangle
import Canon.Skein.Planar.Tangle.Sanity
import Canon.Lemmas.Planar.BoxCircle
import Canon.Lemmas.Planar.CoherentUnique
import Canon.Lemmas.Planar.SimilarNetwork

/-!
# Tests: planar tangles cut out of planar networks

* Properties: a network has at most one planar `k`-tangle; the tangle lies in the box and in
  the network, contains what the curves and the boxes of the network have in the box, and
  meets the boundary of the box precisely in the marked points, which lie on curves and in no
  box of the network; the corner `(0, 0)` lies in a positive region, off the network.
* The orientation is not a choice: a network that cuts out a planar tangle has exactly one
  coherent orientation in which the corner `(0, 0)` is positive, and when it has a curve the
  corner is positive in every coherent orientation of its regions.
* Values: a planar `1`-tangle meets the boundary of the standard `1`-box in `(1, 1)` and
  `(1, 0)`, and a planar `0`-tangle does not meet the boundary of the standard `0`-box.
* Networks made of one circle: `isPlanarTangle_circle_iff` says when such a network has a
  planar `k`-tangle.  Examples: a string joining the two marked points of the standard `1`-box,
  and a closed string in the standard `0`-box.  Non-examples: the same two circles run
  anticlockwise (the corner lies in a negative region), a circle that touches the boundary at
  the marked points (transversality), and a circle that meets the boundary at a third point.
* In a network made of one circle the coherent orientation is unique, so the corner lies in
  the positive region of every coherent orientation (`isPlanarTangle_circle_corner`).
* A box on a string: the standard `1`-box scaled by `5/6`, with an arc that leaves its top
  marked point, crosses the boundary of the standard `1`-box at `(1, 1)`, runs around outside
  and comes back through `(1, 0)` to its bottom marked point (`exists_isPlanarTangle_boxed_strand`).
* Networks without curves: the empty network gives the empty planar `0`-tangle, the empty set
  is a planar `k`-tangle for no other `k`, a network without curves has planar `k`-tangles
  only for `k = 0`, and a box without marked points inside the standard `0`-box is a planar
  `0`-tangle.
* Positive networks: a network inside the standard `0`-box is a planar `0`-tangle exactly when
  its unbounded region is positively oriented (`PlanarNetwork.IsPositive`).
* Labellings: that box with either label of `L 0 = Bool`, and the sets cut out of labelled
  planar networks are the planar tangles.
-/

namespace PlanarAlgebra.BoxTangleTests

open Set Metric Complex PlanarCurve
open scoped Real

/-! ### Properties -/

section Properties

variable {N : PlanarNetwork} {k : ℕ} {T T' : Set ℂ}

/-- Property. A network has at most one planar `k`-tangle. -/
theorem isPlanarTangle_unique (h : N.IsPlanarTangle k T) (h' : N.IsPlanarTangle k T') :
    T = T' :=
  h.1.trans h'.1.symm

/-- Property. A planar `k`-tangle lies in the standard `k`-box and in the network: in the union
of its curves and its boxes. -/
theorem isPlanarTangle_subset (h : N.IsPlanarTangle k T) :
    T ⊆ standardBox k ∧ T ⊆ N.curves.support ∪ boxUnion N.size N.chart := by
  rw [h.1]
  exact ⟨inter_subset_right, inter_subset_left⟩

/-- Property. A planar tangle contains every point of a curve of the network that lies in the
box. -/
theorem isPlanarTangle_curve_mem (h : N.IsPlanarTangle k T)
    (s : Fin N.curves.m ⊕ Fin N.curves.l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : N.curves.curve s t ∈ standardBox k) : N.curves.curve s t ∈ T := by
  rw [h.1]
  exact ⟨Or.inl (mem_iUnion.2 ⟨s, mem_image_of_mem _ ht⟩), hz⟩

/-- Property. A planar tangle contains every point of a box of the network that lies in the
standard box. -/
theorem isPlanarTangle_box_mem (h : N.IsPlanarTangle k T) (i : Fin N.b) {z : ℂ}
    (hz : z ∈ standardBox (N.size i)) (hz' : N.chart i z ∈ standardBox k) : N.chart i z ∈ T := by
  rw [h.1]
  exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩), hz'⟩

/-- Property. A planar `k`-tangle meets the boundary of the standard `k`-box precisely in the
marked points of the box. -/
theorem isPlanarTangle_inter_frontier (h : N.IsPlanarTangle k T) :
    T ∩ frontier (standardBox k) = range (standardBoxMark k) := by
  rw [h.1, inter_assoc, inter_eq_self_of_subset_right (frontier_standardBox_subset k),
    inter_comm, h.2.1]

/-- Property. The marked points of the box belong to the planar tangle. -/
theorem isPlanarTangle_mark_mem (h : N.IsPlanarTangle k T) (i : Fin (2 * k)) :
    standardBoxMark k i ∈ T := by
  have hi : standardBoxMark k i ∈ T ∩ frontier (standardBox k) := by
    rw [isPlanarTangle_inter_frontier h]
    exact mem_range_self i
  exact hi.1

/-- Property. Every marked point of the box lies on a curve of the network, at a parameter
where the velocity of the curve is not horizontal; it is not an end point of an arc, and it
lies in no box of the network. -/
theorem isPlanarTangle_mark (h : N.IsPlanarTangle k T) (i : Fin (2 * k)) :
    (∃ s, ∃ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t = standardBoxMark k i ∧
        (deriv (N.curves.curve s) t).im ≠ 0) ∧
      standardBoxMark k i ∉ range N.curves.endpoint ∧
      standardBoxMark k i ∉ boxUnion N.size N.chart := by
  have hz' := h.2.2.1 (mem_range_self i)
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz'.1
  obtain ⟨t, ht, hst⟩ := hs
  exact ⟨⟨s, t, ht, hst, h.2.2.2.1 s t ht (hst ▸ mem_range_self i)⟩, hz'.2,
    fun hb => Set.disjoint_left.1 N.interior hz' hb⟩

/-- Property. The orientation at the corner: the regions of the network have a coherent
orientation in which `(0, 0)` lies in a positive region; in particular this corner of the box
lies neither on a curve nor in a box of the network. -/
theorem isPlanarTangle_corner (h : N.IsPlanarTangle k T) :
    ∃ P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (0 : ℂ) ∈ P ∧
      (0 : ℂ) ∉ N.curves.support ∪ boxUnion N.size N.chart ∧ (0 : ℂ) ∉ T := by
  obtain ⟨P, hP, h0⟩ := h.2.2.2.2
  exact ⟨P, hP, h0, hP.1 h0, fun hT => hP.1 h0 ((isPlanarTangle_subset h).2 hT)⟩

/-- Property (the orientation is not a choice). A network that cuts out a planar tangle has
exactly one coherent orientation of its regions in which the corner `(0, 0)` is positively
oriented: a network with a curve has only one coherent orientation, and a network without
curves has only one region, the complement of its boxes. -/
theorem isPlanarTangle_existsUnique_orientation (h : N.IsPlanarTangle k T) :
    ∃! P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (0 : ℂ) ∈ P := by
  obtain ⟨P, hP, h0⟩ := h.2.2.2.2
  exact ⟨P, ⟨hP, h0⟩, fun P' hP' => N.isCoherent_unique_of_mem hP'.1 hP hP'.2 h0⟩

/-- Property (the orientation is not a choice). When a network with at least one curve cuts
out a planar tangle, the corner `(0, 0)` lies in the positive region of every coherent
orientation of its regions. -/
theorem isPlanarTangle_zero_mem_of_isCoherent (h : N.IsPlanarTangle k T)
    (hc : 0 < N.curves.m + N.curves.l) {P : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) : (0 : ℂ) ∈ P := by
  obtain ⟨P', hP', h0⟩ := h.2.2.2.2
  rw [N.isCoherent_unique hc hP hP']
  exact h0

end Properties

/-! ### Boundary points of small tangles -/

/-- Value. A planar `1`-tangle meets the boundary of the standard `1`-box precisely in the two
marked points `(1, 1)` and `(1, 0)`. -/
theorem isPlanarTangle_one_inter_frontier {N : PlanarNetwork} {T : Set ℂ}
    (h : N.IsPlanarTangle 1 T) : T ∩ frontier (standardBox 1) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  rw [isPlanarTangle_inter_frontier h]
  exact range_standardBoxMark_one

/-- Value. A planar `0`-tangle does not meet the boundary of the standard `0`-box. -/
theorem isPlanarTangle_zero_inter_frontier {N : PlanarNetwork} {T : Set ℂ}
    (h : N.IsPlanarTangle 0 T) : T ∩ frontier (standardBox 0) = ∅ := by
  rw [isPlanarTangle_inter_frontier h]
  exact range_standardBoxMark_zero

/-! ### Networks made of one circle -/

/-- Property. A network whose only curve is a circle with centre `c` and radius `ρ`, run once,
has a planar `k`-tangle exactly when the circle meets the boundary of the standard `k`-box
precisely in the marked points, no marked point lies straight above or below the centre (there
the circle would be horizontal), and the corner `(0, 0)` lies inside the circle when it is run
anticlockwise, outside when it is run clockwise.  The tangle is the part of the circle in the
box. -/
theorem isPlanarTangle_circle_iff {N : PlanarNetwork} {c : ℂ} {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : w = 2 * π ∨ w = -(2 * π)) (hb : N.b = 0) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc c ρ 0 w) (k : ℕ) (T : Set ℂ) :
    N.IsPlanarTangle k T ↔
      T = sphere c ρ ∩ standardBox k ∧
        frontier (standardBox k) ∩ sphere c ρ = range (standardBoxMark k) ∧
        (∀ z ∈ range (standardBoxMark k), z.re ≠ c.re) ∧
        ((w = 2 * π ∧ (0 : ℂ) ∈ ball c ρ) ∨ (w = -(2 * π) ∧ (0 : ℂ) ∉ closedBall c ρ)) := by
  have h : N.IsRound c ρ w := ⟨hb, hm, hl, hc⟩
  have hsupp := h.support_eq hρ hw
  have hw0 : w ≠ 0 := by
    rcases hw with rfl | rfl <;> simp [Real.pi_ne_zero]
  have himg : ∀ z, z ∈ sphere c ρ ↔ ∃ t ∈ Icc (0 : ℝ) 1, circleArc c ρ 0 w t = z := by
    intro z
    rcases hw with rfl | rfl
    · rw [← image_circleArc_Icc c 0 hρ.le]
      rfl
    · rw [← image_circleArc_neg_Icc c 0 hρ.le]
      rfl
  have hcar : N.carrier = sphere c ρ := by
    rw [PlanarNetwork.carrier, hsupp, h.boxUnion_eq, union_empty]
  unfold PlanarNetwork.IsPlanarTangle
  rw [hcar, hsupp, h.range_endpoint, sdiff_empty]
  refine and_congr_right fun _ => and_congr_right fun hfr => ?_
  have hsub : range (standardBoxMark k) ⊆ sphere c ρ := hfr ▸ inter_subset_right
  constructor
  · rintro ⟨-, htr, P, hP, h0⟩
    refine ⟨fun z hz hre => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := (himg z).1 (hsub hz)
      obtain ⟨s⟩ := h.nonempty_index
      have := htr s t ht (by rw [h.curve_eq s]; exact hz)
      rw [h.curve_eq s, deriv_circleArc_im, sub_re, hre, sub_self, mul_zero] at this
      exact this rfl
    · rcases hw with rfl | rfl
      · rw [h.isCoherent_pos_iff hρ] at hP
        subst hP
        exact Or.inl ⟨rfl, h0⟩
      · rw [h.isCoherent_neg_iff hρ] at hP
        subst hP
        exact Or.inr ⟨rfl, h0⟩
  · rintro ⟨hre, hcor⟩
    refine ⟨hsub, fun s t _ hz => ?_, ?_⟩
    · rw [h.curve_eq s] at hz ⊢
      rw [deriv_circleArc_im, sub_re]
      exact mul_ne_zero hw0 (sub_ne_zero.2 (hre _ hz))
    · rcases hcor with ⟨rfl, h0⟩ | ⟨rfl, h0⟩
      · exact ⟨ball c ρ, (h.isCoherent_pos_iff hρ).2 rfl, h0⟩
      · exact ⟨(closedBall c ρ)ᶜ, (h.isCoherent_neg_iff hρ).2 rfl, h0⟩

/-- Property (the orientation is not a choice). In a network whose only curve is a circle the
coherent orientation of the regions is unique, so when the network has a planar tangle the
corner `(0, 0)` lies in the positive region of every coherent orientation. -/
theorem isPlanarTangle_circle_corner {N : PlanarNetwork} {c : ℂ} {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : w = 2 * π ∨ w = -(2 * π)) (hb : N.b = 0) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc c ρ 0 w) {k : ℕ} {T : Set ℂ}
    (h : N.IsPlanarTangle k T) {P : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) : (0 : ℂ) ∈ P := by
  have hR : N.IsRound c ρ w := ⟨hb, hm, hl, hc⟩
  obtain ⟨P', hP', h0⟩ := h.2.2.2.2
  rcases hw with rfl | rfl
  · rw [hR.isCoherent_pos_iff hρ] at hP hP'
    rw [hP, ← hP']
    exact h0
  · rw [hR.isCoherent_neg_iff hρ] at hP hP'
    rw [hP, ← hP']
    exact h0

/-- Example. A string through the standard `1`-box.  In a network whose only curve is the
circle with centre `(61/40, 1/2)` and radius `29/40`, run clockwise, the standard `1`-box cuts
out a planar `1`-tangle: the arc of the circle to the left of the line `x = 1`, one string that
joins the marked points `(1, 1)` and `(1, 0)`. -/
theorem exists_isPlanarTangle_strand :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ s, N.curves.curve (.inr s) = circleArc ⟨61 / 40, 1 / 2⟩ (29 / 40) 0 (-(2 * π))) ∧
      N.IsPlanarTangle 1 {z | z ∈ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∧ z.re ≤ 1} := by
  refine ⟨roundNetwork ⟨61 / 40, 1 / 2⟩ (29 / 40) (-(2 * π)) (by norm_num) (Or.inr rfl), rfl,
    rfl, rfl, fun _ => rfl, ?_⟩
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inr rfl) rfl rfl rfl (fun _ => rfl),
    range_standardBoxMark_one]
  refine ⟨sphere_strand_inter_standardBox.symm, frontier_standardBox_inter_sphere_strand, ?_,
    Or.inr ⟨rfl, zero_notMem_closedBall_closure⟩⟩
  rintro z (rfl | rfl) <;> norm_num

/-- Non-example (orientation). The same circle run anticlockwise gives no planar `1`-tangle:
the corner `(0, 0)` then lies in the negatively oriented region outside the circle. -/
theorem not_isPlanarTangle_strand_anticlockwise (N : PlanarNetwork) (hb : N.b = 0)
    (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨61 / 40, 1 / 2⟩ (29 / 40) 0 (2 * π))
    (T : Set ℂ) : ¬N.IsPlanarTangle 1 T := by
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inl rfl) hb hm hl hc]
  rintro ⟨-, -, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact zero_notMem_closedBall_closure (ball_subset_closedBall h)
  · linarith [Real.pi_pos]

/-- Non-example (transversality). The circle with centre `(1, 1/2)` and radius `1/2`, run
clockwise, meets the boundary of the standard `1`-box precisely in the marked points `(1, 1)`
and `(1, 0)` and has the corner `(0, 0)` in its positive region, but it touches the boundary
at the marked points without crossing it: it gives no planar `1`-tangle. -/
theorem not_isPlanarTangle_tangent (N : PlanarNetwork) (hb : N.b = 0) (hm : N.curves.m = 0)
    (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨1, 1 / 2⟩ (1 / 2) 0 (-(2 * π)))
    (T : Set ℂ) : ¬N.IsPlanarTangle 1 T := by
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inr rfl) hb hm hl hc,
    range_standardBoxMark_one]
  rintro ⟨-, -, h, -⟩
  exact h ⟨1, 1⟩ (Or.inl rfl) rfl

/-- Non-example (precisely the marked points). The circle with centre `(11/8, 1/2)` and radius
`5/8`, run clockwise, crosses the boundary of the standard `1`-box at the marked points
`(1, 1)` and `(1, 0)` and has the corner `(0, 0)` in its positive region, but it meets the
boundary also at `(7/4, 1)`, which is not a marked point: it gives no planar `1`-tangle. -/
theorem not_isPlanarTangle_third (N : PlanarNetwork) (hb : N.b = 0) (hm : N.curves.m = 0)
    (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨11 / 8, 1 / 2⟩ (5 / 8) 0 (-(2 * π)))
    (T : Set ℂ) : ¬N.IsPlanarTangle 1 T := by
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inr rfl) hb hm hl hc,
    range_standardBoxMark_one]
  rintro ⟨-, h, -⟩
  have h3 := mem_frontier_standardBox_inter_sphere_third
  rw [h] at h3
  rcases h3 with h3 | h3 <;> have h4 := congrArg re h3 <;> norm_num at h4

/-- Example. A closed string.  In a network whose only curve is the circle with centre
`(1/2, 1/2)` and radius `1/4`, run clockwise, the whole circle is a planar `0`-tangle: it lies
in the standard `0`-box away from its boundary, and the region outside the circle, where the
corner `(0, 0)` lies, is positively oriented. -/
theorem exists_isPlanarTangle_loop :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ s, N.curves.curve (.inr s) = circleArc ⟨1 / 2, 1 / 2⟩ (1 / 4) 0 (-(2 * π))) ∧
      N.IsPlanarTangle 0 (sphere (⟨1 / 2, 1 / 2⟩ : ℂ) (1 / 4)) := by
  refine ⟨roundNetwork ⟨1 / 2, 1 / 2⟩ (1 / 4) (-(2 * π)) (by norm_num) (Or.inr rfl), rfl,
    rfl, rfl, fun _ => rfl, ?_⟩
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inr rfl) rfl rfl rfl (fun _ => rfl),
    range_standardBoxMark_zero]
  exact ⟨(inter_eq_left.2 sphere_loop_subset_standardBox).symm,
    frontier_standardBox_inter_sphere_loop, fun z hz => absurd hz (notMem_empty z),
    Or.inr ⟨rfl, zero_notMem_closedBall_loop⟩⟩

/-- Non-example (the unbounded region is positive). The same closed string run anticlockwise is
no planar `0`-tangle: the region outside the circle, where the corner `(0, 0)` lies, is then
negatively oriented. -/
theorem not_isPlanarTangle_loop_anticlockwise (N : PlanarNetwork) (hb : N.b = 0)
    (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨1 / 2, 1 / 2⟩ (1 / 4) 0 (2 * π))
    (T : Set ℂ) : ¬N.IsPlanarTangle 0 T := by
  rw [isPlanarTangle_circle_iff (by norm_num) (Or.inl rfl) hb hm hl hc]
  rintro ⟨-, -, -, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact zero_notMem_closedBall_loop (ball_subset_closedBall h)
  · linarith [Real.pi_pos]

/-! ### A box on a string -/

/-- Example. A box on the through string.  The network has one box of size `1`, the standard
`1`-box scaled by `5/6` and placed inside the standard `1`-box, and one arc: it leaves the top
marked point of the small box, runs anticlockwise around the circle with centre `(1/3, 1/2)`
and radius `5/6`, crossing the boundary of the standard `1`-box at `(1, 1)` and at `(1, 0)`,
and comes back to the bottom marked point of the small box.  The corner `(0, 0)` lies inside
the circle, in the positive region.  The standard `1`-box cuts out a planar `1`-tangle: the
small box with the two pieces of the string that join its marked points to `(1, 1)` and
`(1, 0)`. -/
theorem exists_isPlanarTangle_boxed_strand :
    ∃ N : PlanarNetwork, N.b = 1 ∧ (∀ i, N.size i = 1) ∧
      (∀ i z, N.chart i z = 5 / 6 * z + ⟨5 * √3 / 12 - 1 / 2, 1 / 12⟩) ∧
      N.curves.m = 1 ∧ N.curves.l = 0 ∧
      (∀ a, N.curves.curve (.inl a) = circleArc ⟨1 / 3, 1 / 2⟩ (5 / 6) (π / 6) (5 * π / 3)) ∧
      N.IsPlanarTangle 1
        ({z | z ∈ sphere (⟨1 / 3, 1 / 2⟩ : ℂ) (5 / 6) ∧ 1 ≤ z.re} ∪ boxUnion N.size N.chart) := by
  have ha : (5 / 6 : ℂ) ≠ 0 := by norm_num
  have har : (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) := by push_cast; rfl
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have hlo : 6 / 5 < √3 := by nlinarith
  have hhi : √3 < 2 := by nlinarith
  set v : ℂ := ⟨5 * √3 / 12 - 1 / 2, 1 / 12⟩ with hv
  set S := similarity (5 / 6) v ha with hS
  have hSre : ∀ w : ℂ, (S w).re = 5 / 6 * w.re + (5 * √3 / 12 - 1 / 2) := fun w => by
    rw [hS, similarity_apply, hv]
    simp only [add_re, mul_re]
    norm_num
  have hSim : ∀ w : ℂ, (S w).im = 5 / 6 * w.im + 1 / 12 := fun w => by
    rw [hS, similarity_apply, hv]
    simp only [add_im, mul_im]
    norm_num
  have hcentre : S boxArcCentre = ⟨1 / 3, 1 / 2⟩ := by
    apply Complex.ext
    · rw [hSre, boxArcCentre]
      ring
    · rw [hSim, boxArcCentre]
      norm_num
  -- the circle of the arc
  have hsph : ∀ w : ℂ, S w ∈ sphere (⟨1 / 3, 1 / 2⟩ : ℂ) (5 / 6) ↔ w ∈ sphere boxArcCentre 1 := by
    intro w
    rw [mem_sphere, mem_sphere, ← hcentre, hS, dist_similarity]
    norm_num
  have hbox : boxUnion (TangleTests.arcNetwork.similar (5 / 6) v ha).size
      (TangleTests.arcNetwork.similar (5 / 6) v ha).chart = S '' standardBox 1 :=
    (boxUnion_trans_similarity _ _).trans (congrArg _ (TangleTests.boxUnion_refl 1))
  have hsupp : (TangleTests.arcNetwork.similar (5 / 6) v ha).curves.support =
      S '' (boxArc '' Icc 0 1) :=
    TangleTests.arcSystem.support_similar.trans (congrArg _ TangleTests.support_arcSystem)
  -- the small box lies inside the standard `1`-box, away from its boundary
  have hin : ∀ z ∈ S '' standardBox 1, (0 < z.re ∧ z.re < 2) ∧ 1 / 12 ≤ z.im ∧ z.im ≤ 11 / 12 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [TangleTests.standardBox_one_eq] at hw
    rw [hSre, hSim]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
  have hsub : S '' (boxArc '' Icc 0 1) ⊆ sphere (⟨1 / 3, 1 / 2⟩ : ℂ) (5 / 6) := by
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    exact (hsph _).2 (TangleTests.boxArc_mem_sphere t)
  have hcover : sphere (⟨1 / 3, 1 / 2⟩ : ℂ) (5 / 6) ⊆
      S '' (boxArc '' Icc 0 1) ∪ S '' standardBox 1 := by
    intro z hz
    obtain ⟨w, rfl⟩ := S.surjective z
    rcases sphere_subset_boxArc_union ((hsph w).1 hz) with h | h
    · exact Or.inl (mem_image_of_mem _ h)
    · exact Or.inr (mem_image_of_mem _ (by rw [TangleTests.standardBox_one_eq]; exact h))
  -- points of the circle, by coordinates
  have hcirc : ∀ z : ℂ, z ∈ sphere (⟨1 / 3, 1 / 2⟩ : ℂ) (5 / 6) ↔
      (z.re - 1 / 3) ^ 2 + (z.im - 1 / 2) ^ 2 = (5 / 6) ^ 2 := fun z => by
    rw [mem_sphere_iff_sq (by norm_num)]
  have hmark1 : (⟨1, 1⟩ : ℂ) ∈ S '' (boxArc '' Icc 0 1) := by
    rcases hcover ((hcirc ⟨1, 1⟩).2 (by norm_num)) with h | h
    · exact h
    · have := (hin _ h).2.2
      norm_num at this
  have hmark0 : (⟨1, 0⟩ : ℂ) ∈ S '' (boxArc '' Icc 0 1) := by
    rcases hcover ((hcirc ⟨1, 0⟩).2 (by norm_num)) with h | h
    · exact h
    · have := (hin _ h).2.1
      norm_num at this
  refine ⟨TangleTests.arcNetwork.similar (5 / 6) v ha, rfl, fun _ => rfl, fun _ _ => rfl, rfl,
    rfl, fun _ => ?_, ?_, ?_, ?_, fun s t _ hz => ?_, ?_⟩
  · funext t
    refine (similarity_circleArc (ha := ha) har boxArcCentre 1 (π / 6) (5 * π / 3) t).trans ?_
    congr 1
    norm_num
  · -- the tangle
    rw [PlanarNetwork.carrier, hsupp, hbox]
    ext z
    constructor
    · rintro (⟨hz, hre⟩ | hz)
      · have hc := (hcirc z).1 hz
        refine ⟨(hcover hz).imp_right id, ?_⟩
        rw [mem_standardBox' (k := 1) (a := 2) (by norm_num)]
        simp only [mem_Icc]
        refine ⟨⟨by linarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
      · have h := hin z hz
        refine ⟨Or.inr hz, ?_⟩
        rw [mem_standardBox' (k := 1) (a := 2) (by norm_num)]
        simp only [mem_Icc]
        exact ⟨⟨h.1.1.le, h.1.2.le⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
    · rintro ⟨hz | hz, hB⟩
      · rw [mem_standardBox' (k := 1) (a := 2) (by norm_num)] at hB
        simp only [mem_Icc] at hB
        have hc := (hcirc z).1 (hsub hz)
        refine Or.inl ⟨hsub hz, ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        nlinarith [hB.1.1, hB.2.1, hB.2.2]
      · exact Or.inr hz
  · -- the boundary of the box
    rw [PlanarNetwork.carrier, hsupp, hbox, range_standardBoxMark_one]
    ext z
    rw [mem_inter_iff, mem_frontier_standardBox' (k := 1) (a := 2) (by norm_num),
      mem_insert_iff, mem_singleton_iff]
    simp only [mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, hz | hz⟩
      · have hc := (hcirc z).1 (hsub hz)
        rcases h5 with h5 | h5 | h5 | h5
        · rw [h5] at hc
          nlinarith
        · rw [h5] at hc
          nlinarith
        · rw [h5] at hc
          refine Or.inr (Complex.ext ?_ h5)
          have : (z.re - 1) * (z.re + 1 / 3) = 0 := by nlinarith
          rcases mul_eq_zero.1 this with h | h
          · simpa using sub_eq_zero.1 h
          · linarith
        · rw [h5] at hc
          refine Or.inl (Complex.ext ?_ h5)
          have : (z.re - 1) * (z.re + 1 / 3) = 0 := by nlinarith
          rcases mul_eq_zero.1 this with h | h
          · simpa using sub_eq_zero.1 h
          · linarith
      · have h := hin z hz
        rcases h5 with h5 | h5 | h5 | h5 <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Or.inl hmark1⟩
      · exact ⟨by norm_num, Or.inl hmark0⟩
  · -- the marked points lie on the arc and are not its end points
    rw [range_standardBoxMark_one, hsupp]
    have hend : ∀ z ∈ range (TangleTests.arcNetwork.similar (5 / 6) v ha).curves.endpoint,
        z.im = 11 / 12 ∨ z.im = 1 / 12 := by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      cases b
      · refine Or.inl ?_
        show (S (boxArc 0)).im = _
        rw [hSim, boxArc_zero]
        norm_num
      · refine Or.inr ?_
        show (S (boxArc 1)).im = _
        rw [hSim, boxArc_one]
        norm_num
    rintro z (rfl | rfl)
    · refine ⟨hmark1, fun h => ?_⟩
      rcases hend _ h with h | h <;> norm_num at h
    · refine ⟨hmark0, fun h => ?_⟩
      rcases hend _ h with h | h <;> norm_num at h
  · -- the string crosses the boundary
    have hd : deriv ((TangleTests.arcNetwork.similar (5 / 6) v ha).curves.curve s) t =
        5 / 6 * deriv boxArc t := by
      rcases s with a | c
      · exact TangleTests.arcSystem.deriv_similar (ha := ha) (.inl a) t
      · exact c.elim0
    have hc : (TangleTests.arcNetwork.similar (5 / 6) v ha).curves.curve s t = S (boxArc t) := by
      rcases s with a | c
      · rfl
      · exact c.elim0
    have hre : (S (boxArc t)).re = 1 := by
      rw [hc, range_standardBoxMark_one] at hz
      rcases hz with h | h <;> rw [h]
    rw [hd, har, im_ofReal_mul, deriv_boxArc_im]
    rw [hSre, boxArc_apply] at hre
    simp only at hre
    have hcos : Real.cos (π / 6 + 5 * π / 3 * t) = 4 / 5 := by linarith
    rw [hcos]
    have := Real.pi_pos
    positivity
  · -- the orientation
    refine ⟨_, hbox ▸ TangleTests.isCoherent_arcSystem.similar, ?_⟩
    refine ⟨⟨3 / 5 - √3 / 2, -(1 / 10)⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_iff_sq (by norm_num), boxArcCentre]
      simp only
      nlinarith
    · rw [TangleTests.standardBox_one_eq]
      rintro ⟨-, h, -⟩
      norm_num at h
    · apply Complex.ext
      · rw [hSre]
        simp only [zero_re]
        ring
      · rw [hSim]
        norm_num

/-! ### Networks without curves -/

/-- Example. The network without boxes and curves gives the empty planar `0`-tangle. -/
theorem exists_isPlanarTangle_empty :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 0 ∧ N.IsPlanarTangle 0 ∅ := by
  have hcar : voidNetwork.carrier = ∅ := by
    rw [PlanarNetwork.carrier, boxUnion_voidNetwork, union_empty]
    exact voidSystem.support_eq_empty rfl rfl
  refine ⟨voidNetwork, rfl, rfl, rfl, ?_, ?_, ?_, fun s t _ hz => ?_, _,
    voidSystem.isCoherent_compl rfl rfl _, ?_⟩
  · rw [hcar, empty_inter]
  · rw [hcar, inter_empty, range_standardBoxMark_zero]
  · rw [range_standardBoxMark_zero]
    exact empty_subset _
  · rw [range_standardBoxMark_zero] at hz
    exact absurd hz (notMem_empty _)
  · rw [boxUnion_voidNetwork]
    exact notMem_empty _

/-- Non-example. The empty set is a planar `k`-tangle only for `k = 0`: a planar tangle
contains the marked points of its box. -/
theorem exists_isPlanarTangle_empty_iff (k : ℕ) :
    (∃ N : PlanarNetwork, N.IsPlanarTangle k ∅) ↔ k = 0 := by
  constructor
  · rintro ⟨N, h⟩
    have h' := isPlanarTangle_inter_frontier h
    rw [empty_inter] at h'
    exact (range_standardBoxMark_eq_empty_iff k).1 h'.symm
  · rintro rfl
    obtain ⟨N, -, -, -, h⟩ := exists_isPlanarTangle_empty
    exact ⟨N, h⟩

/-- Non-example (the marked points lie on curves). A network without curves has planar
`k`-tangles only for `k = 0`, when the box has no marked points: a marked point has to lie on a
curve, and not on a box of the network that touches the boundary there. -/
theorem isPlanarTangle_no_curves (N : PlanarNetwork) (hm : N.curves.m = 0)
    (hl : N.curves.l = 0) {k : ℕ} {T : Set ℂ} (h : N.IsPlanarTangle k T) : k = 0 := by
  refine (range_standardBoxMark_eq_empty_iff k).1 (subset_empty_iff.1 fun z hz => ?_)
  have hz' := (h.2.2.1 hz).1
  rwa [N.curves.support_eq_empty hm hl] at hz'

/-- Example. A box without marked points.  The network without curves whose only box is the
square with corners `(3/8, 3/8)` and `(5/8, 5/8)` lies in the standard `0`-box away from its
boundary, and the square is a planar `0`-tangle: the boxes of the network belong to the
tangle. -/
theorem exists_isPlanarTangle_box :
    ∃ N : PlanarNetwork, N.b = 1 ∧ N.curves.m = 0 ∧ N.curves.l = 0 ∧
      N.IsPlanarTangle 0 (Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8)) := by
  have hbox : boxUnion (quarterBoxNetwork ⟨3 / 8, 3 / 8⟩).size
      (quarterBoxNetwork ⟨3 / 8, 3 / 8⟩).chart =
      Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [boxUnion_quarterBoxNetwork]
    norm_num
  have hcar : (quarterBoxNetwork ⟨3 / 8, 3 / 8⟩).carrier =
      Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8) := by
    rw [PlanarNetwork.carrier, hbox]
    exact (congrArg (· ∪ _) (voidSystem.support_eq_empty rfl rfl)).trans (empty_union _)
  refine ⟨quarterBoxNetwork ⟨3 / 8, 3 / 8⟩, rfl, rfl, rfl, ?_, ?_, ?_, fun s t _ hz => ?_,
    _, voidSystem.isCoherent_compl rfl rfl _, ?_⟩
  · rw [hcar]
    exact (inter_eq_left.2 quarterBox_subset_standardBox.1).symm
  · rw [hcar, range_standardBoxMark_zero]
    exact quarterBox_subset_standardBox.2
  · rw [range_standardBoxMark_zero]
    exact empty_subset _
  · rw [range_standardBoxMark_zero] at hz
    exact absurd hz (notMem_empty _)
  · rw [hbox]
    exact zero_notMem_quarterBox

/-! ### Positive networks -/

/-- Property (the planar `0`-tangles are the positive networks in the box). A planar network
that lies inside the standard `0`-box, away from its boundary, is a planar `0`-tangle exactly
when its regions have a coherent orientation in which the unbounded region is positive: the
corner `(0, 0)` lies in the unbounded region. -/
theorem isPlanarTangle_zero_iff_isPositive {N : PlanarNetwork}
    (hN : N.carrier ⊆ interior (standardBox 0)) :
    N.IsPlanarTangle 0 N.carrier ↔ ∃ P, N.IsPositive P := by
  have hsub : (interior (standardBox 0))ᶜ ⊆ (N.curves.support ∪ boxUnion N.size N.chart)ᶜ :=
    compl_subset_compl.2 hN
  have h0 : (0 : ℂ) ∈ (interior (standardBox 0))ᶜ := by
    rw [mem_compl_iff, mem_interior_standardBox_zero]
    simp
  constructor
  · rintro ⟨-, -, -, -, P, hP, hP0⟩
    refine ⟨P, hP, 2, fun z hz => ?_⟩
    exact hP.2.1 _ hP0 (isPreconnected_compl_interior_standardBox_zero.subset_connectedComponentIn
      h0 hsub (notMem_interior_standardBox_zero_of_norm hz))
  · rintro ⟨P, hP, R, hR⟩
    refine ⟨(inter_eq_left.2 (hN.trans interior_subset)).symm, ?_, ?_, fun s t _ hz => ?_, P,
      hP, ?_⟩
    · rw [range_standardBoxMark_zero]
      exact subset_empty_iff.1 fun z hz =>
        (disjoint_left.1 disjoint_interior_frontier (hN hz.2) hz.1).elim
    · rw [range_standardBoxMark_zero]
      exact empty_subset _
    · rw [range_standardBoxMark_zero] at hz
      exact absurd hz (notMem_empty _)
    · have hn : max R 2 < ‖((max R 2 + 1 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith
      exact hP.2.1 _ (hR _ ((le_max_left R 2).trans_lt hn))
        (isPreconnected_compl_interior_standardBox_zero.subset_connectedComponentIn
          (notMem_interior_standardBox_zero_of_norm ((le_max_right R 2).trans_lt hn)) hsub h0)

/-! ### Labellings -/

/-- Example (labelling). A labelled planar tangle is cut out of a labelled planar network
through its underlying network, and its labels are those of the boxes.  The box of the planar
`0`-tangle above, a box of size `0`, can carry either label from `L 0 = Bool`. -/
theorem exists_labelled_isPlanarTangle_box (q : Bool) :
    ∃ N : LabelledPlanarNetwork fun _ => Bool, N.b = 1 ∧ (∀ i h, N.label i h = q) ∧
      N.toPlanarNetwork.IsPlanarTangle 0 (Icc (3 / 8 : ℝ) (5 / 8) ×ℂ Icc (3 / 8 : ℝ) (5 / 8)) := by
  obtain ⟨N, hb, -, -, h⟩ := exists_isPlanarTangle_box
  exact ⟨⟨N, fun _ _ => q⟩, hb, fun _ _ => rfl, h⟩

/-- Property (labelling). Every planar network carries labels from any sets of labels, so the
sets cut out of labelled planar networks are the planar tangles. -/
theorem exists_labelled_isPlanarTangle_iff (L : ℕ → Type*) (k : ℕ) (T : Set ℂ) :
    (∃ N : LabelledPlanarNetwork L, N.toPlanarNetwork.IsPlanarTangle k T) ↔
      ∃ N : PlanarNetwork, N.IsPlanarTangle k T :=
  ⟨fun ⟨N, h⟩ => ⟨N.toPlanarNetwork, h⟩, fun ⟨N, h⟩ => ⟨⟨N, fun _ h => h.some⟩, h⟩⟩

end PlanarAlgebra.BoxTangleTests
