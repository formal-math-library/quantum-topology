/-
Tests for the annular tangles cut out of planar networks.
-/
import Canon.Skein.Planar.AnnularNetwork
import Canon.Skein.Planar.Tangle.Sanity
import Canon.Lemmas.Planar.RoundNetwork
import Canon.Lemmas.Planar.SimilarNetwork
import Canon.Lemmas.Planar.CoherentUnique

/-!
# Tests: annular tangles cut out of planar networks

* Properties: the tangle cut out of a network is unique, lies in the annulus, contains the
  parts of the curves and of the boxes that lie there, and meets the boundary of the annulus
  exactly at the marked points, which lie on curves and in no box.
* Values: the marked points of `A_{1,0}`, `A_{0,1}` and `A_{0,0}`, and the points where annular
  `1`–`0` and `0`–`1` tangles meet the boundary.
* Networks made of one circle: `isAnnularTangle_circle_iff` says when such a network cuts out
  an annular tangle.  Examples: the closure of a string around the standard `1`-box in
  `A_{1,0}`, and a cap between the two marked points of the outer boundary of `A_{0,1}`.
  Non-examples: the same closure run anticlockwise (orientation), a circle that touches the
  boundary at the marked points (transversality), a circle that meets the boundary at a third
  point, and a circle around the inner box of `A_{0,0}` (the two corners lie in regions of
  opposite orientations).
* For a one-circle network that cuts out an annular tangle, every coherent orientation has the
  two corners in its positive region (`isAnnularTangle_circle_corners`).
* Networks without curves: the empty network gives the empty annular `0`–`0` tangle, the empty
  set is an annular `j`–`k` tangle for no other `j` and `k`, a network without curves cuts an
  annular tangle only out of `A_{0,0}`, and a box without marked points in `A_{0,0}` is an
  annular tangle.
* A box with strings: a box of size `2` whose marked points are joined in pairs by two caps,
  placed in `A_{0,0}`, is an annular tangle; it is the image under `z ↦ z/8 + (17/16, 1/2)` of
  the network of the standard `2`-box with two caps of the tests of planar networks.
  Non-example: a network that has the inner box of the annulus among its boxes.
* The orientation is not a choice: a network that cuts out an annular tangle has exactly one
  coherent orientation with the two corners positive
  (`isAnnularTangle_existsUnique_orientation`), and if it has a curve, every coherent
  orientation has the two corners positive (`isAnnularTangle_corners_of_isCoherent`).
* Labellings: the boxes of these tangles with either label of `L 0 = Bool` or `L 2 = Bool`, and
  the sets cut out of labelled planar networks are the annular tangles.
-/

namespace PlanarAlgebra.AnnularNetworkTests

open Set Metric Complex PlanarCurve
open scoped Real

/-! ### Properties -/

section Properties

variable {N : PlanarNetwork} {j k : ℕ} {T T' : Set ℂ}

/-- Property. The annulus cuts at most one annular tangle out of a network. -/
theorem isAnnularTangle_unique (h : N.IsAnnularTangle j k T) (h' : N.IsAnnularTangle j k T') :
    T = T' :=
  h.1.trans h'.1.symm

/-- Property. An annular `j`–`k` tangle lies in the annulus `A_{j,k}` and in the network. -/
theorem isAnnularTangle_subset (h : N.IsAnnularTangle j k T) :
    T ⊆ annulus j k ∧ T ⊆ N.curves.support ∪ boxUnion N.size N.chart := by
  rw [h.1]
  exact ⟨inter_subset_right, inter_subset_left⟩

/-- Property. An annular tangle contains the part in the annulus of every curve of the
network. -/
theorem isAnnularTangle_curve_mem (h : N.IsAnnularTangle j k T)
    (s : Fin N.curves.m ⊕ Fin N.curves.l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : N.curves.curve s t ∈ annulus j k) : N.curves.curve s t ∈ T := by
  rw [h.1]
  exact ⟨Or.inl (mem_iUnion.2 ⟨s, mem_image_of_mem _ ht⟩), hz⟩

/-- Property. An annular tangle contains the part in the annulus of every box of the
network. -/
theorem isAnnularTangle_box_mem (h : N.IsAnnularTangle j k T) (i : Fin N.b) {z : ℂ}
    (hz : z ∈ standardBox (N.size i)) (hz' : N.chart i z ∈ annulus j k) : N.chart i z ∈ T := by
  rw [h.1]
  exact ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩), hz'⟩

/-- Property. An annular `j`–`k` tangle meets the boundary of the annulus `A_{j,k}` exactly at
the marked points: those of the standard `j`-box and those of the outer boundary. -/
theorem isAnnularTangle_inter_frontier (h : N.IsAnnularTangle j k T) :
    T ∩ frontier (annulus j k) = range (standardBoxMark j) ∪ range (annulusOuterMark j k) := by
  have hsub : frontier (annulus j k) ⊆ annulus j k := (isClosed_annulus j k).frontier_subset
  rw [h.1, inter_assoc, inter_eq_self_of_subset_right hsub, inter_comm, h.2.1]
  rfl

/-- Property. Every marked point of the annulus lies on a curve of the network, at a parameter
where the curve is not horizontal, and it is neither an end point of an arc nor a point of a
box. -/
theorem isAnnularTangle_mark (h : N.IsAnnularTangle j k T) {z : ℂ}
    (hz : z ∈ range (standardBoxMark j) ∪ range (annulusOuterMark j k)) :
    (∃ s, ∃ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t = z ∧ (deriv (N.curves.curve s) t).im ≠ 0) ∧
      z ∉ range N.curves.endpoint ∧ z ∉ boxUnion N.size N.chart := by
  have hz' := h.2.2.1 hz
  obtain ⟨s, hs⟩ := mem_iUnion.1 hz'.1
  obtain ⟨t, ht, rfl⟩ := hs
  exact ⟨⟨s, t, ht, rfl, h.2.2.2.1 s t ht hz⟩, hz'.2,
    fun hb => Set.disjoint_left.1 N.interior hz' hb⟩

/-- Property. The orientation at the two corners: the regions of the network have a coherent
orientation for which `(-1/2, -1/2)` and `(0, 0)` lie in positive regions; in particular
these two points lie neither on a curve nor in a box. -/
theorem isAnnularTangle_corners (h : N.IsAnnularTangle j k T) :
    ∃ P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (⟨-1/2, -1/2⟩ : ℂ) ∈ P ∧
      (0 : ℂ) ∈ P ∧ (⟨-1/2, -1/2⟩ : ℂ) ∉ N.curves.support ∪ boxUnion N.size N.chart ∧
      (0 : ℂ) ∉ N.curves.support ∪ boxUnion N.size N.chart := by
  obtain ⟨P, hP, h1, h2⟩ := h.2.2.2.2
  exact ⟨P, hP, h1, h2, hP.1 h1, hP.1 h2⟩

end Properties

/-! ### Marked points of small annuli -/

/-- Value. The annulus `A_{1,0}` has the two marked points `(1, 1)` and `(1, 0)`, on its inner
boundary. -/
theorem annulusMarks_one_zero : annulusMarks 1 0 = {⟨1, 1⟩, ⟨1, 0⟩} := by
  rw [annulusMarks, range_standardBoxMark_one, range_annulusOuterMark_zero, union_empty]

/-- Value. The annulus `A_{0,1}` has the two marked points `(3/2, 3/2)` and `(3/2, -1/2)`, on
its outer boundary. -/
theorem annulusMarks_zero_one : annulusMarks 0 1 = {⟨3 / 2, 3 / 2⟩, ⟨3 / 2, -(1 / 2)⟩} := by
  rw [annulusMarks, range_standardBoxMark_zero, range_annulusOuterMark_zero_one, empty_union]

/-- Value. The annulus `A_{j,k}` has no marked points exactly when `j = 0` and `k = 0`. -/
theorem annulusMarks_eq_empty_iff (j k : ℕ) : annulusMarks j k = ∅ ↔ j = 0 ∧ k = 0 := by
  have hfin : ∀ n : ℕ, IsEmpty (Fin (2 * n)) ↔ n = 0 := fun n =>
    ⟨fun h => by_contra fun hn => h.false ⟨0, by omega⟩, fun h => h ▸ Fin.isEmpty'⟩
  rw [annulusMarks, union_empty_iff, range_eq_empty_iff, range_eq_empty_iff, hfin, hfin]

/-- Value. An annular `1`–`0` tangle meets the boundary of `A_{1,0}` exactly at `(1, 1)` and
`(1, 0)`, the marked points of the standard `1`-box. -/
theorem isAnnularTangle_one_zero_inter_frontier {N : PlanarNetwork} {T : Set ℂ}
    (h : N.IsAnnularTangle 1 0 T) : T ∩ frontier (annulus 1 0) = {⟨1, 1⟩, ⟨1, 0⟩} := by
  rw [isAnnularTangle_inter_frontier h]
  exact annulusMarks_one_zero

/-- Value. An annular `0`–`1` tangle meets the boundary of `A_{0,1}` exactly at `(3/2, 3/2)`
and `(3/2, -1/2)`, the marked points of the outer boundary. -/
theorem isAnnularTangle_zero_one_inter_frontier {N : PlanarNetwork} {T : Set ℂ}
    (h : N.IsAnnularTangle 0 1 T) :
    T ∩ frontier (annulus 0 1) = {⟨3 / 2, 3 / 2⟩, ⟨3 / 2, -(1 / 2)⟩} := by
  rw [isAnnularTangle_inter_frontier h]
  exact annulusMarks_zero_one

/-! ### Networks made of one circle -/

/-- Property. A network whose only curve is a circle with centre `c` and radius `ρ`, run once,
cuts an annular tangle out of `A_{j,k}` exactly when the circle meets the boundary of the
annulus precisely at the marked points, no marked point lies straight above or below the
centre (there the circle would be horizontal), and the two corners lie inside the circle when
it is run anticlockwise, outside when it is run clockwise.  The tangle is the part of the
circle in the annulus. -/
theorem isAnnularTangle_circle_iff {N : PlanarNetwork} {c : ℂ} {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : w = 2 * π ∨ w = -(2 * π)) (hb : N.b = 0) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc c ρ 0 w) (j k : ℕ) (T : Set ℂ) :
    N.IsAnnularTangle j k T ↔
      T = sphere c ρ ∩ annulus j k ∧ frontier (annulus j k) ∩ sphere c ρ = annulusMarks j k ∧
        (∀ z ∈ annulusMarks j k, z.re ≠ c.re) ∧
        ((w = 2 * π ∧ (⟨-1/2, -1/2⟩ : ℂ) ∈ ball c ρ ∧ (0 : ℂ) ∈ ball c ρ) ∨
          (w = -(2 * π) ∧ (⟨-1/2, -1/2⟩ : ℂ) ∉ closedBall c ρ ∧ (0 : ℂ) ∉ closedBall c ρ)) := by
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
  unfold PlanarNetwork.IsAnnularTangle
  rw [hcar, hsupp, h.range_endpoint, sdiff_empty]
  refine and_congr_right fun _ => and_congr_right fun hfr => ?_
  have hsub : annulusMarks j k ⊆ sphere c ρ := hfr ▸ inter_subset_right
  constructor
  · rintro ⟨-, htr, P, hP, h1, h2⟩
    refine ⟨fun z hz hre => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := (himg z).1 (hsub hz)
      obtain ⟨s⟩ := h.nonempty_index
      have := htr s t ht (by rw [h.curve_eq s]; exact hz)
      rw [h.curve_eq s, deriv_circleArc_im, sub_re, hre, sub_self, mul_zero] at this
      exact this rfl
    · rcases hw with rfl | rfl
      · rw [h.isCoherent_pos_iff hρ] at hP
        subst hP
        exact Or.inl ⟨rfl, h1, h2⟩
      · rw [h.isCoherent_neg_iff hρ] at hP
        subst hP
        exact Or.inr ⟨rfl, h1, h2⟩
  · rintro ⟨hre, hcor⟩
    refine ⟨hsub, fun s t _ hz => ?_, ?_⟩
    · rw [h.curve_eq s] at hz ⊢
      rw [deriv_circleArc_im, sub_re]
      exact mul_ne_zero hw0 (sub_ne_zero.2 (hre _ hz))
    · rcases hcor with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact ⟨ball c ρ, (h.isCoherent_pos_iff hρ).2 rfl, h1, h2⟩
      · exact ⟨(closedBall c ρ)ᶜ, (h.isCoherent_neg_iff hρ).2 rfl, h1, h2⟩

/-- Property (the orientation is not a choice). In a network whose only curve is a circle the
coherent orientation of the regions is unique, so when the network cuts out an annular tangle
the two corners lie in the positive region of every coherent orientation. -/
theorem isAnnularTangle_circle_corners {N : PlanarNetwork} {c : ℂ} {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : w = 2 * π ∨ w = -(2 * π)) (hb : N.b = 0) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc c ρ 0 w) {j k : ℕ} {T : Set ℂ}
    (h : N.IsAnnularTangle j k T) {P : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) :
    (⟨-1/2, -1/2⟩ : ℂ) ∈ P ∧ (0 : ℂ) ∈ P := by
  have hR : N.IsRound c ρ w := ⟨hb, hm, hl, hc⟩
  obtain ⟨P', hP', h1, h2⟩ := h.2.2.2.2
  rcases hw with rfl | rfl
  · rw [hR.isCoherent_pos_iff hρ] at hP hP'
    rw [hP, ← hP']
    exact ⟨h1, h2⟩
  · rw [hR.isCoherent_neg_iff hρ] at hP hP'
    rw [hP, ← hP']
    exact ⟨h1, h2⟩

/-- Example. The closure of a string around the standard `1`-box.  In a network whose only
curve is the circle with centre `(61/40, 1/2)` and radius `29/40`, run clockwise, the annulus
`A_{1,0}` cuts out an annular `1`–`0` tangle: the arc of the circle to the right of the line
`x = 1`, which joins the marked points `(1, 1)` and `(1, 0)` around the right end of the
box. -/
theorem exists_isAnnularTangle_closure :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ s, N.curves.curve (.inr s) = circleArc ⟨61 / 40, 1 / 2⟩ (29 / 40) 0 (-(2 * π))) ∧
      N.IsAnnularTangle 1 0 {z | z ∈ sphere (⟨61 / 40, 1 / 2⟩ : ℂ) (29 / 40) ∧ 1 ≤ z.re} := by
  refine ⟨roundNetwork ⟨61 / 40, 1 / 2⟩ (29 / 40) (-(2 * π)) (by norm_num) (Or.inr rfl), rfl,
    rfl, rfl, fun _ => rfl, ?_⟩
  rw [isAnnularTangle_circle_iff (by norm_num) (Or.inr rfl) rfl rfl rfl (fun _ => rfl),
    annulusMarks_one_zero]
  refine ⟨sphere_closure_inter_annulus.symm, frontier_annulus_inter_sphere_closure, ?_,
    Or.inr ⟨rfl, corner_notMem_closedBall_closure, zero_notMem_closedBall_closure⟩⟩
  rintro z (rfl | rfl) <;> norm_num

/-- Non-example (orientation). The same circle run anticlockwise cuts no annular tangle out of
`A_{1,0}`: the corners `(-1/2, -1/2)` and `(0, 0)` then lie in the negatively oriented region
outside the circle. -/
theorem not_isAnnularTangle_closure_anticlockwise (N : PlanarNetwork) (hb : N.b = 0)
    (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨61 / 40, 1 / 2⟩ (29 / 40) 0 (2 * π))
    (T : Set ℂ) : ¬N.IsAnnularTangle 1 0 T := by
  rw [isAnnularTangle_circle_iff (by norm_num) (Or.inl rfl) hb hm hl hc]
  rintro ⟨-, -, -, ⟨-, -, h⟩ | ⟨h, -⟩⟩
  · exact zero_notMem_closedBall_closure (ball_subset_closedBall h)
  · linarith [Real.pi_pos]

/-- Non-example (transversality). The circle with centre `(1, 1/2)` and radius `1/2`, run
clockwise, meets the boundary of `A_{1,0}` exactly at the marked points `(1, 1)` and `(1, 0)`
and has the two corners in its positive region, but it touches the boundary at the marked
points without crossing it: it cuts out no annular tangle. -/
theorem not_isAnnularTangle_tangent (N : PlanarNetwork) (hb : N.b = 0) (hm : N.curves.m = 0)
    (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨1, 1 / 2⟩ (1 / 2) 0 (-(2 * π)))
    (T : Set ℂ) : ¬N.IsAnnularTangle 1 0 T := by
  rw [isAnnularTangle_circle_iff (by norm_num) (Or.inr rfl) hb hm hl hc, annulusMarks_one_zero]
  rintro ⟨-, -, h, -⟩
  exact h ⟨1, 1⟩ (Or.inl rfl) rfl

/-- Non-example (precisely the marked points). The circle with centre `(11/8, 1/2)` and radius
`5/8`, run clockwise, crosses the boundary of `A_{1,0}` at the marked points `(1, 1)` and
`(1, 0)` and has the two corners in its positive region, but it meets the boundary also at
`(7/4, 1)`, which is not a marked point: it cuts out no annular tangle. -/
theorem not_isAnnularTangle_third (N : PlanarNetwork) (hb : N.b = 0) (hm : N.curves.m = 0)
    (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨11 / 8, 1 / 2⟩ (5 / 8) 0 (-(2 * π)))
    (T : Set ℂ) : ¬N.IsAnnularTangle 1 0 T := by
  rw [isAnnularTangle_circle_iff (by norm_num) (Or.inr rfl) hb hm hl hc, annulusMarks_one_zero]
  rintro ⟨-, h, -⟩
  have h3 := mem_frontier_annulus_inter_sphere_third
  rw [h] at h3
  rcases h3 with h3 | h3 <;> have h4 := congrArg re h3 <;> norm_num at h4

/-- Non-example (the orientation at both corners). A circle around the inner box of `A_{0,0}`,
with centre `(1/2, 1/2)` and radius `4/5`, lies in the annulus away from its boundary, and
`A_{0,0}` has no marked points; but the corner `(0, 0)` lies inside the circle and the corner
`(-1/2, -1/2)` outside, in regions of opposite orientations: run in either direction, the
circle cuts out no annular tangle. -/
theorem not_isAnnularTangle_around (N : PlanarNetwork) {w : ℝ} (hw : w = 2 * π ∨ w = -(2 * π))
    (hb : N.b = 0) (hm : N.curves.m = 0) (hl : N.curves.l = 1)
    (hc : ∀ s, N.curves.curve (.inr s) = circleArc ⟨1 / 2, 1 / 2⟩ (4 / 5) 0 w) (T : Set ℂ) :
    ¬N.IsAnnularTangle 0 0 T := by
  rw [isAnnularTangle_circle_iff (by norm_num) hw hb hm hl hc]
  rintro ⟨-, -, -, ⟨-, h, -⟩ | ⟨-, -, h⟩⟩
  · exact zero_mem_ball_around_and_corner_notMem.2 (ball_subset_closedBall h)
  · exact h (ball_subset_closedBall zero_mem_ball_around_and_corner_notMem.1)

/-- Example. A cap on the outer boundary.  In a network whose only curve is the circle with
centre `(17/6, 1/2)` and radius `5/3`, run clockwise, the annulus `A_{0,1}` cuts out an
annular `0`–`1` tangle: the arc of the circle to the left of the line `x = 3/2`, which joins
the marked points `(3/2, 3/2)` and `(3/2, -1/2)` of the outer boundary. -/
theorem exists_isAnnularTangle_cap :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 1 ∧
      (∀ s, N.curves.curve (.inr s) = circleArc ⟨17 / 6, 1 / 2⟩ (5 / 3) 0 (-(2 * π))) ∧
      N.IsAnnularTangle 0 1 {z | z ∈ sphere (⟨17 / 6, 1 / 2⟩ : ℂ) (5 / 3) ∧ z.re ≤ 3 / 2} := by
  refine ⟨roundNetwork ⟨17 / 6, 1 / 2⟩ (5 / 3) (-(2 * π)) (by norm_num) (Or.inr rfl), rfl,
    rfl, rfl, fun _ => rfl, ?_⟩
  rw [isAnnularTangle_circle_iff (by norm_num) (Or.inr rfl) rfl rfl rfl (fun _ => rfl),
    annulusMarks_zero_one]
  refine ⟨sphere_cap_inter_annulus.symm, frontier_annulus_inter_sphere_cap, ?_,
    Or.inr ⟨rfl, corners_notMem_closedBall_cap.1, corners_notMem_closedBall_cap.2⟩⟩
  rintro z (rfl | rfl) <;> norm_num

/-! ### Networks without curves -/

/-- Example. The network without boxes and curves gives the empty annular `0`–`0` tangle. -/
theorem exists_isAnnularTangle_empty :
    ∃ N : PlanarNetwork, N.b = 0 ∧ N.curves.m = 0 ∧ N.curves.l = 0 ∧
      N.IsAnnularTangle 0 0 ∅ := by
  have h0 : annulusMarks 0 0 = ∅ := (annulusMarks_eq_empty_iff 0 0).2 ⟨rfl, rfl⟩
  have hcar : voidNetwork.carrier = ∅ := by
    rw [PlanarNetwork.carrier, boxUnion_voidNetwork, union_empty]
    exact voidSystem.support_eq_empty rfl rfl
  refine ⟨voidNetwork, rfl, rfl, rfl, ?_, ?_, ?_, fun s t _ hz => ?_, _,
    voidSystem.isCoherent_compl rfl rfl _, ?_, ?_⟩
  · rw [hcar, empty_inter]
  · rw [hcar, inter_empty, h0]
  · rw [h0]
    exact empty_subset _
  · rw [h0] at hz
    exact absurd hz (notMem_empty _)
  · rw [boxUnion_voidNetwork]
    exact notMem_empty _
  · rw [boxUnion_voidNetwork]
    exact notMem_empty _

/-- Non-example. The empty set is an annular `j`–`k` tangle only for `j = 0` and `k = 0`: an
annular tangle contains the marked points of its annulus. -/
theorem exists_isAnnularTangle_empty_iff (j k : ℕ) :
    (∃ N : PlanarNetwork, N.IsAnnularTangle j k ∅) ↔ j = 0 ∧ k = 0 := by
  constructor
  · rintro ⟨N, h⟩
    have h' := isAnnularTangle_inter_frontier h
    rw [empty_inter] at h'
    exact (annulusMarks_eq_empty_iff j k).1 h'.symm
  · rintro ⟨rfl, rfl⟩
    obtain ⟨N, -, -, -, h⟩ := exists_isAnnularTangle_empty
    exact ⟨N, h⟩

/-- Non-example (the marked points lie on curves). A network without curves cuts an annular
tangle only out of `A_{0,0}`, the annulus without marked points: a marked point has to lie on
a curve, and not on a box that touches the boundary of the annulus there. -/
theorem isAnnularTangle_no_curves (N : PlanarNetwork) (hm : N.curves.m = 0)
    (hl : N.curves.l = 0) {j k : ℕ} {T : Set ℂ} (h : N.IsAnnularTangle j k T) :
    j = 0 ∧ k = 0 := by
  refine (annulusMarks_eq_empty_iff j k).1 (subset_empty_iff.1 fun z hz => ?_)
  have hz' := (h.2.2.1 hz).1
  rwa [N.curves.support_eq_empty hm hl] at hz'

/-- Example. A box without marked points.  The network without curves whose only box is the
square with corners `(-3/8, -3/8)` and `(-1/8, -1/8)` lies in the annulus `A_{0,0}` away from
its boundary, and the square is an annular `0`–`0` tangle: the boxes of the network belong to
the tangle. -/
theorem exists_isAnnularTangle_box :
    ∃ N : PlanarNetwork, N.b = 1 ∧ N.curves.m = 0 ∧ N.curves.l = 0 ∧
      N.IsAnnularTangle 0 0 (Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8))) := by
  have h0 : annulusMarks 0 0 = ∅ := (annulusMarks_eq_empty_iff 0 0).2 ⟨rfl, rfl⟩
  have hbox : boxUnion (quarterBoxNetwork ⟨-(3 / 8), -(3 / 8)⟩).size
      (quarterBoxNetwork ⟨-(3 / 8), -(3 / 8)⟩).chart =
      Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8)) := by
    rw [boxUnion_quarterBoxNetwork]
    norm_num
  have hcar : (quarterBoxNetwork ⟨-(3 / 8), -(3 / 8)⟩).carrier =
      Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8)) := by
    rw [PlanarNetwork.carrier, hbox]
    exact (congrArg (· ∪ _) (voidSystem.support_eq_empty rfl rfl)).trans (empty_union _)
  refine ⟨quarterBoxNetwork ⟨-(3 / 8), -(3 / 8)⟩, rfl, rfl, rfl, ?_, ?_, ?_, fun s t _ hz => ?_,
    _, voidSystem.isCoherent_compl rfl rfl _, ?_, ?_⟩
  · rw [hcar]
    exact (inter_eq_left.2 quarterBox_subset_annulus.1).symm
  · rw [hcar, h0]
    exact quarterBox_subset_annulus.2
  · rw [h0]
    exact empty_subset _
  · rw [h0] at hz
    exact absurd hz (notMem_empty _)
  · rw [hbox, mem_compl_iff, mem_reProdIm, mem_Icc]
    norm_num
  · rw [hbox, mem_compl_iff, mem_reProdIm, mem_Icc]
    norm_num

/-! ### A box with strings -/

/-- Example. A marked box carrying strings.  The network has one box of size `2`, the rectangle
`[17/16, 23/16] × [1/2, 5/8]` (the standard `2`-box scaled by `1/8`), and two arcs: the half
circle of radius `1/16` above `(5/4, 5/8)`, from the first marked point of the box to the
second, and the half circle of radius `1/16` below `(5/4, 1/2)`, from the third to the fourth,
both run clockwise.  It lies in the annulus `A_{0,0}`, to the right of the inner box and away
from the boundary, and the two corners lie in its positive region, the outside of the box and
of the two half discs: the whole network is an annular `0`–`0` tangle. -/
theorem exists_isAnnularTangle_capped_box :
    ∃ N : PlanarNetwork, N.b = 1 ∧ (∀ i, N.size i = 2) ∧
      (∀ i z, N.chart i z = 1 / 8 * z + ⟨17 / 16, 1 / 2⟩) ∧ N.curves.m = 2 ∧ N.curves.l = 0 ∧
      (∃ a, N.curves.curve (.inl a) = circleArc ⟨5 / 4, 5 / 8⟩ (1 / 16) π (-π)) ∧
      (∃ a, N.curves.curve (.inl a) = circleArc ⟨5 / 4, 1 / 2⟩ (1 / 16) 0 (-π)) ∧
      N.IsAnnularTangle 0 0 (N.curves.support ∪ boxUnion N.size N.chart) := by
  have ha : (1 / 8 : ℂ) ≠ 0 := by norm_num
  have har : (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) := by push_cast; rfl
  have h0 : annulusMarks 0 0 = ∅ := (annulusMarks_eq_empty_iff 0 0).2 ⟨rfl, rfl⟩
  have hbox : boxUnion (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).size
      (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).chart =
      similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha '' standardBox 2 :=
    (boxUnion_trans_similarity _ _).trans (congrArg _ (TangleTests.boxUnion_refl 2))
  have hsupp : (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).curves.support =
      similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha '' TangleTests.capSystem.support :=
    TangleTests.capSystem.support_similar
  -- the network lies in a small rectangle
  have hK : ∀ z ∈ (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).curves.support ∪
      boxUnion (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).size
        (TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha).chart,
      (17 / 16 ≤ z.re ∧ z.re ≤ 23 / 16) ∧ 7 / 16 ≤ z.im ∧ z.im ≤ 11 / 16 := by
    have key : ∀ w : ℂ, (0 ≤ w.re ∧ w.re ≤ 3) ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 3 / 2 →
        (17 / 16 ≤ (similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha w).re ∧
          (similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha w).re ≤ 23 / 16) ∧
        7 / 16 ≤ (similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha w).im ∧
          (similarity (1 / 8) ⟨17 / 16, 1 / 2⟩ ha w).im ≤ 11 / 16 := by
      rintro w ⟨⟨h1, h2⟩, h3, h4⟩
      rw [similarity_apply]
      simp only [add_re, add_im, mul_re, mul_im, one_div, inv_re, inv_im]
      norm_num
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [hsupp, hbox, TangleTests.support_capSystem]
    rintro _ (⟨w, (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩), rfl⟩ | ⟨w, hw, rfl⟩)
    · have h := TangleTests.abs_sub_le_of_mem_closedBall
        (sphere_subset_closedBall (TangleTests.cap_mem_sphere t).1)
      have h1 := abs_le.1 h.1
      have h2 := abs_le.1 h.2
      simp only at h1 h2
      exact key _ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h := TangleTests.abs_sub_le_of_mem_closedBall
        (sphere_subset_closedBall (TangleTests.cap_mem_sphere t).2)
      have h1 := abs_le.1 h.1
      have h2 := abs_le.1 h.2
      simp only at h1 h2
      exact key _ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [TangleTests.standardBox_two_eq] at hw
      exact key _ ⟨⟨hw.1.1, hw.1.2⟩, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  refine ⟨TangleTests.capNetwork.similar (1 / 8) ⟨17 / 16, 1 / 2⟩ ha, rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, ⟨(0 : Fin 2), ?_⟩, ⟨(1 : Fin 2), ?_⟩, ?_, ?_, ?_,
    fun s t _ hz => ?_, ?_⟩
  · funext t
    refine (similarity_circleArc (ha := ha) har ⟨3 / 2, 1⟩ (1 / 2) π (-π) t).trans ?_
    congr 1
    · apply Complex.ext <;> norm_num
    · norm_num
  · funext t
    refine (similarity_circleArc (ha := ha) har ⟨3 / 2, 0⟩ (1 / 2) 0 (-π) t).trans ?_
    congr 1
    · apply Complex.ext <;> norm_num
    · norm_num
  · refine (inter_eq_left.2 fun z hz => ?_).symm
    have h := hK z hz
    rw [mem_annulus' (j := 0) (k := 0) (a := 3 / 2) (b := 3 / 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)]
    simp only [mem_Icc, mem_Ioo]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · linarith [h.1.1]
    · linarith [h.1.2]
    · linarith [h.2.1]
    · linarith [h.2.2]
    · rintro ⟨⟨-, h1⟩, -⟩
      linarith [h.1.1]
  · rw [h0]
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h := hK z hz.2
    have hz1 := hz.1
    rw [mem_frontier_annulus' (j := 0) (k := 0) (a := 3 / 2) (b := 3 / 2) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)] at hz1
    simp only [mem_Icc] at hz1
    rcases hz1 with ⟨-, -, h'⟩ | ⟨⟨-, h1⟩, -, -⟩
    · rcases h' with h' | h' | h' | h' <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · linarith [h.1.1]
  · rw [h0]
    exact empty_subset _
  · rw [h0] at hz
    exact absurd hz (notMem_empty _)
  · refine ⟨_, hbox ▸ TangleTests.isCoherent_capSystem.similar, ?_, ?_⟩
    · refine ⟨⟨-(25 / 2), -8⟩, ?_, ?_⟩
      · rintro ((h | h) | h)
        · rw [TangleTests.standardBox_two_eq] at h
          have := h.1.1
          norm_num at this
        · have := (abs_le.1 (TangleTests.abs_sub_le_of_mem_closedBall h).1).1
          norm_num at this
        · have := (abs_le.1 (TangleTests.abs_sub_le_of_mem_closedBall h).1).1
          norm_num at this
      · rw [similarity_apply]
        apply Complex.ext <;> norm_num
    · refine ⟨⟨-(17 / 2), -4⟩, ?_, ?_⟩
      · rintro ((h | h) | h)
        · rw [TangleTests.standardBox_two_eq] at h
          have := h.1.1
          norm_num at this
        · have := (abs_le.1 (TangleTests.abs_sub_le_of_mem_closedBall h).1).1
          norm_num at this
        · have := (abs_le.1 (TangleTests.abs_sub_le_of_mem_closedBall h).1).1
          norm_num at this
      · rw [similarity_apply]
        apply Complex.ext <;> norm_num

/-- Non-example (the inner box is a hole). A network that has the standard `j`-box itself among
its boxes, for `j ≠ 0`, cuts no annular tangle out of `A_{j,k}`: the marked points of the inner
boundary are then end points of arcs, and a marked point of the annulus is not an end point.
So the standard `2`-box with its two caps is not an annular `2`–`k` tangle. -/
theorem not_isAnnularTangle_of_inner_box (N : PlanarNetwork) {j : ℕ} (hj : j ≠ 0) (i : Fin N.b)
    (hs : N.size i = j) (hc : N.chart i = Homeomorph.refl ℂ) (k : ℕ) (T : Set ℂ) :
    ¬N.IsAnnularTangle j k T := by
  subst hs
  intro h
  have hm := (h.2.2.1 (Or.inl ⟨⟨0, by omega⟩, rfl⟩)).2
  obtain ⟨x, -, hx⟩ := N.ends.2.2 ⟨i, ⟨0, by omega⟩, rfl⟩
  rw [hc] at hx
  exact hm ⟨x, hx⟩

/-! ### The orientation is determined -/

/-- Property (the orientation is not a choice). The orientation of the regions that the
definition asks for is unique: a network that cuts out an annular tangle has exactly one
coherent orientation in which the two corners are positively oriented.  A network with a curve
has only one coherent orientation, and a network without curves has only one region, the
complement of its boxes. -/
theorem isAnnularTangle_existsUnique_orientation {N : PlanarNetwork} {j k : ℕ} {T : Set ℂ}
    (h : N.IsAnnularTangle j k T) :
    ∃! P, N.curves.IsCoherent (boxUnion N.size N.chart) P ∧ (⟨-1/2, -1/2⟩ : ℂ) ∈ P ∧
      (0 : ℂ) ∈ P := by
  obtain ⟨P, hP, h1, h2⟩ := h.2.2.2.2
  exact ⟨P, ⟨hP, h1, h2⟩, fun P' hP' => N.isCoherent_unique_of_mem hP'.1 hP hP'.2.2 h2⟩

/-- Property (the orientation is not a choice). When a network with at least one curve cuts
out an annular tangle, the two corners lie in the positive region of every coherent
orientation of its regions: the words "for some coherent orientation" of the definition may be
read "for every coherent orientation". -/
theorem isAnnularTangle_corners_of_isCoherent {N : PlanarNetwork} {j k : ℕ} {T : Set ℂ}
    (h : N.IsAnnularTangle j k T) (hc : 0 < N.curves.m + N.curves.l) {P : Set ℂ}
    (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) :
    (⟨-1/2, -1/2⟩ : ℂ) ∈ P ∧ (0 : ℂ) ∈ P := by
  obtain ⟨P', hP', h1, h2⟩ := h.2.2.2.2
  rw [N.isCoherent_unique hc hP hP']
  exact ⟨h1, h2⟩

/-! ### Labellings -/

/-- Example (labelling). A labelled annular tangle is cut out of a labelled planar network
through its underlying network, and its labels are those of the boxes.  The box of the annular
`0`–`0` tangle above, a box of size `0`, can carry either label from `L 0 = Bool`. -/
theorem exists_labelled_isAnnularTangle_box (q : Bool) :
    ∃ N : LabelledPlanarNetwork fun _ => Bool, N.b = 1 ∧ (∀ i h, N.label i h = q) ∧
      N.toPlanarNetwork.IsAnnularTangle 0 0
        (Icc (-(3 / 8) : ℝ) (-(1 / 8)) ×ℂ Icc (-(3 / 8) : ℝ) (-(1 / 8))) := by
  obtain ⟨N, hb, -, -, h⟩ := exists_isAnnularTangle_box
  exact ⟨⟨N, fun _ _ => q⟩, hb, fun _ _ => rfl, h⟩

/-- Example (labelling). The box of size `2` with its two caps in `A_{0,0}`, with either label
from `L 2 = Bool`: a labelled annular `0`–`0` tangle with a labelled box that carries
strings. -/
theorem exists_labelled_isAnnularTangle_capped_box (q : Bool) :
    ∃ N : LabelledPlanarNetwork fun _ => Bool, N.b = 1 ∧ (∀ i, N.size i = 2) ∧
      N.curves.m = 2 ∧ (∀ i h, N.label i h = q) ∧
      N.toPlanarNetwork.IsAnnularTangle 0 0 (N.curves.support ∪ boxUnion N.size N.chart) := by
  obtain ⟨N, hb, hs, -, hm, -, -, -, h⟩ := exists_isAnnularTangle_capped_box
  exact ⟨⟨N, fun _ _ => q⟩, hb, hs, hm, fun _ _ => rfl, h⟩

/-- Property (labelling). Every planar network carries labels from any sets of labels, so the
sets cut out of labelled planar networks are the annular tangles. -/
theorem exists_labelled_isAnnularTangle_iff (L : ℕ → Type*) (j k : ℕ) (T : Set ℂ) :
    (∃ N : LabelledPlanarNetwork L, N.toPlanarNetwork.IsAnnularTangle j k T) ↔
      ∃ N : PlanarNetwork, N.IsAnnularTangle j k T :=
  ⟨fun ⟨N, h⟩ => ⟨N.toPlanarNetwork, h⟩, fun ⟨N, h⟩ => ⟨⟨N, fun _ h => h.some⟩, h⟩⟩

end PlanarAlgebra.AnnularNetworkTests
