/-
Full twists of a space in an embedded solid cylinder.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Full twists in a solid cylinder

A space is cut open along a disc, one side of the cut is turned some full times in itself, and the
two sides are glued together again.  The result is a homeomorphism of the exterior of the circle
that bounds the disc.  To describe it as a map, the turning is spread over the discs of a solid
cylinder on one side of the cut.

## Main definitions

* `Published2.CylinderTwist.IsProfile`: functions that say how the turning is spread.
* `Published2.CylinderTwist.twistMap`: the map of the space that turns the discs of the cylinder.
* `Published2.CylinderTwist.twist`: the full twists, homeomorphisms of the complement of the wall of
  the cylinder.
-/

open Metric Set Topology
open scoped ContDiff

namespace Published2.CylinderTwist

/-- The function `φ` is a profile of a twist: it is smooth, zero for `t ≤ 0` and one for `t ≥ 1`. -/
def IsProfile (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ t ≤ 0, φ t = 0) ∧ ∀ t ≥ 1, φ t = 1

/-- The map of `ℂ × ℝ` that turns the plane at height `t` by `k φ(t)` full turns about the axis. -/
noncomputable def turn (φ : ℝ → ℝ) (k : ℤ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (Circle.exp (2 * Real.pi * (k * φ p.2)) * p.1, p.2)

variable {X : Type*} [TopologicalSpace X] {c : ℂ × ℝ → X} (hc : IsOpenEmbedding c) {φ : ℝ → ℝ}
  {k l : ℤ} {p : ℂ × ℝ}

/-- The map of the space `X` that turns the disc `c (D × {t})` in itself by `k φ(t)` full turns,
where `c : ℂ × ℝ → X` is an open embedding and `D` the closed unit disc: a point `c (x, t)` with
`|x| < 1` goes to `c (exp (2π i k φ(t)) x, t)`, and all other points are fixed. -/
noncomputable def twistMap (φ : ℝ → ℝ) (k : ℤ) (y : X) : X :=
  open Classical in
  if y ∈ c '' (ball 0 1 ×ˢ univ) then c (turn φ k ((hc.toOpenPartialHomeomorph c).symm y)) else y

/-! ### The turning of the plane -/

theorem turn_turn : turn φ k (turn φ l p) = turn φ (k + l) p := by
  refine Prod.ext ?_ rfl
  change (Circle.exp (2 * Real.pi * (k * φ p.2)) : ℂ) *
    ((Circle.exp (2 * Real.pi * (l * φ p.2)) : ℂ) * p.1) = _
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add, ← add_mul, ← Int.cast_add]
  rfl

theorem norm_fst_turn : ‖(turn φ k p).1‖ = ‖p.1‖ := by
  change ‖(Circle.exp _ : ℂ) * p.1‖ = _
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- Where the profile is an integer the plane is turned by full turns. -/
theorem turn_eq_self {m : ℤ} (h : φ p.2 = m) : turn φ k p = p := by
  refine Prod.ext ?_ rfl
  change (Circle.exp (2 * Real.pi * (k * φ p.2)) : ℂ) * p.1 = _
  rw [h, ← Int.cast_mul, mul_comm (2 * Real.pi), Circle.exp_int_mul_two_pi, Circle.coe_one, one_mul]

theorem turn_zero : turn φ 0 p = p := by
  refine Prod.ext ?_ rfl
  change (Circle.exp (2 * Real.pi * ((0 : ℤ) * φ p.2)) : ℂ) * p.1 = _
  rw [Int.cast_zero, zero_mul, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]

theorem continuous_turn (hφ : Continuous φ) (k : ℤ) : Continuous (turn φ k) := by
  unfold turn
  fun_prop

/-! ### The map of the space -/

/-- The value on the open cylinder. -/
theorem twistMap_apply (h : ‖p.1‖ < 1) : twistMap hc φ k (c p) = c (turn φ k p) := by
  have hp : c p ∈ c '' (ball 0 1 ×ˢ univ) :=
    mem_image_of_mem c ⟨mem_ball_zero_iff.2 h, mem_univ _⟩
  rw [twistMap, if_pos hp]
  exact congrArg (fun q => c (turn φ k q))
    ((hc.toOpenPartialHomeomorph c).left_inv (mem_univ p))

/-- The points off the open cylinder are fixed. -/
theorem twistMap_of_notMem {y : X} (h : y ∉ c '' (ball 0 1 ×ˢ univ)) : twistMap hc φ k y = y :=
  if_neg h

/-- Twists in one cylinder add up. -/
theorem twistMap_twistMap (y : X) :
    twistMap hc φ k (twistMap hc φ l y) = twistMap hc φ (k + l) y := by
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    rw [mem_ball_zero_iff] at hp
    rw [twistMap_apply hc hp, twistMap_apply hc (norm_fst_turn.trans_lt hp), twistMap_apply hc hp,
      turn_turn]
  · simp only [twistMap_of_notMem hc h]

theorem twistMap_zero (y : X) : twistMap hc φ 0 y = y := by
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    rw [twistMap_apply hc (mem_ball_zero_iff.1 hp), turn_zero]
  · exact twistMap_of_notMem hc h

/-- A twist moves only points between the bottom and the top of the cylinder. -/
theorem twistMap_eq_self (hφ : IsProfile φ) {y : X}
    (hy : y ∉ c '' (ball 0 1 ×ˢ Ioo 0 1)) : twistMap hc φ k y = y := by
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · obtain ⟨p, ⟨hp, -⟩, rfl⟩ := h
    rw [twistMap_apply hc (mem_ball_zero_iff.1 hp)]
    rcases le_or_gt p.2 0 with h | h
    · rw [turn_eq_self (m := 0) (by rw [hφ.2.1 _ h, Int.cast_zero])]
    · rcases le_or_gt 1 p.2 with h' | h'
      · rw [turn_eq_self (m := 1) (by rw [hφ.2.2 _ h', Int.cast_one])]
      · exact absurd ⟨p, ⟨hp, h, h'⟩, rfl⟩ hy
  · exact twistMap_of_notMem hc h

/-- The wall of the cylinder is fixed, so its complement is kept. -/
theorem twistMap_mem_wall_iff (k : ℤ) {y : X} :
    twistMap hc φ k y ∈ c '' (sphere 0 1 ×ˢ Icc 0 1) ↔ y ∈ c '' (sphere 0 1 ×ˢ Icc 0 1) := by
  have h (k : ℤ) {y : X} (hy : y ∈ c '' (sphere 0 1 ×ˢ Icc 0 1)) : twistMap hc φ k y = y := by
    obtain ⟨p, hp, rfl⟩ := hy
    refine twistMap_of_notMem hc fun ⟨q, hq, h⟩ => ?_
    obtain rfl := hc.injective h
    exact (mem_ball_zero_iff.1 hq.1).ne (mem_sphere_zero_iff_norm.1 hp.1)
  refine ⟨fun hy => ?_, fun hy => (h k hy).symm ▸ hy⟩
  have h' := h (-k) hy
  rw [twistMap_twistMap, neg_add_cancel, twistMap_zero] at h'
  rwa [h']

variable [T2Space X]

/-- Near a point that lies neither in the open cylinder nor on the wall no twist moves anything. -/
theorem eventually_twistMap_eq_self {y : X} (h : y ∉ c '' (ball 0 1 ×ˢ univ))
    (hy : y ∉ c '' (sphere 0 1 ×ˢ Icc 0 1)) :
    ∀ᶠ z in 𝓝 y, ∀ φ, IsProfile φ → ∀ k, twistMap hc φ k z = z := by
  have hcl : IsClosed (c '' (closedBall 0 1 ×ˢ Icc 0 1)) :=
    (((isCompact_closedBall 0 1).prod isCompact_Icc).image hc.continuous).isClosed
  have hy' : y ∉ c '' (closedBall 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h' | h'
    · exact h (mem_image_of_mem c ⟨mem_ball_zero_iff.2 h', mem_univ _⟩)
    · exact hy (mem_image_of_mem c ⟨mem_sphere_zero_iff_norm.2 h', hp'⟩)
  filter_upwards [hcl.isOpen_compl.mem_nhds hy'] with z hz φ hφ k
  exact twistMap_eq_self hc hφ fun hz' =>
    hz (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self) hz')

/-- Off the wall of the cylinder the map is continuous. -/
theorem continuousOn_twistMap (hφ : IsProfile φ) (k : ℤ) :
    ContinuousOn (twistMap hc φ k) (c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : y ∈ c '' (ball 0 1 ×ˢ univ)
  · have ho : IsOpen (c '' (ball 0 1 ×ˢ univ)) := hc.isOpenMap _ (isOpen_ball.prod isOpen_univ)
    have hs : ContinuousAt (hc.toOpenPartialHomeomorph c).symm y :=
      (hc.toOpenPartialHomeomorph c).symm.continuousAt (by
        rw [OpenPartialHomeomorph.symm_source, hc.toOpenPartialHomeomorph_target]
        exact image_subset_range _ _ h)
    refine ContinuousAt.congr ((hc.continuous.comp
      (continuous_turn hφ.1.continuous k)).continuousAt.comp hs) ?_
    filter_upwards [ho.mem_nhds h] with z hz
    exact (if_pos hz).symm
  · refine ContinuousAt.congr continuousAt_id ?_
    filter_upwards [eventually_twistMap_eq_self hc h hy] with z hz using (hz φ hφ k).symm

/-- The **`k` full twists** of the Hausdorff space `X` in the solid cylinder `c (D × [0, 1])`, where
`c : ℂ × ℝ → X` is an open embedding and `D` the closed unit disc: a homeomorphism of the complement
of the wall `c (∂D × [0, 1])` with itself.  The disc `c (D × {t})` is turned in itself by `k φ(t)`
full turns, where the profile `φ` is zero for `t ≤ 0` and one for `t ≥ 1`, so that only points
between the bottom `c (D × {0})` and the top `c (D × {1})` are moved.  This is the result of cutting
the exterior of the circle `c (∂D × {0})`, without a tubular neighbourhood that contains the wall,
open along the disc `c (D × {0})`, turning one side of the cut by `k` full turns and gluing the two
sides together again.

See more: kegel-legendrian-knot-complement p.4 ; kegel-legendrian-knot-complement p.3
Convention: any Hausdorff space instead of the 3-sphere; the wall is left out instead of a tubular neighbourhood of the circle; `k > 0` turns counterclockwise in `D` as `t` grows. -/
noncomputable def twist (hφ : IsProfile φ) (k : ℤ) :
    ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ ≃ₜ ↥(c '' (sphere 0 1 ×ˢ Icc 0 1))ᶜ where
  toFun y := ⟨twistMap hc φ k y, mt (twistMap_mem_wall_iff hc k).1 y.2⟩
  invFun y := ⟨twistMap hc φ (-k) y, mt (twistMap_mem_wall_iff hc (-k)).1 y.2⟩
  left_inv y := Subtype.ext <| (twistMap_twistMap hc _).trans <|
    (congrArg (twistMap hc φ · (y : X)) (neg_add_cancel k)).trans (twistMap_zero hc _)
  right_inv y := Subtype.ext <| (twistMap_twistMap hc _).trans <|
    (congrArg (twistMap hc φ · (y : X)) (add_neg_cancel k)).trans (twistMap_zero hc _)
  continuous_toFun := (continuousOn_twistMap hc hφ k).restrict.subtype_mk _
  continuous_invFun := (continuousOn_twistMap hc hφ (-k)).restrict.subtype_mk _

end Published2.CylinderTwist
