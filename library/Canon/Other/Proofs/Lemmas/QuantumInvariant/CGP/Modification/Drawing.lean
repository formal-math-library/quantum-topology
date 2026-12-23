import Canon.Other.Proofs.Lemmas.Knot.StackedCircles
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Curves
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant
import Mathlib.Topology.Order.IntermediateValue

/-!
# What the closed diagram with two coupons one over the other draws

The long arc covers the turns, the strand on the right and the outer legs of the coupons; the two
short arcs cover the legs between the coupons.

## Main results

* `Canon.ModifiedStrand.drawnStrands_closeUp`: what the closed diagram draws.
* `Canon.ModifiedStrand.drawn_oval`: the round curve covers the same turns and a vertical segment.
-/

noncomputable section

open Set Real Filter Canon.SlicedTangle
open scoped Topology ContDiff

namespace Canon.ModifiedStrand

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The points of a curve on a set of parameters, each with the colour and its direction. -/
def drawn (a : κ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : Set ℝ) :
    Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (fun t => (a, c t, directionOf (deriv c t))) '' s

/-- A piece that runs forwards along a curve covers an interval of it. -/
lemma drawn_eq_of_reparam (a : κ) {γ c : ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ → ℝ}
    (hγ : Differentiable ℝ γ) (hc : Differentiable ℝ c)
    (hθ : ∀ u ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧ HasDerivAt θ d u)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, γ u = c (θ u)) :
    drawn a γ (Icc 0 1) = drawn a c (Icc (θ 0) (θ 1)) := by
  have hθc : ContinuousOn θ (Icc 0 1) := fun u hu => by
    obtain ⟨d, -, hd⟩ := hθ u hu
    exact hd.continuousAt.continuousWithinAt
  have hmono : MonotoneOn θ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hθc (fun u hu => ?_) fun u hu => ?_ <;>
      obtain ⟨d, hd0, hd⟩ := hθ u (interior_subset hu)
    · exact hd.differentiableAt.differentiableWithinAt
    · rw [hd.deriv]; exact hd0.le
  rw [drawn, drawn, ← hθc.image_Icc_of_monotoneOn zero_le_one hmono, image_image]
  refine image_congr fun u hu => ?_
  obtain ⟨d, hd0, hd⟩ := hθ u hu
  have h1 := ((hγ u).hasDerivAt.hasDerivWithinAt (s := Icc 0 1)).congr (fun x hx => (h x hx).symm)
    (h u hu).symm
  have h2 := ((hc (θ u)).hasDerivAt.scomp u hd).hasDerivWithinAt (s := Icc 0 1)
  rw [h u hu, (uniqueDiffOn_Icc one_pos u hu).eq_deriv _ h1 h2,
    RibbonGraphExamples.directionOf_smul hd0]

/-- Adjacent intervals join. -/
lemma drawn_union {a : κ} {c : ℝ → EuclideanSpace ℝ (Fin 3)} {p q r : ℝ} (h : p ≤ q) (h' : q ≤ r) :
    drawn a c (Icc p q) ∪ drawn a c (Icc q r) = drawn a c (Icc p r) := by
  rw [drawn, drawn, drawn, ← image_union, Icc_union_Icc_eq_Icc h h']

/-- The point of a plane curve given by its first coordinate as a function of the angle. -/
def point (x : ℝ → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x θ, 0, height θ]

/-- The long arc, as a curve. -/
def outerCurve : ℝ → EuclideanSpace ℝ (Fin 3) := point outer

/-- The round curve. -/
def ovalCurve : ℝ → EuclideanSpace ℝ (Fin 3) := point oval

/-- The left short arc, by height. -/
def shortLeftCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[shortLeft (5 / 3 + 2 * t / 3), 0, 5 / 3 + 2 * t / 3]

/-- The right short arc, by height. -/
def shortRightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[shortRight (5 / 3 + 2 * t / 3), 0, 5 / 3 + 2 * t / 3]

lemma contDiff_point {x : ℝ → ℝ} (h : ContDiff ℝ ∞ x) : ContDiff ℝ ∞ (point x) :=
  RibbonGraphExamples.contDiff_vec h contDiff_const contDiff_height

lemma contDiff_outerCurve : ContDiff ℝ ∞ outerCurve := contDiff_point contDiff_outer

lemma contDiff_ovalCurve : ContDiff ℝ ∞ ovalCurve := contDiff_point contDiff_oval

/-- A leg of a coupon from `x = a` to `x = b` in the third of a layer above height `z`. -/
def leg (z a b u : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a + (b - a) * swell u, 0, z + u / 3]

/-- The strand of the right side run downwards in the layer above height `z`. -/
def downLeg (z a b u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + (b - a) * swell (1 - u), 0, z + (1 - u)]

lemma differentiable_leg (z a b : ℝ) : Differentiable ℝ (leg z a b) :=
  (RibbonGraphExamples.contDiff_vec (contDiff_const.add
    (contDiff_const.mul RibbonGraphExamples.contDiff_swell)) contDiff_const
    (by fun_prop)).differentiable (by simp)

lemma differentiable_downLeg (z a b : ℝ) : Differentiable ℝ (downLeg z a b) :=
  (RibbonGraphExamples.contDiff_vec (contDiff_const.add (contDiff_const.mul
    (RibbonGraphExamples.contDiff_swell.comp (by fun_prop)))) contDiff_const
    (by fun_prop)).differentiable (by simp)

section Diagram

variable {P V W : κ} (f : Coupon [(P, true)] [(V, true), (W, true)])
  (g : Coupon [(V, true), (W, true)] [(P, true)])

/-- The two coupons, one over the other. -/
def inserted : SlicedTangle κ Coupon [(P, true)] [(P, true)] :=
  ⟨[⟨[], .coupon f, []⟩, ⟨[], .coupon g, []⟩], rfl, rfl, rfl⟩

/-- What the legs of two coupons in the layers above height `k` draw. -/
def legs (P V W : κ) (k : ℝ) :
    Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  drawn P (leg k 1 (1 / 2)) (Icc 0 1) ∪ drawn P (leg (k + 5 / 3) (1 / 2) 1) (Icc 0 1) ∪
    (drawn V (leg (k + 2 / 3) (5 / 12) 1) (Icc 0 1) ∪
      drawn V (leg (k + 1) 1 (5 / 12)) (Icc 0 1)) ∪
    (drawn W (leg (k + 2 / 3) (7 / 12) 2) (Icc 0 1) ∪
      drawn W (leg (k + 1) 2 (7 / 12)) (Icc 0 1))

/-- What the closure adds: the turns and the strand on the right. -/
def closing (P : κ) : Set (κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  drawn P (capCurve 3 1) (Icc 0 1) ∪ drawn P (downLeg 2 3 2) (Icc 0 1) ∪
    drawn P (downLeg 1 2 3) (Icc 0 1) ∪ drawn P (fun t => cupCurve 0 1 (1 - t)) (Icc 0 1)

lemma mem_drawnStrands_iff {s t : List (TangleEnd κ)} (d : SlicedTangle κ Coupon s t)
    (q : κ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    q ∈ d.drawnStrands ↔ ∃ γ ∈ d.pieces, q ∈ drawn γ.1 γ.2 (Icc 0 1) := by
  simp only [SlicedTangle.drawnStrands, drawn, mem_image, mem_ofPred_eq]
  exact exists_congr fun γ => and_congr_right fun _ =>
    exists_congr fun u => and_congr_right fun _ => eq_comm

lemma drawnStrands_inserted : (inserted f g).drawnStrands = legs P V W 0 := by
  have h : (inserted f g).pieces = [(P, leg 0 1 (1 / 2)), (V, leg (2 / 3) (5 / 12) 1),
      (W, leg (2 / 3) (7 / 12) 2), (V, leg 1 1 (5 / 12)), (W, leg 1 2 (7 / 12)),
      (P, leg (5 / 3) (1 / 2) 1)] := by
    simp [inserted, SlicedTangle.pieces, Slice.pieces, Generator.pieces, orientPiece,
      List.mapIdx_cons, Generator.src, Generator.tgt]
    unfold leg
    norm_num
  ext q
  rw [mem_drawnStrands_iff, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, legs,
    mem_union, zero_add]
  tauto

/-- The closed diagram draws the closing pieces and the legs, one layer higher. -/
lemma drawnStrands_closeUp_legs :
    (inserted f g).closeUp.drawnStrands = closing P ∪ legs P V W 1 := by
  have h : (inserted f g).closeUp.pieces = [(P, fun t => cupCurve 0 1 (1 - t)),
      (P, leg 1 1 (1 / 2)), (V, leg (1 + 2 / 3) (5 / 12) 1),
      (W, leg (1 + 2 / 3) (7 / 12) 2), (P, downLeg 1 2 3), (V, leg (1 + 1) 1 (5 / 12)),
      (W, leg (1 + 1) 2 (7 / 12)), (P, leg (1 + 5 / 3) (1 / 2) 1), (P, downLeg 2 3 2),
      (P, capCurve 3 1)] := by
    simp [inserted, SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight,
      Slice.whisker, SlicedTangle.ofGenerator, SlicedTangle.pieces, Slice.pieces,
      Generator.pieces, orientPiece, TangleEnd.flip, List.mapIdx_cons, Generator.src,
      Generator.tgt, risingCurve]
    unfold leg downLeg
    norm_num
  ext q
  rw [mem_drawnStrands_iff, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, legs,
    closing, mem_union]
  tauto

end Diagram

/-! ### The pieces along the curves -/

lemma hasDerivAt_arcsin_affine {m n u : ℝ} (hm : 0 < m) (h : |m * u + n| < 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => arcsin (m * t + n)) d u := by
  rw [abs_lt] at h
  refine ⟨1 / √(1 - (m * u + n) ^ 2) * m, ?_, ?_⟩
  · exact mul_pos (one_div_pos.2 (sqrt_pos.2 (by nlinarith))) hm
  · exact HasDerivAt.comp (h := fun t => m * t + n) u (hasDerivAt_arcsin h.1.ne' h.2.ne)
      ((((hasDerivAt_id' u).const_mul m).congr_deriv (mul_one m)).add_const n)

lemma cos_arcsin_pos {y : ℝ} (h : |y| < 1) : 0 < cos (arcsin y) := by
  rw [abs_lt] at h
  rw [cos_arcsin]
  exact sqrt_pos.2 (by nlinarith)

/-- The angle on the right side, one turn on. -/
def rightAngle (y : ℝ) : ℝ := 2 * π + arcsin y

/-- The cosine of the angle on a turn at the parameter `u`. -/
def turnCos (u : ℝ) : ℝ := cos (π * u) * √((9 + sin (π * u)) / (1 + sin (π * u))) / 5

lemma sin_pi_mul_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ sin (π * u) :=
  sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hu.1, pi_pos]) (by nlinarith [hu.2, pi_pos])

lemma one_sub_turnCos_sq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 - turnCos u ^ 2 = ((4 + sin (π * u)) / 5) ^ 2 := by
  have h := sin_pi_mul_nonneg hu
  rw [turnCos, div_pow, mul_pow, sq_sqrt (by positivity),
    show cos (π * u) ^ 2 = (1 - sin (π * u)) * (1 + sin (π * u)) by
      nlinarith [sin_sq_add_cos_sq (π * u)]]
  field_simp
  ring

lemma sin_arccos_turnCos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    sin (arccos (turnCos u)) = (4 + sin (π * u)) / 5 := by
  rw [sin_arccos, one_sub_turnCos_sq hu, sqrt_sq (by linarith [sin_pi_mul_nonneg hu])]

lemma abs_turnCos_lt {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : |turnCos u| < 1 := by
  have h := one_sub_turnCos_sq hu
  have := sin_pi_mul_nonneg hu
  exact abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one

lemma hasDerivAt_arccos_turnCos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => arccos (turnCos t)) d u := by
  have hs := sin_pi_mul_nonneg hu
  set s := sin (π * u) with hsdef
  set c := cos (π * u) with hcdef
  have h1 : (0 : ℝ) < 1 + s := by linarith
  set q := √((9 + s) / (1 + s)) with hqdef
  have hq : 0 < q := sqrt_pos.2 (div_pos (by linarith) h1)
  have hpu : HasDerivAt (fun t => π * t) π u := by simpa using (hasDerivAt_id u).const_mul π
  have hsin := hpu.sin
  have hroot := ((hsin.const_add 9).div (hsin.const_add 1) h1.ne').sqrt
    (div_pos (show (0 : ℝ) < 9 + s by linarith) h1).ne'
  have hd : HasDerivAt turnCos (-(π * s * q + 4 * π * c ^ 2 / ((1 + s) ^ 2 * q)) / 5) u := by
    refine ((hpu.cos.mul hroot).div_const 5).congr_deriv ?_
    simp only [Pi.div_apply]
    rw [← hsdef, ← hcdef, ← hqdef]
    field_simp
    ring
  have hneg : 0 < π * s * q + 4 * π * c ^ 2 / ((1 + s) ^ 2 * q) := by
    rcases eq_or_lt_of_le hs with h0 | h0
    · have : c ^ 2 = 1 := by rw [hcdef]; nlinarith [sin_sq_add_cos_sq (π * u)]
      rw [← h0, this]
      positivity
    · positivity
  have hh := abs_lt.1 (abs_turnCos_lt hu)
  refine ⟨_, ?_, (hasDerivAt_arccos hh.1.ne' hh.2.ne).comp u hd⟩
  refine mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.2 (sqrt_pos.2 ?_))) (by linarith)
  nlinarith

lemma turnArg_of_turn {u θ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hs : |sin θ| = (4 + sin (π * u)) / 5) {e : ℝ} (hc : cos θ = e * turnCos u) :
    turnArg θ = e * cos (π * u) := by
  have h := sin_pi_mul_nonneg hu
  set q := √((9 + sin (π * u)) / (1 + sin (π * u))) with hqdef
  have hq : 0 < q := sqrt_pos.2 (by positivity)
  have : √(5 * (5 * |sin θ| - 3) / (1 + |sin θ|)) = 5 / q := by
    rw [hs, hqdef, show 5 * (5 * ((4 + sin (π * u)) / 5) - 3) / (1 + (4 + sin (π * u)) / 5) =
        5 ^ 2 / ((9 + sin (π * u)) / (1 + sin (π * u))) by field_simp; ring,
      sqrt_div' _ (by positivity), sqrt_sq (by norm_num)]
  rw [turnArg, this, hc, turnCos, ← hqdef]
  field_simp

lemma swell_eq_transition (u : ℝ) : swell u = smoothTransition ((1 + -1 * cos (π * u)) / 2) := by
  rw [swell]
  ring_nf

/-- The top turn. -/
lemma point_top {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ovalCurve (π + arccos (turnCos u)) = capCurve 3 1 u ∧
      outerCurve (π + arccos (turnCos u)) = capCurve 3 1 u := by
  have h := sin_pi_mul_nonneg hu
  have hh := abs_lt.1 (abs_turnCos_lt hu)
  have hs : sin (π + arccos (turnCos u)) = -((4 + sin (π * u)) / 5) := by
    rw [add_comm, sin_add_pi, sin_arccos_turnCos hu]
  have ha : |sin (π + arccos (turnCos u))| = (4 + sin (π * u)) / 5 := by
    rw [hs, abs_neg, abs_of_nonneg (by positivity)]
  have hside : side (π + arccos (turnCos u)) = swell u := by
    rw [side_eq_turn (by rw [ha]; linarith), turnArg_of_turn hu ha (e := -1) (by
      rw [add_comm, cos_add_pi, cos_arccos hh.1.le hh.2.le]; ring), swell_eq_transition]
  have hz : height (π + arccos (turnCos u)) = 3 + sin (π * u) / 4 := by rw [height, hs]; ring
  have ho : oval (π + arccos (turnCos u)) = 1 + swell u := by
    rw [oval, hside, hz, bulge_of_notMem fun hv => by linarith [hv.2], add_zero, mul_one]
  constructor
  · rw [ovalCurve, point, ho, hz, capCurve]
  · rw [outerCurve, point, outer, ho, hz, dent_of_notMem fun hv => by linarith [hv.2], zero_mul,
      sub_zero, capCurve]

/-- The bottom turn. -/
lemma point_bottom {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ovalCurve (2 * π + arccos (turnCos u)) = cupCurve 0 1 (1 - u) ∧
      outerCurve (2 * π + arccos (turnCos u)) = cupCurve 0 1 (1 - u) := by
  have h := sin_pi_mul_nonneg hu
  have hh := abs_lt.1 (abs_turnCos_lt hu)
  have hs : sin (2 * π + arccos (turnCos u)) = (4 + sin (π * u)) / 5 := by
    rw [add_comm, sin_add_two_pi, sin_arccos_turnCos hu]
  have ha : |sin (2 * π + arccos (turnCos u))| = (4 + sin (π * u)) / 5 := by
    rw [hs, abs_of_nonneg (by positivity)]
  have hside : side (2 * π + arccos (turnCos u)) = swell (1 - u) := by
    rw [side_eq_turn (by rw [ha]; linarith), turnArg_of_turn hu ha (e := 1) (by
      rw [add_comm, cos_add_two_pi, cos_arccos hh.1.le hh.2.le, one_mul]), swell_eq_transition,
      show π * (1 - u) = π - π * u by ring, cos_pi_sub]
    ring_nf
  have hz : height (2 * π + arccos (turnCos u)) = 1 - sin (π * u) / 4 := by rw [height, hs]; ring
  have hz' : 1 - sin (π * (1 - u)) / 4 = 1 - sin (π * u) / 4 := by
    rw [show π * (1 - u) = π - π * u by ring, sin_pi_sub]
  have ho : oval (2 * π + arccos (turnCos u)) = 1 + swell (1 - u) := by
    rw [oval, hside, hz, bulge_of_notMem fun hv => by linarith [hv.1], add_zero, mul_one]
  constructor
  · rw [ovalCurve, point, ho, hz, cupCurve, zero_add, hz']
  · rw [outerCurve, point, outer, ho, hz, dent_of_notMem fun hv => by linarith [hv.1], zero_mul,
      sub_zero, cupCurve, zero_add, hz']

/-- A point on the right side. -/
lemma point_right {y : ℝ} (hy : |y| ≤ 4 / 5) :
    ovalCurve (rightAngle y) = !₂[2 + bulge (1 - 5 / 4 * y), 0, 2 - 5 / 4 * y] ∧
      outerCurve (rightAngle y) = ovalCurve (rightAngle y) := by
  have hy' := abs_le.1 hy
  have hc : 0 < cos (rightAngle y) := by
    rw [rightAngle, add_comm, cos_add_two_pi]
    exact cos_arcsin_pos (by linarith)
  have hz : height (rightAngle y) = 2 - 5 / 4 * y := by
    rw [height, rightAngle, add_comm, sin_add_two_pi, sin_arcsin (by linarith) (by linarith)]
  obtain ⟨h1, h2⟩ := rightward hc
  refine ⟨?_, by rw [outerCurve, ovalCurve, point, point, h2]⟩
  rw [ovalCurve, point, h1, hz, bend_of_mem ⟨by linarith, by linarith⟩, sub_zero,
    show 2 - 5 / 4 * y - 1 = 1 - 5 / 4 * y by ring]

/-- A point on the left side, where the round curve is straight. -/
lemma point_left {θ y : ℝ} (hc : cos θ < 0) (hs : sin θ = y) (hy : |y| ≤ 4 / 5) :
    ovalCurve θ = !₂[1, 0, 2 - 5 / 4 * y] ∧
      outerCurve θ = !₂[1 - dent (2 - 5 / 4 * y), 0, 2 - 5 / 4 * y] := by
  have hy' := abs_le.1 hy
  have hz : height θ = 2 - 5 / 4 * y := by rw [height, hs]
  obtain ⟨h1, h2⟩ := leftward hc
  rw [hz, bend_of_mem ⟨by linarith, by linarith⟩, add_zero] at h1 h2
  exact ⟨by rw [ovalCurve, point, h1, hz], by rw [outerCurve, point, h2, hz]⟩

/-- Either curve covers the turns and the right side on one interval of angles. -/
lemma drawn_closing (a : κ) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : c = ovalCurve ∨ c = outerCurve) :
    drawn a c (Icc (π + arcsin (4 / 5)) (3 * π - arcsin (4 / 5))) = closing a := by
  have hd : Differentiable ℝ c := by
    rcases hc with rfl | rfl
    exacts [contDiff_ovalCurve.differentiable (by simp),
      contDiff_outerCurve.differentiable (by simp)]
  have e0 : arccos (turnCos 0) = arcsin (4 / 5) := by
    rw [show turnCos 0 = 3 / 5 by
      simp [turnCos, show (9 : ℝ) = 3 ^ 2 by norm_num], arccos_eq_arcsin (by norm_num),
      show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e1 : arccos (turnCos 1) = π - arcsin (4 / 5) := by
    rw [show turnCos 1 = -(3 / 5) by
      simp [turnCos, show (9 : ℝ) = 3 ^ 2 by norm_num]; ring, arccos_neg,
      arccos_eq_arcsin (by norm_num),
      show 1 - (3 / 5 : ℝ) ^ 2 = (4 / 5) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hcap := drawn_eq_of_reparam a (γ := capCurve 3 1) (θ := fun u => π + arccos (turnCos u))
    ((RibbonGraphExamples.contDiff_vec (contDiff_const.add RibbonGraphExamples.contDiff_swell)
      contDiff_const (by fun_prop)).differentiable (by simp)) hd
    (fun u hu => (hasDerivAt_arccos_turnCos hu).imp fun d h => ⟨h.1, h.2.const_add π⟩)
    (fun u hu => by rcases hc with rfl | rfl <;> simp only [(point_top hu).1, (point_top hu).2])
  have hcup := drawn_eq_of_reparam a (γ := fun t => cupCurve 0 1 (1 - t))
    (θ := fun u => 2 * π + arccos (turnCos u))
    ((RibbonGraphExamples.contDiff_vec (contDiff_const.add
      (RibbonGraphExamples.contDiff_swell.comp (by fun_prop)))
      contDiff_const (by fun_prop)).differentiable (by simp)) hd
    (fun u hu => (hasDerivAt_arccos_turnCos hu).imp fun d h => ⟨h.1, h.2.const_add (2 * π)⟩)
    (fun u hu => by
      rcases hc with rfl | rfl <;> simp only [(point_bottom hu).1, (point_bottom hu).2])
  have hr : ∀ k n x y : ℝ, (∀ u ∈ Icc (0 : ℝ) 1, |4 / 5 * u + n| ≤ 4 / 5 ∧
      !₂[2 + bulge (1 - 5 / 4 * (4 / 5 * u + n)), 0, 2 - 5 / 4 * (4 / 5 * u + n)] =
        downLeg k x y u) →
      drawn a (downLeg k x y) (Icc 0 1) =
        drawn a c (Icc (rightAngle n) (rightAngle (4 / 5 + n))) := by
    intro k n x y h
    have := drawn_eq_of_reparam a (θ := fun u => rightAngle (4 / 5 * u + n))
      (differentiable_downLeg k x y) hd (fun u hu =>
        (hasDerivAt_arcsin_affine (by norm_num) (by linarith [(h u hu).1])).imp
          fun d hd => ⟨hd.1, hd.2.const_add (2 * π)⟩) fun u hu => by
        have hp := point_right (h u hu).1
        rcases hc with rfl | rfl
        · rw [hp.1, (h u hu).2]
        · rw [hp.2, hp.1, (h u hu).2]
    simpa using this
  have hr2 := hr 2 (-(4 / 5)) 3 2 fun u hu => by
    refine ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [show 1 - 5 / 4 * (4 / 5 * u + -(4 / 5)) = 2 - u by ring,
      bulge_of_one_le (by linarith [hu.2]),
      show 2 - (2 - u) = u by ring, swellStep_of_mem hu, downLeg, swell_one_sub]
    ring_nf
  have hr1 := hr 1 0 2 3 fun u hu => by
    refine ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [show 1 - 5 / 4 * (4 / 5 * u + 0) = 1 - u by ring, bulge_of_le_one (by linarith [hu.1]),
      swellStep_of_mem ⟨by linarith [hu.2], by linarith [hu.1]⟩, downLeg]
    ring_nf
  simp only [e0, e1] at hcap hcup
  simp only [rightAngle, add_neg_cancel, arcsin_zero, arcsin_neg, add_zero] at hr1 hr2
  have hA0 : 0 ≤ arcsin (4 / 5) := arcsin_nonneg.2 (by norm_num)
  have hA : arcsin (4 / 5) ≤ π / 2 := arcsin_le_pi_div_two _
  rw [closing, hcap, hcup, hr1, hr2,
    show π + (π - arcsin (4 / 5)) = 2 * π + -arcsin (4 / 5) by ring,
    show 2 * π + (π - arcsin (4 / 5)) = 3 * π - arcsin (4 / 5) by ring,
    drawn_union (by linarith) (by linarith), drawn_union (by linarith) (by linarith),
    drawn_union (by linarith) (by linarith)]

lemma cos_left {y : ℝ} (hy : |y| ≤ 4 / 5) :
    cos (π + arcsin y) < 0 ∧ cos (3 * π - arcsin y) < 0 ∧ sin (3 * π - arcsin y) = y ∧
      sin (π + arcsin y) = -y := by
  have h := cos_arcsin_pos (show |y| < 1 by linarith)
  have hy' := abs_le.1 hy
  rw [show 3 * π - arcsin y = (π - arcsin y) + 2 * π by ring, cos_add_two_pi, sin_add_two_pi,
    cos_pi_sub, sin_pi_sub, add_comm π, cos_add_pi, sin_add_pi,
    sin_arcsin (by linarith) (by linarith)]
  exact ⟨by linarith, by linarith, rfl, rfl⟩

/-- The long arc covers the outer legs of the coupons besides the closing pieces. -/
lemma drawn_outer (a : κ) :
    drawn a outerCurve (Icc (π + arcsin (8 / 15)) (3 * π - arcsin (8 / 15))) =
      drawn a (leg (1 + 5 / 3) (1 / 2) 1) (Icc 0 1) ∪ closing a ∪
        drawn a (leg 1 1 (1 / 2)) (Icc 0 1) := by
  have hd := contDiff_outerCurve.differentiable (by simp)
  have htop := drawn_eq_of_reparam a (θ := fun u => π + arcsin (4 / 15 * u + 8 / 15))
    (differentiable_leg (1 + 5 / 3) (1 / 2) 1) hd
    (fun u hu => (hasDerivAt_arcsin_affine (by norm_num)
      (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)).imp
        fun d h => ⟨h.1, h.2.const_add π⟩) fun u hu => by
      have hy : |4 / 15 * u + 8 / 15| ≤ 4 / 5 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      obtain ⟨hc, -, -, hs⟩ := cos_left hy
      rw [(point_left hc hs (by rwa [abs_neg])).2, leg, dent,
        show 3 * (2 - 5 / 4 * -(4 / 15 * u + 8 / 15) - 1) = 5 + u by ring,
        show 3 * (3 - (2 - 5 / 4 * -(4 / 15 * u + 8 / 15))) = 1 - u by ring,
        swellStep_of_one_le (by linarith [hu.1]), swellStep_one_sub, swellStep_of_mem hu]
      ring_nf
  have hbot := drawn_eq_of_reparam a (θ := fun u => 3 * π - arcsin (-(4 / 15) * u + 4 / 5))
    (differentiable_leg 1 1 (1 / 2)) hd
    (fun u hu => (hasDerivAt_arcsin_affine (m := 4 / 15) (n := -(4 / 5)) (by norm_num)
      (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)).imp fun d h => ⟨h.1,
        (h.2.const_add (3 * π)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp only
          rw [show -(4 / 15) * t + 4 / 5 = -(4 / 15 * t + -(4 / 5)) by ring, arcsin_neg]
          ring)⟩) fun u hu => by
      have hy : |-(4 / 15) * u + 4 / 5| ≤ 4 / 5 :=
        abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain ⟨-, hc, hs, -⟩ := cos_left hy
      rw [(point_left hc hs hy).2, leg, dent,
        show 3 * (2 - 5 / 4 * (-(4 / 15) * u + 4 / 5) - 1) = u by ring,
        show 3 * (3 - (2 - 5 / 4 * (-(4 / 15) * u + 4 / 5))) = 6 - u by ring,
        swellStep_of_mem hu, swellStep_of_one_le (u := 6 - u) (by linarith [hu.2])]
      ring_nf
  norm_num at htop hbot
  have h1 : arcsin (8 / 15) ≤ arcsin (4 / 5) := monotone_arcsin (by norm_num)
  have h0 : 0 ≤ arcsin (8 / 15) := arcsin_nonneg.2 (by norm_num)
  have h2 : arcsin (4 / 5) ≤ π / 2 := arcsin_le_pi_div_two _
  rw [show (1 + 5 / 3 : ℝ) = 8 / 3 by norm_num, htop, hbot,
    ← drawn_closing a (.inr rfl : outerCurve = ovalCurve ∨ outerCurve = outerCurve),
    drawn_union (by linarith) (by linarith [pi_pos]),
    drawn_union (by linarith [pi_pos]) (by linarith)]

/-- The round curve covers the closing pieces and the straight segment at `x₀ = 1`. -/
lemma drawn_oval (a : κ) :
    drawn a ovalCurve (Icc (π + arcsin (4 / 5)) (3 * π + arcsin (4 / 5))) =
      closing a ∪ (fun z => (a, !₂[1, 0, z], !₂[0, 0, 1])) '' Icc (1 : ℝ) 3 := by
  have hd := contDiff_ovalCurve.differentiable (by simp)
  let seg : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[1, 0, 1 + 2 * u]
  have hseg := drawn_eq_of_reparam a (γ := seg)
    (θ := fun u => 3 * π - arcsin (-(8 / 5) * u + 4 / 5))
    ((RibbonGraphExamples.contDiff_vec contDiff_const contDiff_const
      (by fun_prop)).differentiable (by simp)) hd
    (fun u hu => (hasDerivAt_arcsin_affine (m := 8 / 5) (n := -(4 / 5)) (by norm_num)
      (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)).imp fun d h => ⟨h.1,
        (h.2.const_add (3 * π)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp only
          rw [show -(8 / 5) * t + 4 / 5 = -(8 / 5 * t + -(4 / 5)) by ring, arcsin_neg]
          ring)⟩) fun u hu => by
      have hy : |-(8 / 5) * u + 4 / 5| ≤ 4 / 5 :=
        abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      obtain ⟨-, hc, hs, -⟩ := cos_left hy
      rw [(point_left hc hs hy).1]
      simp only [seg]
      ring_nf
  norm_num at hseg
  have himg : drawn a seg (Icc 0 1) =
      (fun z => (a, (!₂[1, 0, z] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1])) ''
        Icc (1 : ℝ) 3 := by
    have hdir : ∀ u, directionOf (deriv seg u) = !₂[0, 0, 1] := fun u => by
      rw [RibbonGraphExamples.deriv_vec (hasDerivAt_const u 1) (hasDerivAt_const u 0)
        (((hasDerivAt_id' u).const_mul 2).const_add 1), mul_one,
        show (!₂[0, 0, 2] : EuclideanSpace ℝ (Fin 3)) = (2 : ℝ) • !₂[0, 0, 1] by
          ext i; fin_cases i <;> simp, RibbonGraphExamples.directionOf_smul two_pos, directionOf,
        show ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_three], inv_one, one_smul]
    have he : Icc (1 : ℝ) 3 = (fun u => 1 + 2 * u) '' Icc 0 1 := by
      simp only [add_comm (1 : ℝ), Set.image_affine_Icc' (two_pos (α := ℝ))]
      norm_num
    simp only [drawn, hdir]
    rw [he, image_image]
  have h2 : arcsin (4 / 5) ≤ π / 2 := arcsin_le_pi_div_two _
  have h0 : 0 ≤ arcsin (4 / 5) := arcsin_nonneg.2 (by norm_num)
  rw [← himg, hseg, ← drawn_closing a (.inl rfl : ovalCurve = ovalCurve ∨ ovalCurve = outerCurve),
    drawn_union (by linarith [pi_pos]) (by linarith)]

/-- The short arcs cover the legs between the coupons. -/
lemma drawn_short (a : κ) (p q : ℝ) :
    drawn a (fun t => (!₂[p + (q - p) * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] :
        EuclideanSpace ℝ (Fin 3))) (Icc 0 1) =
      drawn a (leg (1 + 2 / 3) p q) (Icc 0 1) ∪ drawn a (leg (1 + 1) q p) (Icc 0 1) := by
  have hd : Differentiable ℝ (fun t => (!₂[p + (q - p) * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] :
      EuclideanSpace ℝ (Fin 3))) :=
    (RibbonGraphExamples.contDiff_vec (contDiff_const.add (contDiff_const.mul
      (contDiff_bulge.comp (by fun_prop)))) contDiff_const (by fun_prop)).differentiable (by simp)
  have h1 := drawn_eq_of_reparam a (θ := fun u => u / 2) (differentiable_leg (1 + 2 / 3) p q) hd
    (fun u _ => ⟨1 / 2, by norm_num, (hasDerivAt_id u).div_const 2⟩) fun u hu => by
      rw [leg, show 2 * (u / 2) = u by ring, bulge_of_le_one hu.2, swellStep_of_mem hu]
      ring_nf
  have h2 := drawn_eq_of_reparam a (θ := fun u => (1 + u) / 2) (differentiable_leg (1 + 1) q p) hd
    (fun u _ => ⟨1 / 2, by norm_num, ((hasDerivAt_id u).const_add 1).div_const 2⟩) fun u hu => by
      rw [leg, show 2 * ((1 + u) / 2) = 1 + u by ring, bulge_of_one_le (by linarith [hu.1]),
        show 2 - (1 + u) = 1 - u by ring, swellStep_one_sub, swellStep_of_mem hu]
      ring_nf
  rw [h1, h2]
  norm_num
  rw [drawn_union (by norm_num) (by norm_num)]

lemma shortLeftCurve_eq :
    shortLeftCurve = fun t => !₂[5 / 12 + (1 - 5 / 12) * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] := by
  funext t
  rw [shortLeftCurve, shortLeft, show 3 * (5 / 3 + 2 * t / 3) - 5 = 2 * t by ring]
  norm_num

lemma shortRightCurve_eq :
    shortRightCurve = fun t => !₂[7 / 12 + (2 - 7 / 12) * bulge (2 * t), 0, 5 / 3 + 2 * t / 3] := by
  funext t
  rw [shortRightCurve, shortRight, show 3 * (5 / 3 + 2 * t / 3) - 5 = 2 * t by ring]
  norm_num

/-- What the closed diagram draws is what the three arcs cover. -/
theorem drawnStrands_closeUp {P V W : κ} (f : Coupon [(P, true)] [(V, true), (W, true)])
    (g : Coupon [(V, true), (W, true)] [(P, true)]) :
    (inserted f g).closeUp.drawnStrands =
      drawn P outerCurve (Icc (π + arcsin (8 / 15)) (3 * π - arcsin (8 / 15))) ∪
        drawn V shortLeftCurve (Icc 0 1) ∪ drawn W shortRightCurve (Icc 0 1) := by
  rw [drawnStrands_closeUp_legs, shortLeftCurve_eq, shortRightCurve_eq, drawn_short, drawn_short,
    drawn_outer, legs]
  ac_rfl

end Canon.ModifiedStrand

end
