import Canon.Other.Proofs.Lemmas.Analysis.RoundedPolygon
import Canon.Other.Proofs.Lemmas.Skein.Torus.Corner

/-!
# Corners of the shape of the smoothing models

A polygon may be rounded with any ramp that vanishes before the corner and is the identity after
it. The rounded corner of the smoothing models is such a ramp, and the ramps form a convex set,
so a polygon rounded by one is joined linearly to the same polygon rounded by another.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff

namespace Canon.Skein.Torus

/-- A ramp for rounding corners: smooth, zero before the corner, the identity after it, symmetric
about it and positive at it. -/
structure IsRamp (r : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ r
  of_le : ∀ s ≤ -(1 / 4 : ℝ), r s = 0
  neg : ∀ s, r (-s) = r s - s
  nonneg : ∀ s, 0 ≤ r s
  pos_zero : 0 < r 0
  le_quarter : ∀ s ≤ (1 / 4 : ℝ), r s ≤ 1 / 4

namespace IsRamp

variable {r : ℝ → ℝ} (hr : IsRamp r)
include hr

/-- After the corner a ramp is the identity. -/
lemma of_ge {s : ℝ} (hs : 1 / 4 ≤ s) : r s = s := by
  have := hr.neg s
  rw [hr.of_le (-s) (by linarith)] at this
  linarith

/-- A ramp is at least the identity. -/
lemma le_self (s : ℝ) : s ≤ r s := by
  linarith [hr.neg s, hr.nonneg (-s)]

/-- Before the end of the step a ramp is less than one half. -/
lemma lt_half {s : ℝ} (hs : s < 1 / 2) : r s < 1 / 2 := by
  rcases le_total s (1 / 4) with h | h
  · linarith [hr.le_quarter s h]
  · rwa [hr.of_ge h]

/-- After the start of the step the other weight is less than one half. -/
lemma sub_lt_half {s : ℝ} (hs : -(1 / 2) < s) : r s - s < 1 / 2 := by
  rw [← hr.neg]
  exact hr.lt_half (by linarith)

end IsRamp

/-- Convex combinations of ramps are ramps. -/
lemma IsRamp.combination {r r' : ℝ → ℝ} (hr : IsRamp r) (hr' : IsRamp r') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsRamp fun s => (1 - u) * r s + u * r' s := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  refine ⟨(contDiff_const.mul hr.smooth).add (contDiff_const.mul hr'.smooth),
    fun s hs => by simp [hr.of_le s hs, hr'.of_le s hs],
    fun s => by rw [hr.neg, hr'.neg]; ring,
    fun s => add_nonneg (mul_nonneg h1 (hr.nonneg s)) (mul_nonneg hu.1 (hr'.nonneg s)), ?_,
    fun s hs => ?_⟩
  · rcases hu.1.eq_or_lt with h | h
    · subst h; simpa using hr.pos_zero
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hr.pos_zero.le) (mul_pos h hr'.pos_zero)
  · nlinarith [mul_le_mul_of_nonneg_left (hr.le_quarter s hs) h1,
      mul_le_mul_of_nonneg_left (hr'.le_quarter s hs) hu.1]

/-- The ramp of the smoothing models, straight outside `(-1/16, 1/16)`. -/
def modelRamp (s : ℝ) : ℝ := (s + cornerDist (2 * s) / 2) / 2

/-- The absolute value is below the rounded one. -/
lemma abs_le_cornerDist (s : ℝ) : |s| ≤ cornerDist s := by
  rw [cornerDist, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) (bend_nonneg _)))

/-- Outside the middle the ramp of the models is straight. -/
lemma modelRamp_of_le {s : ℝ} (hs : s ≤ -(1 / 16)) : modelRamp s = 0 := by
  rw [modelRamp, cornerDist_eq_abs (by rw [abs_of_neg] <;> linarith), abs_of_neg (by linarith)]
  ring

/-- The ramp of the models is a ramp. -/
lemma isRamp_modelRamp : IsRamp modelRamp := by
  refine ⟨(contDiff_id.add ((contDiff_cornerDist.comp (contDiff_const.mul contDiff_id)).div_const
      2)).div_const 2, fun s hs => modelRamp_of_le (by linarith), fun s => ?_, fun s => ?_, ?_,
    fun s hs => ?_⟩
  · simp only [modelRamp, mul_neg, cornerDist_neg]; ring
  · have := (abs_le.1 (abs_le_cornerDist (2 * s))).1
    unfold modelRamp; linarith
  · have := cornerDist_pos (2 * 0)
    simp only [modelRamp, mul_zero] at this ⊢; linarith
  · rcases lt_or_ge |2 * s| (1 / 8) with h | h
    · have := cornerDist_le h
      unfold modelRamp; linarith
    · rw [modelRamp, cornerDist_eq_abs h]
      rcases abs_choice (2 * s) with e | e <;> rw [e] <;> linarith

/-- The ramp of rounded polygons is a ramp. -/
lemma isRamp_edgeRamp : IsRamp edgeRamp := by
  have hneg : ∀ s, edgeRamp (-s) = edgeRamp s - s := by
    have hd : ∀ s, HasDerivAt (fun x => edgeRamp (-x) - edgeRamp x + x) 0 s := fun s => by
      refine ((((hasDerivAt_edgeRamp (-s)).comp s (hasDerivAt_neg s)).sub
        (hasDerivAt_edgeRamp s)).add (hasDerivAt_id s)).congr_deriv ?_
      linear_combination -cornerWeight_add_neg s
    intro s
    have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
      s 0
    simp only [neg_zero, sub_self, add_zero] at h
    linarith
  refine ⟨contDiff_edgeRamp, fun s hs => edgeRamp_of_le hs, hneg, edgeRamp_nonneg, ?_,
    fun s hs => (monotone_edgeRamp hs).trans edgeRamp_quarter.le⟩
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_cornerWeight.intervalIntegrable _ _) (fun u hu => ?_) (by norm_num)
  exact smoothTransition.pos_of_pos (by linarith [hu.1])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The piece around its `k`-th vertex of a polygon rounded by a ramp. -/
def cornerPiece (r : ℝ → ℝ) (P : ℤ → E) (k : ℤ) (t : ℝ) : E :=
  P k + (t - k) • (P k - P (k - 1)) + r (t - k) • (P (k + 1) - P k - (P k - P (k - 1)))

/-- The polygon through a sequence of points at unit time per step, rounded by a ramp. -/
def cornerPath (r : ℝ → ℝ) (P : ℤ → E) (t : ℝ) : E := cornerPiece r P (round t) t

/-- With the ramp of rounded polygons this is the rounded polygon. -/
lemma cornerPath_edgeRamp (P : ℤ → E) : cornerPath edgeRamp P = rounded P := rfl

/-- The piece of the heights around the `k`-th vertex. -/
def bumpPiece (c : ℤ → ℝ) (k : ℤ) (t : ℝ) : ℝ := 1 / 2 + c k * (bend ((8 * (t - k)) ^ 2) / 8)

/-- Heights along a rounded polygon: one half, with bumps of the crossing model at the vertices. -/
def bumpPath (c : ℤ → ℝ) (t : ℝ) : ℝ := bumpPiece c (round t) t

/-- Something defined piecewise by the nearest vertex agrees with the piece of every vertex at
distance at most `3 / 4`, when neighbouring pieces agree between the vertices. -/
lemma piece_round {α : Type*} {f : ℤ → ℝ → α}
    (hf : ∀ (k : ℤ) (t : ℝ), 1 / 4 ≤ t - k → t - k ≤ 3 / 4 → f (k + 1) t = f k t)
    {k : ℤ} {t : ℝ} (h : |t - k| ≤ 3 / 4) : f (round t) t = f k t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sub_round t)
  have hlt : |((round t - k : ℤ) : ℝ)| < 2 := by
    rw [abs_lt]; push_cast; constructor <;> linarith
  obtain ⟨h3, h4⟩ := abs_lt.1 (show |round t - k| < 2 by exact_mod_cast hlt)
  rcases (show round t = k - 1 ∨ round t = k ∨ round t = k + 1 by omega) with e | e | e
  · rw [e] at r1 r2 ⊢
    push_cast at r1 r2
    have := hf (k - 1) t (by push_cast; linarith) (by push_cast; linarith)
    rw [sub_add_cancel] at this
    exact this.symm
  · rw [e]
  · rw [e] at r1 r2 ⊢
    push_cast at r1 r2
    exact hf k t (by linarith) (by linarith)

variable {r : ℝ → ℝ} {P : ℤ → E}

/-- A rounded polygon is given by the piece of any vertex at distance at most `3 / 4`. -/
lemma cornerPath_eq (hr : IsRamp r) {k : ℤ} {t : ℝ} (h : |t - k| ≤ 3 / 4) :
    cornerPath r P t = cornerPiece r P k t := by
  refine piece_round (f := cornerPiece r P) (fun j s h1 h2 => ?_) h
  have a : r (s - j) = s - j := hr.of_ge h1
  have b : r (s - ((j + 1 : ℤ) : ℝ)) = 0 := hr.of_le _ (by push_cast; linarith)
  simp only [cornerPiece, a, b, zero_smul, add_zero, add_sub_cancel_right]
  push_cast
  module

/-- The heights are given by the piece of any vertex at distance at most `3 / 4`. -/
lemma bumpPath_eq (c : ℤ → ℝ) {k : ℤ} {t : ℝ} (h : |t - k| ≤ 3 / 4) :
    bumpPath c t = bumpPiece c k t := by
  refine piece_round (f := bumpPiece c) (fun j s h1 h2 => ?_) h
  have hz : ∀ x : ℝ, 1 / 16 ≤ |x| → bend ((8 * x) ^ 2) = 0 := fun x hx => bend_eq_zero (by
    nlinarith [sq_abs x, abs_nonneg x])
  simp only [bumpPiece,
    hz _ (show (1 : ℝ) / 16 ≤ |s - j| from le_trans (by linarith) (le_abs_self _)),
    hz _ (show (1 : ℝ) / 16 ≤ |s - ((j + 1 : ℤ) : ℝ)| from
      le_trans (by push_cast; linarith) (neg_le_abs _))]
  ring

/-- Around any time a rounded polygon and its heights are one piece. -/
lemma abs_sub_round_lt {t y : ℝ} (hy : |y - t| < 1 / 4) : |y - round t| ≤ 3 / 4 := by
  linarith [abs_sub_le y t (round t), abs_sub_round t]

/-- Rounded polygons are smooth, jointly in the parameters on which the vertices and the ramp
depend smoothly. -/
lemma contDiff_cornerPath {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : X → ℤ → E}
    {ρ : X → ℝ → ℝ} (hQ : ∀ k, ContDiff ℝ ∞ fun x => Q x k)
    (hρ : ContDiff ℝ ∞ fun p : X × ℝ => ρ p.1 p.2) (hramp : ∀ x, IsRamp (ρ x)) :
    ContDiff ℝ ∞ fun p : X × ℝ => cornerPath (ρ p.1) (Q p.1) p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set k := round p.2
  have hv : ∀ j, ContDiff ℝ ∞ fun q : X × ℝ => Q q.1 j := fun j => (hQ j).comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun q : X × ℝ => q.2 - k := contDiff_snd.sub contDiff_const
  have hc : ContDiff ℝ ∞ fun q : X × ℝ => cornerPiece (ρ q.1) (Q q.1) k q.2 :=
    ((hv k).add (ht.smul ((hv k).sub (hv (k - 1))))).add
      ((hρ.comp (contDiff_fst.prodMk ht)).smul
        (((hv (k + 1)).sub (hv k)).sub ((hv k).sub (hv (k - 1)))))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (f := fun q : X × ℝ => |q.2 - p.2|) (by fun_prop)
    continuous_const).mem_nhds (show |p.2 - p.2| < 1 / 4 by simp)] with q hq
  exact cornerPath_eq (hramp _) (abs_sub_round_lt hq)

/-- A rounded polygon is smooth. -/
lemma contDiff_cornerPath_curve (hr : IsRamp r) (P : ℤ → E) : ContDiff ℝ ∞ (cornerPath r P) :=
  (contDiff_cornerPath (X := ℝ) (Q := fun _ => P) (ρ := fun _ => r) (fun _ => contDiff_const)
    (hr.smooth.comp contDiff_snd) fun _ => hr).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The heights are smooth. -/
lemma contDiff_bumpPath (c : ℤ → ℝ) : ContDiff ℝ ∞ (bumpPath c) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  have hc : ContDiff ℝ ∞ (bumpPiece c (round t)) :=
    contDiff_const.add (contDiff_const.mul ((contDiff_bend.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).pow 2)).div_const 8))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  exact bumpPath_eq c (abs_sub_round_lt hy)

/-- The heights lie well inside `(0, 1)` when the coefficients are at most one. -/
lemma bumpPath_mem {c : ℤ → ℝ} (hc : ∀ k, |c k| ≤ 1) (t : ℝ) :
    bumpPath c t ∈ Icc (63 / 128 : ℝ) (65 / 128) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hc (round t))
  have a := bend_nonneg ((8 * (t - (round t : ℝ))) ^ 2)
  have b := bend_le ((8 * (t - (round t : ℝ))) ^ 2)
  constructor <;> simp only [bumpPath, bumpPiece] <;> nlinarith

/-- A rounded polygon repeats with a shift when its vertices do. -/
lemma cornerPath_add_period {L : ℤ} {v : E} (h : ∀ k, P (k + L) = P k + v) (t : ℝ) :
    cornerPath r P (t + L) = cornerPath r P t + v := by
  simp only [cornerPath, round_add_intCast, cornerPiece, h,
    show round t + L - 1 = round t - 1 + L by ring, show round t + L + 1 = round t + 1 + L by ring]
  push_cast
  rw [show t + (L : ℝ) - ((round t : ℝ) + L) = t - round t by ring]
  module

/-- The heights repeat when the coefficients do. -/
lemma bumpPath_add_period {c : ℤ → ℝ} {L : ℤ} (h : ∀ k, c (k + L) = c k) (t : ℝ) :
    bumpPath c (t + L) = bumpPath c t := by
  rw [bumpPath, round_add_intCast, bumpPiece, bumpPath, bumpPiece, h]
  push_cast
  rw [show t + (L : ℝ) - ((round t : ℝ) + L) = t - round t by ring]

/-- A rounded polygon is immersed when no combination with sum one of two successive steps
vanishes. -/
lemma deriv_cornerPath_ne_zero (hr : IsRamp r)
    (h : ∀ (k : ℤ) (a b : ℝ), a + b = 1 → a • (P k - P (k - 1)) + b • (P (k + 1) - P k) ≠ 0)
    (t : ℝ) : deriv (cornerPath r P) t ≠ 0 := by
  set k := round t
  have hs : HasDerivAt (fun u : ℝ => u - k) 1 t := (hasDerivAt_id t).sub_const _
  have he : cornerPath r P =ᶠ[𝓝 t] cornerPiece r P k := by
    filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    exact cornerPath_eq hr (abs_sub_round_lt hy)
  have hd : HasDerivAt (cornerPiece r P k) ((1 - deriv r (t - k)) • (P k - P (k - 1)) +
      deriv r (t - k) • (P (k + 1) - P k)) t :=
    (((hs.smul_const (P k - P (k - 1))).const_add (P k)).add
      ((((hr.smooth.differentiable (by simp) (t - k)).hasDerivAt).comp t hs).smul_const
        (P (k + 1) - P k - (P k - P (k - 1))))).congr_deriv (by module)
  rw [he.deriv_eq, hd.deriv]
  exact h k _ _ (by ring)

end Canon.Skein.Torus

end
