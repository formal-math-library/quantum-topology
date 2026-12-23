import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.RegularShape

/-!
# Coordinates of moving points at infinity

Three moving points give coordinates to the others.  If the shape of a moving simplex tends to a
number, the limits of the coordinates of three vertices give that of the fourth.  Starting from `0`
and `1`, regular simplices reach in this way a dense set of numbers.

## Main definitions

* `KashaevVolumeConjecture.VolumeRigidity.IsFrame`: three distinct points at infinity.
* `KashaevVolumeConjecture.VolumeRigidity.HasCoordinate`: the limit of the coordinate of a point.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.HasCoordinate.of_infty`
* `KashaevVolumeConjecture.VolumeRigidity.HasCoordinate.of_triangle`
* `KashaevVolumeConjecture.VolumeRigidity.dense_of_regular`
-/

noncomputable section

open Filter Topology
open PreBloch (crossRatio det)
open scoped OnePoint Real

namespace KashaevVolumeConjecture.VolumeRigidity

/-- The determinant of two distinct points. -/
theorem det_ne_zero {a b : OnePoint ℂ} (h : a ≠ b) : det a b ≠ 0 :=
  mt (PreBloch.det_eq_zero_iff a b).1 h

/-- The value of the cross-ratio where it is infinite. -/
theorem crossRatio_self (o p i : OnePoint ℂ) : crossRatio o p i p = 0 := by
  rw [crossRatio, (PreBloch.det_eq_zero_iff p p).2 rfl, zero_mul, div_zero]

/-- Three distinct points at infinity, which give coordinates `0`, `∞` and `1`. -/
def IsFrame (o p i : OnePoint ℂ) : Prop := o ≠ p ∧ i ≠ p ∧ i ≠ o

variable {o p i a b c d : OnePoint ℂ}

/-- The difference of two coordinates. -/
theorem IsFrame.crossRatio_sub (h : IsFrame o p i) (ha : a ≠ p) (hb : b ≠ p) :
    crossRatio o p i a - crossRatio o p i b =
      det i p / det i o * det o p * (det a b / (det a p * det b p)) := by
  have h1 := det_ne_zero h.2.2
  have h2 := det_ne_zero ha
  have h3 := det_ne_zero hb
  rw [crossRatio, crossRatio]
  field_simp
  simp only [det]
  ring

theorem IsFrame.ne_zero (h : IsFrame o p i) : det i p / det i o * det o p ≠ 0 :=
  mul_ne_zero (div_ne_zero (det_ne_zero h.2.1)
    (det_ne_zero h.2.2)) (det_ne_zero h.1)

/-- The cross-ratio in coordinates. -/
theorem IsFrame.crossRatio_eq (h : IsFrame o p i) (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p)
    (hd : d ≠ p) : crossRatio a b c d =
      (crossRatio o p i d - crossRatio o p i a) * (crossRatio o p i c - crossRatio o p i b) /
      ((crossRatio o p i d - crossRatio o p i b) * (crossRatio o p i c - crossRatio o p i a)) := by
  have h0 := h.ne_zero
  rw [h.crossRatio_sub hd ha, h.crossRatio_sub hc hb, h.crossRatio_sub hd hb,
    h.crossRatio_sub hc ha]
  have h1 := det_ne_zero ha
  have h2 := det_ne_zero hb
  have h3 := det_ne_zero hc
  have h4 := det_ne_zero hd
  generalize det i p / det i o * det o p = K at h0
  rw [crossRatio]
  by_cases h5 : det d b = 0
  · simp [h5]
  by_cases h6 : det c a = 0
  · simp [h6]
  field_simp

/-- The cross-ratio with the point at infinity of the frame in the second place. -/
theorem IsFrame.crossRatio_infty (h : IsFrame o p i) (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p) :
    crossRatio a p b c = (crossRatio o p i c - crossRatio o p i a) /
      (crossRatio o p i b - crossRatio o p i a) := by
  have h0 := h.ne_zero
  rw [h.crossRatio_sub hc ha, h.crossRatio_sub hb ha]
  have h1 := det_ne_zero ha
  have h2 := det_ne_zero hb
  have h3 := det_ne_zero hc
  generalize det i p / det i o * det o p = K at h0
  rw [crossRatio]
  by_cases h5 : det b a = 0
  · simp [h5]
  field_simp

/-- The cross-ratio with the point at infinity of the frame in the last place. -/
theorem IsFrame.crossRatio_infty_right (h : IsFrame o p i) (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p) :
    crossRatio a b c p = (crossRatio o p i c - crossRatio o p i b) /
      (crossRatio o p i c - crossRatio o p i a) := by
  have h0 := h.ne_zero
  rw [h.crossRatio_sub hc ha, h.crossRatio_sub hc hb]
  have h1 := det_ne_zero ha
  have h2 := det_ne_zero hb
  have h3 := det_ne_zero hc
  have e : ∀ x, det p x = -det x p := fun x => by simp only [det]; ring
  generalize det i p / det i o * det o p = K at h0
  rw [crossRatio, e, e]
  by_cases h5 : det c a = 0
  · simp [h5]
  field_simp

/-- The coordinate of a point from the shape of a simplex with a vertex at `∞`. -/
theorem IsFrame.eq_add_mul (h : IsFrame o p i) (ha : a ≠ p) (hb : b ≠ p)
    (hs : crossRatio a p b c ≠ 0) : c ≠ p ∧ crossRatio o p i c = crossRatio o p i a +
      (crossRatio o p i b - crossRatio o p i a) * crossRatio a p b c := by
  have hc : c ≠ p := fun e => hs (e ▸ crossRatio_self a p b)
  rw [h.crossRatio_infty ha hb hc] at hs ⊢
  exact ⟨hc, by rw [mul_div_cancel₀ _ (div_ne_zero_iff.1 hs).2, add_sub_cancel]⟩

section Limit

variable {T : Type*} {l : Filter T} {o p i a b c d : T → OnePoint ℂ} {α β γ s : ℂ}

/-- The coordinate of a moving point tends to a complex number. -/
def HasCoordinate (l : Filter T) (o p i a : T → OnePoint ℂ) (α : ℂ) : Prop :=
  (∀ᶠ t in l, a t ≠ p t) ∧ Tendsto (fun t => crossRatio (o t) (p t) (i t) (a t)) l (𝓝 α)

/-- The limit of the coordinate of a point from the shape of a simplex with a vertex at `∞`. -/
theorem HasCoordinate.of_infty (h : ∀ᶠ t in l, IsFrame (o t) (p t) (i t))
    (ha : HasCoordinate l o p i a α) (hb : HasCoordinate l o p i b β)
    (hs : Tendsto (fun t => crossRatio (a t) (p t) (b t) (c t)) l (𝓝 s)) (hs0 : s ≠ 0) :
    HasCoordinate l o p i c (α + (β - α) * s) := by
  have key := h.and (ha.1.and (hb.1.and (hs.eventually_ne hs0)))
  exact ⟨key.mono fun t ht => (ht.1.eq_add_mul ht.2.1 ht.2.2.1 ht.2.2.2).1,
    (ha.2.add ((hb.2.sub ha.2).mul hs)).congr' (key.mono fun t ht =>
      (ht.1.eq_add_mul ht.2.1 ht.2.2.1 ht.2.2.2).2.symm)⟩

/-- The limit of the coordinate of a point from the shape of a simplex with three other vertices. -/
theorem HasCoordinate.of_triangle (h : ∀ᶠ t in l, IsFrame (o t) (p t) (i t))
    (ha : HasCoordinate l o p i a α) (hb : HasCoordinate l o p i b β)
    (hc : HasCoordinate l o p i c γ) (hbc : γ ≠ β)
    (hs : Tendsto (fun t => crossRatio (b t) (a t) (c t) (d t)) l (𝓝 s)) (hs0 : s ≠ 0)
    (hs1 : s ≠ (γ - α) / (γ - β)) :
    HasCoordinate l o p i d
      ((s * α - (γ - α) / (γ - β) * β) / (s - (γ - α) / (γ - β))) := by
  let q : T → ℂ := fun t =>
    (crossRatio (o t) (p t) (i t) (c t) - crossRatio (o t) (p t) (i t) (a t)) /
    (crossRatio (o t) (p t) (i t) (c t) - crossRatio (o t) (p t) (i t) (b t))
  have hq : Tendsto q l (𝓝 ((γ - α) / (γ - β))) :=
    (hc.2.sub ha.2).div (hc.2.sub hb.2) (sub_ne_zero.2 hbc)
  have hsq := (hs.sub hq).eventually_ne (sub_ne_zero.2 hs1)
  have hd : ∀ᶠ t in l, d t ≠ p t := by
    filter_upwards [h, ha.1, hb.1, hc.1, hsq] with t ht h1 h2 h3 h4 e
    exact sub_ne_zero.1 h4 (by rw [e, ht.crossRatio_infty_right h2 h1 h3])
  refine ⟨hd, (((hs.mul ha.2).sub (hq.mul hb.2)).div (hs.sub hq) (sub_ne_zero.2 hs1)).congr' ?_⟩
  filter_upwards [h, ha.1, hb.1, hc.1, hd, hs.eventually_ne hs0, hsq,
    (hc.2.sub hb.2).eventually_ne (sub_ne_zero.2 hbc)] with t ht h1 h2 h3 h4 h5 h6 h7
  refine (div_eq_iff h6).2 ?_
  have e := ht.crossRatio_eq h2 h1 h3 h4
  rw [e] at h5
  have h8 := (mul_ne_zero_iff.1 (div_ne_zero_iff.1 h5).2).1
  simp only [q, e]
  field_simp
  ring

end Limit

/-- Some turn of a short vector by a multiple of `π / 3` brings a point nearer to the origin. -/
theorem exists_norm_sub_lt {v w : ℂ} (hv : v ≠ 0) (h : ‖v‖ < ‖w‖) :
    ∃ j : ℕ, ‖w - v * regularShape ^ j‖ < ‖w‖ := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hv0 := Complex.normSq_pos.2 hv
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm] at h
  by_contra! hj
  have e3 : regularShape ^ 3 = -1 := by linear_combination (regularShape + 1) * regularShape_sq
  have key : ∀ k : ℂ, (∃ j : ℕ, regularShape ^ j = k) → ‖w‖ ≤ ‖w - v * k‖ := by
    rintro _ ⟨j, rfl⟩
    exact hj j
  have hk : ∀ k : ℂ, k.re * k.re + k.im * k.im = 1 → ‖w‖ ≤ ‖w - v * k‖ →
      2 * (k.re * (w.re * v.re + w.im * v.im) + k.im * (w.im * v.re - w.re * v.im)) ≤
        Complex.normSq v := fun k hk hk' => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm] at hk'
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im] at hk' ⊢
    linear_combination hk' + (v.re * v.re + v.im * v.im) * hk
  have e := regularShape_eq
  have h0 := hk 1 (by simp) (key _ ⟨0, pow_zero _⟩)
  have h1 := hk regularShape (by rw [e]; ring_nf; nlinarith) (key _ ⟨1, pow_one _⟩)
  have h2 := hk (regularShape - 1) (by rw [e]; simp; ring_nf; nlinarith)
    (key _ ⟨2, regularShape_sq⟩)
  have h4 := hk (-1) (by simp) (key _ ⟨3, e3⟩)
  have h5 := hk (-regularShape) (by rw [e]; simp; ring_nf; nlinarith)
    (key _ ⟨4, by rw [pow_succ, e3]; ring⟩)
  have h6 := hk (1 - regularShape) (by rw [e]; simp; ring_nf; nlinarith)
    (key _ ⟨5, by linear_combination regularShape ^ 2 * e3 - regularShape_sq⟩)
  have hPQ : (w.re * v.re + w.im * v.im) ^ 2 + (w.im * v.re - w.re * v.im) ^ 2 =
      Complex.normSq w * Complex.normSq v := by
    simp only [Complex.normSq_apply]
    ring
  rw [e] at h1 h2 h5 h6
  simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
    Complex.sub_im] at h0 h1 h2 h4 h5 h6
  generalize w.re * v.re + w.im * v.im = P at *
  generalize w.im * v.re - w.re * v.im = Q at *
  generalize Complex.normSq v = N at *
  generalize Complex.normSq w = M at *
  have q0 : (2 * P) ^ 2 ≤ N ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have q1 : (P + √3 * Q) ^ 2 ≤ N ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have q2 : (-P + √3 * Q) ^ 2 ≤ N ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith

/-- A set of numbers with `0` and `1` that contains the vertices and the centres of the equilateral
triangles over its pairs is dense. -/
theorem dense_of_regular {S : Set ℂ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + (b - a) * regularShape ∈ S)
    (hS' : ∀ a ∈ S, ∀ b ∈ S, a + (b - a) * ((1 + regularShape) / 3) ∈ S) : Dense S := by
  have hn : ‖(1 + regularShape) / 3‖ < 1 := by
    rw [norm_div, div_lt_one (by simp)]
    refine (norm_add_le _ _).trans_lt ?_
    have : ‖regularShape‖ = 1 := by
      rw [regularShape, Hyperbolic.angleVertex, div_self, Complex.ofReal_one, one_mul,
        Complex.norm_exp_ofReal_mul_I]
      rw [Real.sin_pi_div_three]
      positivity
    simp [this]
    norm_num
  have hC : ∀ {k : ℂ}, (∀ a ∈ S, ∀ b ∈ S, a + (b - a) * k ∈ S) →
      ∀ a ∈ closure S, ∀ b ∈ closure S, ∀ n : ℕ, a + (b - a) * k ^ n ∈ closure S := by
    intro k hk a ha b hb n
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have := map_mem_closure₂ (f := fun a b => a + (b - a) * k) (by fun_prop) ha ih hk
      convert this using 1
      ring
  intro z
  by_contra hz
  obtain ⟨a, ha, hr⟩ := isClosed_closure.exists_infDist_eq_dist ⟨0, subset_closure h0⟩ z
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ closure S, b ≠ a := by
    by_cases h : (0 : ℂ) = a
    · exact ⟨1, subset_closure h1, fun e => one_ne_zero (e.trans h.symm)⟩
    · exact ⟨0, subset_closure h0, h⟩
  have hza : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => hz (e ▸ ha))
  have hlim : Tendsto (fun n : ℕ => ‖(b - a) * ((1 + regularShape) / 3) ^ n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).const_mul (b - a)).norm
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hza).exists
  have hk : (1 + regularShape) / 3 ≠ 0 := by
    rw [regularShape_eq]
    exact fun h => by have := congrArg Complex.re h; norm_num at this
  obtain ⟨j, hj⟩ := exists_norm_sub_lt (mul_ne_zero (sub_ne_zero.2 hba) (pow_ne_zero n hk)) hn
  have h2 := hC hS a ha _ (hC hS' a ha b hb n) j
  rw [add_sub_cancel_left] at h2
  have h3 := Metric.infDist_le_dist_of_mem (x := z) h2
  rw [hr, dist_eq_norm, dist_eq_norm, ← sub_sub] at h3
  exact hj.not_ge h3

end KashaevVolumeConjecture.VolumeRigidity
