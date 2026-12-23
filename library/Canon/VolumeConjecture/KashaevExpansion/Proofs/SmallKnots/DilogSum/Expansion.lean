import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.SumExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound

/-!
# The expansion of a q-Pochhammer sum at a saddle

Bounds of elementary functions on a compact set `K` of real points give the expansion of the sum
to all orders: outside `K` the real value is below a level `r` under the saddle value; on `K` the
quadratic bound along imaginary segments keeps the shifted lines, and the plane through the
critical point away from a convex `R₀`, below `r`; on `R₀` the curvature form is positive.

## Main definitions

* `DilogData.gradient`: the gradient of the potential.
* `DilogData.SaddleBounds`: the bounds to be certified.
* `DilogData.rate`, `DilogData.signSum`: the exponential and the polynomial rate.

## Main results

* `DilogData.exists_hasExpansion`: the expansion, with a leading coefficient that is not zero.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog Filter Topology Asymptotics
open Canon.FiveTwo (strip logTerm logTermDeriv curvature hasDerivAt_logTerm)
open scoped Matrix

namespace VolumeConjecture.Expansion

variable {n : ℕ}

namespace DilogData

variable (D : DilogData n)

/-- The gradient of the potential. -/
def gradient (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  ∑ j, ((D.term j).sign : ℂ) * ((D.term j).coeff i : ℂ) * logTerm ((D.term j).arg z) +
    2 * Real.pi * I * (∑ l, ((D.quad i l : ℂ) + (D.quad l i : ℂ)) * z l + D.linN i)

/-- The Hessian of the potential. -/
def hessian (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i l =>
  ∑ j, ((D.term j).sign : ℂ) * ((D.term j).coeff i : ℂ) * ((D.term j).coeff l : ℂ) *
      logTermDeriv ((D.term j).arg z) +
    2 * Real.pi * I * ((D.quad i l : ℂ) + (D.quad l i : ℂ))

/-- The derivative along a line is the pairing with the gradient. -/
theorem lineDeriv_eq_sum (z q : Fin n → ℂ) :
    D.lineDeriv z q = ∑ i, D.gradient z i * q i := by
  have hsym : ∑ i, ∑ l, (D.quad i l : ℂ) * (z i * q l + q i * z l) =
      ∑ i, (∑ l, ((D.quad i l : ℂ) + (D.quad l i : ℂ)) * z l) * q i := by
    simp only [mul_add, sum_add_distrib, sum_mul, add_mul]
    rw [add_comm, sum_comm (f := fun i l => (D.quad i l : ℂ) * (z i * q l))]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)
      (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)
  rw [lineDeriv, hsym]
  simp only [gradient, add_mul, mul_add, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin D.numTerms)))]
  simp only [mul_assoc, mul_comm (logTerm _)]

/-- The derivative of the gradient. -/
theorem hasDerivAt_gradient {z : Fin n → ℂ} (hz : z ∈ D.domain) (q : Fin n → ℂ) (i : Fin n) :
    HasDerivAt (fun t : ℂ => D.gradient (z + t • q) i) (∑ l, D.hessian z i l * q l) 0 := by
  have h0 : z + (0 : ℂ) • q ∈ D.domain := by simpa using hz
  have h1 := HasDerivAt.fun_sum (u := univ) fun j (_ : j ∈ univ) =>
    ((hasDerivAt_logTerm (h0 j).1 (h0 j).2).comp (0 : ℂ)
      (D.hasDerivAt_arg_line j z q 0)).const_mul
        (((D.term j).sign : ℂ) * ((D.term j).coeff i : ℂ))
  have hx : ∀ l, HasDerivAt (fun t : ℂ => (z + t • q) l) (q l) 0 := fun l => by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (q l)).const_add (z l)
  have h2 := ((HasDerivAt.fun_sum (u := univ) fun l (_ : l ∈ univ) =>
    (hx l).const_mul ((D.quad i l : ℂ) + (D.quad l i : ℂ))).add_const (D.linN i : ℂ)).const_mul
      (2 * (Real.pi : ℂ) * I)
  refine (h1.add h2).congr_deriv ?_
  simp only [hessian, zero_smul, add_zero, add_mul, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, mul_left_comm (logTermDeriv _), mul_comm (logTermDeriv _), mul_add,
    add_mul, mul_sum, sum_add_distrib]

/-- The sum of the signs, twice the power of `√N` in the prefactor. -/
def signSum : ℤ := ∑ j, (D.term j).sign

/-- The exponential rate of the sum, with saddle `z₀`. -/
def rate (z₀ : Fin n → ℂ) : ℂ := D.potential z₀ - D.signSum * (Real.pi * I / 8)

/-- The prefactor is `exp (- π i σ N / 8) (√N) ^ σ` times an expansion, `σ` the sum of the
signs. -/
theorem exists_hasExpansion_prefactor :
    ∃ b : ℕ → ℂ, b 0 ≠ 0 ∧ HasExpansion
      (fun N : ℕ => D.prefactor N / (exp (N * -(D.signSum * (Real.pi * I / 8))) *
        ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum)) b := by
  obtain ⟨b, hb0, hb⟩ := exists_hasExpansion_comp_inv
    (G := fun w => exp (D.signSum * (Real.pi * I / 4 - Real.pi * I / 12 * w)))
    (by fun_prop)
  refine ⟨b, hb0 ▸ exp_ne_zero _, hb.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsqrt : ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum = exp (D.signSum * ((Real.log N : ℂ) / 2)) := by
    rw [exp_int_mul, show (Real.log N : ℂ) / 2 = ((Real.log N / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_exp, ← Real.log_sqrt hN'.le, Real.exp_log (Real.sqrt_pos.2 hN')]
  simp only [prefactor]
  rw [hsqrt, ← exp_add, ← exp_sub, qdilog_endpoint hN, dilog_half]
  simp only [signSum]
  congr 1
  push_cast
  ring

/-- The bounds that give the expansion at the critical point `x₀ + i v`, on the region `K` with
the concavity region `R₀`, the height `Y`, the form bound `c` and the level `r`. -/
structure SaddleBounds (x₀ v : Fin n → ℝ) (K R₀ : Set (Fin n → ℝ)) (Y c r : ℝ) : Prop where
  isCompact : IsCompact K
  box : ∀ x ∈ K, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
  inner : ∀ x ∈ K, ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1
  height_pos : 0 < Y
  form_pos : 0 < c
  critical : ∀ i, D.gradient (complexPoint x₀ v) i = 0
  le_value : r ≤ (D.potential (complexPoint x₀ v)).re
  subset : R₀ ⊆ K
  convex : Convex ℝ R₀
  mem_interior : x₀ ∈ interior R₀
  outside : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1) → x ∉ interior K → D.realValue x < r
  lines : ∀ x ∈ K, ∀ i, ∀ y : ℝ, |y| = Y → ∃ e, e - 2 * Real.pi * Y < r ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, (D.potential (complexPoint x (s • Pi.single i y))).re ≤
      (1 - s) * D.realValue x + s * e
  plane : ∀ x ∈ K, x ∉ R₀ → ∃ e, e < r ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (D.potential (complexPoint x (s • v))).re ≤ (1 - s) * D.realValue x + s * e
  concave : ∀ x ∈ R₀, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ h, c * ‖h‖ ^ 2 ≤ D.form x (s • v) h

namespace SaddleBounds

variable {D} {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y c r : ℝ}
  (B : D.SaddleBounds x₀ v K R₀ Y c r)
include B

theorem mem_domain {x : Fin n → ℝ} (hx : x ∈ K) (y : Fin n → ℝ) : complexPoint x y ∈ D.domain :=
  D.complexPoint_mem_domain (B.inner x hx) y

theorem mem_set : x₀ ∈ K := B.subset (interior_subset B.mem_interior)

/-- Off the level the imaginary segment over `R₀` is convex. -/
theorem re_segment_le {x : Fin n → ℝ} (hx : x ∈ R₀) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (D.potential (complexPoint x (s • v))).re ≤
      (1 - s) * (D.potential (complexPoint x 0)).re + s * (D.potential (complexPoint x v)).re := by
  have e : ∀ t : ℝ, complexPoint x 0 + (t : ℂ) • complexPoint 0 v = complexPoint x (t • v) :=
    fun t => by
      funext i
      simp [mul_assoc]
  have hd := fun t : ℝ => D.hasDerivAt_re_line (z := complexPoint x 0) (q := complexPoint 0 v)
    (s := t) (by rw [e]; exact B.mem_domain (B.subset hx) _)
  simp only [e] at hd
  have hc : ConvexOn ℝ (Set.Icc 0 1) fun t : ℝ => (D.potential (complexPoint x (t • v))).re :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (hd t).1.continuousAt.continuousWithinAt)
      (fun t _ => (hd t).1.hasDerivWithinAt) (fun t _ => (hd t).2.hasDerivWithinAt) fun t ht => by
        rw [D.re_lineDeriv2_imag (B.inner x (B.subset hx))]
        refine le_trans ?_ (B.concave x hx t (interior_subset ht) v)
        have := B.form_pos
        positivity
  have h := hc.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  simpa using h

/-- The saddle value is at most the real value below it. -/
theorem le_re_potential :
    (D.potential (complexPoint x₀ v)).re ≤ (D.potential (complexPoint x₀ 0)).re := by
  have hx := interior_subset B.mem_interior
  have e : ∀ t : ℝ, complexPoint x₀ v + (t : ℂ) • complexPoint 0 (-v) =
      complexPoint x₀ ((1 - t) • v) := fun t => by
    funext i
    simp
    ring
  have hd := fun t : ℝ => D.hasDerivAt_re_line (z := complexPoint x₀ v) (q := complexPoint 0 (-v))
    (s := t) (by rw [e]; exact B.mem_domain B.mem_set _)
  simp only [e] at hd
  have h := Canon.FiveTwo.le_add_of_deriv2_le (K := 0) (fun t _ => (hd t).1.neg)
    (fun t _ => (hd t).2.neg) fun t ht => ?_
  · simp only [sub_self, zero_smul, sub_zero, one_smul, lineDeriv_eq_sum, B.critical, zero_mul,
      sum_const_zero, zero_re, neg_zero, add_zero, zero_div, Pi.neg_apply] at h
    linarith
  · rw [D.re_lineDeriv2_imag (B.inner x₀ B.mem_set), neg_nonpos]
    refine le_trans ?_ (B.concave x₀ hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (-v))
    have := B.form_pos
    positivity

/-- The plane through the critical point over `R₀`. -/
theorem re_plane_le {x : Fin n → ℝ} (hx : x ∈ R₀) :
    (D.potential (complexPoint x v)).re ≤
      (D.potential (complexPoint x₀ v)).re - c / 2 * ‖x - x₀‖ ^ 2 := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, x₀ + s • (x - x₀) ∈ R₀ := fun s hs =>
    B.convex.add_smul_sub_mem (interior_subset B.mem_interior) hx hs
  refine (D.re_potential_le_of_form (c := c * ‖x - x₀‖ ^ 2)
    (fun q => by simp [lineDeriv_eq_sum, B.critical])
    (fun s hs j => B.inner _ (B.subset (hseg s hs)) j) fun s hs => ?_).trans (le_of_eq (by ring))
  simpa using B.concave _ (hseg s hs) 1 (by simp) (x - x₀)

/-- The hypothesis of the lattice expansion on the plane. -/
theorem re_plane_lt {x : Fin n → ℝ} (hx : x ∈ K) (hne : x ≠ x₀) :
    (D.potential (complexPoint x v)).re < (D.potential (complexPoint x₀ v)).re := by
  by_cases h : x ∈ R₀
  · have h1 := B.re_plane_le h
    have : 0 < c / 2 * ‖x - x₀‖ ^ 2 := by
      have := B.form_pos
      have := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    linarith
  · obtain ⟨e, hlt, he⟩ := B.plane x hx h
    have h1 := he 1 (by simp)
    simp only [one_smul, sub_self, zero_mul, one_mul, zero_add] at h1
    linarith [B.le_value]

/-- The hypothesis of the lattice expansion on the segments towards the plane. -/
theorem re_segment_lt {x : Fin n → ℝ} (hx : x ∈ K)
    (hlow : (D.potential (complexPoint x 0)).re < (D.potential (complexPoint x₀ v)).re) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (D.potential (complexPoint x (s • v))).re < (D.potential (complexPoint x₀ v)).re := by
  by_cases h : x ∈ R₀
  · have hne : x ≠ x₀ := fun e => by linarith [B.le_re_potential, e ▸ hlow]
    have := B.re_segment_le h hs
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left (B.re_plane_lt hx hne) h0,
        mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.2 hs.2)]
  · obtain ⟨e, hlt, he⟩ := B.plane x hx h
    have h1 := he s hs
    rw [D.re_potential_real (B.inner x hx)] at hlow
    rcases hs.1.eq_or_lt with rfl | h0
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
      linarith
    · nlinarith [mul_lt_mul_of_pos_left (hlt.trans_le B.le_value) h0,
        mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.2 hs.2)]

/-- The hypothesis of the lattice expansion on the lines parallel to the imaginary axes. -/
theorem re_side_lt {x : Fin n → ℝ} (hx : x ∈ K)
    (hlow : (D.potential (complexPoint x 0)).re < (D.potential (complexPoint x₀ v)).re) (i : Fin n)
    {y : ℝ} (hy : |y| ≤ Y) :
    (D.potential (complexPoint x (Pi.single i y))).re - 2 * Real.pi * |y| <
      (D.potential (complexPoint x₀ v)).re := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa using hlow
  have hY := B.height_pos
  have ha : 0 < |y| := abs_pos.2 hy0
  obtain ⟨w, hw, e⟩ : ∃ w, |w| = Y ∧ y = |y| / Y * w := by
    refine ⟨y * (Y / |y|), ?_, by field_simp⟩
    rw [abs_mul, abs_of_pos (div_pos hY ha), mul_div_cancel₀ _ ha.ne']
  obtain ⟨e', hlt, he⟩ := B.lines x hx i w hw
  set s := |y| / Y with hs_def
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hY).2 hy⟩
  have hs0 : 0 < s := div_pos ha hY
  have h1 := he s hs
  rw [show s • Pi.single i w = (Pi.single i y : Fin n → ℝ) by
    rw [← Pi.single_smul, smul_eq_mul, ← e]] at h1
  rw [D.re_potential_real (B.inner x hx)] at hlow
  have hys : |y| = s * Y := by rw [hs_def, div_mul_cancel₀ _ hY.ne']
  rw [hys]
  nlinarith [mul_lt_mul_of_pos_left (hlt.trans_le B.le_value) hs0,
    mul_le_mul_of_nonneg_left hlow.le (sub_nonneg.2 hs.2)]

end SaddleBounds

/-- A compact neighbourhood in the domain of the segments of the lattice expansion. -/
theorem exists_compact_nhds {Z : Set (Fin n → ℂ)} (hZ : IsCompact Z) (hZU : Z ⊆ D.domain) :
    ∃ U, IsOpen U ∧ Z ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ D.domain := by
  obtain ⟨δ, hδ, h⟩ := hZ.exists_cthickening_subset_open D.isOpen_domain hZU
  have hc : closure (Metric.thickening δ Z) ⊆ Metric.cthickening δ Z :=
    Metric.closure_thickening_subset_cthickening _ _
  exact ⟨_, Metric.isOpen_thickening, Metric.self_subset_thickening hδ Z,
    hZ.cthickening.of_isClosed_subset isClosed_closure hc, hc.trans h⟩

/-- A bound uniform in the points of a compact set for the distance to the cube. -/
theorem eventually_outside_le {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y c r : ℝ}
    (B : D.SaddleBounds x₀ v K R₀ Y c r) :
    ∃ η > 0, ∀ᶠ N : ℕ in atTop, ∀ k ∈ D.indices N, cellCenter N k ∉ K →
      D.realValue (cellCenter N k) ≤ r - η := by
  set E : (Fin n → ℝ) → ℝ := fun x => max (r - D.realValue x)
    (∑ j, max (max (-(D.term j).realArg x) ((D.term j).realArg x - 1)) 0) with hE
  set A := Set.Icc (0 : Fin n → ℝ) 1 \ interior K
  have hA : IsCompact A := isCompact_Icc.diff isOpen_interior
  have hEc : ContinuousOn E A := ((continuous_const.sub D.continuous_realValue).max
    (continuous_finsetSum _ fun j _ => (((D.term j).continuous_realArg.neg.max
      ((D.term j).continuous_realArg.sub continuous_const)).max continuous_const))).continuousOn
  have hpos : ∀ x ∈ A, 0 < E x := fun x hx => by
    by_contra hle
    obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 hle)
    have h3 : ∀ j, (D.term j).realArg x ∈ Set.Icc (0 : ℝ) 1 := fun j => by
      have h := (sum_eq_zero_iff_of_nonneg fun j _ => le_max_right _ _).1
        (le_antisymm h2 (sum_nonneg fun j _ => le_max_right _ _)) j (mem_univ j)
      obtain ⟨h, -⟩ := max_le_iff.1 h.le
      obtain ⟨a, b⟩ := max_le_iff.1 h
      exact ⟨by linarith, by linarith⟩
    linarith [B.outside x (fun i => ⟨hx.1.1 i, hx.1.2 i⟩) h3 hx.2]
  obtain ⟨η, hη, hηE⟩ : ∃ η > 0, ∀ x ∈ A, η ≤ E x := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hA.exists_isMinOn h hEc
      exact ⟨E x₁, hpos x₁ hx₁, fun x hx => hmin hx⟩
  refine ⟨η, hη, ?_⟩
  have hlim : Tendsto (fun N : ℕ => (∑ j, |((D.term j).shift).re|) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_lt_const hη, eventually_gt_atTop 0] with N hN hN0 k hk hkK
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hbox : cellCenter N k ∈ A := by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => hkK (interior_subset h)⟩ <;>
    · obtain ⟨h0, h1⟩ := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 (mem_filter.1 hk).1 i)
      have h0' : (0 : ℝ) ≤ k i := Int.cast_nonneg_iff.2 h0
      have h1' : (k i : ℝ) + 1 ≤ N := by exact_mod_cast Int.add_one_le_iff.2 h1
      simp only [Pi.zero_apply, Pi.one_apply, cellCenter]
      first | positivity | (rw [div_le_one (by positivity)]; linarith)
  have hexc : ∑ j, max (max (-(D.term j).realArg (cellCenter N k))
      ((D.term j).realArg (cellCenter N k) - 1)) 0 < η := by
    refine lt_of_le_of_lt ?_ hN
    rw [sum_div]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨h0, h1⟩ := (mem_filter.1 hk).2 j
    have harg : (D.term j).realArg (cellCenter N k) + ((D.term j).shift).re / N =
        (2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) := by
      have h := congrArg re ((D.term j).arg_cellCenter hN0 k)
      rw [DilogTerm.arg_complexPoint,
        show (2 * ((D.term j).index N k : ℂ) + 1) / (2 * N) =
          (((2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by push_cast; ring] at h
      rw [ofReal_re] at h
      simpa [Complex.div_natCast_re] using h
    have l0 : 0 ≤ (2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) := by
      have : (0 : ℝ) ≤ (D.term j).index N k := Int.cast_nonneg_iff.2 h0
      positivity
    have l1 : (2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : ((D.term j).index N k : ℝ) + 1 ≤ N := by exact_mod_cast Int.add_one_le_iff.2 h1
      linarith
    have h3 := le_abs_self (((D.term j).shift).re / N)
    have h4 := neg_abs_le (((D.term j).shift).re / N)
    rw [abs_div, abs_of_pos hN'] at h3 h4
    refine max_le (max_le ?_ ?_) (by positivity) <;> linarith
  rcases le_max_iff.1 (hηE _ hbox) with h | h <;> linarith

/-- **The expansion of a q-Pochhammer sum at a saddle.** With certified bounds, and `σ + n = 3`
for the sum of the signs `σ`, the sum is `exp (N rate) N ^ (3 / 2)` times an expansion whose
leading coefficient is not zero. -/
theorem exists_hasExpansion {x₀ v : Fin n → ℝ} {K R₀ : Set (Fin n → ℝ)} {Y c r : ℝ}
    (B : D.SaddleBounds x₀ v K R₀ Y c r) (hσ : D.signSum + n = 3) :
    ∃ a : ℕ → ℂ, a 0 ≠ 0 ∧ HasExpansion (fun N : ℕ => (∑ k ∈ D.indices N, D.summand N k) /
      (exp (N * D.rate (complexPoint x₀ v)) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a := by
  classical
  set z₀ := complexPoint x₀ v with hz₀
  set ς := (D.potential z₀).re with hς
  set Z : Set (Fin n → ℂ) := (⋃ j : Fin n, (fun q : (Fin n → ℝ) × ℝ =>
      complexPoint q.1 (Pi.single j q.2)) '' K ×ˢ Set.Icc (-Y) Y) ∪
    (fun q : (Fin n → ℝ) × ℝ => complexPoint q.1 (q.2 • v)) '' K ×ˢ Set.Icc (0 : ℝ) 1
  have hZ : IsCompact Z := (isCompact_iUnion fun j => (B.isCompact.prod isCompact_Icc).image
    (continuous_complexPoint continuous_fst ((continuous_single j).comp continuous_snd))).union
    ((B.isCompact.prod isCompact_Icc).image
      (continuous_complexPoint continuous_fst (continuous_snd.smul continuous_const)))
  have hZU : Z ⊆ D.domain := by
    rintro z (hz | ⟨q, hq, rfl⟩)
    · obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.1 hz
      exact B.mem_domain hq.1 _
    · exact B.mem_domain hq.1 _
  obtain ⟨U, hU, hZsub, hUc, hUdom⟩ := D.exists_compact_nhds hZ hZU
  have hUD : U ⊆ D.domain := subset_closure.trans hUdom
  have hmemv : ∀ x ∈ K, ∀ s ∈ Set.Icc (0 : ℝ) 1, complexPoint x (s • v) ∈ U := fun x hx s hs =>
    hZsub (Or.inr ⟨(x, s), ⟨hx, hs⟩, rfl⟩)
  have hmemY : ∀ x ∈ K, ∀ j y, |y| ≤ Y → complexPoint x (Pi.single j y) ∈ U := fun x hx j y hy =>
    hZsub (Or.inl (Set.mem_iUnion.2 ⟨j, (x, y), ⟨hx, abs_le.1 hy⟩, rfl⟩))
  have hh := D.eventually_differentiableOn_exponent hUc hUdom subset_closure
  have hintK : x₀ ∈ interior K := interior_mono B.subset B.mem_interior
  have hfront : ∀ x ∈ frontier K, (D.potential (complexPoint x 0)).re < ς := fun x hx => by
    have hxK := B.isCompact.isClosed.frontier_subset hx
    rw [D.re_potential_real (B.inner x hxK)]
    exact (B.outside x (fun i => Set.Ioo_subset_Icc_self (B.box x hxK i))
      (fun j => Set.Ioo_subset_Icc_self (B.inner x hxK j)) hx.2).trans_le B.le_value
  have hline : ∀ x ∈ K, ∀ j y, |y| = Y →
      (D.potential (complexPoint x (Pi.single j y))).re - 2 * Real.pi * Y < ς :=
    fun x hx j y hy => by
    obtain ⟨e, hlt, he⟩ := B.lines x hx j y hy
    have h1 := he 1 (by simp)
    simp only [one_smul, sub_self, zero_mul, one_mul, zero_add] at h1
    linarith [B.le_value]
  have hnear : ∀ᶠ x in 𝓝 x₀,
      (D.potential (complexPoint x v)).re ≤ ς - c / 2 * ‖x - x₀‖ ^ 2 :=
    eventually_of_mem (mem_interior_iff_mem_nhds.1 B.mem_interior) fun x hx => B.re_plane_le hx
  set T : ℕ → Finset (Fin n → ℤ) := fun N => (D.indices N).filter fun k => cellCenter N k ∈ K
  have hT : ∀ᶠ N in atTop, ∀ k, k ∈ T N ↔ cellCenter N k ∈ K := by
    obtain ⟨δ, hδ, hin⟩ : ∃ δ > 0, ∀ x ∈ K, ∀ j, δ ≤ (D.term j).realArg x ∧
        (D.term j).realArg x ≤ 1 - δ := by
      have h := fun j => (eventually_forall_le_sub B.isCompact
        ((D.term j).continuous_realArg.continuousOn.neg) (ς := 0)
        fun x hx => neg_lt_zero.2 (B.inner x hx j).1).and (eventually_forall_le_sub B.isCompact
        (D.term j).continuous_realArg.continuousOn (ς := 1) fun x hx => (B.inner x hx j).2)
      obtain ⟨δ, hδ, h'⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 h)).exists
      simp only [Pi.neg_apply] at h'
      exact ⟨δ, hδ, fun x hx j => ⟨by linarith [(h' j).1 x hx], (h' j).2 x hx⟩⟩
    have hlim : Tendsto (fun N : ℕ => (∑ j, |((D.term j).shift).re|) / N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_lt_const hδ, eventually_gt_atTop 0] with N hN hN0 k
    refine ⟨fun h => (mem_filter.1 h).2,
      fun hk => mem_filter.2 ⟨mem_filter.2 ⟨?_, fun j => ?_⟩, hk⟩⟩
    · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
      obtain ⟨h0, h1⟩ := B.box _ hk i
      have hN' : (0 : ℝ) < 2 * N := by positivity
      rw [cellCenter, lt_div_iff₀ hN', zero_mul] at h0
      rw [cellCenter, div_lt_one hN'] at h1
      constructor
      · by_contra hneg
        have : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
        linarith
      · rw [← Int.cast_lt (R := ℝ), Int.cast_natCast]
        linarith
    · obtain ⟨d0, d1⟩ := hin _ hk j
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
      have hs := (single_le_sum (f := fun j => |((D.term j).shift).re|) (fun _ _ => abs_nonneg _)
        (mem_univ j))
      have hsh : |((D.term j).shift).re / N| < δ := by
        rw [abs_div, abs_of_pos hN']
        exact (div_le_div_of_nonneg_right hs hN'.le).trans_lt hN
      have h := congrArg re ((D.term j).arg_cellCenter hN0 k)
      rw [DilogTerm.arg_complexPoint,
        show (2 * ((D.term j).index N k : ℂ) + 1) / (2 * N) =
          (((2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) : ℝ) : ℂ) by push_cast; ring,
        ofReal_re] at h
      simp [Complex.div_natCast_re] at h
      obtain ⟨a, b⟩ := abs_lt.1 hsh
      have e0 : 0 < (2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) := by linarith
      have e1 : (2 * ((D.term j).index N k : ℝ) + 1) / (2 * N) < 1 := by linarith
      rw [lt_div_iff₀ (by positivity), zero_mul] at e0
      rw [div_lt_one (by positivity)] at e1
      constructor
      · by_contra hneg
        have : ((D.term j).index N k : ℝ) ≤ -1 := by
          exact_mod_cast (show (D.term j).index N k ≤ -1 by omega)
        linarith
      · rw [← Int.cast_lt (R := ℝ), Int.cast_natCast]
        linarith
  obtain ⟨b, hb0, hb⟩ := D.exists_hasExpansion_prefactor
  -- the points outside `K`
  obtain ⟨η, hη, hout⟩ := D.eventually_outside_le B
  have hneg : IsNegligible fun N : ℕ => (∑ k ∈ D.indices N with cellCenter N k ∉ K, D.summand N k) /
      exp (N * D.rate z₀) := by
    refine isNegligible_sum_div_exp (half_pos hη) 1 1 n 0 (Eventually.of_forall fun N => ?_) ?_
    · have : (D.indices N).card ≤ N ^ n := (card_filter_le _ _).trans (by simp)
      simpa using (Nat.cast_le (α := ℝ)).2 ((card_filter_le _ _).trans this)
    · filter_upwards [hout, D.norm_summand_le (half_pos hη)] with N hN hNs k hk
      obtain ⟨h1, h2⟩ := mem_filter.1 hk
      refine (hNs k h1).trans ?_
      rw [pow_zero, mul_one, one_mul, Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : (D.rate z₀).re = ς := by simp [rate, hς]
      linarith [hN k h1 h2, B.le_value]
  have hσ' : (D.signSum : ℝ) / 2 + (n : ℝ) / 2 = 3 / 2 := by
    have : (D.signSum : ℝ) + n = 3 := by exact_mod_cast hσ
    linarith
  obtain ⟨a, ha, -, hexpand⟩ := exists_sum_expansion (g := D.gradient) (H := D.hessian z₀) (q := 0)
    (u := fun N => (∑ k ∈ D.indices N, D.summand N k) /
      exp (N * -(D.signSum * (Real.pi * I / 8))))
    hU (D.differentiableOn_potential.mono hUD) (fun i => (D.differentiableOn_expCoeff i).mono hUD)
    hh (D.hasExponentExpansion_exponent.mono hUD) B.isCompact B.height_pos hmemY
    hmemv (funext B.critical) hintK hfront hline
    (fun x hx j y hy =>
      B.re_side_lt (B.isCompact.isClosed.frontier_subset hx) (hfront x hx) j hy)
    (fun x hx s hs =>
      B.re_segment_lt (B.isCompact.isClosed.frontier_subset hx) (hfront x hx) hs)
    (fun x hx hne => B.re_plane_lt hx hne)
    (half_pos B.form_pos) hnear hT
    (by
      filter_upwards [D.isOpen_domain.mem_nhds (B.mem_domain B.mem_set v)] with z hz q
      simpa [lineDeriv_eq_sum] using D.hasDerivAt_potential_line (z := z) (q := q) (t := 0)
        (by simpa using hz))
    (fun q i => D.hasDerivAt_gradient (B.mem_domain B.mem_set v) q i) hb hb0 hσ'
    (by
      simp only [mul_zero, exp_zero, one_mul, zero_add]
      refine fun m => (hneg m).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with N hN0
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
      have hpow : (((N : ℝ) ^ ((D.signSum : ℝ) / 2) : ℝ) : ℂ) =
          ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum := by
        rw [← ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hN'.le]
        ring_nf
      have hne : ((Real.sqrt N : ℝ) : ℂ) ^ D.signSum ≠ 0 :=
        zpow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hN'))
      have hsplit := sum_filter_add_sum_filter_not (D.indices N) (fun k => cellCenter N k ∈ K)
        (D.summand N)
      simp only [T, hpow, rate, mul_sub, exp_sub, mul_neg, exp_neg, ← hsplit, ← mul_sum,
        sum_congr rfl fun k (hk : k ∈ (D.indices N).filter fun k => cellCenter N k ∈ K) =>
          D.summand_eq (mem_filter.1 hk).1]
      field_simp
      ring)
  simp only [zero_add] at hexpand
  refine ⟨a, ha, hexpand.congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [rate, mul_sub, exp_sub, ← hz₀, div_div, mul_neg, exp_neg]
  ring

end DilogData

end VolumeConjecture.Expansion

end
