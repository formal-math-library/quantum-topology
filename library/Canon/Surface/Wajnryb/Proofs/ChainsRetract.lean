/-
The first three strips of a chain deformation retract onto the curves.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsBands
import Canon.Topology.DeformationRetract

/-!
# Deforming three plumbed strips onto their curves

In a square of a crossing the point `(u, v)` is pushed onto the cross by shrinking each coordinate
towards zero by the absolute value of the other; outside the squares the height goes to zero.

## Main results

* `Surface.ChainPlumbing.isDeformationRetract_bandSet`.
-/

noncomputable section

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff unitInterval

namespace Surface

/-- The number `u` moved towards zero by `r`, stopping at zero. -/
def softShrink (u r : ℝ) : ℝ := u - max (-r) (min r u)

/-- Shrinking commutes with the sign. -/
theorem softShrink_neg (u : ℝ) {r : ℝ} (hr : 0 ≤ r) : softShrink (-u) r = -softShrink u r := by
  simp only [softShrink, max_def, min_def]
  split_ifs <;> linarith

/-- Shrinking does not increase the absolute value. -/
theorem abs_softShrink_le (u : ℝ) {r : ℝ} (hr : 0 ≤ r) : |softShrink u r| ≤ |u| := by
  simp only [softShrink, max_def, min_def]
  rw [abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self u, neg_le_abs u, abs_nonneg u]

/-- A number of absolute value at most `r` shrinks to zero. -/
theorem softShrink_eq_zero {u r : ℝ} (h : |u| ≤ r) : softShrink u r = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp only [softShrink, max_def, min_def]
  split_ifs <;> linarith

/-- The zigzag of period one half which is the signed distance to the nearest multiple of one
half near these multiples. -/
def zigzag (x : ℝ) : ℝ := ‖((x + 1 / 8 : ℝ) : AddCircle (1 / 2 : ℝ))‖ - 1 / 8

/-- The distance to the crossings on the core of the strip `i` among the first three. -/
def crossDist : ℕ → ℝ → ℝ
  | 1, x => ‖((x - 1 / 2 : ℝ) : AddCircle (1 : ℝ))‖
  | 2, x => ‖(x : AddCircle (1 / 2 : ℝ))‖
  | _, x => ‖(x : AddCircle (1 : ℝ))‖

/-- The retraction of a strip onto its core and the crossing cores, in its coordinates. -/
def stripRetraction (i : ℕ) (z : ℂ) : ℂ :=
  ⟨z.re - max (-|z.im|) (min |z.im| (zigzag z.re)), softShrink z.im (crossDist i z.re)⟩

/-- An integer multiple of one half is zero on the circle of length one half. -/
theorem coe_half_mul_eq_zero (k : ℤ) : ((k * (1 / 2) : ℝ) : AddCircle (1 / 2 : ℝ)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 / 2 : ℝ)).2 ⟨k, by simp⟩

/-- An integer is zero on the circle of length one. -/
theorem coe_int_eq_zero (k : ℤ) : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩

/-- The zigzag near a multiple of one half. -/
theorem zigzag_add (k : ℤ) {t : ℝ} (ht : |t| ≤ 1 / 8) : zigzag (k * (1 / 2) + t) = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [zigzag, add_assoc, AddCircle.coe_add, coe_half_mul_eq_zero, zero_add,
    (AddCircle.norm_coe_eq_abs_iff (1 / 2 : ℝ) (by norm_num)).2
      (abs_le.2 ⟨by norm_num; linarith, by norm_num; linarith⟩),
    abs_of_nonneg (by linarith)]
  ring

/-- The distance to the crossings near a crossing of the first or second strip with the next. -/
theorem crossDist_add_half {i : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2) (a : ℤ) {t : ℝ}
    (ht : |t| ≤ 1 / 8) : crossDist i (1 / 2 + a + t) = |t| := by
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [crossDist, show (1 : ℝ) / 2 + a + t - 1 / 2 = a + t by ring, AddCircle.coe_add,
      coe_int_eq_zero, zero_add,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num; linarith)]
  · rw [crossDist, show (1 : ℝ) / 2 + a + t = ((2 * a + 1 : ℤ) : ℝ) * (1 / 2) + t by
      push_cast; ring, AddCircle.coe_add, coe_half_mul_eq_zero, zero_add,
      (AddCircle.norm_coe_eq_abs_iff (1 / 2 : ℝ) (by norm_num)).2 (by norm_num; linarith)]

/-- The distance to the crossings near a crossing of the second or third strip with the one
before. -/
theorem crossDist_add_int {i : ℕ} (hi : 2 ≤ i) (hi3 : i ≤ 3) (b : ℤ) {t : ℝ}
    (ht : |t| ≤ 1 / 8) : crossDist i (b + t) = |t| := by
  obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
  · rw [crossDist, show (b : ℝ) + t = ((2 * b : ℤ) : ℝ) * (1 / 2) + t by push_cast; ring,
      AddCircle.coe_add, coe_half_mul_eq_zero, zero_add,
      (AddCircle.norm_coe_eq_abs_iff (1 / 2 : ℝ) (by norm_num)).2 (by norm_num; linarith)]
  · rw [crossDist, AddCircle.coe_add, coe_int_eq_zero, zero_add,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by norm_num; linarith)]
    all_goals omega

/-- The distance to the crossings is not negative. -/
theorem crossDist_nonneg (i : ℕ) (x : ℝ) : 0 ≤ crossDist i x := by
  rcases i with _ | _ | _ | _ <;> simp only [crossDist] <;> positivity

/-- The retraction of a strip commutes with the periods. -/
theorem stripRetraction_add_int (i : ℕ) (z : ℂ) (k : ℤ) :
    stripRetraction i (z + k) = stripRetraction i z + k := by
  have hz : zigzag (z.re + k) = zigzag z.re := by
    rw [zigzag, zigzag, show z.re + k + 1 / 8 = z.re + 1 / 8 + ((2 * k : ℤ) : ℝ) * (1 / 2) by
      push_cast; ring, AddCircle.coe_add _ _, coe_half_mul_eq_zero, add_zero]
  have hd : crossDist i (z.re + k) = crossDist i z.re := by
    rcases i with _ | _ | _ | _ <;> simp only [crossDist]
    · rw [AddCircle.coe_add, coe_int_eq_zero, add_zero]
    · rw [show z.re + k - 1 / 2 = z.re - 1 / 2 + (k : ℝ) by ring, AddCircle.coe_add,
        coe_int_eq_zero, add_zero]
    · rw [show z.re + k = z.re + ((2 * k : ℤ) : ℝ) * (1 / 2) by push_cast; ring,
        AddCircle.coe_add, coe_half_mul_eq_zero, add_zero]
    · rw [AddCircle.coe_add, coe_int_eq_zero, add_zero]
  refine Complex.ext ?_ ?_
  · simp [stripRetraction, hz]; ring
  · simp [stripRetraction, hd]

/-- The retraction of a strip is continuous. -/
theorem continuous_stripRetraction (i : ℕ) : Continuous (stripRetraction i) := by
  have hz : Continuous zigzag :=
    ((continuous_norm.comp (AddCircle.continuous_mk' _)).comp
      (continuous_id.add continuous_const)).sub continuous_const
  have hd : Continuous (crossDist i) := by
    rcases i with _ | _ | _ | _
    · exact continuous_norm.comp (AddCircle.continuous_mk' _)
    · exact (continuous_norm.comp (AddCircle.continuous_mk' _)).comp
        (continuous_id.sub continuous_const)
    · exact continuous_norm.comp (AddCircle.continuous_mk' _)
    · exact continuous_norm.comp (AddCircle.continuous_mk' _)
  unfold stripRetraction softShrink
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The retraction does not increase the height. -/
theorem abs_im_stripRetraction_le (i : ℕ) (z : ℂ) : |(stripRetraction i z).im| ≤ |z.im| :=
  abs_softShrink_le _ (crossDist_nonneg i z.re)

/-- The retraction fixes the core. -/
theorem stripRetraction_ofReal (i : ℕ) (x : ℝ) : stripRetraction i x = x := by
  refine Complex.ext ?_ ?_
  · simp [stripRetraction]
  · simp [stripRetraction, softShrink_eq_zero, crossDist_nonneg]

/-- In a square of a crossing, read in the lower strip. -/
theorem stripRetraction_square_left {i : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2) (a : ℤ) {z : ℂ}
    (hz : |z.im| ≤ 1 / 8) :
    stripRetraction i (1 / 2 + Complex.I * z + a) =
      1 / 2 + Complex.I * ⟨softShrink z.re |z.im|, softShrink z.im |z.re|⟩ + a := by
  have hre : (1 / 2 + Complex.I * z + a).re = 1 / 2 + a + -z.im := by simp; ring
  have him : (1 / 2 + Complex.I * z + a).im = z.re := by simp
  have hzz : zigzag (1 / 2 + a + -z.im) = -z.im := by
    rw [show (1 : ℝ) / 2 + a = ((2 * a + 1 : ℤ) : ℝ) * (1 / 2) by push_cast; ring]
    exact zigzag_add _ (by rwa [abs_neg])
  refine Complex.ext ?_ ?_
  · simp only [stripRetraction, hre, him, hzz]
    have h := softShrink_neg z.im (abs_nonneg z.re)
    simp only [softShrink] at h
    simp [softShrink]
    linarith
  · simp only [stripRetraction, hre, him,
      crossDist_add_half hi hi2 a (show |-z.im| ≤ 1 / 8 by rwa [abs_neg])]
    simp

/-- In a square of a crossing, read in the upper strip. -/
theorem stripRetraction_square_right {i : ℕ} (hi : 2 ≤ i) (hi3 : i ≤ 3) (b : ℤ) {z : ℂ}
    (hr : |z.re| ≤ 1 / 8) :
    stripRetraction i (z + b) = ⟨softShrink z.re |z.im|, softShrink z.im |z.re|⟩ + (b : ℂ) := by
  have hre : (z + b).re = b + z.re := by simp; ring
  have hzz : zigzag (b + z.re) = z.re := by
    rw [show (b : ℝ) = ((2 * b : ℤ) : ℝ) * (1 / 2) by push_cast; ring]
    exact zigzag_add _ hr
  refine Complex.ext ?_ ?_
  · simp only [stripRetraction, hre, hzz]
    simp [softShrink]
    ring
  · simp only [stripRetraction, hre, crossDist_add_int hi hi3 b hr]
    simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {c : ℕ → Set S} {n : ℕ}

namespace ChainPlumbing

variable (P : ChainPlumbing o c n) {δ : ℝ}

/-- The deformation of a strip, in its coordinates. -/
def stripDeformation (i : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  (1 - t : ℝ) * z + (t : ℝ) * stripRetraction i z

/-- The deformation does not increase the height. -/
theorem abs_im_stripDeformation_le (i : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    |(stripDeformation i t z).im| ≤ |z.im| := by
  have h : |(stripRetraction i z).im| ≤ |z.im| := abs_im_stripRetraction_le i z
  rw [abs_le] at h ⊢
  simp only [stripDeformation, Complex.add_im, Complex.im_ofReal_mul]
  constructor <;> nlinarith [ht.1, ht.2, h.1, h.2, le_abs_self z.im, neg_le_abs z.im]

/-- Representatives of one point move to representatives of one point. -/
theorem strip_stripDeformation_congr (hn : 3 ≤ n) (hδ : δ < P.width) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {i j : ℕ} (hi : i ∈ Finset.Icc 1 3) (hj : j ∈ Finset.Icc 1 3)
    {p q : ℂ} (hp : |p.im| ≤ δ) (hq : |q.im| ≤ δ) (h : P.strip i p = P.strip j q) :
    P.strip i (stripDeformation i t p) = P.strip j (stripDeformation j t q) := by
  wlog hij : i ≤ j generalizing i j p q
  · exact (this hj hi hq hp h.symm (le_of_not_ge hij)).symm
  rw [Finset.mem_Icc] at hi hj
  rcases hij.eq_or_lt with rfl | hlt
  · obtain ⟨k, rfl⟩ := P.injective_mod i p q (by linarith [P.width_le]) (by linarith [P.width_le]) h
    rw [show stripDeformation i t (p + k) = stripDeformation i t p + k by
      simp only [stripDeformation, stripRetraction_add_int]; push_cast; ring, P.periodic]
  · obtain ⟨rfl, z, a, b, hzr, hzi, rfl, rfl⟩ :=
      P.overlap i j hi.1 hlt (by omega) p q (hp.trans_lt hδ) (hq.trans_lt hδ) h
    have h1 : |z.re| ≤ 1 / 8 := hzr.le.trans P.width_le
    have h2 : |z.im| ≤ 1 / 8 := hzi.le.trans P.width_le
    set w : ℂ := ⟨softShrink z.re |z.im|, softShrink z.im |z.re|⟩
    set v : ℂ := (1 - t : ℝ) * z + (t : ℝ) * w
    have hv : |v.re| < P.width ∧ |v.im| < P.width := by
      have ha := abs_softShrink_le z.re (abs_nonneg z.im)
      have hb := abs_softShrink_le z.im (abs_nonneg z.re)
      rw [abs_le] at ha hb
      rw [abs_lt] at hzr hzi
      simp only [v, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, abs_lt]
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · nlinarith [ha.1, le_abs_self z.re, neg_le_abs z.re, abs_lt.2 hzr, ht.1]
      · nlinarith [ha.2, le_abs_self z.re, neg_le_abs z.re, abs_lt.2 hzr, ht.1]
      · nlinarith [hb.1, le_abs_self z.im, neg_le_abs z.im, abs_lt.2 hzi, ht.1]
      · nlinarith [hb.2, le_abs_self z.im, neg_le_abs z.im, abs_lt.2 hzi, ht.1]
    have e1 : stripDeformation i t (1 / 2 + Complex.I * z + a) = 1 / 2 + Complex.I * v + a := by
      rw [stripDeformation, stripRetraction_square_left hi.1 (by omega) a h2]
      simp only [v]; push_cast; ring
    have e2 : stripDeformation (i + 1) t (z + b) = v + b := by
      rw [stripDeformation, stripRetraction_square_right (by omega) (by omega) b h1]
      simp only [v]; push_cast; ring
    rw [e1, e2, P.periodic, P.periodic, P.cross i hi.1 (by omega) v hv.1 hv.2]

/-- The end of the deformation lies on the first three curves. -/
theorem strip_stripRetraction_mem (hn : 3 ≤ n) (hδ : δ < P.width) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 3) {z : ℂ} (hz : |z.im| ≤ δ) :
    P.strip i (stripRetraction i z) ∈ c 1 ∪ c 2 ∪ c 3 := by
  rw [← P.range_core 1 le_rfl (by omega), ← P.range_core 2 (by norm_num) (by omega),
    ← P.range_core 3 (by norm_num) hn]
  rw [Finset.mem_Icc] at hi
  have hw := hz.trans_lt hδ
  have h8 := P.width_le
  rcases le_or_gt |z.im| (crossDist i z.re) with h | h
  · have hr : stripRetraction i z = ((stripRetraction i z).re : ℂ) :=
      Complex.ext (by simp) (by simp [stripRetraction, softShrink_eq_zero h])
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact .inl (.inl ⟨_, congrArg (P.strip 1) hr.symm⟩)
    · exact .inl (.inr ⟨_, congrArg (P.strip 2) hr.symm⟩)
    · exact .inr ⟨_, congrArg (P.strip 3) hr.symm⟩
  · -- near a crossing the point goes to the core of the neighbour
    obtain ⟨k, t, hk, htd⟩ : ∃ (k : ℤ) (t : ℝ), z.re = k * (1 / 2) + t ∧ |t| = crossDist i z.re ∧
        (i = 1 → Odd k) ∧ (i = 3 → Even k) := by
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · refine ⟨2 * round (z.re - 1 / 2) + 1, z.re - 1 / 2 - round (z.re - 1 / 2),
          by push_cast; ring, ?_, fun _ => ⟨_, rfl⟩, by simp⟩
        rw [crossDist, AddCircle.norm_eq]; simp [mul_comm]
      · refine ⟨round (2 * z.re), z.re - round (2 * z.re) * (1 / 2), by ring, ?_, by simp, by simp⟩
        rw [crossDist, AddCircle.norm_eq]; simp [mul_comm]
      · refine ⟨2 * round z.re, z.re - round z.re, by push_cast; ring, ?_, by simp,
          fun _ => ⟨round z.re, two_mul _⟩⟩
        show _ = ‖((z.re : ℝ) : AddCircle (1 : ℝ))‖
        rw [AddCircle.norm_eq]; simp
    obtain ⟨htd, hodd, heven⟩ := htd
    have ht : |t| ≤ |z.im| := htd ▸ h.le
    have htw : |(softShrink z.im (abs t))| < P.width :=
      (abs_softShrink_le _ (abs_nonneg t)).trans_lt hw
    set w := softShrink z.im |t|
    have hr : stripRetraction i z = ⟨k * (1 / 2), w⟩ := by
      refine Complex.ext ?_ (by simp [stripRetraction, w, htd])
      have := softShrink_eq_zero ht
      simp only [softShrink] at this
      simp only [stripRetraction]
      rw [hk, zigzag_add k (ht.trans (hw.le.trans h8))]
      linarith
    rw [hr]
    have hwr : |(-w : ℝ)| < P.width := by rwa [abs_neg]
    have hzero : |(0 : ℝ)| < P.width := by simpa using P.width_pos
    rcases Int.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
    · have e : P.strip i ⟨k * (1 / 2), w⟩ = P.strip i ⟨0, w⟩ := by
        rw [← P.strip_add_int i 0 w l, hl]
        push_cast
        ring_nf
      rw [e]
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · exact absurd (hodd rfl) (Int.not_odd_iff_even.2 ⟨l, hl⟩)
      · refine .inl (.inl ⟨1 / 2 - w, ?_⟩)
        show P.strip 1 _ = _
        rw [P.cross 1 le_rfl (by omega) ⟨0, w⟩ hzero htw]
        congr 1
        exact Complex.ext (by simp; ring) (by simp)
      · refine .inl (.inr ⟨1 / 2 - w, ?_⟩)
        show P.strip 2 _ = _
        rw [P.cross 2 (by norm_num) (by omega) ⟨0, w⟩ hzero htw]
        congr 1
        exact Complex.ext (by simp; ring) (by simp)
    · have e : P.strip i ⟨k * (1 / 2), w⟩ = P.strip i ⟨1 / 2, w⟩ := by
        rw [← P.strip_add_int i (1 / 2) w l, hl]
        push_cast
        ring_nf
      rw [e]
      obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      · refine .inl (.inr ⟨w, ?_⟩)
        show P.strip 2 _ = _
        rw [P.cross 1 le_rfl (by omega) (w : ℂ) (by simpa using htw) (by simpa using P.width_pos)]
        congr 1
        exact Complex.ext (by simp) (by simp)
      · refine .inr ⟨w, ?_⟩
        show P.strip 3 _ = _
        rw [P.cross 2 (by norm_num) (by omega) (w : ℂ) (by simpa using htw)
          (by simpa using P.width_pos)]
        congr 1
        exact Complex.ext (by simp) (by simp)
      · exact absurd (heven rfl) (Int.not_even_iff_odd.2 ⟨l, hl⟩)

/-- **Retracting the strips.**  The union of the first three closed strips deformation retracts
onto the first three curves. -/
theorem isDeformationRetract_bandSet [T2Space S] (hn : 3 ≤ n) (hδ0 : 0 ≤ δ) (hδ : δ < P.width) :
    IsDeformationRetract (Subtype.val ⁻¹' (c 1 ∪ c 2 ∪ c 3) : Set (P.bandSet δ)) := by
  set N := P.bandSet δ
  let R : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-δ) δ
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  have hRim : ∀ z : R, |(z : ℂ).im| ≤ δ := fun z => abs_le.2 (Complex.mem_reProdIm.1 z.2).2
  let J : Fin 3 → ℕ := fun k => k + 1
  have hJ : ∀ k, J k ∈ Finset.Icc 1 3 := fun k => Finset.mem_Icc.2 ⟨by simp [J], by simp [J]⟩
  have hmem : ∀ {i}, i ∈ Finset.Icc 1 3 → ∀ {z : ℂ}, |z.im| ≤ δ → P.strip i z ∈ N :=
    fun {i} hi {z} hz => mem_biUnion hi ⟨z, hz, rfl⟩
  let π : Fin 3 × R → N := fun p => ⟨P.strip (J p.1) p.2, hmem (hJ p.1) (hRim p.2)⟩
  have hπ : Continuous π := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_prod_of_discrete_left.2 fun k =>
      (P.continuous (J k)).comp continuous_subtype_val
  have hπs : Surjective π := fun x => by
    obtain ⟨i, hi, z, hz, hzx⟩ : ∃ i ∈ Finset.Icc 1 3, ∃ z : ℂ, |z.im| ≤ δ ∧ P.strip i z = x := by
      have := x.2
      simp only [N, bandSet, mem_iUnion, mem_image, exists_prop] at this
      exact this
    obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
    refine ⟨(⟨i - 1, by omega⟩, ⟨⟨Int.fract z.re, z.im⟩, Complex.mem_reProdIm.2
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hz⟩⟩), Subtype.ext ?_⟩
    show P.strip (i - 1 + 1) _ = _
    rw [Nat.sub_add_cancel hi1, ← hzx, ← P.strip_add_int i (Int.fract z.re) z.im ⌊z.re⌋,
      Int.fract_add_floor]
  let G : C(I × (Fin 3 × R), N) :=
    ⟨fun p => ⟨P.strip (J p.2.1) (stripDeformation (J p.2.1) p.1 p.2.2), hmem (hJ _)
      ((abs_im_stripDeformation_le _ p.1.2 _).trans (hRim _))⟩, by
      refine Continuous.subtype_mk ?_ _
      have : Continuous fun q : Fin 3 × I × R =>
          P.strip (J q.1) (stripDeformation (J q.1) q.2.1 q.2.2) := by
        refine continuous_prod_of_discrete_left.2 fun k => ?_
        have := continuous_stripRetraction (J k)
        have := P.continuous (J k)
        simp only [stripDeformation]
        fun_prop
      exact this.comp (by fun_prop : Continuous fun p : I × (Fin 3 × R) => (p.2.1, p.1, p.2.2))⟩
  let πI : C(I × (Fin 3 × R), I × N) := ⟨Prod.map id π, continuous_id.prodMap hπ⟩
  have hq : IsQuotientMap πI :=
    πI.continuous.isClosedMap.isQuotientMap πI.continuous (surjective_id.prodMap hπs)
  have hfac : FactorsThrough G πI := by
    rintro ⟨t, k, z⟩ ⟨t', k', z'⟩ h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
    exact Subtype.ext (P.strip_stripDeformation_congr hn hδ t.2 (hJ k) (hJ k') (hRim z) (hRim z')
      (congrArg Subtype.val h'))
  let H : C(I × N, N) := hq.lift G hfac
  have hH : ∀ t p, H (t, π p) = G (t, p) := fun t p =>
    ContinuousMap.congr_fun (hq.lift_comp G hfac) (t, p)
  have h0 : ∀ x, H (0, x) = x := fun x => by
    obtain ⟨p, rfl⟩ := hπs x
    rw [hH]
    refine Subtype.ext ?_
    show P.strip _ (stripDeformation _ ((0 : I) : ℝ) _) = P.strip _ _
    simp [stripDeformation]
  have h1 : ∀ x, (H (1, x) : S) ∈ c 1 ∪ c 2 ∪ c 3 := fun x => by
    obtain ⟨p, rfl⟩ := hπs x
    rw [hH]
    show P.strip _ (stripDeformation _ ((1 : I) : ℝ) _) ∈ _
    simpa [stripDeformation] using P.strip_stripRetraction_mem hn hδ (hJ p.1) (hRim p.2)
  have hfix : ∀ t (x : N), (x : S) ∈ c 1 ∪ c 2 ∪ c 3 → H (t, x) = x := fun t x hx => by
    obtain ⟨p, rfl⟩ := hπs x
    obtain ⟨j, hj, s, hs⟩ : ∃ j ∈ Finset.Icc 1 3, ∃ s : ℝ, P.strip j s = (π p : S) := by
      rw [← P.range_core 1 le_rfl (by omega), ← P.range_core 2 (by norm_num) (by omega),
        ← P.range_core 3 (by norm_num) hn] at hx
      rcases hx with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
      exacts [⟨1, by simp, s, hs⟩, ⟨2, by simp, s, hs⟩, ⟨3, by simp, s, hs⟩]
    rw [hH]
    refine Subtype.ext ?_
    show P.strip (J p.1) (stripDeformation (J p.1) t p.2) = _
    rw [P.strip_stripDeformation_congr hn hδ t.2 (hJ p.1) hj (hRim p.2)
      (q := (s : ℂ)) (by simpa using hδ0) hs.symm, ← hs, stripDeformation, stripRetraction_ofReal]
    congr 1
    push_cast
    ring
  refine ⟨⟨fun x => H (1, x), H.continuous.comp (Continuous.prodMk_right 1)⟩, fun x => h1 x, ⟨?_⟩⟩
  exact { toContinuousMap := H
          map_zero_left := h0
          map_one_left := fun x => rfl
          prop' := fun t x hx => hfix t x hx }

end ChainPlumbing

end Surface
