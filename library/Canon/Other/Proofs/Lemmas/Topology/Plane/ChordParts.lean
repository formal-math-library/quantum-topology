import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscCut
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarChords
import Mathlib.Analysis.Convex.Contractible

/-!
# The parts of a disc cut along crosscuts, seen from one region

Straightened, finitely many disjoint crosscuts are chords and a region between them is convex. The
chords it reaches cut off half discs on the other side, which are apart and with it fill the disc.
With some of them and without the other chords it is again convex in the open disc.

## Main results

* `Canon.exists_chordHalfDisc_map`
* `Canon.exists_chord_parts`
* `Canon.IsDiscMap.simplyConnectedSpace_image`
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology ComplexConjugate

namespace Canon

/-- The projective map of the disc to itself that moves the vertical diameter to the chord at
`a`. -/
private def chordShift (a : ℝ) (y : ℂ) : ℂ :=
  ⟨(y.re + a) / (1 + a * y.re), y.im * √(1 - a ^ 2) / (1 + a * y.re)⟩

private lemma chordShift_props {a : ℝ} (ha : a ^ 2 < 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    0 < 1 + a * y.re ∧ ‖chordShift a y‖ ≤ 1 ∧ (‖chordShift a y‖ = 1 ↔ ‖y‖ = 1) ∧
      ((chordShift a y).re ≤ a ↔ y.re ≤ 0) ∧ ((chordShift a y).re = a ↔ y.re = 0) ∧
      chordShift (-a) (chordShift a y) = y := by
  rw [norm_le_one_iff] at hy
  have hd : 0 < 1 + a * y.re := by nlinarith [sq_nonneg (a + y.re)]
  have hc0 : 0 < 1 - a ^ 2 := by linarith
  set c := √(1 - a ^ 2) with hc
  have hcc : c ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hc0.le
  have hkey : (chordShift a y).re ^ 2 + (chordShift a y).im ^ 2 =
      1 - c ^ 2 * (1 - (y.re ^ 2 + y.im ^ 2)) / (1 + a * y.re) ^ 2 := by
    simp only [chordShift, ← hc]
    rw [div_pow, div_pow, eq_sub_iff_add_eq, ← add_div, ← add_div,
      div_eq_one_iff_eq (by positivity)]
    linear_combination (1 - y.re ^ 2) * hcc
  refine ⟨hd, norm_le_one_iff.2 ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkey, sub_le_self_iff]
    exact div_nonneg (mul_nonneg (sq_nonneg c) (by linarith)) (sq_nonneg _)
  · rw [norm_eq_one_iff_sq, norm_eq_one_iff_sq, hkey, sub_eq_self, div_eq_zero_iff,
      or_iff_left (by positivity), mul_eq_zero, or_iff_right (by rw [hcc]; exact hc0.ne')]
    constructor <;> intro h <;> linarith
  · simp only [chordShift]
    rw [div_le_iff₀ hd]
    constructor <;> intro h <;> nlinarith
  · simp only [chordShift]
    rw [div_eq_iff hd.ne']
    constructor <;> intro h <;> nlinarith
  · have hd' : 1 + -a * ((y.re + a) / (1 + a * y.re)) = c ^ 2 / (1 + a * y.re) := by
      rw [hcc]; field_simp; ring
    have hcne : c ^ 2 ≠ 0 := by rw [hcc]; exact hc0.ne'
    apply Complex.ext <;> simp only [chordShift, ← hc, neg_sq, hd']
    · rw [div_add' _ _ _ hd.ne', div_div_div_cancel_right₀ hd.ne', div_eq_iff hcne]
      linear_combination (-y.re) * hcc
    · rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ hd.ne', mul_assoc, ← sq,
        mul_div_cancel_right₀ _ hcne]

/-- The disc map onto the part beyond a chord, the upper semicircle going to the chord. -/
theorem exists_chordHalfDisc_map {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ h : ℂ → ℂ, IsDiscMap h ∧ h '' closedBall 0 1 = chordHalfDisc u v ∧
      h '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = segment ℝ u v ∧
      h '' sphere 0 1 = chordHalfDisc u v ∩ sphere 0 1 ∪ segment ℝ u v := by
  set r := ‖v - u‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
  set ω : ℂ := I * (v - u) / r with hωdef
  have hω : ‖ω‖ = 1 := by simp [hωdef, ← hr, abs_of_pos hr0, hr0.ne']
  have hωω : ω * conj ω = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, hω]; simp
  set a := (u * conj ω).re with hadef
  have hside : ∀ x, sideLine u v x = -r * ((x * conj ω).re - a) := fun x ↦ by
    have : (v - u : ℂ) = -I * (r * ω) := by
      rw [hωdef, mul_div_cancel₀ _ (by exact_mod_cast hr0.ne'), ← mul_assoc]
      simp
    simp only [sideLine, this, hadef, mul_re, mul_im, conj_re, conj_im, sub_re, sub_im, neg_re,
      neg_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have ha : a ^ 2 < 1 := by
    have hn : ∀ {x : ℂ}, ‖x‖ = 1 → (x * conj ω).re ^ 2 + (x * conj ω).im ^ 2 = 1 := fun hx ↦ by
      rw [← norm_eq_one_iff_sq, norm_mul, hx, norm_conj, hω, one_mul]
    refine lt_of_le_of_ne (by nlinarith [hn hu]) fun he ↦ huv ?_
    have hu0 : (u * conj ω).im = 0 := by
      have := hn hu
      rw [← hadef, he] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hva : (v * conj ω).re = a := by
      have := hside v
      rw [show sideLine u v v = 0 from sideLine_eq_zero_of_mem_segment (right_mem_segment ℝ u v)]
        at this
      nlinarith
    have hv0 : (v * conj ω).im = 0 := by
      have := hn hv
      rw [hva, he] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    calc u = u * conj ω * ω := by rw [mul_assoc, mul_comm (conj ω), hωω, mul_one]
      _ = v * conj ω * ω := by
        congr 1; exact Complex.ext (hadef.symm.trans hva.symm) (hu0.trans hv0.symm)
      _ = v := by rw [mul_assoc, mul_comm (conj ω), hωω, mul_one]
  set h : ℂ → ℂ := fun z ↦ ω * chordShift a (-I * squashDown z) with hhdef
  have hy : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖-I * squashDown z‖ ≤ 1 := fun hz ↦ by
    simpa using (squashDown_props hz).1
  have hcoord : ∀ z, h z * conj ω = chordShift a (-I * squashDown z) := fun z ↦ by
    rw [hhdef, mul_right_comm, hωω, one_mul]
  have hnorm : ∀ z, ‖h z‖ = ‖chordShift a (-I * squashDown z)‖ := fun z ↦ by simp [hhdef, hω]
  have hmem : ∀ {z : ℂ}, ‖z‖ ≤ 1 → h z ∈ chordHalfDisc u v := fun {z} hz ↦ by
    obtain ⟨-, h1, -, h3, -⟩ := chordShift_props ha (hy hz)
    refine ⟨mem_closedBall_zero_iff.2 ((hnorm z).trans_le h1), ?_⟩
    rw [mem_ofPred_eq, hside, hcoord]
    have := h3.2 (by simpa using (squashDown_props hz).2.1)
    nlinarith
  have hline : ∀ {z : ℂ}, ‖z‖ ≤ 1 → (sideLine u v (h z) = 0 ↔ ‖z‖ = 1 ∧ 0 ≤ z.im) := fun {z} hz ↦ by
    obtain ⟨-, -, -, -, h4, -⟩ := chordShift_props ha (hy hz)
    rw [← squashDown_im_eq_zero_iff hz, hside, hcoord, mul_eq_zero, or_iff_right
      (neg_ne_zero.2 hr0.ne'), sub_eq_zero, h4]
    simp
  have hcirc : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ‖h z‖ = 1 → ‖z‖ = 1 := fun {z} hz h1 ↦ by
    have := (chordShift_props ha (hy hz)).2.2.1.1 ((hnorm z).symm.trans h1)
    exact ((squashDown_props hz).2.2.1 (by simpa using this)).1
  have hsurj : ∀ x ∈ chordHalfDisc u v, ∃ z, ‖z‖ ≤ 1 ∧ h z = x := fun x hx ↦ by
    have hn : ‖x * conj ω‖ ≤ 1 := by simpa [hω] using hx.1
    have hre : (x * conj ω).re ≤ a := by
      have h0 : 0 ≤ sideLine u v x := hx.2
      rw [hside] at h0
      nlinarith
    have ha' : (-a) ^ 2 < 1 := by rwa [neg_sq]
    obtain ⟨-, h1, -, -, -, h5⟩ := chordShift_props ha' hn
    rw [neg_neg] at h5
    set y := chordShift (-a) (x * conj ω) with hy'
    have hyre : y.re ≤ 0 := by
      obtain ⟨-, -, -, h3, -⟩ := chordShift_props ha h1
      rw [h5] at h3
      exact h3.1 hre
    obtain ⟨z, hz, hzy, -⟩ := exists_squashDown_eq (y := I * y) (by simpa using h1)
      (by simpa using hyre)
    refine ⟨z, hz, ?_⟩
    rw [hhdef]
    simp only
    rw [hzy, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul, h5, mul_left_comm, hωω, mul_one]
  have hd : IsDiscMap h := by
    refine ⟨continuousOn_const.mul ?_, fun z hz z' hz' he ↦ ?_⟩
    · refine ContinuousOn.comp (g := chordShift a) (t := {y | 1 + a * y.re ≠ 0}) ?_
        (continuousOn_const.mul isDiscMap_squashDown.continuousOn)
        fun z hz ↦ (chordShift_props ha (hy (mem_closedBall_zero_iff.1 hz))).1.ne'
      have : chordShift a = fun y : ℂ ↦ (((y.re + a) / (1 + a * y.re) : ℝ) : ℂ) +
          ((y.im * √(1 - a ^ 2) / (1 + a * y.re) : ℝ) : ℂ) * I :=
        funext fun y ↦ (Complex.re_add_im (chordShift a y)).symm
      rw [this]
      fun_prop (disch := exact fun y hy ↦ hy)
    · rw [mem_closedBall_zero_iff] at hz hz'
      have h0 : ω ≠ 0 := fun e ↦ by simp [e] at hω
      have := congrArg (chordShift (-a)) (mul_left_cancel₀ h0 he)
      rw [(chordShift_props ha (hy hz)).2.2.2.2.2, (chordShift_props ha (hy hz')).2.2.2.2.2] at this
      exact isDiscMap_squashDown.injOn (mem_closedBall_zero_iff.2 hz)
        (mem_closedBall_zero_iff.2 hz') (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) this)
  have hseg : ∀ x, x ∈ segment ℝ u v ↔ x ∈ chordHalfDisc u v ∧ sideLine u v x = 0 := fun x ↦ by
    refine ⟨fun hx ↦ ⟨⟨(convex_closedBall (0 : ℂ) 1).segment_subset (by simp [hu]) (by simp [hv])
      hx,
      (sideLine_eq_zero_of_mem_segment hx).ge⟩, sideLine_eq_zero_of_mem_segment hx⟩, fun hx ↦ ?_⟩
    exact (mem_segment_of_sideLine_eq_zero hu hv huv hx.2 (mem_closedBall_zero_iff.1 hx.1.1)).2
  have hup : h '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = segment ℝ u v := by
    ext x
    rw [hseg]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hmem hz.1.le, (hline hz.1.le).2 hz⟩
    · rintro ⟨hx, h0⟩
      obtain ⟨z, hz, rfl⟩ := hsurj x hx
      exact ⟨z, (hline hz).1 h0, rfl⟩
  refine ⟨h, hd, ?_, hup, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmem (mem_closedBall_zero_iff.1 hz)
    · intro hx
      obtain ⟨z, hz, rfl⟩ := hsurj x hx
      exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  · rw [← hup]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rcases le_total 0 z.im with him | him
      · exact .inr ⟨z, ⟨hz, him⟩, rfl⟩
      · refine .inl ⟨hmem hz.le, mem_sphere_zero_iff_norm.2 ((hnorm z).trans
          ((chordShift_props ha (hy hz.le)).2.2.1.2 ?_))⟩
        simp [(squashDown_props hz.le).2.2.2.1 hz him, hz]
    · rintro (⟨hx, h1⟩ | ⟨z, hz, rfl⟩)
      · obtain ⟨z, hz, rfl⟩ := hsurj x hx
        exact ⟨z, mem_sphere_zero_iff_norm.2 (hcirc hz (mem_sphere_zero_iff_norm.1 h1)), rfl⟩
      · exact ⟨z, mem_sphere_zero_iff_norm.2 hz.1, rfl⟩

section Straight

variable {ι : Type*} {p q : ι → ℂ} {w : ℂ}

/-- The region on the side of `w` of all chords, when `w` is on the negative side of each. -/
private lemma mem_region_iff {x : ℂ} : x ∈ chordRegion p q (fun _ ↦ false) ↔
    ‖x‖ ≤ 1 ∧ ∀ i, sideLine (p i) (q i) x ≤ 0 := by
  simp [chordRegion]

/-- The open region on the side of `w` of all chords. -/
private lemma mem_openRegion_iff {x : ℂ} : x ∈ openChordRegion p q (fun _ ↦ false) ↔
    ‖x‖ < 1 ∧ ∀ i, sideLine (p i) (q i) x < 0 := by
  simp [openChordRegion]

variable (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (hpq : ∀ i, p i ≠ q i)
  (hd : ∀ i j, j ≠ i → ∀ x ∈ closedBall (0 : ℂ) 1,
    sideLine (p i) (q i) x = 0 → sideLine (p j) (q j) x ≠ 0)
  (hw : ‖w‖ < 1) (hwf : ∀ i, sideLine (p i) (q i) w < 0)

include hp hq hpq in
/-- The chord is the zero set of its side function in the disc. -/
private lemma mem_segment_iff {i : ι} {x : ℂ} : x ∈ segment ℝ (p i) (q i) ↔
    ‖x‖ ≤ 1 ∧ sideLine (p i) (q i) x = 0 :=
  ⟨fun hx ↦ ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
      (by simp [hp i]) (by simp [hq i]) hx), sideLine_eq_zero_of_mem_segment hx⟩,
    fun hx ↦ (mem_segment_of_sideLine_eq_zero (hp i) (hq i) (hpq i) hx.2 hx.1).2⟩

include hp hq hpq hd in
/-- A chord that reaches the region lies in it. -/
private lemma segment_subset_region {i : ι}
    (hi : (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p i) (q i)).Nonempty) :
    segment ℝ (p i) (q i) ⊆ chordRegion p q (fun _ ↦ false) := by
  obtain ⟨y, hyR, hyi⟩ := hi
  intro x hx
  rw [mem_segment_iff hp hq hpq] at hx hyi
  exact chord_subset_chordRegion (hd i) hyR hyi.2 ⟨mem_closedBall_zero_iff.2 hx.1, hx.2⟩

include hw hwf in
/-- The segment from `w` to a point beyond a chord crosses that chord. -/
private lemma exists_crossing {i : ι} {x : ℂ} (hx : ‖x‖ ≤ 1) (hxi : 0 ≤ sideLine (p i) (q i) x) :
    ∃ y, ‖y‖ ≤ 1 ∧ sideLine (p i) (q i) y = 0 ∧ ∀ j,
      (sideLine (p i) (q i) x - sideLine (p i) (q i) w) * sideLine (p j) (q j) y =
        sideLine (p i) (q i) x * sideLine (p j) (q j) w -
          sideLine (p i) (q i) w * sideLine (p j) (q j) x := by
  set f := fun j x ↦ sideLine (p j) (q j) x
  have hw' : f i w < 0 := hwf i
  have hd : 0 < f i x - f i w := by linarith [show 0 ≤ f i x from hxi]
  set t := -f i w / (f i x - f i w)
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith [show 0 ≤ f i x from hxi])⟩
  refine ⟨(1 - t) • w + t • x, mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1)
    (mem_closedBall_zero_iff.2 hw.le) (mem_closedBall_zero_iff.2 hx) (by linarith [ht.2]) ht.1
    (by ring)), ?_, fun j ↦ ?_⟩
  · rw [sideLine_combo (by ring)]
    show (1 - t) * f i w + t * f i x = 0
    simp only [t]
    field_simp
    ring
  · rw [sideLine_combo (by ring)]
    show (f i x - f i w) * ((1 - t) * f j w + t * f j x) = f i x * f j w - f i w * f j x
    simp only [t]
    field_simp
    ring

include hp hq hpq hw hwf in
/-- The region and the parts beyond the chords that reach it fill the disc. -/
private lemma exists_beyond [Finite ι] {x : ℂ} (hx : ‖x‖ ≤ 1)
    (hxR : x ∉ chordRegion p q (fun _ ↦ false)) :
    ∃ i, (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p i) (q i)).Nonempty ∧
      0 < sideLine (p i) (q i) x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simp only [mem_region_iff, hx, true_and, not_forall, not_le] at hxR
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun j ↦ 0 < sideLine (p j) (q j) x).exists_min_image
    (fun j ↦ -sideLine (p j) (q j) w / (sideLine (p j) (q j) x - sideLine (p j) (q j) w))
    (hxR.imp fun j hj ↦ by simp [hj])
  rw [Finset.mem_filter] at hi
  obtain ⟨y, hy, hy0, hyf⟩ := exists_crossing hw hwf hx hi.2.le
  refine ⟨i, ⟨y, mem_region_iff.2 ⟨hy, fun j ↦ ?_⟩, (mem_segment_iff hp hq hpq).2 ⟨hy, hy0⟩⟩, hi.2⟩
  have hpos : 0 < sideLine (p i) (q i) x - sideLine (p i) (q i) w := by
    linarith [hi.2, hwf i]
  refine nonpos_of_mul_nonpos_right ?_ hpos
  rw [hyf j]
  by_cases hj : 0 < sideLine (p j) (q j) x
  · have := hmin j (by simp [hj])
    rw [div_le_div_iff₀ hpos (by linarith [hwf j])] at this
    nlinarith
  · nlinarith [mul_neg_of_pos_of_neg hi.2 (hwf j),
      mul_nonneg_of_nonpos_of_nonpos (hwf i).le (not_lt.1 hj)]

include hp hq hpq hd hw hwf in
/-- The parts beyond two chords that reach the region are apart. -/
private lemma not_beyond_both {i j : ι} (hij : j ≠ i)
    (hi : (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p i) (q i)).Nonempty)
    (hj : (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p j) (q j)).Nonempty) {x : ℂ}
    (hxi : x ∈ chordHalfDisc (p i) (q i)) : sideLine (p j) (q j) x < 0 := by
  by_contra! hxj
  have hx := mem_closedBall_zero_iff.1 hxi.1
  have key : ∀ {a b : ι}, b ≠ a →
      (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p a) (q a)).Nonempty →
      0 ≤ sideLine (p a) (q a) x →
      sideLine (p a) (q a) x * sideLine (p b) (q b) w -
        sideLine (p a) (q a) w * sideLine (p b) (q b) x < 0 := fun {a b} hab ha hxa ↦ by
    obtain ⟨y, hy, hy0, hyf⟩ := exists_crossing hw hwf hx hxa
    rw [← hyf b]
    have hyR := mem_region_iff.1 (segment_subset_region hp hq hpq hd ha
      ((mem_segment_iff hp hq hpq).2 ⟨hy, hy0⟩))
    exact mul_neg_of_pos_of_neg (by linarith [hwf a]) ((hyR.2 b).lt_of_ne
      (hd a b hab y (mem_closedBall_zero_iff.2 hy) hy0))
  nlinarith [key hij hi hxi.2, key (Ne.symm hij) hj hxj]

include hp hq hpq hd hw hwf in
/-- The region with some of the parts beyond it, less the other chords, is where the side
functions of the other chords are negative. -/
private lemma parts_eq [Finite ι] {J S : Finset ι}
    (hJ : ∀ i, i ∈ J ↔ (chordRegion p q (fun _ ↦ false) ∩ segment ℝ (p i) (q i)).Nonempty)
    (hS : S ⊆ J) :
    ((chordRegion p q (fun _ ↦ false) ∪ ⋃ i ∈ S, chordHalfDisc (p i) (q i)) \
        ⋃ i ∈ (J : Set ι) \ S, segment ℝ (p i) (q i)) ∩ ball 0 1 =
      ball 0 1 ∩ ⋂ i ∈ (J : Set ι) \ S, {x | sideLine (p i) (q i) x < 0} := by
  ext x
  simp only [mem_inter_iff, Set.mem_sdiff, mem_union, mem_iUnion, mem_iInter, mem_ofPred_eq,
    mem_ball_zero_iff, exists_prop, Finset.mem_coe]
  constructor
  · rintro ⟨⟨hx, hxL⟩, hxb⟩
    refine ⟨hxb, fun j hj ↦ ?_⟩
    rcases hx with hx | ⟨i, hi, hxi⟩
    · exact ((mem_region_iff.1 hx).2 j).lt_of_ne
        fun h0 ↦ hxL ⟨j, hj, (mem_segment_iff hp hq hpq).2 ⟨hxb.le, h0⟩⟩
    · exact not_beyond_both hp hq hpq hd hw hwf (fun e : j = i ↦ hj.2 (e ▸ hi))
        ((hJ i).1 (hS hi)) ((hJ j).1 hj.1) hxi
  · rintro ⟨hxb, hneg⟩
    refine ⟨⟨?_, fun ⟨j, hj, hxj⟩ ↦ (hneg j hj).ne (sideLine_eq_zero_of_mem_segment hxj)⟩, hxb⟩
    by_contra! hn
    obtain ⟨i, hi, hxi⟩ := exists_beyond hp hq hpq hw hwf hxb.le hn.1
    have hiS : i ∈ S := by_contra fun h ↦ (hneg i ⟨(hJ i).2 hi, h⟩).not_gt hxi
    exact hn.2 i hiS ⟨mem_closedBall_zero_iff.2 hxb.le, hxi.le⟩

end Straight

/-- The image of a difference in the domain of injectivity. -/
private lemma image_sdiff_of_subset {α β : Type*} {f : α → β} {D A B : Set α} (hf : InjOn f D)
    (hA : A ⊆ D) (hB : B ⊆ D) : f '' (A \ B) = f '' A \ f '' B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem f hx.1, fun h ↦ hx.2 ((hf.mem_image_iff hB (hA hx.1)).1 h)⟩
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h ↦ hn (mem_image_of_mem f h)⟩, rfl⟩

/-- An embedded disc keeps simple connectedness. -/
theorem IsDiscMap.simplyConnectedSpace_image {X : Type*} [TopologicalSpace X] [T2Space X]
    {g : ℂ → X} (hg : IsDiscMap g) {T : Set ℂ} (hT : T ⊆ closedBall 0 1)
    [SimplyConnectedSpace T] : SimplyConnectedSpace (g '' T) := by
  have hinv : ∀ y : g '' T, invFunOn g (closedBall 0 1) y ∈ T := by
    rintro ⟨_, x, hx, rfl⟩
    rw [hg.injOn.leftInvOn_invFunOn (hT hx)]
    exact hx
  have e : T ≃ₜ (g '' T) :=
    { toFun := fun x ↦ ⟨g x, mem_image_of_mem g x.2⟩
      invFun := fun y ↦ ⟨invFunOn g (closedBall 0 1) y, hinv y⟩
      left_inv := fun x ↦ Subtype.ext (hg.injOn.leftInvOn_invFunOn (hT x.2))
      right_inv := fun y ↦ Subtype.ext (invFunOn_eq (image_mono hT y.2))
      continuous_toFun := (hg.continuousOn.comp_continuous continuous_subtype_val
        fun x ↦ hT x.2).subtype_mk _
      continuous_invFun := ((continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn
        hg.injOn).comp_continuous continuous_subtype_val
          fun y ↦ image_mono hT y.2).subtype_mk _ }
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

variable {ι : Type*}

/-- A region of the disc less finitely many disjoint crosscuts is cut off from the rest by the
crosscuts in its closure, each of which bounds a disc on the other side. With some of these discs
and without the other crosscuts it is simply connected. -/
theorem exists_chord_parts [Finite ι] {e : ι → ℝ → ℂ} (he : ∀ i, IsCrosscut (e i))
    (hd : Pairwise fun i j => Disjoint (e i '' Icc 0 1) (e j '' Icc 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz' : ∀ i, z ∉ e i '' Icc 0 1) :
    ∃ (J : Finset ι) (O : ι → Set ℂ),
      let C := connectedComponentIn (ball (0 : ℂ) 1 \ ⋃ i, e i '' Icc 0 1) z
      (∀ i, i ∈ J ↔ (closure C ∩ e i '' Icc 0 1).Nonempty) ∧
      (∃ f : ℂ → ℂ, IsDiscMap f ∧ f '' closedBall 0 1 = closure C ∧ f '' ball 0 1 = C) ∧
      closedBall (0 : ℂ) 1 = closure C ∪ ⋃ i ∈ J, O i ∧
      closure C ∩ ball 0 1 = C ∪ ⋃ i ∈ J, e i '' Ioo 0 1 ∧
      (∀ i ∈ J, O i ∩ closure C = e i '' Icc 0 1) ∧
      (J : Set ι).PairwiseDisjoint O ∧
      (∀ i ∈ J, ∃ h : ℂ → ℂ, IsDiscMap h ∧ h '' closedBall 0 1 = O i ∧
        h '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = e i '' Icc 0 1 ∧
        h '' sphere 0 1 = O i ∩ sphere 0 1 ∪ e i '' Icc 0 1) ∧
      ∀ S : Finset ι, S ⊆ J → SimplyConnectedSpace
        ↥(((closure C ∪ ⋃ i ∈ S, O i) \ ⋃ i ∈ (J : Set ι) \ S, e i '' Icc 0 1) ∩ ball 0 1) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hend : ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j →
      ({e i 0, e i 1} : Set ℂ) ≠ {e j 0, e j 1} := fun i _ j _ hij h ↦ by
    have : e i 0 ∈ ({e j 0, e j 1} : Set ℂ) := h ▸ mem_insert _ _
    refine disjoint_left.1 (hd hij) (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) ?_
    rcases this with h' | h' <;> rw [h']
    exacts [mem_image_of_mem _ (left_mem_Icc.2 zero_le_one),
      mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)]
  obtain ⟨G, hG, hGe⟩ := exists_straighten_crosscuts Finset.univ (fun i _ ↦ he i)
    (fun i _ j _ hij ↦ (hd hij).mono (image_mono Ioo_subset_Icc_self)
      (image_mono Ioo_subset_Icc_self)) hend
  set K := invFunOn G (closedBall 0 1)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set w := K z
  have hw : ‖w‖ < 1 := hG.symm.norm_lt_one hz1
  have hGw : G w = z := hG.apply_symm hz1.le
  have hIcc : Icc (0 : ℝ) 1 = insert 0 (insert 1 (Ioo 0 1)) := by
    rw [Ioo_insert_right zero_lt_one, Ioc_insert_left zero_le_one]
  have hGseg : ∀ i, G '' segment ℝ (e i 0) (e i 1) = e i '' Icc 0 1 := fun i ↦ by
    rw [← insert_endpoints_openSegment, image_insert_eq, image_insert_eq,
      hGe i (Finset.mem_univ i), hG.apply_eq _ (he i).norm_zero, hG.apply_eq _ (he i).norm_one,
      hIcc, image_insert_eq, image_insert_eq]
  -- the chords, oriented so that the region is on their negative sides
  obtain ⟨p, q, hp, hq, hpq, hseg, hwf⟩ : ∃ p q : ι → ℂ, (∀ i, ‖p i‖ = 1) ∧ (∀ i, ‖q i‖ = 1) ∧
      (∀ i, p i ≠ q i) ∧ (∀ i, segment ℝ (p i) (q i) = segment ℝ (e i 0) (e i 1)) ∧
      ∀ i, sideLine (p i) (q i) w < 0 := by
    have hside : ∀ i, sideLine (e i 0) (e i 1) w ≠ 0 := fun i h0 ↦ hz' i (by
      rw [← hGseg, ← hGw]
      exact mem_image_of_mem G (mem_segment_of_sideLine_eq_zero (he i).norm_zero (he i).norm_one
        (he i).ne h0 hw.le).2)
    refine ⟨fun i ↦ if sideLine (e i 0) (e i 1) w < 0 then e i 0 else e i 1,
      fun i ↦ if sideLine (e i 0) (e i 1) w < 0 then e i 1 else e i 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro i <;> rcases lt_or_gt_of_ne (hside i) with h | h
    all_goals first
      | simp [h, (he i).norm_zero, (he i).norm_one, (he i).ne] ; done
      | simp [not_lt.2 h.le, (he i).norm_zero, (he i).norm_one, (he i).ne.symm] ; done
      | simp [not_lt.2 h.le, segment_symm ℝ (e i 1), sideLine_swap (e i 0) (e i 1), h]
  have hGL : ∀ i, G '' segment ℝ (p i) (q i) = e i '' Icc 0 1 := fun i ↦ by rw [hseg, hGseg]
  have hLb : ∀ i, segment ℝ (p i) (q i) ⊆ closedBall (0 : ℂ) 1 := fun i ↦
    (convex_closedBall _ _).segment_subset (by simp [hp i]) (by simp [hq i])
  have hdl : ∀ i j, j ≠ i → ∀ x ∈ closedBall (0 : ℂ) 1,
      sideLine (p i) (q i) x = 0 → sideLine (p j) (q j) x ≠ 0 := fun i j hji x hx h0 h1 ↦ by
    have hx' := mem_closedBall_zero_iff.1 hx
    exact disjoint_left.1 (hd hji)
      (hGL j ▸ mem_image_of_mem G ((mem_segment_iff hp hq hpq).2 ⟨hx', h1⟩))
      (hGL i ▸ mem_image_of_mem G ((mem_segment_iff hp hq hpq).2 ⟨hx', h0⟩))
  set R := chordRegion p q (fun _ ↦ false)
  set R' := openChordRegion p q (fun _ ↦ false)
  have hR'b : R' ⊆ closedBall (0 : ℂ) 1 := inter_subset_left.trans ball_subset_closedBall
  have hRb : R ⊆ closedBall (0 : ℂ) 1 := inter_subset_left
  have hHb : ∀ i, chordHalfDisc (p i) (q i) ⊆ closedBall (0 : ℂ) 1 := fun i ↦ inter_subset_left
  have hwR : w ∈ R' := mem_openRegion_iff.2 ⟨hw, hwf⟩
  set U := ball (0 : ℂ) 1 \ ⋃ i, e i '' Icc 0 1
  have hC : connectedComponentIn U z = G '' R' := by
    refine Subset.antisymm (fun y hy ↦ ?_) ?_
    · have hsub := connectedComponentIn_subset U z
      have hKc : IsPreconnected (K '' connectedComponentIn U z) :=
        isPreconnected_connectedComponentIn.image _ (hG.symm.continuousOn.mono fun y hy ↦
          ball_subset_closedBall (hsub hy).1)
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hsub hy).1
      refine ⟨K y, mem_openRegion_iff.2 ⟨hG.symm.norm_lt_one hy1, fun i ↦ ?_⟩,
        hG.apply_symm hy1.le⟩
      have hne : ∀ x ∈ K '' connectedComponentIn U z, sideLine (p i) (q i) x ≠ 0 := by
        rintro _ ⟨y', hy', rfl⟩ h0
        have hy'1 : ‖y'‖ < 1 := mem_ball_zero_iff.1 (hsub hy').1
        refine (hsub hy').2 (mem_iUnion.2 ⟨i, hGL i ▸ ⟨K y', ?_, hG.apply_symm hy'1.le⟩⟩)
        exact (mem_segment_iff hp hq hpq).2 ⟨(hG.symm.norm_lt_one hy'1).le, h0⟩
      rcases forall_sign_of_isPreconnected hKc (continuous_sideLine _ _).continuousOn hne with h | h
      · exact absurd (h w (mem_image_of_mem K (mem_connectedComponentIn
          ⟨hz, fun hm ↦ (mem_iUnion.1 hm).elim hz'⟩))) (hwf i).not_gt
      · exact h _ (mem_image_of_mem K hy)
    · refine (((convex_chordRegion (u := p) (v := q) fun _ ↦ false).interior.isPreconnected.image G
        ?_).subset_connectedComponentIn ⟨w, ?_, hGw⟩ ?_) |>.trans' ?_
      · rw [interior_chordRegion hpq]; exact hG.continuousOn.mono hR'b
      · rw [interior_chordRegion hpq]; exact hwR
      · rw [interior_chordRegion hpq]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hxf⟩ := mem_openRegion_iff.1 hx
        refine ⟨mem_ball_zero_iff.2 (hG.norm_lt_one hx1), fun hm ↦ ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        rw [← hGL i, hG.injOn.mem_image_iff (hLb i) (hR'b hx)] at hi
        exact (hxf i).ne (sideLine_eq_zero_of_mem_segment hi)
      · rw [interior_chordRegion hpq]
  have hcl : closure (connectedComponentIn U z) = G '' R := by
    have hRR' : closure R' = R := closure_openChordRegion hpq ⟨w, hwR⟩
    rw [hC]
    refine Subset.antisymm (closure_minimal (image_mono (openChordRegion_subset _))
      ((isCompact_chordRegion _).image_of_continuousOn (hG.continuousOn.mono hRb)).isClosed) ?_
    rw [← hRR']
    exact (hG.continuousOn.mono (hRR' ▸ hRb)).image_closure
  refine ⟨Finset.univ.filter fun i ↦ (R ∩ segment ℝ (p i) (q i)).Nonempty,
    fun i ↦ G '' chordHalfDisc (p i) (q i), ?_⟩
  intro C
  show (∀ i, _) ∧ _
  rw [show closure C = G '' R from hcl, show C = G '' R' from hC]
  set J := Finset.univ.filter fun i ↦ (R ∩ segment ℝ (p i) (q i)).Nonempty
  have hJ : ∀ i, i ∈ J ↔ (R ∩ segment ℝ (p i) (q i)).Nonempty := fun i ↦ by simp [J]
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, fun i _ ↦ ?_,
    fun S hS ↦ ?_⟩
  · rw [hJ, ← hGL i, ← hG.injOn.image_inter hRb (hLb i), image_nonempty]
  · obtain ⟨f, hf, hfR, hfi⟩ := exists_isDiscMap_image_eq (convex_chordRegion _)
      (isCompact_chordRegion (u := p) (v := q) fun _ ↦ false)
      (by rw [interior_chordRegion hpq]; exact ⟨w, hwR⟩)
    refine ⟨G ∘ f, (IsDiscMap.mk hG.continuousOn hG.injOn).comp hf
      fun x hx ↦ hRb (hfR.subset (mem_image_of_mem f hx)), by rw [image_comp, hfR], ?_⟩
    rw [image_comp, hfi, interior_chordRegion hpq]
  · refine Subset.antisymm (fun y hy ↦ ?_) (union_subset ((image_mono hRb).trans hG.image_eq.le)
      (iUnion₂_subset fun i _ ↦ (image_mono (hHb i)).trans hG.image_eq.le))
    obtain ⟨x, hx, rfl⟩ := hG.image_eq.ge hy
    by_cases hxR : x ∈ R
    · exact .inl (mem_image_of_mem G hxR)
    · obtain ⟨i, hi, hxi⟩ := exists_beyond hp hq hpq hw hwf
        (mem_closedBall_zero_iff.1 hx) hxR
      exact .inr (mem_iUnion₂.2 ⟨i, (hJ i).2 hi, mem_image_of_mem G ⟨hx, hxi.le⟩⟩)
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hx1 : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 (hRb hx)).lt_of_ne fun h1 ↦
        (mem_ball_zero_iff.1 hy).ne ((hG.norm_eq_one_iff h1.le).2 h1)
      by_cases hall : ∀ i, sideLine (p i) (q i) x < 0
      · exact .inl (mem_image_of_mem G (mem_openRegion_iff.2 ⟨hx1, hall⟩))
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have h0 := le_antisymm ((mem_region_iff.1 hx).2 i) hi
        have hxL : x ∈ segment ℝ (p i) (q i) := (mem_segment_iff hp hq hpq).2 ⟨hx1.le, h0⟩
        refine .inr (mem_iUnion₂.2 ⟨i, (hJ i).2 ⟨x, hx, hxL⟩, ?_⟩)
        obtain ⟨t, ht, hte⟩ := hGL i ▸ mem_image_of_mem G hxL
        refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, hte⟩ <;> rintro rfl
        exacts [(hG.norm_lt_one hx1).ne (hte ▸ (he i).norm_zero),
          (hG.norm_lt_one hx1).ne (hte ▸ (he i).norm_one)]
    · rintro (⟨x, hx, rfl⟩ | hy)
      · exact ⟨mem_image_of_mem G (openChordRegion_subset _ hx),
          mem_ball_zero_iff.2 (hG.norm_lt_one (mem_openRegion_iff.1 hx).1)⟩
      · obtain ⟨i, hi, t, ht, rfl⟩ := mem_iUnion₂.1 hy
        refine ⟨?_, mem_ball_zero_iff.2 ((he i).norm_lt t ht)⟩
        refine image_mono (segment_subset_region hp hq hpq hdl ((hJ i).1 hi)) ?_
        rw [hGL i]
        exact mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  · rw [← hG.injOn.image_inter (hHb i) hRb, ← hGL i]
    refine congrArg (G '' ·) (Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨⟨hLb i hx,
      (sideLine_eq_zero_of_mem_segment hx).ge⟩, segment_subset_region hp hq hpq hdl
        ((hJ i).1 hi) hx⟩)
    exact (mem_segment_iff hp hq hpq).2 ⟨mem_closedBall_zero_iff.1 hx.1.1,
      le_antisymm ((mem_region_iff.1 hx.2).2 i) hx.1.2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hy
    rw [hG.injOn.mem_image_iff (hHb j) (hHb i hx)] at hy
    exact (not_beyond_both hp hq hpq hdl hw hwf (Ne.symm hij) ((hJ i).1 hi) ((hJ j).1 hj)
      hx).not_ge hy.2
  · obtain ⟨h, hh, hcb, hup, hsph⟩ := exists_chordHalfDisc_map (hp i) (hq i) (hpq i)
    have hmaps : MapsTo h (closedBall 0 1) (closedBall 0 1) := fun x hx ↦
      hHb i (hcb.subset (mem_image_of_mem h hx))
    refine ⟨G ∘ h, (IsDiscMap.mk hG.continuousOn hG.injOn).comp hh hmaps, ?_, ?_, ?_⟩
    · rw [image_comp, hcb]
    · rw [image_comp, hup, hGL]
    · rw [image_comp, hsph, image_union, hGL, hG.injOn.image_inter (hHb i) sphere_subset_closedBall,
        show G '' sphere 0 1 = sphere 0 1 from (image_congr fun x hx ↦
          hG.apply_eq x (mem_sphere_zero_iff_norm.1 hx)).trans (image_id _)]
  · set T := ball (0 : ℂ) 1 ∩ ⋂ i ∈ (J : Set ι) \ S, {x | sideLine (p i) (q i) x < 0}
    have hTc : Convex ℝ T := (convex_ball _ _).inter <| convex_iInter₂ fun i _ ↦ by
      intro x hx y hy a b ha hb hab
      rw [mem_ofPred_eq] at *
      rw [sideLine_combo hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        simpa using hy
      · nlinarith [mul_neg_of_pos_of_neg ha' hx]
    have := hTc.contractibleSpace ⟨w, mem_ball_zero_iff.2 hw, mem_iInter₂.2 fun i _ ↦ hwf i⟩
    have hTb : T ⊆ closedBall (0 : ℂ) 1 := inter_subset_left.trans ball_subset_closedBall
    suffices hT' : ((G '' R ∪ ⋃ i ∈ S, G '' chordHalfDisc (p i) (q i)) \
        ⋃ i ∈ (J : Set ι) \ S, e i '' Icc 0 1) ∩ ball 0 1 = G '' T by
      rw [hT']
      exact (IsDiscMap.mk hG.continuousOn hG.injOn).simplyConnectedSpace_image hTb
    have hball : G '' ball 0 1 = ball 0 1 := by
      refine Subset.antisymm ?_ fun y hy ↦ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact mem_ball_zero_iff.2 (hG.norm_lt_one (mem_ball_zero_iff.1 hx))
      · exact ⟨K y, mem_ball_zero_iff.2 (hG.symm.norm_lt_one (mem_ball_zero_iff.1 hy)),
          hG.apply_symm (mem_ball_zero_iff.1 hy).le⟩
    have hU : R ∪ ⋃ i ∈ S, chordHalfDisc (p i) (q i) ⊆ closedBall (0 : ℂ) 1 :=
      union_subset hRb (iUnion₂_subset fun i _ ↦ hHb i)
    have hL : (⋃ i ∈ (J : Set ι) \ S, segment ℝ (p i) (q i)) ⊆ closedBall (0 : ℂ) 1 :=
      iUnion₂_subset fun i _ ↦ hLb i
    simp only [← hGL, ← image_iUnion₂, ← image_union]
    conv_lhs => rw [← hball]
    rw [← image_sdiff_of_subset hG.injOn hU hL, ← hG.injOn.image_inter
      (sdiff_subset.trans hU) ball_subset_closedBall, parts_eq hp hq hpq hdl hw hwf hJ hS]

end Canon

end
