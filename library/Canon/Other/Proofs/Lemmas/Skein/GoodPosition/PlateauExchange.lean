import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.Plateau

/-!
# A transposition of heights on a plateau

Two strands on a plateau whose heights are neighbours may exchange the order of their heights, the
one on the left being lowered past the other: the exchange of the models undoes the difference.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A point of the model circle is never strictly in the open first quadrant. -/
lemma exchange_quadrant {φ : ℝ} (h : φ ∈ Icc (0 : ℝ) Real.pi) :
    (Complex.exp ((φ : ℂ) * Complex.I) * (-1 + Complex.I)).re ≤ 0 ∨
      (Complex.exp ((φ : ℂ) * Complex.I) * (-1 + Complex.I)).im ≤ 0 := by
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rcases le_total (Real.cos φ) (Real.sin φ) with h' | h'
  · exact .inr (by linarith)
  · exact .inl (by linarith)

/-- The height on the model circle is at most twice the radius from that of the centre. -/
lemma abs_exchange_im_le (φ : ℝ) :
    |(Complex.exp ((φ : ℂ) * Complex.I) * (-1 + Complex.I)).im| ≤ 2 := by
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos φ, Real.cos_le_one φ, Real.neg_one_le_sin φ,
    Real.sin_le_one φ]

/-- A vector to the left or not above, combined with one strictly to the lower left, is not zero
unless it is zero itself. -/
lemma combo_ne_zero {d d' : ℂ} {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hd : d ≠ 0)
    (h : d.re ≤ 0 ∨ d.im ≤ 0) (hr : d'.re < 0) (hi : d'.im < 0) :
    (1 - l) • d + l • d' ≠ 0 := by
  intro he
  rcases eq_or_lt_of_le hl.1 with h0 | h0
  · exact hd (by simpa [← h0] using he)
  · have h1 := congrArg Complex.re he
    have h2 := congrArg Complex.im he
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.zero_re, Complex.zero_im] at h1 h2
    rcases h with h | h
    · nlinarith [mul_neg_of_pos_of_neg h0 hr, mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 hl.2) h]
    · nlinarith [mul_neg_of_pos_of_neg h0 hi, mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 hl.2) h]

/-- Points of which two stay in a window of heights and the others outside, at different heights
there, are told apart by anything finer than the height that tells the two apart. -/
lemma injective_of_window {N : ℕ} {p r : Fin N} {lo hi : ℝ} {q Z : Fin N → ℂ}
    (hout : ∀ i, i ≠ p → i ≠ r → (q i).im ∉ Icc lo hi)
    (hothers : Set.InjOn (fun i => (q i).im) {i | i ≠ p ∧ i ≠ r})
    (hZ : ∀ j, (j = p ∨ j = r) → (Z j).im ∈ Icc lo hi) (hZo : ∀ j, j ≠ p → j ≠ r → Z j = q j)
    {X : Type*} {f : ℂ → X} (hf : ∀ z w, f z = f w → z.im = w.im) (hd : f (Z p) ≠ f (Z r)) :
    Injective fun j => f (Z j) := by
  intro i j he
  have him := hf _ _ he
  by_cases hi' : i = p ∨ i = r <;> by_cases hj' : j = p ∨ j = r
  · rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    exacts [rfl, absurd he hd, absurd he.symm hd, rfl]
  · rw [not_or] at hj'
    have := hZ i hi'
    rw [him, hZo j hj'.1 hj'.2] at this
    exact absurd this (hout j hj'.1 hj'.2)
  · rw [not_or] at hi'
    have := hZ j hj'
    rw [← him, hZo i hi'.1 hi'.2] at this
    exact absurd this (hout i hi'.1 hi'.2)
  · rw [not_or] at hi' hj'
    rw [hZo i hi'.1 hi'.2, hZo j hj'.1 hj'.2] at him
    exact hothers hi' hj' him

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} {b : ι → LevelBand F} {e : ι} {N : ℕ}
  {S : GraphSite b e N} (A : Plateau S)

namespace Plateau

/-- The moved places changed further on the inner plateau to `E`. -/
def innerPlace (q : Fin N → ℂ) (E : Fin N → ℝ → ℂ) (j : Fin N) (x : ℝ) : ℂ :=
  A.movedPlace q j x + plateauBump A.level (A.width / 2) x • (E j x - q j)

/-- Changed places fit when the changes stay off one another and in the unit interval of heights. -/
lemma fits_inner {q : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j) (k : Fin N → ℤ)
    {E : Fin N → ℝ → ℂ} (hE : ∀ j, ContDiff ℝ ∞ (E j))
    (hinj : ∀ x, Injective fun j => A.innerPlace q E j x)
    (him : ∀ x j, (E j x).im ∈ Ioo (0 : ℝ) 1) :
    A.Fits (A.innerPlace q E) (A.movedAngle k) := by
  have h := A.fits_moved hq k
  refine ⟨fun j => (h.contDiff_place j).add
    ((contDiff_plateauBump _ _).smul ((hE j).sub contDiff_const)), h.contDiff_angle,
    fun j x hx => ⟨?_, (h.outside j x hx).2⟩, hinj, fun x j => ?_⟩
  · rw [innerPlace, (h.outside j x hx).1, plateauBump_eq_zero (by linarith [A.width_pos])
      fun hm => hx ⟨by linarith [hm.1, A.width_pos], by linarith [hm.2, A.width_pos]⟩]
    simp
  · by_cases hs : plateauBump A.level (A.width / 2) x = 0
    · simpa [innerPlace, hs] using h.height_mem x j
    · have hb := plateauBump_mem A.level (A.width / 2) x
      have h₁ := (convex_Ioo (0 : ℝ) 1) (A.gate_height j _ (hq j)) (him x j)
        (by linarith [hb.2] : 0 ≤ 1 - plateauBump A.level (A.width / 2) x) hb.1 (by ring)
      have hmv : A.movedPlace q j x = q j := by
        simp [movedPlace, plateauBump_outer A.width_pos hs]
      convert h₁ using 1
      simp only [innerPlace, hmv, Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      ring

/-- On the middle of the inner plateau the changed places are the changes, upright. -/
lemma inner_localPart (q : Fin N → ℂ) (E : Fin N → ℝ → ℂ) (k : Fin N → ℤ) :
    (A.put (A.innerPlace q E) (A.movedAngle k)).localPart A.level (A.width / 8) =
      {z | ∃ j, ∃ x ∈ Icc (-(A.width / 8)) (A.width / 8),
        z = ((x, E j (A.level + x)), (0, Complex.I))} := by
  refine Set.ext fun z => exists_congr fun j => exists_congr fun x => and_congr_right fun hx => ?_
  have hw := A.width_pos
  have hmem : A.level + x ∈ Icc (A.level - A.width) (A.level + A.width) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₁ : plateauBump A.level A.width (A.level + x) = 1 :=
    plateauBump_eq_one hw ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₂ : plateauBump A.level (A.width / 2) (A.level + x) = 1 :=
    plateauBump_eq_one (by linarith) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [put, (GraphData.patch_of_mem _ _ hmem j).1, (GraphData.patch_of_mem _ _ hmem j).2]
  simp [GraphData.ofAngle, innerPlace, movedPlace, movedAngle, h₁, h₂, GraphData.turnedUp_two_pi]

/-- Without changes the changed data are the moved data. -/
lemma put_inner_const (q : Fin N → ℂ) (k : Fin N → ℤ) :
    A.put (A.innerPlace q fun j _ => q j) (A.movedAngle k) = A.moved q k := by
  have : A.innerPlace q (fun j _ => q j) = A.movedPlace q := by
    funext j x
    simp [innerPlace]
  rw [this, moved]

variable [Finite ι] [DecidableEq ι] {V : Type*}
  {hb : Pairwise (Disjoint on fun e => (b e).range)} {v : StatedTangle F → V}
  (hP : IsStepInvariant b v) (hS : IsSliceInvariant b v)
include hP hS

/-- **Transposition**: of two strands with neighbouring heights the left one may be lowered past
the other. -/
theorem value_moved_exchange {q q' : Fin N → ℂ} (hq : ∀ j, q j ∈ A.gate j)
    (hq' : ∀ j, q' j ∈ A.gate j) (k : Fin N → ℤ) {p r : Fin N} (hpr : p ≠ r)
    (hsame : ∀ i, i ≠ p → i ≠ r → q' i = q i) {lo hi : ℝ}
    (hout : ∀ i, i ≠ p → i ≠ r → (q i).im ∉ Icc lo hi)
    (hothers : Set.InjOn (fun i => (q i).im) {i | i ≠ p ∧ i ≠ r})
    (hwin : (q p).im ∈ Icc lo hi ∧ (q r).im ∈ Icc lo hi ∧ (q' p).im ∈ Icc lo hi ∧
      (q' r).im ∈ Icc lo hi)
    (hwin' : Icc lo hi ⊆ Ioo (0 : ℝ) 1)
    (hh : (q r).im < (q p).im) (hh' : (q' p).im < (q' r).im)
    (hleft : (q p - q r).re < 0) (hleft' : (q' p - q' r).re < 0) :
    S.value hb v A.level (A.moved q k) = S.value hb v A.level (A.moved q' k) := by
  classical
  have hw := A.width_pos
  have hlh : lo < hi := by linarith [hwin.1.2, hwin.2.1.1]
  set ρ : ℝ := (hi - lo) / 4 with hρ_def
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  set c : ℂ := Complex.mk 0 ((lo + hi) / 2)
  have hcwin : Icc (c.im - 2 * ρ) (c.im + 2 * ρ) = Icc lo hi := by
    congr 1 <;> simp only [c, ρ] <;> ring
  -- the model positions and their half turn
  set rot : ℝ → ℂ := fun x => Complex.exp ((Real.pi * levelBump (A.width / 8) (x - A.level) : ℝ) *
    Complex.I) * (-1 + Complex.I)
  have hrotc : ContDiff ℝ ∞ rot := by
    refine (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ?_).mul
      contDiff_const)).mul contDiff_const
    exact contDiff_const.mul ((contDiff_levelBump _).comp (contDiff_id.sub contDiff_const))
  set M : Fin N → ℂ := fun j => if j = p then c + ρ * (-1 + Complex.I) else
    if j = r then c - ρ * (-1 + Complex.I) else q j
  set R : Fin N → ℝ → ℂ := fun j x => if j = p then c + ρ * rot x else
    if j = r then c - ρ * rot x else q j
  have hrot : ∀ x, ((rot x).re ≤ 0 ∨ (rot x).im ≤ 0) ∧ |(rot x).im| ≤ 2 ∧ rot x ≠ 0 := fun x => by
    have hb := levelBump_mem (A.width / 8) (x - A.level)
    refine ⟨exchange_quadrant ⟨mul_nonneg Real.pi_pos.le hb.1, ?_⟩, abs_exchange_im_le _,
      mul_ne_zero (Complex.exp_ne_zero _) ?_⟩
    · exact mul_le_of_le_one_right Real.pi_pos.le hb.2
    · intro h
      simpa using congrArg Complex.im h
  have hMmem : ∀ j, (j = p ∨ j = r) → (M j).im ∈ Icc lo hi := fun j hj => by
    rw [← hcwin]
    rcases hj with rfl | rfl <;> simp [M, hpr.symm] <;> constructor <;> linarith
  have hRmem : ∀ j x, (j = p ∨ j = r) → (R j x).im ∈ Icc lo hi := fun j x hj => by
    rw [← hcwin]
    have := abs_le.1 (hrot x).2.1
    rcases hj with rfl | rfl <;> simp [R, hpr.symm] <;> constructor <;> nlinarith
  have hqwin : ∀ j, (j = p ∨ j = r) → (q j).im ∈ Icc lo hi ∧ (q' j).im ∈ Icc lo hi := by
    rintro j (rfl | rfl)
    exacts [⟨hwin.1, hwin.2.2.1⟩, ⟨hwin.2.1, hwin.2.2.2⟩]
  have hMo : ∀ j, j ≠ p → j ≠ r → M j = q j := fun j h₁ h₂ => by simp [M, h₁, h₂]
  have hRo : ∀ j x, j ≠ p → j ≠ r → R j x = q j := fun j x h₁ h₂ => by simp [R, h₁, h₂]
  have hRd : ∀ x, R p x - R r x = (2 * ρ : ℝ) * rot x := fun x => by
    simp [R, hpr.symm]
    ring
  have hMd : M p - M r = (2 * ρ : ℝ) * (-1 + Complex.I) := by
    simp [M, hpr.symm]
    ring
  -- configurations separated by the window
  have hsep : ∀ Z : Fin N → ℂ, (∀ j, (j = p ∨ j = r) → (Z j).im ∈ Icc lo hi) →
      (∀ j, j ≠ p → j ≠ r → Z j = q j) → Z p - Z r ≠ 0 → Injective Z := fun Z hZ hZo hd =>
    injective_of_window hout hothers hZ hZo (f := id) (fun _ _ => congrArg Complex.im)
      (sub_ne_zero.1 hd)
  have hsepH : ∀ Z : Fin N → ℂ, (∀ j, (j = p ∨ j = r) → (Z j).im ∈ Icc lo hi) →
      (∀ j, j ≠ p → j ≠ r → Z j = q j) → (Z p).im ≠ (Z r).im →
      Injective fun j => (Z j).im := fun Z hZ hZo hd =>
    injective_of_window hout hothers hZ hZo (f := Complex.im) (fun _ _ => id) hd
  have hmix : ∀ {u v : ℝ} {l : ℝ}, u ∈ Icc lo hi → v ∈ Icc lo hi → l ∈ Icc (0 : ℝ) 1 →
      (1 - l) * u + l * v ∈ Icc lo hi := fun {u v l} hu hv hl => by
    simpa [smul_eq_mul] using
      (convex_Icc lo hi) hu hv (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)
  have hconv : ∀ (E : Fin N → ℝ → ℂ) {x : ℝ}, plateauBump A.level (A.width / 2) x ≠ 0 → ∀ j,
      A.innerPlace q E j x = (1 - plateauBump A.level (A.width / 2) x) • q j +
        plateauBump A.level (A.width / 2) x • E j x := fun E x hs j => by
    simp only [innerPlace, movedPlace, plateauBump_outer hw hs]
    module
  have hE : ∀ (E : Fin N → ℝ → ℂ), (∀ j x, (j = p ∨ j = r) → (E j x).im ∈ Icc lo hi) →
      (∀ j x, j ≠ p → j ≠ r → E j x = q j) → (∀ x s, s ∈ Icc (0 : ℝ) 1 →
        plateauBump A.level (A.width / 2) x = s → s ≠ 0 →
        (1 - s) • (q p - q r) + s • (E p x - E r x) ≠ 0) →
      ∀ x, Injective fun j => A.innerPlace q E j x := by
    intro E hE hEo hd x
    by_cases hs : plateauBump A.level (A.width / 2) x = 0
    · have := (A.fits_moved hq k).injective x
      simpa [innerPlace, hs] using this
    · have hb := plateauBump_mem A.level (A.width / 2) x
      simp only [hconv E hs]
      refine hsep _ (fun j hj => ?_) (fun j h₁ h₂ => by rw [hEo j x h₁ h₂]; module) ?_
      · simpa [Complex.add_im, Complex.smul_im] using hmix (hqwin j hj).1 (hE j x hj) hb
      · convert hd x _ hb rfl hs using 1
        module
  have hEim : ∀ (E : Fin N → ℝ → ℂ), (∀ j x, (j = p ∨ j = r) → (E j x).im ∈ Icc lo hi) →
      (∀ j x, j ≠ p → j ≠ r → E j x = q j) → ∀ x j, (E j x).im ∈ Ioo (0 : ℝ) 1 := by
    intro E hE hEo x j
    by_cases hj : j = p ∨ j = r
    · exact hwin' (hE j x hj)
    · rw [not_or] at hj
      rw [hEo j x hj.1 hj.2]
      exact A.gate_height j _ (hq j)
  -- facts about the relative positions
  have hd₀ : (q p - q r).re < 0 ∧ 0 < (q p - q r).im := ⟨hleft, by simpa using hh⟩
  have hd₁ : (M p - M r).re < 0 ∧ 0 < (M p - M r).im := by
    rw [hMd]; simp; linarith
  have hne : ∀ {d d' : ℂ} {l : ℝ}, 0 < d.im → 0 < d'.im → l ∈ Icc (0 : ℝ) 1 →
      (1 - l) • d + l • d' ≠ 0 := fun {d d' l} h h' hl he => by
    have := (convex_Ioi (0 : ℝ)) h h' (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)
    rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
    have h2 := congrArg Complex.im he
    simp [Complex.add_im] at h2
    linarith
  have hRout : ∀ j x, x ∉ Ioo (A.level - A.width / 16) (A.level + A.width / 16) → R j x = M j :=
    fun j x hx => by
      have h : levelBump (A.width / 8) (x - A.level) = 0 := levelBump_eq_zero (by linarith)
        fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
      simp [R, M, rot, h]
  have hRpair : ∀ x s, s ∈ Icc (0 : ℝ) 1 → plateauBump A.level (A.width / 2) x = s → s ≠ 0 →
      ((1 - s) • (q p - q r) + s • (R p x - R r x)) ≠ 0 ∧
      (((1 - s) • (q p - q r) + s • (R p x - R r x)).re ≤ 0 ∨
        ((1 - s) • (q p - q r) + s • (R p x - R r x)).im ≤ 0) := fun x s hs hsx hs0 => by
    by_cases hx : x ∈ Ioo (A.level - A.width / 16) (A.level + A.width / 16)
    · obtain rfl : s = 1 := hsx ▸ plateauBump_eq_one (by linarith)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [sub_self, zero_smul, one_smul, zero_add, hRd]
      refine ⟨mul_ne_zero (by exact_mod_cast (by linarith : (2 * ρ) ≠ 0)) (hrot x).2.2, ?_⟩
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      rcases (hrot x).1 with h | h
      · exact .inl (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
      · exact .inr (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    · rw [hRout p x hx, hRout r x hx]
      have h := (convex_Iio (0 : ℝ)) hd₀.1 hd₁.1 (by linarith [hs.2] : 0 ≤ 1 - s) hs.1 (by ring)
      refine ⟨hne hd₀.2 hd₁.2 hs, .inl ?_⟩
      simp only [Complex.add_re, Complex.smul_re]
      exact (mem_Iio.1 h).le
  -- the three data
  have hwM : ∀ j (_x : ℝ), (j = p ∨ j = r) → (M j).im ∈ Icc lo hi := fun j _ hj => hMmem j hj
  have hconst : ContDiff ℝ ∞ (rot) := hrotc
  have hfit₀ : A.Fits (A.innerPlace q fun j _ => q j) (A.movedAngle k) :=
    A.fits_inner hq k (fun _ => contDiff_const)
      (hE _ (fun j _ hj => (hqwin j hj).1) (fun _ _ _ _ => rfl)
        fun x s hs _ _ => hne hd₀.2 hd₀.2 hs)
      (hEim _ (fun j _ hj => (hqwin j hj).1) fun _ _ _ _ => rfl)
  have hfitM : A.Fits (A.innerPlace q fun j _ => M j) (A.movedAngle k) :=
    A.fits_inner hq k (fun _ => contDiff_const)
      (hE _ hwM (fun j _ => hMo j) fun x s hs _ _ => hne hd₀.2 hd₁.2 hs)
      (hEim _ hwM fun j _ => hMo j)
  have hfitR : A.Fits (A.innerPlace q R) (A.movedAngle k) := by
    refine A.fits_inner hq k (fun j => ?_)
      (hE _ hRmem hRo fun x s hs hsx hs0 => (hRpair x s hs hsx hs0).1) (hEim _ hRmem hRo)
    by_cases h₁ : j = p
    · simpa [R, h₁] using contDiff_const.add (contDiff_const.mul hconst)
    · by_cases h₂ : j = r
      · simpa [R, h₁, h₂, hpr.symm] using contDiff_const.sub (contDiff_const.mul hconst)
      · simpa [R, h₁, h₂] using contDiff_const
  have hlev1 : plateauBump A.level (A.width / 2) A.level = 1 :=
    plateauBump_eq_one (by linarith) ⟨by linarith, by linarith⟩
  have hlevel : ∀ E : Fin N → ℝ → ℂ, ∀ j, A.innerPlace q E j A.level = E j A.level := fun E j => by
    simp [innerPlace, (A.moved_level q k j).1, hlev1]
  have hang : ∀ j, A.movedAngle k j A.level = A.movedAngle k j A.level ∧
      ∃ z : ℤ, A.movedAngle k j A.level = 2 * Real.pi * z := fun j =>
    ⟨rfl, k j, (A.moved_level q k j).2⟩
  -- step 1: to the model positions
  have step₁ : S.value hb v A.level (A.moved q k) =
      S.value hb v A.level (A.put (A.innerPlace q fun j _ => M j) (A.movedAngle k)) := by
    rw [← A.put_inner_const q k]
    refine A.value_put_eq hP hfit₀ hfitM (fun l hl x => ?_) (fun l hl => ?_) hang
    · have he : (fun j => (1 - l) • A.innerPlace q (fun j _ => q j) j x +
          l • A.innerPlace q (fun j _ => M j) j x) =
          fun j => A.innerPlace q (fun j _ => (1 - l) • q j + l • M j) j x := by
        funext j
        simp only [innerPlace]
        module
      rw [he]
      refine hE _ (fun j _ hj => ?_) (fun j _ h₁ h₂ => by rw [hMo j h₁ h₂]; module)
        (fun x s hs _ _ => ?_) x
      · simpa [Complex.add_im, Complex.smul_im] using hmix (hqwin j hj).1 (hMmem j hj) hl
      · convert hne hd₀.2 (d' := (1 - l) • (q p - q r) + l • (M p - M r)) ?_ hs using 1
        · module
        · have := (convex_Ioi (0 : ℝ)) hd₀.2 hd₁.2 (by linarith [hl.2] : 0 ≤ 1 - l) hl.1 (by ring)
          simpa [Complex.add_im, Complex.smul_im] using this
    · simp only [hlevel]
      refine hsepH _ (fun j hj => ?_)
        (fun j h₁ h₂ => by rw [hMo j h₁ h₂]; module) ?_
      · simpa [Complex.add_im, Complex.smul_im] using hmix (hqwin j hj).1 (hMmem j hj) hl
      · intro he
        refine absurd ?_ (hne hd₀.2 hd₁.2 hl)
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at he
        have h1 : (q r).im < (q p).im := hh
        have h2 : (M r).im < (M p).im := by simpa using hd₁.2
        rcases eq_or_lt_of_le hl.1 with h0 | h0
        · rw [← h0] at he; linarith
        · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hl.2) (sub_pos.2 h1).le]
  -- step 2: the exchange
  have hRlev : ∀ j, R j A.level = if j = p then M r else if j = r then M p else q j := fun j => by
    simp [R, rot, levelBump_zero, M, hpr.symm, Complex.exp_pi_mul_I]
    split_ifs <;> ring
  have step₂ : S.value hb v A.level (A.put (A.innerPlace q fun j _ => M j) (A.movedAngle k)) =
      S.value hb v A.level (A.put (A.innerPlace q R) (A.movedAngle k)) := by
    obtain ⟨o⟩ : Nonempty (Fin (Fintype.card {i // i ≠ p ∧ i ≠ r}) ≃ {i // i ≠ p ∧ i ≠ r}) :=
      ⟨(Fintype.equivFin _).symm⟩
    set τ : Fin (Fintype.card {i // i ≠ p ∧ i ≠ r}) → ℂ := fun i => q (o i).1
    have hwindow : IsWindow ρ c τ := ⟨hρ, hcwin ▸ hwin',
      fun i => hcwin ▸ hout _ (o i).2.1 (o i).2.2,
      fun i j h => o.injective (Subtype.ext (hothers (o i).2 (o j).2 h))⟩
    refine (GraphSite.value_eq_of_slice S hb hP (y := A.level) (w := A.width / 8) (by linarith)
      (by linarith [A.lower_mem]) (by linarith [A.upper_mem]) (hfitR.allows) (hfitM.allows)
      (fun j x hx => ?_) ?_ ?_ fun α β hα hβ hαβ => ?_).symm
    · by_cases hm : x ∈ Icc (A.level - A.width) (A.level + A.width)
      · simp [GraphData.coordsAt, put, GraphData.patch_of_mem _ _ hm, GraphData.ofAngle, innerPlace,
          hRout _ x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩]
      · simp [GraphData.coordsAt, put, GraphData.patch_of_notMem _ _ hm]
    · refine A.isAdmissibleLevel_put ?_ fun j => ⟨k j, (A.moved_level q k j).2⟩
      simp only [hlevel]
      refine hsepH _ (fun j hj => hRmem j _ hj) (fun j h₁ h₂ => hRo j _ h₁ h₂) ?_
      rw [hRlev, hRlev]
      simp only [if_true, if_neg hpr.symm]
      intro he
      have := hd₁.2
      rw [Complex.sub_im] at this
      linarith
    · refine A.isAdmissibleLevel_put ?_ fun j => ⟨k j, (A.moved_level q k j).2⟩
      simp only [hlevel]
      refine hsepH _ hMmem hMo fun he => ?_
      simpa [he] using hd₁.2
    · refine hS.exchange e α β (A.width / 8) ρ c 1 _ τ hwindow hα hβ ?_
      convert hαβ using 1 <;> rw [A.inner_localPart] <;> ext z <;> constructor
      · rintro (⟨i, x, hx, rfl⟩ | ⟨δ, x, hx, rfl⟩)
        · exact ⟨(o i).1, x, hx, by simp [τ, R, (o i).2.1, (o i).2.2]⟩
        · rcases Int.units_eq_one_or δ with rfl | rfl
          · exact ⟨p, x, hx, by simp [R, rot]; ring⟩
          · exact ⟨r, x, hx, by simp [R, rot, hpr.symm]; ring⟩
      · rintro ⟨j, x, hx, rfl⟩
        by_cases h₁ : j = p
        · exact .inr ⟨1, x, hx, by simp [R, rot, h₁]; ring⟩
        · by_cases h₂ : j = r
          · exact .inr ⟨-1, x, hx, by simp [R, rot, h₂, hpr.symm]; ring⟩
          · exact .inl ⟨o.symm ⟨j, h₁, h₂⟩, x, hx, by simp [τ, R, h₁, h₂]⟩
      · rintro (⟨i, x, hx, rfl⟩ | ⟨i, x, hx, rfl⟩)
        · exact ⟨(o i).1, x, hx, by simp [τ, M, (o i).2.1, (o i).2.2]⟩
        · fin_cases i
          · exact ⟨p, x, hx, by simp [M]⟩
          · exact ⟨r, x, hx, by simp [M, hpr.symm]⟩
      · rintro ⟨j, x, hx, rfl⟩
        by_cases h₁ : j = p
        · exact .inr ⟨0, x, hx, by simp [M, h₁]⟩
        · by_cases h₂ : j = r
          · exact .inr ⟨1, x, hx, by simp [M, h₂, hpr.symm]⟩
          · exact .inl ⟨o.symm ⟨j, h₁, h₂⟩, x, hx, by simp [τ, M, h₁, h₂]⟩
  -- step 3: to the other order
  rw [step₁, step₂, moved]
  refine A.value_put_eq hP hfitR (A.fits_moved hq' k) (fun l hl x => ?_) (fun l hl => ?_) hang
  · by_cases hs : plateauBump A.level (A.width / 2) x = 0
    · refine A.injective_of_mem fun j => ?_
      have hb := plateauBump_mem A.level A.width x
      have hl' : (0 : ℝ) ≤ 1 - l := by linarith [hl.2]
      have h₁ := A.convex_gate j (A.place_mem j) (A.convex_gate j (hq j) (hq' j) hl' hl.1 (by ring))
        (by linarith [hb.2] : 0 ≤ 1 - plateauBump A.level A.width x) hb.1 (by ring)
      convert h₁ using 1
      simp only [innerPlace, hs, zero_smul, add_zero, movedPlace]
      module
    · have hb := plateauBump_mem A.level (A.width / 2) x
      have hmv : ∀ j, A.movedPlace q' j x = q' j := fun j => by
        simp [movedPlace, plateauBump_outer hw hs]
      simp only [hconv R hs, hmv]
      refine hsep _ (fun j hj => ?_)
        (fun j h₁ h₂ => by rw [hRo j x h₁ h₂, hsame j h₁ h₂]; module) ?_
      · obtain ⟨h₁, h₂⟩ := hmix (hmix (hqwin j hj).1 (hRmem j x hj) hb) (hqwin j hj).2 hl
        simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mem_Icc]
        exact ⟨h₁, h₂⟩
      · obtain ⟨hne0, hq0⟩ := hRpair x _ hb rfl hs
        convert combo_ne_zero hl hne0 hq0 hleft' (by simpa using hh') using 1
        module
  · simp only [hlevel, fun j => (A.moved_level q' k j).1]
    refine hsepH _ (fun j hj => ?_) (fun j h₁ h₂ => by rw [hRo j _ h₁ h₂, hsame j h₁ h₂]; module) ?_
    · simpa [Complex.add_im, Complex.smul_im] using hmix (hRmem j _ hj) (hqwin j hj).2 hl
    · intro he
      simp only [hRlev, if_true, if_neg hpr.symm, Complex.add_im, Complex.smul_im,
        smul_eq_mul] at he
      have h2 : (M r).im < (M p).im := by simpa using hd₁.2
      rcases eq_or_lt_of_le hl.1 with h0 | h0
      · rw [← h0] at he; linarith
      · nlinarith [mul_pos h0 (sub_pos.2 hh'), mul_nonneg (sub_nonneg.2 hl.2) (sub_pos.2 h2).le]

end Plateau

end Canon.Skein
