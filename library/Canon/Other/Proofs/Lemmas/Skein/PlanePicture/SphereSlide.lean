import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.StrandMeridian
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# A circle round three of the four strands

In a slab where a link consists of the four vertical strands, a horizontal circle round the three
strands over `-1`, `0`, `1` is a circle round the strand over `2`: it slides over a large sphere
which touches the slab from above, holds all of the link above the slab and meets the link only
once on each strand. So it multiplies the link by `-(A⁴ + A⁻⁴)` as well.

## Main definitions

* `Canon.Skein.PlanePicture.sphereSection`: the circle in which a plane cuts the sphere.

## Main results

* `Canon.Skein.PlanePicture.mk_triple_meridian`.
-/

noncomputable section

open Set Function Real Bundle
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity
open Closure (sn cn sn_sq_add_cn_sq)

variable {L₀ : FramedLink (𝓡 3) E3} {h μ Λ : ℝ}

/-- A link has large spheres which touch the slab from above and meet it only on the strands. -/
lemma exists_sphere_on_strands (hμ : 0 < μ) (hL₀ : HasFourStrands L₀ h μ) (B : ℝ) :
    ∃ Λ : ℝ, B ≤ Λ ∧ ∀ p ∈ L₀.image, p 0 ^ 2 + p 1 ^ 2 + (p 2 - (h + Λ)) ^ 2 = Λ ^ 2 →
      p 0 ∈ strandAbscissae ∧ p 2 = h + Λ - √(Λ ^ 2 - p 0 ^ 2) := by
  obtain ⟨C, hC⟩ := (FramedLink.isCompact_image L₀).bddAbove_image
    (f := fun p : E3 => p 0 ^ 2 + p 1 ^ 2 + (p 2 - h) ^ 2) (by fun_prop)
  refine ⟨max (max B μ) (C / μ + 1),
    (le_max_left _ _).trans (le_max_left _ _), fun p hp e => ?_⟩
  set L := max (max B μ) (C / μ + 1)
  have hLμ : μ ≤ L := (le_max_right B μ).trans (le_max_left _ _)
  have hC' : C < L * μ := by
    have := mul_le_mul_of_nonneg_right (show C / μ + 1 ≤ L from le_max_right _ _) hμ.le
    rw [add_mul, div_mul_cancel₀ _ hμ.ne'] at this
    linarith
  have hp' : p 0 ^ 2 + p 1 ^ 2 + (p 2 - h) ^ 2 ≤ C := hC ⟨p, hp, rfl⟩
  have hlow : 0 ≤ p 2 - h := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hhigh : p 2 - h < μ := by nlinarith
  obtain ⟨h1, h2⟩ := hL₀.of_mem_image hp (abs_lt.2 ⟨by linarith, hhigh⟩)
  refine ⟨h2, ?_⟩
  rw [h1] at e
  have : √(L ^ 2 - p 0 ^ 2) = h + L - p 2 := by
    rw [show L ^ 2 - p 0 ^ 2 = (h + L - p 2) ^ 2 by linear_combination -e]
    exact sqrt_sq (by linarith)
  linarith

/-! ### The section of the sphere by a plane -/

/-- The radius of the circle in which the plane `ν x + m (z - h - Λ) = d` cuts the sphere of radius
`Λ` about `(0, 0, h + Λ)`. -/
def sectionRadius (Λ ν m d : ℝ) : ℝ := √(Λ ^ 2 - d ^ 2 / (ν ^ 2 + m ^ 2))

/-- That circle. -/
def sphereSection (h Λ ν m d : ℝ) : ℝ → E3 :=
  tiltLoop (d * ν / (ν ^ 2 + m ^ 2)) (h + Λ + d * m / (ν ^ 2 + m ^ 2))
    (-(sectionRadius Λ ν m d * m) / √(ν ^ 2 + m ^ 2))
    (sectionRadius Λ ν m d * ν / √(ν ^ 2 + m ^ 2)) (sectionRadius Λ ν m d)

variable {ν m d : ℝ}

/-- A plane at distance less than the radius cuts the sphere in a circle. -/
lemma sectionRadius_pos (hN : 0 < ν ^ 2 + m ^ 2) (hd : d ^ 2 < Λ ^ 2 * (ν ^ 2 + m ^ 2)) :
    0 < sectionRadius Λ ν m d :=
  sqrt_pos.2 (by rwa [sub_pos, div_lt_iff₀ hN])

/-- The circle is framed by the normal of its plane. -/
lemma isFramedLoop_sphereSection (hN : 0 < ν ^ 2 + m ^ 2)
    (hd : d ^ 2 < Λ ^ 2 * (ν ^ 2 + m ^ 2)) :
    IsFramedLoop (sphereSection h Λ ν m d) (tiltFrame ν m 0) := by
  have hn := sqrt_pos.2 hN
  have hr := sectionRadius_pos hN hd
  refine isFramedLoop_tilt _ _ hr.ne' (.inl ⟨rfl, ne_of_lt ?_⟩)
  have e : -(sectionRadius Λ ν m d * m) / √(ν ^ 2 + m ^ 2) * m -
      sectionRadius Λ ν m d * ν / √(ν ^ 2 + m ^ 2) * ν =
      -(sectionRadius Λ ν m d * (ν ^ 2 + m ^ 2) / √(ν ^ 2 + m ^ 2)) := by ring
  rw [e]
  exact neg_neg_of_pos (by positivity)

/-- The circle lies on the plane and on the sphere. -/
lemma sphereSection_mem (hN : 0 < ν ^ 2 + m ^ 2) (hd : d ^ 2 < Λ ^ 2 * (ν ^ 2 + m ^ 2)) (t : ℝ) :
    ν * sphereSection h Λ ν m d t 0 + m * (sphereSection h Λ ν m d t 2 - (h + Λ)) = d ∧
      sphereSection h Λ ν m d t 0 ^ 2 + sphereSection h Λ ν m d t 1 ^ 2 +
        (sphereSection h Λ ν m d t 2 - (h + Λ)) ^ 2 = Λ ^ 2 := by
  have hn := sqrt_pos.2 hN
  have hn2 : √(ν ^ 2 + m ^ 2) ^ 2 = ν ^ 2 + m ^ 2 := sq_sqrt hN.le
  have hr2 : sectionRadius Λ ν m d ^ 2 = Λ ^ 2 - d ^ 2 / (ν ^ 2 + m ^ 2) :=
    sq_sqrt (by rw [sub_nonneg, div_le_iff₀ hN]; exact hd.le)
  set R := sectionRadius Λ ν m d
  set N := ν ^ 2 + m ^ 2 with hN'
  set n := √N
  have e0 : sphereSection h Λ ν m d t 0 = d / N * ν - R * cn t / n * m := by
    simp [sphereSection, tiltLoop, R, N, n]
    ring
  have e1 : sphereSection h Λ ν m d t 1 = R * sn t := by simp [sphereSection, tiltLoop, R]
  have e2 : sphereSection h Λ ν m d t 2 - (h + Λ) = d / N * m + R * cn t / n * ν := by
    simp [sphereSection, tiltLoop, R, N, n]
    ring
  have hu : (d / N) ^ 2 * N = d ^ 2 / N := by field_simp
  have hw : (R * cn t / n) ^ 2 * N = R ^ 2 * cn t ^ 2 := by
    rw [div_pow, hn2]
    field_simp
  rw [e0, e1, e2]
  constructor
  · have : d / N * N = d := div_mul_cancel₀ d hN.ne'
    linear_combination this - (d / N) * hN'
  · linear_combination hu + hw + hr2 + R ^ 2 * sn_sq_add_cn_sq t -
      ((d / N) ^ 2 + (R * cn t / n) ^ 2) * hN'

lemma contDiff_sphereSection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν m d t : X → ℝ} (hν : ContDiff ℝ ∞ ν) (hm : ContDiff ℝ ∞ m) (hd : ContDiff ℝ ∞ d)
    (ht : ContDiff ℝ ∞ t) (hN : ∀ q, 0 < ν q ^ 2 + m q ^ 2)
    (hlt : ∀ q, d q ^ 2 < Λ ^ 2 * (ν q ^ 2 + m q ^ 2)) :
    ContDiff ℝ ∞ fun q => sphereSection h Λ (ν q) (m q) (d q) (t q) := by
  have hNd : ContDiff ℝ ∞ fun q => ν q ^ 2 + m q ^ 2 := (hν.pow 2).add (hm.pow 2)
  have hr : ContDiff ℝ ∞ fun q => sectionRadius Λ (ν q) (m q) (d q) :=
    (contDiff_const.sub ((hd.pow 2).div hNd fun q => (hN q).ne')).sqrt fun q => by
      have := hlt q
      rw [← div_lt_iff₀ (hN q)] at this
      exact (sub_pos.2 this).ne'
  have hnd : ContDiff ℝ ∞ fun q => √(ν q ^ 2 + m q ^ 2) := hNd.sqrt fun q => (hN q).ne'
  exact contDiff_tiltLoop ((hd.mul hν).div hNd fun q => (hN q).ne')
    (contDiff_const.add ((hd.mul hm).div hNd fun q => (hN q).ne'))
    ((hr.mul hm).neg.div hnd fun q => (sqrt_pos.2 (hN q)).ne')
    ((hr.mul hν).div hnd fun q => (sqrt_pos.2 (hN q)).ne') hr ht

/-! ### The three moves -/

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The circle round three strands rises to the sphere. -/
lemma exists_raised_triple (hL₀ : HasFourStrands L₀ h μ) {c : ℝ} (hc : 0 < c)
    (hΛ : 2 ≤ Λ) (hrise : Λ - √(Λ ^ 2 - 9 / 4) < μ) {L : FramedLink (𝓡 3) E3}
    (hL : L.support =
      L₀.support ∪ loopPoints (tiltLoop 0 h (3 / 2) 0 (3 / 2)) (tiltFrame 0 c 0)) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = L₀.support ∪
        loopPoints (sphereSection h Λ 0 1 (-√(Λ ^ 2 - 9 / 4))) (tiltFrame 0 1 0) ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        SkeinModule.mk (standardOrientation 3) R A L' := by
  set T := √(Λ ^ 2 - 9 / 4)
  have hT2 : T ^ 2 = Λ ^ 2 - 9 / 4 := sq_sqrt (by nlinarith)
  have hTΛ : T ≤ Λ := by nlinarith [sqrt_nonneg (Λ ^ 2 - 9 / 4)]
  have hflip : loopPoints (tiltLoop 0 h (3 / 2) 0 (3 / 2)) (tiltFrame 0 c 0) =
      loopPoints (tiltLoop 0 h (-(3 / 2)) 0 (3 / 2)) (tiltFrame 0 c 0) := by
    have hs : ∀ t, sn (1 / 2 - t) = sn t ∧ cn (1 / 2 - t) = -cn t := fun t => by
      constructor
      · show sin (2 * π * (1 / 2 - t)) = sin (2 * π * t)
        rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, sin_pi_sub]
      · show cos (2 * π * (1 / 2 - t)) = -cos (2 * π * t)
        rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, cos_pi_sub]
    refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨t, rfl⟩ <;>
      refine ⟨1 / 2 - t, TotalSpace.ext ?_ (heq_of_eq ?_)⟩
    · simp only [tiltLoop, (hs t).1, (hs t).2]
      norm_num
    · show tiltFrame 0 c 0 (1 / 2 - t) = tiltFrame 0 c 0 t
      simp [tiltFrame]
    · simp only [tiltLoop, (hs t).1, (hs t).2]
      norm_num
    · show tiltFrame 0 c 0 (1 / 2 - t) = tiltFrame 0 c 0 t
      simp [tiltFrame]
  obtain ⟨L', hL', e⟩ := exists_mk_eq_moving_loop
    (x := fun s => tiltLoop 0 (h + s * (Λ - T)) (-(3 / 2)) 0 (3 / 2))
    (v := fun s => tiltFrame 0 ((1 - s) * c + s) 0)
    (contDiff_tiltLoop contDiff_const (contDiff_const.add (contDiff_fst.mul contDiff_const))
      contDiff_const contDiff_const contDiff_const contDiff_snd)
    (contDiff_tiltFrame contDiff_const
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst)
      contDiff_const contDiff_snd)
    (fun s hs => isFramedLoop_tilt _ _ (by norm_num) (.inl ⟨rfl, by
      rw [zero_mul, sub_zero]
      refine mul_ne_zero (by norm_num) (ne_of_gt ?_)
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · nlinarith [mul_pos (sub_pos.2 hlt) hc, hs.1]⟩))
    (L₀ := L₀) (fun s hs t hmem => by
      have hz : |s * (Λ - T)| < μ := by
        rw [abs_of_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hTΛ))]
        nlinarith [hs.1, hs.2]
      obtain ⟨h1, h2⟩ := hL₀.of_mem_image hmem (by simpa [tiltLoop] using hz)
      simp [tiltLoop] at h1 h2
      have h3 := sn_sq_add_cn_sq t
      rw [h1] at h3
      rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with e | e <;> rw [e] at h2 <;>
        norm_num [strandAbscissae] at h2)
    (L := L) (by rw [hL, hflip]; simp) A
  refine ⟨L', hL'.trans ?_, e⟩
  have hr : sectionRadius Λ 0 1 (-T) = 3 / 2 := by
    rw [sectionRadius, show Λ ^ 2 - (-T) ^ 2 / (0 ^ 2 + 1 ^ 2) = (3 / 2) ^ 2 by
      norm_num; linarith]
    exact sqrt_sq (by norm_num)
  simp only [sphereSection, hr]
  norm_num
  rw [show h + (Λ - T) = h + Λ + -T by ring]

/-- The planes of the pencil separate the fourth strand from the others. -/
lemma pencil_bounds (hΛ : 10 < Λ) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    (0 < (2 * σ) ^ 2 + (1 - σ - σ * √(Λ ^ 2 - 4)) ^ 2) ∧
    (((1 - σ) * -√(Λ ^ 2 - 9 / 4) + σ * (Λ ^ 2 - 1 / 4)) ^ 2 <
      Λ ^ 2 * ((2 * σ) ^ 2 + (1 - σ - σ * √(Λ ^ 2 - 4)) ^ 2)) ∧
    ∀ x ∈ strandAbscissae, 2 * σ * x + (1 - σ - σ * √(Λ ^ 2 - 4)) * -√(Λ ^ 2 - x ^ 2) ≠
      (1 - σ) * -√(Λ ^ 2 - 9 / 4) + σ * (Λ ^ 2 - 1 / 4) := by
  set T := √(Λ ^ 2 - 9 / 4)
  set S := √(Λ ^ 2 - 4) with hSdef
  have hT2 : T ^ 2 = Λ ^ 2 - 9 / 4 := sq_sqrt (by nlinarith)
  have hS2 : S ^ 2 = Λ ^ 2 - 4 := sq_sqrt (by nlinarith)
  have hS0 : 0 < S := sqrt_pos.2 (by nlinarith)
  have hST : S < T := sqrt_lt_sqrt (by nlinarith) (by linarith)
  have hTΛ : T < Λ := by nlinarith
  have hSΛ : S * Λ < Λ ^ 2 - 1 / 4 :=
    lt_of_pow_lt_pow_left₀ 2 (by nlinarith) (by rw [mul_pow, hS2]; nlinarith)
  have hN : 0 < (2 * σ) ^ 2 + (1 - σ - σ * S) ^ 2 := by
    rcases h0.eq_or_lt with rfl | h
    · norm_num
    · positivity
  set d := (1 - σ) * -T + σ * (Λ ^ 2 - 1 / 4) with hd
  set m := 1 - σ - σ * S with hm
  have htwo : 0 < 2 * (2 * σ) - m * S - d := by
    rw [show 2 * (2 * σ) - m * S - d = (1 - σ) * (T - S) + σ * (1 / 4) by
      rw [hd, hm]; linear_combination σ * hS2]
    rcases h0.eq_or_lt with rfl | h
    · linarith
    · nlinarith
  have hzero : 0 < d + m * Λ := by
    rw [show d + m * Λ = (1 - σ) * (Λ - T) + σ * (Λ ^ 2 - 1 / 4 - S * Λ) by rw [hd, hm]; ring]
    rcases h0.eq_or_lt with rfl | h
    · linarith
    · nlinarith [mul_pos h (sub_pos.2 hSΛ)]
  refine ⟨hN, ?_, fun x hx e => ?_⟩
  · rcases le_or_gt 0 d with hd0 | hd0
    · calc d ^ 2 < (2 * (2 * σ) - m * S) ^ 2 := pow_lt_pow_left₀ (by linarith) hd0 two_ne_zero
        _ ≤ Λ ^ 2 * ((2 * σ) ^ 2 + m ^ 2) := by
          nlinarith [sq_nonneg (2 * σ * S + 2 * m)]
    · calc d ^ 2 = (-d) ^ 2 := (neg_sq d).symm
        _ < (m * Λ) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
        _ ≤ Λ ^ 2 * ((2 * σ) ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (2 * σ * Λ)]
  · simp only [strandAbscissae, mem_insert_iff, mem_singleton_iff] at hx
    rcases (show x = 2 ∨ (x ^ 2 ≤ 1 ∧ x ≤ 1) by
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num) with rfl | ⟨hx2, hx1⟩
    · rw [show Λ ^ 2 - (2 : ℝ) ^ 2 = Λ ^ 2 - 4 by norm_num, ← hSdef] at e
      linarith
    · have hw2 := sq_sqrt (show 0 ≤ Λ ^ 2 - x ^ 2 by nlinarith)
      have hTw : T < √(Λ ^ 2 - x ^ 2) := sqrt_lt_sqrt (by nlinarith) (by linarith)
      set w := √(Λ ^ 2 - x ^ 2)
      have hfar : 2 * x + S * w - Λ ^ 2 + 1 / 4 ≤ -(1 / 4) := by
        nlinarith [sq_nonneg (S - w), sq_nonneg (x - 1)]
      have e' : (1 - σ) * (w - T) + σ * -(2 * x + S * w - Λ ^ 2 + 1 / 4) = 0 := by
        rw [hd, hm] at e
        linear_combination -e
      rcases h0.eq_or_lt with rfl | h
      · linarith
      · nlinarith [mul_pos h (show 0 < -(2 * x + S * w - Λ ^ 2 + 1 / 4) by linarith),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hTw.le)]

/-- The circle slides over the sphere. -/
lemma exists_slid_triple (hΛ : 10 < Λ)
    (hsphere : ∀ p ∈ L₀.image, p 0 ^ 2 + p 1 ^ 2 + (p 2 - (h + Λ)) ^ 2 = Λ ^ 2 →
      p 0 ∈ strandAbscissae ∧ p 2 = h + Λ - √(Λ ^ 2 - p 0 ^ 2))
    {L : FramedLink (𝓡 3) E3} (hL : L.support = L₀.support ∪
      loopPoints (sphereSection h Λ 0 1 (-√(Λ ^ 2 - 9 / 4))) (tiltFrame 0 1 0)) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = L₀.support ∪
        loopPoints (sphereSection h Λ 2 (-√(Λ ^ 2 - 4)) (Λ ^ 2 - 1 / 4))
          (tiltFrame 2 (-√(Λ ^ 2 - 4)) 0) ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        SkeinModule.mk (standardOrientation 3) R A L' := by
  set S := √(Λ ^ 2 - 4)
  set T := √(Λ ^ 2 - 9 / 4)
  let σ : ℝ → ℝ := smoothTransition
  have hb := fun s => pencil_bounds hΛ (σ := σ s) (smoothTransition.nonneg s)
    (smoothTransition.le_one s)
  have hσd : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 := smoothTransition.contDiff.comp contDiff_fst
  have hνd : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * σ q.1 := contDiff_const.mul hσd
  have hmd : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - σ q.1 - σ q.1 * S :=
    (contDiff_const.sub hσd).sub (hσd.mul contDiff_const)
  have hdd : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - σ q.1) * -T + σ q.1 * (Λ ^ 2 - 1 / 4) :=
    ((contDiff_const.sub hσd).mul contDiff_const).add (hσd.mul contDiff_const)
  obtain ⟨L', hL', e⟩ := exists_mk_eq_moving_loop
    (x := fun s => sphereSection h Λ (2 * σ s) (1 - σ s - σ s * S)
      ((1 - σ s) * -T + σ s * (Λ ^ 2 - 1 / 4)))
    (v := fun s => tiltFrame (2 * σ s) (1 - σ s - σ s * S) 0)
    (contDiff_sphereSection hνd hmd hdd contDiff_snd (fun q => (hb q.1).1) fun q => (hb q.1).2.1)
    (contDiff_tiltFrame hνd hmd contDiff_const contDiff_snd)
    (fun s _ => isFramedLoop_sphereSection (hb s).1 (hb s).2.1)
    (L₀ := L₀) (fun s _ t hmem => by
      obtain ⟨hplane, hsph⟩ := sphereSection_mem (h := h) (hb s).1 (hb s).2.1 t
      obtain ⟨hx, hz⟩ := hsphere _ hmem hsph
      refine (hb s).2.2 _ hx ?_
      rw [hz] at hplane
      linear_combination hplane)
    (L := L) (by
      rw [hL]
      simp [σ, smoothTransition.zero, T]) A
  refine ⟨L', hL'.trans ?_, e⟩
  simp [σ, smoothTransition.one, S]

/-- The landing circles meet only the strands, and those not. -/
lemma notMem_image_landing (hL₀ : HasFourStrands L₀ h μ) (hΛ : 10 < Λ) {S r a ee cx cz s : ℝ}
    (hS0 : 0 < S) (hlow : 10 < S * μ) (hSΛ' : S ≤ Λ) (hcx : cx ∈ Icc (19 / 10 : ℝ) 2)
    (ha : a ∈ Icc (6 / 10 : ℝ) (71 / 100)) (hrb : r ∈ Icc (69 / 100 : ℝ) (71 / 100))
    (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (hplane : 2 * tiltLoop cx cz a ee r t 0 + -S * (tiltLoop cx cz a ee r t 2 - (h + Λ)) =
      Λ ^ 2 - 1 / 4)
    (hsph : tiltLoop cx cz a ee r t 0 ^ 2 + tiltLoop cx cz a ee r t 1 ^ 2 +
      (tiltLoop cx cz a ee r t 2 - (h + Λ)) ^ 2 = Λ ^ 2) :
    tiltLoop (cx + s * (2 - cx)) (h + (1 - s) * (cz - h)) (a + s * (3 / 4 - a)) ((1 - s) * ee)
      (r + s * (3 / 4 - r)) t ∉ L₀.image := by
  intro hmem
  obtain ⟨h0, h1⟩ := hs
  have hcn : -1 ≤ cn t ∧ cn t ≤ 1 := ⟨neg_one_le_cos _, cos_le_one _⟩
  have h0a : a * cn t ≤ a := by
    linarith only [mul_le_mul_of_nonneg_left hcn.2 (show 0 ≤ a by linarith only [ha.1])]
  generalize hpdef : tiltLoop cx cz a ee r t = p at hplane hsph
  have hp0 : p 0 ≤ 3 := by
    rw [← hpdef, show tiltLoop cx cz a ee r t 0 = cx + a * cn t by simp [tiltLoop]]
    linarith only [h0a, hcx.2, ha.2]
  have hz0 : 0 ≤ p 2 - h := by
    have hle : (p 2 - (h + Λ)) ^ 2 ≤ Λ ^ 2 := by
      linarith only [hsph, sq_nonneg (p 0), sq_nonneg (p 1)]
    linarith only [(abs_le_of_sq_le_sq' hle (by linarith)).1]
  have hSw : S * (p 2 - h) ≤ 7 := by
    have h4 : S * (p 2 - h) = S * Λ - (-S * (p 2 - (h + Λ))) := by ring
    have h5 := mul_le_mul_of_nonneg_right hSΛ' (show (0 : ℝ) ≤ Λ by linarith only [hΛ])
    have h6 : Λ * Λ = Λ ^ 2 := by ring
    linarith only [hp0, h4, h5, h6, hplane]
  have hzμ : p 2 - h < μ :=
    lt_of_mul_lt_mul_left (show S * (p 2 - h) < S * μ by linarith only [hSw, hlow]) hS0.le
  obtain ⟨e1, e2⟩ := hL₀.of_mem_image hmem (by
    rw [show tiltLoop (cx + s * (2 - cx)) (h + (1 - s) * (cz - h)) (a + s * (3 / 4 - a))
        ((1 - s) * ee) (r + s * (3 / 4 - r)) t 2 - h = (1 - s) * (p 2 - h) by
      simp [← hpdef, tiltLoop]; ring, abs_of_nonneg (mul_nonneg (sub_nonneg.2 h1) hz0)]
    linarith only [hzμ, mul_le_mul_of_nonneg_right (show 1 - s ≤ 1 by linarith only [h0]) hz0])
  have hb : 0 < r + s * (3 / 4 - r) := by
    linarith only [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ r - 1 / 2 by linarith only [hrb.1]),
      h0, h1]
  have hcs : 19 / 10 ≤ cx + s * (2 - cx) ∧ cx + s * (2 - cx) ≤ 2 := by
    constructor <;> linarith only [hcx.1, mul_nonneg h0 (sub_nonneg.2 hcx.2),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hcx.2)]
  have has : 6 / 10 ≤ a + s * (3 / 4 - a) ∧ a + s * (3 / 4 - a) ≤ 3 / 4 := by
    have hd : 0 ≤ 3 / 4 - a := by linarith only [ha.2]
    constructor <;> linarith only [ha.1, mul_nonneg h0 hd, mul_nonneg (sub_nonneg.2 h1) hd]
  simp [tiltLoop, hb.ne'] at e1 e2
  have h3 := sn_sq_add_cn_sq t
  rw [e1] at h3
  simp only [strandAbscissae, mem_insert_iff, mem_singleton_iff] at e2
  rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by linarith) with e | e <;> rw [e] at e2 <;>
    rcases e2 with e2 | e2 | e2 | e2 <;> linarith only [e2, hcs.1, hcs.2, has.1, has.2]

/-- The circle lands round the fourth strand. -/
lemma exists_landed_triple (hL₀ : HasFourStrands L₀ h μ) (hΛ : 10 < Λ)
    (hlow : 10 < √(Λ ^ 2 - 4) * μ) {L : FramedLink (𝓡 3) E3} (hL : L.support = L₀.support ∪
      loopPoints (sphereSection h Λ 2 (-√(Λ ^ 2 - 4)) (Λ ^ 2 - 1 / 4))
        (tiltFrame 2 (-√(Λ ^ 2 - 4)) 0)) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = L₀.support ∪
        loopPoints (tiltLoop 2 h (3 / 4) 0 (3 / 4)) (tiltFrame 0 (-1) 0) ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        SkeinModule.mk (standardOrientation 3) R A L' := by
  set S := √(Λ ^ 2 - 4) with hSdef
  have hS2 : S ^ 2 = Λ ^ 2 - 4 := sq_sqrt (by nlinarith)
  have hS0 : 0 < S := sqrt_pos.2 (by nlinarith)
  have hSΛ : 9 / 10 * Λ ≤ S := by nlinarith
  have hSΛ' : S ≤ Λ := by nlinarith
  have hN : (2 : ℝ) ^ 2 + (-S) ^ 2 = Λ ^ 2 := by rw [neg_sq, hS2]; ring
  have hd : (Λ ^ 2 - 1 / 4) ^ 2 < Λ ^ 2 * (2 ^ 2 + (-S) ^ 2) := by rw [hN]; nlinarith
  have hN0 : 0 < (2 : ℝ) ^ 2 + (-S) ^ 2 := by positivity
  set r := sectionRadius Λ 2 (-S) (Λ ^ 2 - 1 / 4) with hrdef
  have hr0 : 0 < r := sectionRadius_pos hN0 hd
  have hr2 : r ^ 2 = 1 / 2 - 1 / (16 * Λ ^ 2) := by
    rw [hrdef, sectionRadius, hN,
      sq_sqrt (by rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith)]
    field_simp
    ring
  set cx := (Λ ^ 2 - 1 / 4) * 2 / Λ ^ 2 with hcxdef
  set cz := h + Λ + (Λ ^ 2 - 1 / 4) * -S / Λ ^ 2
  set a := r * S / Λ with hadef
  set ee := r * 2 / Λ
  have hsec : sphereSection h Λ 2 (-S) (Λ ^ 2 - 1 / 4) = tiltLoop cx cz a ee r := by
    rw [sphereSection, ← hrdef, hN, sqrt_sq (by linarith)]
    simp [cx, cz, a, ee]
  have hcx : cx ∈ Icc (19 / 10 : ℝ) 2 := by
    rw [hcxdef]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have hrb : r ∈ Icc (69 / 100 : ℝ) (71 / 100) := by
    have h1 : 1 / (16 * Λ ^ 2) ≤ 1 / 100 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 0 ≤ 1 / (16 * Λ ^ 2) := by positivity
    constructor <;> nlinarith
  have ha : a ∈ Icc (6 / 10 : ℝ) (71 / 100) := by
    rw [hadef]
    constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith [hrb.1]
    · rw [div_le_iff₀ (by linarith)]; nlinarith [hrb.2, hrb.1]
  have hee : 0 ≤ ee := by positivity
  clear_value S r a ee cx cz
  obtain ⟨L', hL', e⟩ := exists_mk_eq_moving_loop
    (x := fun s => tiltLoop (cx + s * (2 - cx)) (h + (1 - s) * (cz - h)) (a + s * (3 / 4 - a))
      ((1 - s) * ee) (r + s * (3 / 4 - r)))
    (v := fun s => tiltFrame ((1 - s) * 2) ((1 - s) * -S + s * -1) 0)
    (contDiff_tiltLoop (contDiff_const.add (contDiff_fst.mul contDiff_const))
      (contDiff_const.add ((contDiff_const.sub contDiff_fst).mul contDiff_const))
      (contDiff_const.add (contDiff_fst.mul contDiff_const))
      ((contDiff_const.sub contDiff_fst).mul contDiff_const)
      (contDiff_const.add (contDiff_fst.mul contDiff_const)) contDiff_snd)
    (contDiff_tiltFrame ((contDiff_const.sub contDiff_fst).mul contDiff_const)
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add (contDiff_fst.mul contDiff_const))
      contDiff_const contDiff_snd)
    (fun s hs => by
      obtain ⟨h0, h1⟩ := hs
      refine isFramedLoop_tilt _ _ (by nlinarith [hrb.1]) (.inl ⟨rfl, ne_of_lt ?_⟩)
      have hfa : 0 < a + s * (3 / 4 - a) := by nlinarith [ha.1, ha.2]
      have hneg : (1 - s) * -S + s * -1 < 0 := by
        rcases h0.eq_or_lt with rfl | hlt
        · linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 h1) hS0.le]
      nlinarith [mul_pos hfa (neg_pos.2 hneg),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) hee) (sub_nonneg.2 h1)])
    (L₀ := L₀) (fun s hs t => by
      obtain ⟨hplane, hsph⟩ := sphereSection_mem (h := h) hN0 hd t
      rw [hsec] at hplane hsph
      exact notMem_image_landing hL₀ hΛ hS0 hlow hSΛ' hcx ha hrb hs hplane hsph)
    (L := L) (by rw [hL, hsec]; simp) A
  refine ⟨L', hL'.trans ?_, e⟩
  simp

/-- **A circle round three strands** in a slab where there are only the strands is a meridian of
the fourth. -/
theorem mk_triple_meridian (hμ : 0 < μ) (hL₀ : HasFourStrands L₀ h μ) {c : ℝ} (hc : 0 < c)
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support =
      L₀.support ∪ loopPoints (tiltLoop 0 h (3 / 2) 0 (3 / 2)) (tiltFrame 0 c 0)) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  obtain ⟨Λ, hΛ, hsphere⟩ := exists_sphere_on_strands hμ hL₀ (20 + 20 / μ)
  have hμ20 : 0 < 20 / μ := by positivity
  have hΛ' : 10 < Λ := by linarith
  have hΛμ : 20 * μ + 20 ≤ Λ * μ := by
    have := mul_le_mul_of_nonneg_right hΛ hμ.le
    rwa [add_mul, div_mul_cancel₀ _ hμ.ne'] at this
  have hS : Λ - 1 ≤ √(Λ ^ 2 - 4) := le_sqrt_of_sq_le (by nlinarith)
  have hT : Λ - μ < √(Λ ^ 2 - 9 / 4) := by
    rcases lt_or_ge (Λ - μ) 0 with hneg | hnn
    · exact hneg.trans_le (sqrt_nonneg _)
    · exact (lt_sqrt hnn).2 (by nlinarith)
  obtain ⟨L₁, hL₁, e₁⟩ :=
    exists_raised_triple (R := R) (A := A) hL₀ hc (Λ := Λ) (by linarith) (by linarith) hL
  obtain ⟨L₂, hL₂, e₂⟩ := exists_slid_triple (R := R) (A := A) hΛ' hsphere hL₁
  obtain ⟨L₃, hL₃, e₃⟩ := exists_landed_triple (R := R) (A := A) hL₀ hΛ' (by nlinarith) hL₂
  rw [e₁, e₂, e₃]
  exact mk_strand_meridian hμ hL₀ (by simp [strandAbscissae]) ⟨by norm_num, by norm_num⟩
    (by norm_num) hL₃

end Canon.Skein.PlanePicture

end
