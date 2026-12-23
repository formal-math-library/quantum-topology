import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.MovingLoop
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.States

/-!
# An oval of the picture shrunk to a round circle

An oval with vertical sides becomes star-shaped about its centre when its top and bottom are
changed by a straight family, and a star-shaped loop is scaled along the rays to a round circle.
The centre is never met, so the inner oval of the nested state goes by an isotopy to a small round
circle about a point that the rest of a link may occupy, framed in the picture by its radius.

## Main definitions

* `Canon.Skein.PlanePicture.ovalLoop`: the oval over a height function.

## Main results

* `Canon.Skein.PlanePicture.exists_mk_eq_inner_oval_round`: the inner oval made round.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Skein.PlanePicture

open FrameParity

/-- The oriented area of two vectors of the picture. -/
def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

@[simp] lemma area_self (v : ℂ) : area v v = 0 := by rw [area]; ring

lemma area_smul_right (v w : ℂ) (r : ℝ) : area v (r • w) = r * area v w := by simp [area]; ring

lemma area_add_right (v w w' : ℂ) : area v (w + w') = area v w + area v w' := by
  simp [area]; ring

/-- A loop of the picture with a framing in or across the picture is a framed loop. -/
theorem isFramedLoop_picture {c d : ℝ → ℂ} {a b : ℝ} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hper : Periodic c 1) (hdper : Periodic d 1) (hinj : ∀ s t, c s = c t → ∃ k : ℤ, t = s + k)
    (hne : ∀ t, deriv c t ≠ 0) (hab : ∀ t, a ≠ 0 ∨ (b ≠ 0 ∧ area (d t) (deriv c t) ≠ 0)) :
    IsFramedLoop (fun t => spacePoint (c t)) fun t => a • normal + b • spacePoint (d t) := by
  refine ⟨contDiff_spacePoint.comp hc,
    contDiff_const.add ((contDiff_spacePoint.comp hd).const_smul b),
    fun t => congrArg spacePoint (hper t),
    fun t => congrArg (fun w => a • normal + b • spacePoint w) (hdper t),
    fun s t h => hinj s t (by simpa using congrArg shadow h), fun t => ?_⟩
  rw [(hasDerivAt_spacePoint ((hc.differentiable (by simp) t).hasDerivAt)).deriv]
  refine LinearIndependent.pair_iff.2 fun α β h => ?_
  have h0 := congrArg (fun p : E3 => p 0) h
  have h1 := congrArg (fun p : E3 => p 1) h
  have h2 := congrArg (fun p : E3 => p 2) h
  simp [spacePoint, normal] at h0 h1 h2
  have hβ : β = 0 := by
    rcases hab t with ha | ⟨hb, hA⟩
    · exact h1.resolve_right ha
    · have : β * b * area (d t) (deriv c t) = 0 := by
        rw [area]; linear_combination (deriv c t).im * h0 - (deriv c t).re * h2
      exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hA)).resolve_right hb
  refine ⟨?_, hβ⟩
  subst hβ
  simp at h0 h2
  by_contra hα
  exact hne t (Complex.ext (h0.resolve_left hα) (h2.resolve_left hα))

/-- The heights of the upper half of an oval over the shoulder. -/
structure IsOvalHeight (Y : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Y
  far : ∀ u, 2 ≤ |u| → Y u = 4 - |u|
  pos : ∀ u, |u| < 4 → 0 < Y u
  falling : ∀ u, 1 / 2 ≤ u → deriv Y u < 0
  rising : ∀ u, u ≤ -(1 / 2) → 0 < deriv Y u

/-- The two halves of an oval, each run from left to right as seen from the centre. -/
def halfOval (Y : ℝ → ℝ) : ZMod 2 → ℝ → ℂ :=
  ![fun u => ⟨shoulder u, Y u⟩, fun u => ⟨shoulder (-u), -Y (-u)⟩]

/-- The oval over a height function. -/
def ovalLoop (Y : ℝ → ℝ) : ℝ → ℂ := chainLoop (halfOval Y)

lemma deriv_shoulder_eq_zero {u : ℝ} (h : 1 / 2 ≤ |u|) : deriv shoulder u = 0 := by
  rcases le_abs'.1 h with h | h
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [shoulder_of_le h]; exact (abs_le.1 (abs_shoulder_le y)).1
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [shoulder_of_ge h]; exact (abs_le.1 (abs_shoulder_le y)).2

namespace IsOvalHeight

variable {Y : ℝ → ℝ} (h : IsOvalHeight Y)
include h

lemma apply_four {u : ℝ} (hu : |u| = 4) : Y u = 0 := by
  rw [h.far u (by rw [hu]; norm_num), hu, sub_self]

lemma nonneg {u : ℝ} (hu : |u| ≤ 4) : 0 ≤ Y u := by
  rcases hu.eq_or_lt with e | e
  exacts [(h.apply_four e).ge, (h.pos u e).le]

lemma injective_top : Injective fun u => (⟨shoulder u, Y u⟩ : ℂ) := by
  intro u v e
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
  simp only at e1 e2
  have hR : StrictAntiOn Y (Ici (1 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) h.contDiff.continuous.continuousOn fun x hx =>
      h.falling x (interior_subset hx)
  have hL : StrictMonoOn Y (Iic (-(1 / 2))) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) h.contDiff.continuous.continuousOn fun x hx =>
      h.rising x (Set.mem_Iic.1 (interior_subset hx :))
  rcases lt_or_ge |u| (1 / 2) with hu | hu
  · rcases lt_or_ge |v| (1 / 2) with hv | hv
    · exact strictMonoOn_shoulder.injOn ⟨(abs_lt.1 hu).1.le, (abs_lt.1 hu).2.le⟩
        ⟨(abs_lt.1 hv).1.le, (abs_lt.1 hv).2.le⟩ e1
    · have := abs_shoulder_lt hu
      rcases le_abs'.1 hv with hv | hv
      · rw [e1, shoulder_of_le hv] at this; norm_num at this
      · rw [e1, shoulder_of_ge hv] at this; norm_num at this
  · rcases le_abs'.1 hu with hu | hu
    · rw [shoulder_of_le hu] at e1
      rcases lt_or_ge |v| (1 / 2) with hv | hv
      · have := abs_shoulder_lt hv; rw [← e1] at this; norm_num at this
      rcases le_abs'.1 hv with hv | hv
      · exact hL.injOn hu hv e2
      · rw [shoulder_of_ge hv] at e1; norm_num at e1
    · rw [shoulder_of_ge hu] at e1
      rcases lt_or_ge |v| (1 / 2) with hv | hv
      · have := abs_shoulder_lt hv; rw [← e1] at this; norm_num at this
      rcases le_abs'.1 hv with hv | hv
      · rw [shoulder_of_le hv] at e1; norm_num at e1
      · exact hR.injOn hu hv e2

lemma hasDerivAt_piece (k : ZMod 2) (u : ℝ) : HasDerivAt (halfOval Y k)
    ((![⟨deriv shoulder u, deriv Y u⟩, ⟨-deriv shoulder (-u), deriv Y (-u)⟩] :
      ZMod 2 → ℂ) k) u := by
  have hd : ∀ x, HasDerivAt (fun y => (⟨shoulder y, Y y⟩ : ℂ)) ⟨deriv shoulder x, deriv Y x⟩ x :=
    fun x => hasDerivAt_mk (contDiff_shoulder.differentiable (by simp) x).hasDerivAt
      (h.contDiff.differentiable (by simp) x).hasDerivAt
  fin_cases k
  · exact hd u
  · have h1 : HasDerivAt (fun y : ℝ => -y) (-1) u := (hasDerivAt_id u).neg
    have := hasDerivAt_mk
      ((contDiff_shoulder.differentiable (by simp) (-u)).hasDerivAt.comp u h1)
      ((h.contDiff.differentiable (by simp) (-u)).hasDerivAt.comp u h1).neg
    simp only [comp_def, mul_neg, mul_one, neg_neg] at this
    exact this

lemma contDiff_piece (k : ZMod 2) : ContDiff ℝ ∞ (halfOval Y k) := by
  fin_cases k
  · exact contDiff_mk contDiff_shoulder h.contDiff
  · exact contDiff_mk (contDiff_shoulder.comp contDiff_id.neg) (h.contDiff.comp contDiff_id.neg).neg

lemma piece_join (k : ZMod 2) (s : ℝ) (hs : |s| < 1) :
    halfOval Y k (4 + s) = halfOval Y (k + 1) (-4 + s) := by
  obtain ⟨s1, s2⟩ := abs_lt.1 hs
  have hp : |(4 : ℝ) + s| = 4 + s := abs_of_nonneg (by linarith)
  have hm : |(-4 : ℝ) + s| = 4 - s := by rw [abs_of_nonpos (by linarith)]; ring
  have e1 := h.far (4 + s) (by rw [hp]; linarith)
  have e2 := h.far (-4 + s) (by rw [hm]; linarith)
  have e3 := h.far (-(4 + s)) (by rw [abs_neg, hp]; linarith)
  have e4 := h.far (-(-4 + s)) (by rw [abs_neg, hm]; linarith)
  rw [hp] at e1
  rw [hm] at e2
  rw [abs_neg, hp] at e3
  rw [abs_neg, hm] at e4
  fin_cases k
  · show (⟨shoulder (4 + s), Y (4 + s)⟩ : ℂ) = ⟨shoulder (-(-4 + s)), -Y (-(-4 + s))⟩
    rw [e1, e4, shoulder_of_ge (by linarith), shoulder_of_ge (by linarith)]
    congr 1; ring
  · show (⟨shoulder (-(4 + s)), -Y (-(4 + s))⟩ : ℂ) = ⟨shoulder (-4 + s), Y (-4 + s)⟩
    rw [e2, e3, shoulder_of_le (by linarith), shoulder_of_le (by linarith)]
    congr 1; ring

lemma im_piece_zero {a : ℝ} (ha : a ∈ Ico (-4 : ℝ) 4) :
    (a ≠ -4 → 0 < (halfOval Y 0 a).im ∧ (halfOval Y 1 a).im < 0) ∧
      halfOval Y 0 (-4) = -(1 / 2) ∧ halfOval Y 1 (-4) = 1 / 2 := by
  refine ⟨fun hne => ?_, ?_, ?_⟩
  · have : |a| < 4 := abs_lt.2 ⟨lt_of_le_of_ne ha.1 hne.symm, ha.2⟩
    exact ⟨h.pos a this, neg_neg_iff_pos.2 (h.pos (-a) (by rwa [abs_neg]))⟩
  · apply Complex.ext
    · show shoulder (-4) = _
      rw [shoulder_of_le (by norm_num)]; simp
    · show Y (-4) = _
      rw [h.apply_four (by norm_num)]; simp
  · apply Complex.ext
    · show shoulder (- -4) = _
      rw [shoulder_of_ge (by norm_num)]; simp
    · show -Y (- -4) = _
      rw [h.apply_four (by norm_num)]; simp

/-- An oval closes up from its two halves. -/
theorem isChain : IsChain (halfOval Y) where
  contDiff := h.contDiff_piece
  join := h.piece_join
  deriv_ne k u _ := by
    rw [(h.hasDerivAt_piece k u).deriv]
    have key : ∀ x, (⟨deriv shoulder x, deriv Y x⟩ : ℂ) ≠ 0 := fun x hx => by
      obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hx
      rcases lt_or_ge |x| (1 / 2) with hb | hb
      · exact (deriv_shoulder_pos hb).ne' h1
      · rcases le_abs'.1 hb with hb | hb
        exacts [(h.rising x hb).ne' h2, (h.falling x hb).ne h2]
    fin_cases k
    · exact key u
    · intro hx
      obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hx
      exact key (-u) (Complex.ext (neg_eq_zero.1 h1) h2)
  inj k l a b ha hb e := by
    obtain ⟨ha', ha0, ha1⟩ := h.im_piece_zero ha
    obtain ⟨hb', hb0, hb1⟩ := h.im_piece_zero hb
    have hkey : k = l := by
      fin_cases k <;> fin_cases l <;> first | rfl | skip
      all_goals exfalso
      · change halfOval Y 0 a = halfOval Y 1 b at e
        rcases eq_or_ne a (-4) with rfl | ha4 <;> rcases eq_or_ne b (-4) with rfl | hb4
        · rw [ha0, hb1] at e; norm_num [Complex.ext_iff] at e
        · have := (hb' hb4).2; rw [← e, ha0] at this; norm_num at this
        · have := (ha' ha4).1; rw [e, hb1] at this; norm_num at this
        · linarith [(ha' ha4).1, (hb' hb4).2, congrArg Complex.im e]
      · change halfOval Y 1 a = halfOval Y 0 b at e
        rcases eq_or_ne a (-4) with rfl | ha4 <;> rcases eq_or_ne b (-4) with rfl | hb4
        · rw [ha1, hb0] at e; norm_num [Complex.ext_iff] at e
        · have := (hb' hb4).1; rw [← e, ha1] at this; norm_num at this
        · have := (ha' ha4).2; rw [e, hb0] at this; norm_num at this
        · linarith [(ha' ha4).2, (hb' hb4).1, congrArg Complex.im e]
    subst hkey
    refine ⟨rfl, ?_⟩
    fin_cases k
    · exact h.injective_top e
    · have e' := congrArg conj e
      exact neg_injective (h.injective_top
        (show (⟨shoulder (-a), Y (-a)⟩ : ℂ) = ⟨shoulder (-b), Y (-b)⟩ from by
          simpa [halfOval, Complex.ext_iff] using e'))

lemma ne_zero (k : ZMod 2) {u : ℝ} (hu : |u| ≤ 4) : halfOval Y k u ≠ 0 := by
  intro e
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e
  have : ∀ x, |x| ≤ 4 → shoulder x = 0 → Y x ≠ 0 := fun x hx hs hy => by
    rcases hx.eq_or_lt with e | e
    · rcases le_abs'.1 (show (1 / 2 : ℝ) ≤ |x| by rw [e]; norm_num) with h' | h'
      · rw [shoulder_of_le h'] at hs; norm_num at hs
      · rw [shoulder_of_ge h'] at hs; norm_num at hs
    · exact (h.pos x e).ne' hy
  fin_cases k
  · exact this u hu e1 e2
  · exact this (-u) (by rwa [abs_neg]) e1 (neg_eq_zero.1 e2)

lemma contDiff_loop : ContDiff ℝ ∞ (ovalLoop Y) :=
  (contDiff_chain h.isChain).comp (contDiff_const.mul contDiff_id)

lemma loop_ne_zero (t : ℝ) : ovalLoop Y t ≠ 0 := by
  obtain ⟨k, a, ha, e⟩ : ∃ k, ∃ a ∈ Ico (-4 : ℝ) 4, halfOval Y k a = ovalLoop Y t := by
    have : ovalLoop Y t ∈ range (chainLoop (halfOval Y)) := mem_range_self t
    rw [range_chainLoop] at this
    simpa using this
  exact e ▸ h.ne_zero k (abs_le.2 ⟨ha.1, ha.2.le⟩)

/-- An oval is a loop. -/
theorem isCurveSystem : IsCurveSystem (fun _ : Fin 1 => (1 : ℝ)) fun _ => ovalLoop Y :=
  IsChain.isCurveSystem (fun _ => h.isChain) fun i j _ _ _ _ _ _ _ => Subsingleton.elim i j

end IsOvalHeight

/-- The family of heights from the inner oval of the nested state to a star-shaped oval. -/
def innerHeight (s u : ℝ) : ℝ :=
  4 + 3 * plateau u - ((1 - s) * arch u + s * (2 * u * shoulder u))

lemma contDiff_innerHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => innerHeight p.1 p.2 :=
  (contDiff_const.add (contDiff_const.mul (contDiff_plateau.comp contDiff_snd))).sub
    (((contDiff_const.sub contDiff_fst).mul (contDiff_arch.comp contDiff_snd)).add
      (contDiff_fst.mul ((contDiff_const.mul contDiff_snd).mul
        (contDiff_shoulder.comp contDiff_snd))))

lemma two_mul_shoulder_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : 2 * u * shoulder u = |u| := by
  rcases le_abs'.1 h with h' | h'
  · rw [shoulder_of_le h', abs_of_nonpos (by linarith)]; ring
  · rw [shoulder_of_ge h', abs_of_nonneg (by linarith)]; ring

lemma mul_shoulder_nonneg (u : ℝ) : 0 ≤ u * shoulder u := by
  rcases le_or_gt (1 / 2) |u| with h | h
  · nlinarith [two_mul_shoulder_of_le h]
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h0 : shoulder 0 = 0 := by rw [shoulder, zero_add, smoothTransition_half, sub_self]
  rcases le_total 0 u with hu | hu
  · exact mul_nonneg hu (h0 ▸ strictMonoOn_shoulder.monotoneOn ⟨by norm_num, by norm_num⟩
      ⟨h1.le, h2.le⟩ hu)
  · exact mul_nonneg_of_nonpos_of_nonpos hu (h0 ▸ strictMonoOn_shoulder.monotoneOn
      ⟨h1.le, h2.le⟩ ⟨by norm_num, by norm_num⟩ hu)

lemma innerHeight_of_le (s : ℝ) {u : ℝ} (h : 1 / 2 ≤ |u|) :
    innerHeight s u = 4 + 3 * plateau u - |u| := by
  rw [innerHeight, arch_of_le h, two_mul_shoulder_of_le h]
  ring

lemma innerHeight_mem {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |u| < 1 / 2 → innerHeight s u ∈ Icc (6 : ℝ) 7 := fun hu => by
  have h1 := arch_pos u
  have h2 := arch_lt_one hu
  have h3 : 2 * u * shoulder u ≤ 1 := by
    have := abs_le.1 (abs_shoulder_le u)
    obtain ⟨u1, u2⟩ := abs_lt.1 hu
    nlinarith
  have h4 := mul_shoulder_nonneg u
  rw [innerHeight, plateau_of_le (by linarith)]
  constructor <;> nlinarith [hs.1, hs.2]

theorem isOvalHeight_innerHeight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsOvalHeight (innerHeight s) := by
  have hcd : ContDiff ℝ ∞ (innerHeight s) :=
    contDiff_innerHeight.comp (f := fun u : ℝ => (s, u)) (contDiff_const.prodMk contDiff_id)
  have hder : ∀ u, 1 / 2 ≤ |u| →
      deriv (innerHeight s) u = 3 * deriv plateau u - u / |u| := fun u hu => by
    have hs0 := deriv_shoulder_eq_zero hu
    have hsh := (contDiff_shoulder.differentiable (by simp) u).hasDerivAt
    rw [hs0] at hsh
    have ha := (contDiff_arch.differentiable (by simp) u).hasDerivAt
    rw [deriv_arch hu, arch_of_le hu] at ha
    have hP := (contDiff_plateau.differentiable (by simp) u).hasDerivAt
    have hd : HasDerivAt
        (fun x => 4 + 3 * plateau x - ((1 - s) * arch x + s * (2 * (x * shoulder x))))
        (3 * deriv plateau u - ((1 - s) * (u / |u|) + s * (2 * (1 * shoulder u + u * 0)))) u :=
      ((hP.const_mul 3).const_add 4).sub
        ((ha.const_mul (1 - s)).add ((((hasDerivAt_id' u).mul hsh).const_mul 2).const_mul s))
    have e : innerHeight s = fun x =>
        4 + 3 * plateau x - ((1 - s) * arch x + s * (2 * (x * shoulder x))) := funext fun x => by
      rw [innerHeight]; ring
    rw [e, hd.deriv]
    rcases le_abs'.1 hu with h' | h'
    · rw [shoulder_of_le h', abs_of_neg (by linarith), div_neg, div_self (by linarith)]; ring
    · rw [shoulder_of_ge h', abs_of_pos (by linarith), div_self (by linarith)]; ring
  have hσ : ∀ u, deriv plateau u = deriv Real.smoothTransition ((9 / 4 - u ^ 2) * (4 / 5)) *
      (-(2 * u) * (4 / 5)) := fun u => by
    have hin : HasDerivAt (fun x : ℝ => (9 / 4 - x ^ 2) * (4 / 5)) (-(2 * u) * (4 / 5)) u := by
      simpa using (((hasDerivAt_id u).pow 2).const_sub (9 / 4)).mul_const (4 / 5 : ℝ)
    exact ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
      hin |>.deriv
  have hd0 : ∀ x, 0 ≤ deriv Real.smoothTransition x :=
    fun _ => Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨hcd, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [innerHeight_of_le s (by linarith), plateau_of_ge (by linarith)]; ring
  · rcases lt_or_ge |u| (1 / 2) with h' | h'
    · linarith [(innerHeight_mem hs h').1]
    · rw [innerHeight_of_le s h']
      linarith [show 0 ≤ plateau u from Real.smoothTransition.nonneg _]
  · rw [hder u (hu.trans (le_abs_self u)), abs_of_pos (by linarith), div_self (by linarith), hσ]
    nlinarith [hd0 ((9 / 4 - u ^ 2) * (4 / 5))]
  · rw [hder u (le_abs.2 (.inr (by linarith))), abs_of_neg (by linarith), div_neg,
      div_self (by linarith), hσ]
    nlinarith [hd0 ((9 / 4 - u ^ 2) * (4 / 5))]

lemma ovalLoop_innerHeight_affine (s t : ℝ) : ovalLoop (innerHeight s) t =
    (1 - s) • ovalLoop (innerHeight 0) t + s • ovalLoop (innerHeight 1) t := by
  simp only [ovalLoop, chainLoop, chain]
  generalize ((⌊8 * ((2 : ℕ) : ℝ) * t / 8 + 1 / 2⌋ : ℤ) : ZMod 2) = k
  generalize 8 * ((2 : ℕ) : ℝ) * t - 8 * (⌊8 * ((2 : ℕ) : ℝ) * t / 8 + 1 / 2⌋ : ℝ) = a
  fin_cases k <;> apply Complex.ext <;> simp [halfOval, innerHeight] <;> ring

lemma contDiff_ovalLoop_innerHeight :
    ContDiff ℝ ∞ (uncurry fun s => ovalLoop (innerHeight s)) := by
  have h : (uncurry fun s => ovalLoop (innerHeight s)) = fun p : ℝ × ℝ =>
      (1 - p.1) • ovalLoop (innerHeight 0) p.2 + p.1 • ovalLoop (innerHeight 1) p.2 :=
    funext fun p => ovalLoop_innerHeight_affine p.1 p.2
  rw [h]
  exact ((contDiff_const.sub contDiff_fst).smul
      ((isOvalHeight_innerHeight ⟨le_rfl, zero_le_one⟩).contDiff_loop.comp contDiff_snd)).add
    (contDiff_fst.smul
      ((isOvalHeight_innerHeight ⟨zero_le_one, le_rfl⟩).contDiff_loop.comp contDiff_snd))

/-- The ovals of the family stay in a rectangle. -/
lemma ovalLoop_innerHeight_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |(ovalLoop (innerHeight s) t).re| ≤ 1 / 2 ∧ |(ovalLoop (innerHeight s) t).im| ≤ 7 := by
  have hY := isOvalHeight_innerHeight hs
  have hb : ∀ u, |u| ≤ 4 → innerHeight s u ∈ Icc (0 : ℝ) 7 := fun u hu => by
    refine ⟨hY.nonneg hu, ?_⟩
    rcases lt_or_ge |u| (1 / 2) with h' | h'
    · exact (innerHeight_mem hs h').2
    · rw [innerHeight_of_le s h']
      linarith [show plateau u ≤ 1 from Real.smoothTransition.le_one _]
  obtain ⟨k, a, ha, e⟩ : ∃ k, ∃ a ∈ Ico (-4 : ℝ) 4,
      halfOval (innerHeight s) k a = ovalLoop (innerHeight s) t := by
    have : ovalLoop (innerHeight s) t ∈ range (chainLoop (halfOval (innerHeight s))) :=
      mem_range_self t
    rw [range_chainLoop] at this
    simpa using this
  have ha' : |a| ≤ 4 := abs_le.2 ⟨ha.1, ha.2.le⟩
  rw [← e]
  fin_cases k
  · have := hb a ha'
    exact ⟨abs_shoulder_le a, abs_le.2 ⟨show -7 ≤ innerHeight s a by linarith [this.1], this.2⟩⟩
  · have := hb (-a) (by rwa [abs_neg])
    exact ⟨abs_shoulder_le (-a), abs_le.2
      ⟨show -7 ≤ -innerHeight s (-a) by linarith [this.2],
        show -innerHeight s (-a) ≤ 7 by linarith [this.1]⟩⟩

/-- The upper half of the last oval turns clockwise about the centre. -/
lemma area_top_neg (x : ℝ) :
    shoulder x * deriv (innerHeight 1) x - innerHeight 1 x * deriv shoulder x < 0 := by
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  rcases lt_or_ge |x| (1 / 2) with hb | hb
  · have hsh := (contDiff_shoulder.differentiable (by simp) x).hasDerivAt
    have hP : deriv plateau x = 0 := by
      refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
      rw [plateau_of_le (u := x) (by linarith)]
      exact Real.smoothTransition.le_one _
    have hPd := (contDiff_plateau.differentiable (by simp) x).hasDerivAt
    rw [hP] at hPd
    have hd : HasDerivAt (innerHeight 1) (-(2 * shoulder x + 2 * x * deriv shoulder x)) x := by
      have e : innerHeight 1 = fun y => 4 + 3 * plateau y - 2 * (y * shoulder y) :=
        funext fun y => by simp [innerHeight]; ring
      rw [e]
      exact (((hPd.const_mul 3).const_add 4).sub
        (((hasDerivAt_id' x).mul hsh).const_mul 2)).congr_deriv (by ring)
    rw [hd.deriv]
    have := (innerHeight_mem (s := 1) ⟨zero_le_one, le_rfl⟩ hb).1
    have h1 := mul_shoulder_nonneg x
    have h2 := deriv_shoulder_pos hb
    nlinarith [sq_nonneg (shoulder x), mul_nonneg h1 h2.le]
  · rw [deriv_shoulder_eq_zero hb, mul_zero, sub_zero]
    rcases le_abs'.1 hb with h' | h'
    · rw [shoulder_of_le h']; nlinarith [hY.rising x h']
    · rw [shoulder_of_ge h']; nlinarith [hY.falling x h']

/-- The last oval turns one way about the centre. -/
lemma area_halfOval_ne_zero (k : ZMod 2) {u : ℝ} (hu : |u| ≤ 4) :
    area (halfOval (innerHeight 1) k u) (deriv (halfOval (innerHeight 1) k) u) ≠ 0 := by
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  have key := fun x (_ : |x| ≤ 4) => area_top_neg x
  rw [(hY.hasDerivAt_piece k u).deriv]
  fin_cases k
  · exact (key u hu).ne
  · have := (key (-u) (by rwa [abs_neg])).ne
    show shoulder (-u) * deriv (innerHeight 1) (-u) -
      -innerHeight 1 (-u) * -deriv shoulder (-u) ≠ 0
    rwa [neg_mul_neg]

lemma area_ovalLoop_ne_zero (t : ℝ) :
    area (ovalLoop (innerHeight 1) t) (deriv (ovalLoop (innerHeight 1)) t) ≠ 0 := by
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  have h := local_param_mem (8 * ((2 : ℕ) : ℝ) * t)
  have he := chain_eventuallyEq hY.isChain (k := ⌊8 * ((2 : ℕ) : ℝ) * t / 8 + 1 / 2⌋)
    (t := 8 * ((2 : ℕ) : ℝ) * t) (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hd := (((contDiff_chain hY.isChain).differentiable (by simp)
    (8 * ((2 : ℕ) : ℝ) * t)).hasDerivAt.scomp t
      ((hasDerivAt_id t).const_mul (8 * ((2 : ℕ) : ℝ)))).deriv
  simp only [comp_def] at hd
  rw [show ovalLoop (innerHeight 1) =
      fun x => chain (halfOval (innerHeight 1)) (8 * ((2 : ℕ) : ℝ) * x) from rfl]
  rw [hd, area_smul_right, he.deriv_eq, deriv_comp_sub_const]
  refine mul_ne_zero (by norm_num) ?_
  exact area_halfOval_ne_zero _ (abs_le.2 ⟨h.1, h.2.le⟩)

/-- The unit vector along a vector of the picture. -/
def direction (w : ℂ) : ℂ := ‖w‖⁻¹ • w

lemma hasDerivAt_direction_comp {c : ℝ → ℂ} {v : ℂ} {t : ℝ} (hc : HasDerivAt c v t)
    (h : ContDiffAt ℝ ∞ (fun x => ‖c x‖⁻¹) t) :
    area (c t) (deriv (fun x => direction (c x)) t) = ‖c t‖⁻¹ * area (c t) v := by
  have hd : HasDerivAt (fun x => direction (c x)) _ t :=
    ((h.differentiableAt (by simp)).hasDerivAt).smul hc
  rw [hd.deriv, area_add_right, area_smul_right, area_smul_right, area_self, mul_zero, add_zero]

/-- The centre of the inner oval. -/
def ovalCentre : ℂ := 1 / 2

/-- The point of the round circle about the centre of the inner oval. -/
def roundPoint (t : ℝ) : ℂ := ⟨Closure.cn t, Closure.sn t⟩

lemma range_direction_ovalLoop :
    range (fun t => direction (ovalLoop (innerHeight 1) t)) = range roundPoint := by
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    set w := direction (ovalLoop (innerHeight 1) t)
    have hn : ‖w‖ = 1 := norm_smul_inv_norm (hY.loop_ne_zero t)
    have hsq : w.im ^ 2 + w.re ^ 2 = 1 := by
      rw [← one_pow 2, ← hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    obtain ⟨u, hu, hu'⟩ := Closure.exists_sn_cn hsq
    exact ⟨u, Complex.ext hu' hu⟩
  · rintro _ ⟨t, rfl⟩
    set C := Closure.cn t
    set S := Closure.sn t
    have hsq : S ^ 2 + C ^ 2 = 1 := Closure.sn_sq_add_cn_sq t
    -- a half of the oval meets the line
    obtain ⟨u, hu, hz⟩ : ∃ u ∈ Icc (-4 : ℝ) 4,
        shoulder u * |S| - innerHeight 1 u * C = 0 := by
      have hcont : ContinuousOn (fun u => shoulder u * |S| - innerHeight 1 u * C) (Icc (-4) 4) :=
        ((contDiff_shoulder.continuous.mul continuous_const).sub
          (hY.contDiff.continuous.mul continuous_const)).continuousOn
      obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by norm_num) hcont (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by rw [shoulder_of_le (by norm_num), hY.apply_four (by norm_num)]
            linarith [abs_nonneg S],
          by rw [shoulder_of_ge (by norm_num), hY.apply_four (by norm_num)]
             linarith [abs_nonneg S]⟩)
      exact ⟨u, hu, e⟩
    have hrange : range (ovalLoop (innerHeight 1)) =
        ⋃ k, halfOval (innerHeight 1) k '' Icc (-4) 4 :=
      range_chainLoop_closure hY.isChain
    -- a point of the oval that is a positive multiple of the given one
    suffices ∃ w ∈ range (ovalLoop (innerHeight 1)), ∃ r : ℝ, 0 < r ∧ w = r • roundPoint t by
      obtain ⟨_, ⟨x, rfl⟩, r, hr, e⟩ := this
      refine ⟨x, ?_⟩
      have hn : ‖roundPoint t‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one]
        simp [roundPoint, Complex.normSq_apply]
        linear_combination hsq
      simp only [direction, e, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rcases eq_or_ne S 0 with hS | hS
    · rw [hS] at hsq
      have hC : C = 1 ∨ C = -1 := sq_eq_one_iff.1 (by linarith)
      rcases hC with hC | hC
      · refine ⟨1 / 2, hrange ▸ mem_iUnion.2 ⟨1, -4, ⟨le_rfl, by norm_num⟩,
          (hY.im_piece_zero (a := -4) ⟨le_rfl, by norm_num⟩).2.2⟩, 1 / 2, by norm_num, ?_⟩
        apply Complex.ext <;> simp [roundPoint, C, S] at hC hS ⊢ <;> simp [hC, hS]
      · refine ⟨-(1 / 2), hrange ▸ mem_iUnion.2 ⟨0, -4, ⟨le_rfl, by norm_num⟩,
          (hY.im_piece_zero (a := -4) ⟨le_rfl, by norm_num⟩).2.1⟩, 1 / 2, by norm_num, ?_⟩
        apply Complex.ext <;> simp [roundPoint, C, S] at hC hS ⊢ <;> simp [hC, hS]
    have hz' := hz
    have hu4 : |u| < 4 := by
      refine lt_of_le_of_ne (abs_le.2 hu) fun h4 => ?_
      rw [hY.apply_four h4, zero_mul, sub_zero] at hz'
      rcases mul_eq_zero.1 hz' with h0 | h0
      · rcases le_abs'.1 (show (1 / 2 : ℝ) ≤ |u| by rw [h4]; norm_num) with h' | h'
        · rw [shoulder_of_le h'] at h0; norm_num at h0
        · rw [shoulder_of_ge h'] at h0; norm_num at h0
      · exact hS (abs_eq_zero.1 h0)
    have hS' : 0 < |S| := abs_pos.2 hS
    have hYu := hY.pos u hu4
    rcases lt_or_gt_of_ne hS with hneg | hpos
    · refine ⟨halfOval (innerHeight 1) 1 (-u), hrange ▸ mem_iUnion.2 ⟨1, -u,
        ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, innerHeight 1 u / |S|, by positivity, ?_⟩
      rw [abs_of_neg hneg] at hz' ⊢
      apply Complex.ext
      · show shoulder (- -u) = ((innerHeight 1 u / -S) • roundPoint t).re
        rw [neg_neg, Complex.smul_re, smul_eq_mul, show (roundPoint t).re = C from rfl]
        field_simp
        linear_combination -hz'
      · show -innerHeight 1 (- -u) = ((innerHeight 1 u / -S) • roundPoint t).im
        rw [neg_neg, Complex.smul_im, smul_eq_mul, show (roundPoint t).im = S from rfl]
        field_simp
    · refine ⟨halfOval (innerHeight 1) 0 u, hrange ▸ mem_iUnion.2 ⟨0, u, hu, rfl⟩,
        innerHeight 1 u / |S|, by positivity, ?_⟩
      rw [abs_of_pos hpos] at hz' ⊢
      apply Complex.ext
      · show shoulder u = ((innerHeight 1 u / S) • roundPoint t).re
        rw [Complex.smul_re, smul_eq_mul, show (roundPoint t).re = C from rfl]
        field_simp
        linear_combination hz'
      · show innerHeight 1 u = ((innerHeight 1 u / S) • roundPoint t).im
        rw [Complex.smul_im, smul_eq_mul, show (roundPoint t).im = S from rfl]
        field_simp

lemma contDiff_direction_comp {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hne : ∀ t, c t ≠ 0) :
    ContDiff ℝ ∞ (fun t => ‖c t‖⁻¹) ∧ ContDiff ℝ ∞ fun t => direction (c t) :=
  ⟨(hc.norm ℝ hne).inv fun t => norm_ne_zero_iff.2 (hne t),
    ((hc.norm ℝ hne).inv fun t => norm_ne_zero_iff.2 (hne t)).smul hc⟩

/-- The oval meets every ray from its centre once. -/
lemma direction_ovalLoop_eq {s t : ℝ}
    (e : direction (ovalLoop (innerHeight 1) s) = direction (ovalLoop (innerHeight 1) t)) :
    ∃ k : ℤ, t = s + k := by
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  set p := halfOval (innerHeight 1)
  have hne : ∀ k u, p k u ≠ 0 := fun k u => by
    rcases le_or_gt |u| 4 with hu | hu
    · exact hY.ne_zero k hu
    · intro h0
      have hu' : 1 / 2 ≤ |u| := by linarith
      have h1 := congrArg Complex.re h0
      fin_cases k
      · replace h1 : shoulder u = 0 := h1
        rcases le_abs'.1 hu' with h | h
        · rw [shoulder_of_le h] at h1; norm_num at h1
        · rw [shoulder_of_ge h] at h1; norm_num at h1
      · replace h1 : shoulder (-u) = 0 := h1
        rcases le_abs'.1 hu' with h | h
        · rw [shoulder_of_ge (by linarith)] at h1; norm_num at h1
        · rw [shoulder_of_le (by linarith)] at h1; norm_num at h1
  have hq : IsChain fun k u => direction (p k u) := by
    refine ⟨fun k => (contDiff_direction_comp (hY.contDiff_piece k) (hne k)).2,
      fun k x hx => congrArg direction (hY.piece_join k x hx), fun k l a b ha hb h => ?_,
      fun k u hu h => ?_⟩
    · -- equal directions give a positive ratio
      obtain ⟨r, hr, hab⟩ : ∃ r : ℝ, 0 < r ∧ p k a = r • p l b := by
        refine ⟨‖p k a‖ * ‖p l b‖⁻¹,
          mul_pos (norm_pos_iff.2 (hne k a)) (inv_pos.2 (norm_pos_iff.2 (hne l b))), ?_⟩
        have := congrArg (‖p k a‖ • ·) h
        simp only [direction, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne k a)), one_smul] at this
        exact this
      have hi := congrArg Complex.im hab
      rw [Complex.smul_im, smul_eq_mul] at hi
      have hre := congrArg Complex.re hab
      rw [Complex.smul_re, smul_eq_mul] at hre
      obtain ⟨ha', ha0, ha1⟩ := hY.im_piece_zero ha
      obtain ⟨hb', hb0, hb1⟩ := hY.im_piece_zero hb
      change p 0 (-4) = -(1 / 2) at ha0
      change p 1 (-4) = 1 / 2 at ha1
      have him : ∀ {j : ZMod 2} {x : ℝ}, x ∈ Ico (-4 : ℝ) 4 → x ≠ -4 → (p j x).im ≠ 0 := by
        intro j x hx hx4
        obtain ⟨h1, -⟩ := hY.im_piece_zero hx
        fin_cases j
        exacts [(h1 hx4).1.ne', (h1 hx4).2.ne]
      have him0 : ∀ j : ZMod 2, (p j (-4)).im = 0 := fun j => by
        fin_cases j
        · show (p 0 (-4)).im = 0
          rw [ha0]; simp
        · show (p 1 (-4)).im = 0
          rw [ha1]; simp
      by_cases ha4 : a = -4
      · subst ha4
        obtain rfl : b = -4 := by
          by_contra hb4
          rw [him0 k] at hi
          exact him hb hb4 ((mul_eq_zero.1 hi.symm).resolve_left hr.ne')
        refine ⟨?_, rfl⟩
        fin_cases k <;> fin_cases l <;> first | rfl | skip
        · change (p 0 (-4)).re = r * (p 1 (-4)).re at hre
          rw [ha0, ha1] at hre; norm_num at hre; linarith
        · change (p 1 (-4)).re = r * (p 0 (-4)).re at hre
          rw [ha0, ha1] at hre; norm_num at hre; linarith
      have hb4 : b ≠ -4 := fun hb4 => by
        rw [hb4, him0 l, mul_zero] at hi
        exact him ha ha4 hi
      have hquot : ∀ x y : ℝ, |x| < 4 → |y| < 4 →
          shoulder x * innerHeight 1 y = shoulder y * innerHeight 1 x → x = y := by
        intro x y hx hy hxy
        have hpos : ∀ z ∈ Ioo (-4 : ℝ) 4, 0 < innerHeight 1 z := fun z hz => hY.pos z (abs_lt.2 hz)
        have hmono : StrictMonoOn (fun z => shoulder z / innerHeight 1 z) (Ioo (-4) 4) := by
          refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz =>
            ((contDiff_shoulder.continuous.continuousAt).div hY.contDiff.continuous.continuousAt
              (hpos z hz).ne').continuousWithinAt) fun z hz => ?_
          rw [interior_Ioo] at hz
          have hd := ((contDiff_shoulder.differentiable (by simp) z).hasDerivAt).div
            ((hY.contDiff.differentiable (by simp) z).hasDerivAt) (hpos z hz).ne'
          rw [show deriv (fun z => shoulder z / innerHeight 1 z) z = _ from hd.deriv]
          refine div_pos ?_ (pow_pos (hpos z hz) 2)
          have hneg := area_top_neg z
          linarith
        exact hmono.injOn (abs_lt.1 hx) (abs_lt.1 hy) (by
          show shoulder x / innerHeight 1 x = shoulder y / innerHeight 1 y
          rw [div_eq_div_iff (hY.pos x hx).ne' (hY.pos y hy).ne', hxy])
      have hla : |a| < 4 := abs_lt.2 ⟨lt_of_le_of_ne ha.1 (Ne.symm ha4), ha.2⟩
      have hlb : |b| < 4 := abs_lt.2 ⟨lt_of_le_of_ne hb.1 (Ne.symm hb4), hb.2⟩
      fin_cases k <;> fin_cases l
      · change shoulder a = r * shoulder b at hre
        change innerHeight 1 a = r * innerHeight 1 b at hi
        exact ⟨rfl, hquot a b hla hlb (by rw [hre, hi]; ring)⟩
      · change (p 0 a).im = r * (p 1 b).im at hi
        linarith [(ha' ha4).1, mul_neg_of_pos_of_neg hr (hb' hb4).2]
      · change (p 1 a).im = r * (p 0 b).im at hi
        linarith [(ha' ha4).2, mul_pos hr (hb' hb4).1]
      · change shoulder (-a) = r * shoulder (-b) at hre
        change -innerHeight 1 (-a) = r * -innerHeight 1 (-b) at hi
        refine ⟨rfl, neg_injective (hquot (-a) (-b) (by rwa [abs_neg]) (by rwa [abs_neg]) ?_)⟩
        linear_combination innerHeight 1 (-b) * hre + shoulder (-b) * hi
    · have hd := (hY.hasDerivAt_piece k u)
      have hA := area_halfOval_ne_zero k (abs_le.2 ⟨hu.1, hu.2.le⟩)
      rw [hd.deriv] at hA
      have := hasDerivAt_direction_comp hd
        (contDiff_direction_comp (hY.contDiff_piece k) (hne k)).1.contDiffAt
      rw [h, area, Complex.zero_re, Complex.zero_im, mul_zero, mul_zero, sub_zero] at this
      exact hA ((mul_eq_zero.1 this.symm).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hne k u))))
  have := (IsChain.isCurveSystem (ι := Fin 1) (p := fun _ => fun k u => direction (p k u))
    (fun _ => hq) fun i j _ _ _ _ _ _ _ => Subsingleton.elim i j).inj 0 0 s t e
  simpa using this.2

/-- The points of the inner oval of the nested state. -/
def innerOval : Set ℂ :=
  range fun t => ovalCentre + ovalLoop (innerHeight 0) t

/-- The round circle about the centre of the inner oval, framed by its radius. -/
def roundPoints : Set (TangentBundle (𝓡 3) E3) :=
  loopPoints (fun t => spacePoint (ovalCentre + (3 / 4 : ℝ) • roundPoint t))
    fun t => spacePoint (roundPoint t)

/-- **The inner oval made round**, beside a link that misses the oval's rectangle apart from its
centre. -/
theorem exists_mk_eq_inner_oval_round {R : Type*} [CommRing R] (A : Rˣ)
    {L₀ L : FramedLink (𝓡 3) E3}
    (hd : ∀ w, |(w - ovalCentre).re| ≤ 3 / 4 → |(w - ovalCentre).im| ≤ 7 → w ≠ ovalCentre →
      spacePoint w ∉ L₀.image)
    (hL : L.support = L₀.support ∪ framedPoint '' innerOval) :
    ∃ L' : FramedLink (𝓡 3) E3, L'.support = L₀.support ∪ roundPoints ∧
      SkeinModule.mk (standardOrientation 3) R A L =
        SkeinModule.mk (standardOrientation 3) R A L' := by
  have hzero : ∀ {v : ℂ}, |v.re| ≤ 3 / 4 → |v.im| ≤ 7 → v ≠ 0 →
      spacePoint (ovalCentre + v) ∉ L₀.image := fun {v} h1 h2 h3 =>
    hd _ (by simpa using h1) (by simpa using h2) (by simpa using h3)
  -- the top and the bottom
  obtain ⟨L₁, hL₁, h₁⟩ := exists_mk_eq_moving_loop
    (x := fun s t => spacePoint (ovalCentre + ovalLoop (innerHeight s) t))
    (v := fun _ _ => normal)
    (contDiff_spacePoint.comp (contDiff_const.add contDiff_ovalLoop_innerHeight)) contDiff_const
    (fun s hs => by
      have hY := isOvalHeight_innerHeight hs
      have hs' := hY.isCurveSystem
      have := isFramedLoop_picture (c := fun t => ovalCentre + ovalLoop (innerHeight s) t)
        (d := fun _ => 0) (a := 1) (b := 0) (contDiff_const.add hY.contDiff_loop) contDiff_const
        (fun t => congrArg (ovalCentre + ·) (hs'.periodic 0 t)) (fun _ => rfl)
        (fun a b e => by simpa using (hs'.inj 0 0 a b (add_left_cancel e)).2)
        (fun t => by rw [deriv_const_add]; exact hs'.deriv_ne 0 t) fun _ => .inl one_ne_zero
      simpa using this)
    (L₀ := L₀) (fun s hs t => by
      obtain ⟨h1, h2⟩ := ovalLoop_innerHeight_bounds hs t
      exact hzero (h1.trans (by norm_num)) h2 ((isOvalHeight_innerHeight hs).loop_ne_zero t))
    (L := L) (by
      rw [hL, innerOval, ← range_comp]
      rfl) A
  -- along the rays
  have hY := isOvalHeight_innerHeight (s := 1) ⟨zero_le_one, le_rfl⟩
  set γ := ovalLoop (innerHeight 1) with hγ
  have hγne := hY.loop_ne_zero
  obtain ⟨hni, hdir⟩ := contDiff_direction_comp hY.contDiff_loop hγne
  let f : ℝ → ℝ → ℝ := fun s t => (1 - s) + s * (3 / 4) * ‖γ t‖⁻¹
  have hfs : ContDiff ℝ ∞ (uncurry f) :=
    (contDiff_const.sub contDiff_fst).add
      ((contDiff_fst.mul contDiff_const).mul (hni.comp contDiff_snd))
  have hfpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < f s t := fun s hs t => by
    have h0 : 0 < ‖γ t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hγne t))
    rcases hs.1.eq_or_lt with rfl | hs'
    · simp [f]
    · have := mul_pos (mul_pos hs' (by norm_num : (0 : ℝ) < 3 / 4)) h0
      show 0 < (1 - s) + s * (3 / 4) * ‖γ t‖⁻¹
      linarith [hs.2]
  obtain ⟨L₂, hL₂, h₂⟩ := exists_mk_eq_moving_loop
    (x := fun s t => spacePoint (ovalCentre + f s t • γ t))
    (v := fun s t => (1 - s) • normal + s • spacePoint (direction (γ t)))
    (contDiff_spacePoint.comp (contDiff_const.add (hfs.smul (hY.contDiff_loop.comp contDiff_snd))))
    (((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul (contDiff_spacePoint.comp (hdir.comp contDiff_snd))))
    (fun s hs => by
      have hper : Periodic γ 1 := hY.isCurveSystem.periodic 0
      have hf : ContDiff ℝ ∞ (f s) := hfs.comp (f := fun t : ℝ => (s, t))
        (contDiff_const.prodMk contDiff_id)
      have hA : ∀ t, area (direction (γ t)) (deriv (fun t => ovalCentre + f s t • γ t) t) =
          ‖γ t‖⁻¹ * (f s t * area (γ t) (deriv γ t)) := fun t => by
        rw [deriv_const_add, (show HasDerivAt (fun t => f s t • γ t) _ t from
          (hf.differentiable (by simp) t).hasDerivAt.smul
            (hY.contDiff_loop.differentiable (by simp) t).hasDerivAt).deriv]
        simp [direction, area]
        ring
      have hA0 : ∀ t, area (direction (γ t)) (deriv (fun t => ovalCentre + f s t • γ t) t) ≠ 0 :=
        fun t => by
          rw [hA]
          exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hγne t)))
            (mul_ne_zero (hfpos s hs t).ne' (area_ovalLoop_ne_zero t))
      refine isFramedLoop_picture (contDiff_const.add (hf.smul hY.contDiff_loop)) hdir
        (fun t => by simp only [f, hper t]) (fun t => congrArg direction (hper t))
        (fun a b e => direction_ovalLoop_eq ?_)
        (fun t h0 => hA0 t (by rw [h0]; simp [area])) fun t => ?_
      · have e' : f s a • γ a = f s b • γ b := add_left_cancel e
        have key : ∀ x, direction (f s x • γ x) = direction (γ x) := fun x => by
          simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (hfpos s hs x), smul_smul]
          congr 1
          have := (hfpos s hs x).ne'
          field_simp
        rw [← key a, ← key b, e']
      · rcases eq_or_ne s 1 with rfl | hs1
        · exact .inr ⟨one_ne_zero, hA0 t⟩
        · exact .inl (sub_ne_zero.2 (Ne.symm hs1)))
    (L₀ := L₀) (fun s hs t => by
      have hf := hfpos s hs t
      obtain ⟨h1, h2⟩ := ovalLoop_innerHeight_bounds (s := 1) ⟨zero_le_one, le_rfl⟩ t
      have hn : 0 < ‖γ t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hγne t))
      have hu : |(γ t).re| * ‖γ t‖⁻¹ ≤ 1 ∧ |(γ t).im| * ‖γ t‖⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv]
        exact ⟨div_le_one_of_le₀ (Complex.abs_re_le_norm _) (norm_nonneg _),
          div_le_one_of_le₀ (Complex.abs_im_le_norm _) (norm_nonneg _)⟩
      refine hzero ?_ ?_ (smul_ne_zero hf.ne' (hγne t))
      · rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_pos hf]
        show ((1 - s) + s * (3 / 4) * ‖γ t‖⁻¹) * |(γ t).re| ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hu.1 hs.1,
          mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.2), hs.1, hs.2]
      · rw [Complex.smul_im, smul_eq_mul, abs_mul, abs_of_pos hf]
        show ((1 - s) + s * (3 / 4) * ‖γ t‖⁻¹) * |(γ t).im| ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hu.2 hs.1,
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hs.2), hs.1, hs.2])
    (L := L₁) (by
      rw [hL₁]
      simp [f, γ]) A
  refine ⟨L₂, ?_, h₁.trans h₂⟩
  rw [hL₂]
  congr 1
  have key : ∀ t, f 1 t • γ t = (3 / 4 : ℝ) • direction (γ t) := fun t => by
    rw [show f 1 t = 3 / 4 * ‖γ t‖⁻¹ by simp [f], direction, smul_smul]
  calc loopPoints _ _ = (fun e => (⟨spacePoint (ovalCentre + (3 / 4 : ℝ) • e), spacePoint e⟩ :
        TangentBundle (𝓡 3) E3)) '' range (fun t => direction (γ t)) := by
        rw [loopPoints, ← range_comp]
        refine congrArg range (funext fun t => ?_)
        simp only [comp_def, sub_self, zero_smul, one_smul, zero_add]
        exact congrArg (fun w => (⟨spacePoint (ovalCentre + w), spacePoint (direction (γ t))⟩ :
          TangentBundle (𝓡 3) E3)) (key t)
    _ = roundPoints := by
        rw [range_direction_ovalLoop, roundPoints, loopPoints, ← range_comp]
        rfl

end Canon.Skein.PlanePicture

end
