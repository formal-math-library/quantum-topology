import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Blend
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Snakes

/-!
# The zigzags are isotopic to caps

The zigzag in the middle never turns back, so a straight family carries it to a cap. The nested
zigzag turns back once; straight families first make it rise up to one highest point, then let
its abscissa increase, then carry it to a cap.

## Main results

* `Canon.Skein.PlanePicture.exists_isIsotopic_pairsPath`;
* `Canon.Skein.PlanePicture.exists_isIsotopic_nestedPath`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.PlanePicture

open FrameParity

/-- The time of the middle zigzag on the middle interval. -/
lemma pairsTime_mem {u : ℝ} (h : |u| < 1 / 2) : 3 / 2 < pairsTime u ∧ pairsTime u < 21 / 2 := by
  obtain ⟨h1, h2⟩ := step_mem h
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  simp only [pairsTime]
  constructor <;> linarith

lemma pairsPath_core {u : ℝ} (h : |u| < 1 / 2) :
    pairsPath u ∈ box (-1) 2 (1 / 4) 3 ∧
      ((pairsPath u).re = 2 ∨ (pairsPath u).re = -1 → 3 / 2 < (pairsPath u).im) := by
  obtain ⟨h1, h2⟩ := pairsTime_mem h
  rw [pairsPath, retimed_of_le (h.le.trans (by norm_num))]
  set w := pairsTime u
  rw [box, Complex.mem_reProdIm, pairsSnake_re, pairsSnake_im]
  have := arch_pos (w - 3)
  have := arch_pos (w - 9)
  have := one_quarter_le_arch (w - 6)
  rcases snake_cases (a := 9) (by norm_num) w with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
  all_goals (try have i1 := step_mem a1)
  all_goals (try have k1 := arch_lt_one a1)
  all_goals simp only [*, Set.mem_Ioo, Set.mem_Icc] at *
  all_goals refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals first
    | trivial
    | linarith
    | exact fun _ => trivial
    | (rintro (e | e) <;> linarith)

/-- **The middle zigzag is isotopic to a wide cap.** -/
theorem exists_isIsotopic_pairsPath {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉ box (-(9 / 8)) (17 / 8) (3 / 16) (25 / 8))
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' (range pairsPath ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (range (cap (1 / 2) 3 2) ∩ upperRegion) ∧
        L.IsIsotopic L' := by
  have hsm : ContDiff ℝ ∞ pairsPath := contDiff_retimed contDiff_pairsSnake contDiff_pairsTime
  obtain ⟨hinj, hd⟩ := retimed_embedded (N := pairsSnake) (φ := pairsTime) (c := 1 / 2) (k := 3)
    (by norm_num) contDiff_pairsSnake contDiff_pairsTime injective_pairsSnake deriv_pairsSnake_ne
    strictMono_pairsTime one_le_deriv_pairsTime (fun u hu => pairsPath_of_le hu)
    (fun u hu => by norm_num; exact (pairsPath_core hu).2)
  have hre : Monotone fun u => (pairsPath u).re := fun a b hab => by
    have hm : ∀ c : ℝ, step (pairsTime a - c) ≤ step (pairsTime b - c) := fun c =>
      Real.smoothTransition.monotone (by linarith [strictMono_pairsTime.monotone hab])
    simp only [pairsPath, retimed, Complex.add_re, pairsSnake_re]
    simp
    linarith [hm 3, hm 6, hm 9]
  have hcap : Monotone fun u => (cap (1 / 2) 3 2 u).re := fun a b hab => by
    have := Real.smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
    simp [cap, shoulder]
    linarith
  refine exists_isIsotopic_monotone hsm (contDiff_cap _ _ _) (fun u hu => pairsPath_of_le hu)
    hinj hd (injective_cap (by norm_num) (by norm_num)) (deriv_cap_ne (by norm_num) (by norm_num))
    (fun u => deriv_re hsm u ▸ hre.deriv_nonneg)
    (fun u => deriv_re (contDiff_cap _ _ _) u ▸ hcap.deriv_nonneg) (fun u hu => ?_) (C := 2)
    (fun u hu => ?_) (ε := 1 / 8) (by norm_num) (a := 1 / 4) (b := 3) (by norm_num) (p := -1)
    (q := 2) (fun u hu => ⟨(pairsPath_core hu).1, ?_⟩)
    (by norm_num; exact fun x hx => by simpa using hR x hx) hL
  · rw [← deriv_re (contDiff_cap _ _ _) u]
    have h : HasDerivAt (fun x => (cap (1 / 2) 3 2 x).re) (3 * deriv shoulder u) u :=
      (((contDiff_shoulder.differentiable (by simp) u).hasDerivAt.const_mul 3).const_add (1 / 2))
    rw [h.deriv]
    linarith [deriv_shoulder_pos hu]
  · rw [(cap_side hu).2]
    linarith [show plateau u ≤ 1 from Real.smoothTransition.le_one _]
  · obtain ⟨h1, h2, h3⟩ := cap_core (c := 1 / 2) (h := 2) (k := 3) (by norm_num) hu
    obtain ⟨h4, h5⟩ := abs_lt.1 h1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A height that rises to a single top at `0` and falls like that of a cap of height two. -/
def hill (u : ℝ) : ℝ := 2 * plateau u - 2 * u * shoulder u

lemma contDiff_hill : ContDiff ℝ ∞ hill :=
  (contDiff_const.mul contDiff_plateau).sub ((contDiff_const.mul contDiff_id).mul contDiff_shoulder)

lemma hill_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : hill u = 2 * plateau u - |u| := by
  rcases le_abs'.1 h with h' | h'
  · rw [hill, shoulder_of_le h', abs_of_neg (by linarith)]; ring
  · rw [hill, shoulder_of_ge h', abs_of_pos (by linarith)]; ring

lemma shoulder_pos {u : ℝ} (h : 0 < u) : 0 < shoulder u := by
  have h0 : shoulder 0 = 0 := by rw [shoulder, zero_add, smoothTransition_half, sub_self]
  rcases le_or_gt (1 / 2) u with h' | h'
  · rw [shoulder_of_ge h']; norm_num
  · exact h0 ▸ strictMonoOn_shoulder ⟨by norm_num, by norm_num⟩ ⟨by linarith, h'.le⟩ h

lemma deriv_hill_neg {u : ℝ} (h : 0 < u) : deriv hill u < 0 := by
  have hP := (contDiff_plateau.differentiable (by simp) u).hasDerivAt
  have hS := (contDiff_shoulder.differentiable (by simp) u).hasDerivAt
  have hd : HasDerivAt hill (2 * deriv plateau u - (2 * 1 * shoulder u + 2 * u * deriv shoulder u))
      u := (hP.const_mul 2).sub (((hasDerivAt_id u).const_mul 2).mul hS)
  rw [hd.deriv]
  have h1 : deriv plateau u ≤ 0 := by
    have hanti : AntitoneOn plateau (Ici 0) := fun a ha b hb hab => plateau_le_plateau (by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact hab)
    have h' := hanti.derivWithin_nonpos (x := u)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds h)] at h'
  have h2 : 0 ≤ deriv shoulder u := by
    have hm : Monotone shoulder := fun a b hab =>
      sub_le_sub_right (Real.smoothTransition.monotone (by linarith)) _
    exact hm.deriv_nonneg
  nlinarith [shoulder_pos h]

lemma hill_neg (u : ℝ) : hill (-u) = hill u := by
  rw [hill, hill, plateau_neg, shoulder_neg]; ring

lemma deriv_hill_pos {u : ℝ} (h : u < 0) : 0 < deriv hill u := by
  have e : deriv hill u = -deriv hill (-u) := by
    conv_lhs => rw [← funext hill_neg]
    exact deriv_comp_neg ..
  rw [e]
  linarith [deriv_hill_neg (show 0 < -u by linarith)]

lemma strictAntiOn_hill : StrictAntiOn hill (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) contDiff_hill.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx; exact deriv_hill_neg hx

lemma strictMonoOn_hill : StrictMonoOn hill (Iic 0) := fun a ha b hb h => by
  have := strictAntiOn_hill (show (0 : ℝ) ≤ -b from neg_nonneg.2 hb)
    (show (0 : ℝ) ≤ -a from neg_nonneg.2 ha) (neg_lt_neg h)
  simpa [hill_neg] using this

/-- The switch of the abscissa above the turn. -/
def bridgeStep (u : ℝ) : ℝ := Real.smoothTransition (2 * u + 1 / 2)

/-- The nested zigzag made to rise to a single top. -/
def risenPath (u : ℝ) : ℂ :=
  ⟨1 - 2 * Real.smoothTransition (4 * u + 2) + 3 * (2 * bridgeStep u - bridgeStep u ^ 2), hill u⟩

/-- A hill with increasing abscissa over the abscissae `1` and `2`. -/
def slopedPath (u : ℝ) : ℂ := ⟨1 + bridgeStep u ^ 2, hill u⟩

lemma bridgeStep_of_le {u : ℝ} (h : u ≤ -(1 / 4)) : bridgeStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bridgeStep_of_ge {u : ℝ} (h : 1 / 4 ≤ u) : bridgeStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma bridgeStep_mem (u : ℝ) : bridgeStep u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma bridgeStep_lt_half {u : ℝ} (h : u < 0) : bridgeStep u < 1 / 2 := by
  rcases le_or_gt u (-(1 / 4)) with h' | h'
  · rw [bridgeStep_of_le h']; norm_num
  · exact smoothTransition_half ▸ smoothTransition_strictMonoOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)

lemma half_le_bridgeStep {u : ℝ} (h : 0 ≤ u) : 1 / 2 ≤ bridgeStep u :=
  smoothTransition_half ▸ Real.smoothTransition.monotone (by linarith)

lemma contDiff_bridgeStep : ContDiff ℝ ∞ bridgeStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

lemma contDiff_risenPath : ContDiff ℝ ∞ risenPath :=
  contDiff_mk ((contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)))).add (contDiff_const.mul
      ((contDiff_const.mul contDiff_bridgeStep).sub (contDiff_bridgeStep.pow 2)))) contDiff_hill

lemma contDiff_slopedPath : ContDiff ℝ ∞ slopedPath :=
  contDiff_mk (contDiff_const.add (contDiff_bridgeStep.pow 2)) contDiff_hill

lemma hasDerivAt_bridgeStep (u : ℝ) :
    HasDerivAt bridgeStep (deriv Real.smoothTransition (2 * u + 1 / 2) * 2) u := by
  have h := (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (2 * u + 1 / 2)).hasDerivAt).comp u (((hasDerivAt_id u).const_mul 2).add_const (1 / 2))
  simp only [mul_one] at h
  exact h

lemma deriv_risenPath (u : ℝ) : deriv risenPath u =
    ⟨-(8 * deriv Real.smoothTransition (4 * u + 2)) +
        12 * (1 - bridgeStep u) * deriv Real.smoothTransition (2 * u + 1 / 2),
      deriv hill u⟩ := by
  have h4 := (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    (4 * u + 2)).hasDerivAt).comp u (((hasDerivAt_id u).const_mul 4).add_const 2)
  have hb := hasDerivAt_bridgeStep u
  exact ((hasDerivAt_mk (((h4.const_mul 2).const_sub 1).add
    (((hb.const_mul 2).sub (hb.pow 2)).const_mul 3))
      (contDiff_hill.differentiable (by simp) u).hasDerivAt).congr_deriv (by
        apply Complex.ext <;> simp; ring)).deriv

lemma deriv_slopedPath (u : ℝ) : deriv slopedPath u =
    ⟨4 * bridgeStep u * deriv Real.smoothTransition (2 * u + 1 / 2), deriv hill u⟩ := by
  exact ((hasDerivAt_mk (((hasDerivAt_bridgeStep u).pow 2).const_add 1)
    (contDiff_hill.differentiable (by simp) u).hasDerivAt).congr_deriv (by
      apply Complex.ext <;> simp; ring)).deriv

lemma risenPath_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : risenPath u = cap (3 / 2) 1 2 u := by
  rcases le_abs'.1 h with h' | h'
  · apply Complex.ext <;> simp [risenPath, cap, hill_of_le h, arch_of_le h, shoulder_of_le h',
      bridgeStep_of_le (show u ≤ -(1 / 4) by linarith),
      Real.smoothTransition.zero_of_nonpos (show 4 * u + 2 ≤ 0 by linarith)]
    norm_num
  · apply Complex.ext <;> simp [risenPath, cap, hill_of_le h, arch_of_le h, shoulder_of_ge h',
      bridgeStep_of_ge (show 1 / 4 ≤ u by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u + 2 by linarith)]
    norm_num

lemma slopedPath_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : slopedPath u = cap (3 / 2) 1 2 u := by
  rcases le_abs'.1 h with h' | h'
  · apply Complex.ext <;> simp [slopedPath, cap, hill_of_le h, arch_of_le h, shoulder_of_le h',
      bridgeStep_of_le (show u ≤ -(1 / 4) by linarith)]
    norm_num
  · apply Complex.ext <;> simp [slopedPath, cap, hill_of_le h, arch_of_le h, shoulder_of_ge h',
      bridgeStep_of_ge (show 1 / 4 ≤ u by linarith)]
    norm_num

lemma nestedPath_re (u : ℝ) : (nestedPath u).re = (nestedSnake (nestedTime u)).re := by
  simp [nestedPath, retimed]

lemma nestedPath_im (u : ℝ) :
    (nestedPath u).im = (nestedSnake (nestedTime u)).im + (2 * plateau u - 2) := by
  simp [nestedPath, retimed]

lemma nestedPath_left {u : ℝ} (h : u < -(1 / 4)) :
    (nestedPath u).re ≤ 1 ∧ (nestedPath u).im < 7 / 2 := by
  have hw := strictMono_nestedTime h
  rw [nestedTime_values.1] at hw
  rw [nestedPath_re, nestedPath_im, nestedSnake_re, nestedSnake_im]
  set w := nestedTime u
  have := arch_pos (w - 3)
  have := show plateau u ≤ 1 from Real.smoothTransition.le_one _
  rcases snake_cases (a := 11) (by norm_num) w with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
  all_goals (try have i1 := step_mem a1)
  all_goals (try have k1 := arch_lt_one a1)
  all_goals simp only [*, Set.mem_Ioo, abs_lt] at *
  all_goals constructor <;> linarith

lemma nestedPath_top {u : ℝ} (h : -(1 / 4) < u) (h' : u ≤ 0) : 7 / 2 < (nestedPath u).im := by
  have hw := strictMono_nestedTime h
  have hw' := strictMono_nestedTime.monotone h'
  rw [nestedTime_values.1] at hw
  rw [nestedTime_values.2] at hw'
  rw [nestedPath_im, plateau_of_le (abs_le.2 ⟨by linarith, by linarith⟩), nestedSnake_im]
  set w := nestedTime u
  rcases snake_cases (a := 11) (by norm_num) w with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
  all_goals (try have k1 := arch_lt_one a1)
  all_goals simp only [*, abs_lt] at *
  all_goals linarith

lemma nestedPath_right {u : ℝ} (h : 0 ≤ u) :
    nestedPath u = ⟨2, 14 + 2 * plateau u - nestedTime u⟩ := by
  have hw := strictMono_nestedTime.monotone h
  rw [nestedTime_values.2] at hw
  apply Complex.ext
  · rw [nestedPath_re, nestedSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
      step_of_ge (by linarith)]
    norm_num
  · rw [nestedPath_im, nestedSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
      turn_of_ge (by linarith)]
    ring

lemma nestedPath_core {u : ℝ} (h : |u| < 1 / 2) :
    nestedPath u ∈ box (-1) 2 (1 / 4) 5 ∧
      ((nestedPath u).re = 2 ∨ (nestedPath u).re = 1 → 3 / 2 < (nestedPath u).im) := by
  have h1 := strictMono_nestedTime (abs_lt.1 h).1
  have h2 := strictMono_nestedTime (abs_lt.1 h).2
  rw [nestedTime_of_le le_rfl] at h1
  rw [nestedTime_of_ge le_rfl] at h2
  rw [nestedPath, retimed_of_le (h.le.trans (by norm_num))]
  set w := nestedTime u
  rw [box, Complex.mem_reProdIm, nestedSnake_re, nestedSnake_im]
  have := arch_pos (w - 3)
  have := arch_pos (w - 11)
  have := one_quarter_le_arch (w - 6)
  rcases snake_cases (a := 11) (by norm_num) w with
      ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ |
      ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩
  all_goals (try have i1 := step_mem a1)
  all_goals (try have k1 := arch_lt_one a1)
  all_goals simp only [*, Set.mem_Ioo, Set.mem_Icc] at *
  all_goals refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  all_goals first
    | trivial
    | linarith
    | exact fun _ => trivial
    | (rintro (e | e) <;> linarith)

lemma antitoneOn_nestedPath_re : AntitoneOn (fun u => (nestedPath u).re) (Iic (-(1 / 4))) :=
  fun a _ b hb hab => by
    have hw : nestedTime b ≤ 19 / 2 := nestedTime_values.1 ▸ strictMono_nestedTime.monotone hb
    have hm : ∀ c : ℝ, step (nestedTime a - c) ≤ step (nestedTime b - c) := fun c =>
      Real.smoothTransition.monotone (by linarith [strictMono_nestedTime.monotone hab])
    simp only [nestedPath_re, nestedSnake_re, step_of_le (show nestedTime b - 11 ≤ -(1 / 2) by
      linarith), step_of_le (show nestedTime a - 11 ≤ -(1 / 2) by
      linarith [strictMono_nestedTime.monotone hab])]
    linarith [hm 3, hm 6]

lemma monotoneOn_nestedPath_re : MonotoneOn (fun u => (nestedPath u).re) (Ici (-(1 / 4))) :=
  fun a ha b _ hab => by
    have hw : 19 / 2 ≤ nestedTime a := nestedTime_values.1 ▸ strictMono_nestedTime.monotone ha
    have hab' := strictMono_nestedTime.monotone hab
    have hm : step (nestedTime a - 11) ≤ step (nestedTime b - 11) :=
      Real.smoothTransition.monotone (by linarith)
    simp only [nestedPath_re, nestedSnake_re,
      step_of_ge (show 1 / 2 ≤ nestedTime a - 3 by linarith),
      step_of_ge (show 1 / 2 ≤ nestedTime a - 6 by linarith),
      step_of_ge (show 1 / 2 ≤ nestedTime b - 3 by linarith),
      step_of_ge (show 1 / 2 ≤ nestedTime b - 6 by linarith)]
    linarith

/-- The straight family from the nested zigzag to the risen one consists of embedded lines. -/
theorem blend_nestedPath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (blend nestedPath risenPath s) ∧
      ∀ u, deriv (blend nestedPath risenPath s) u ≠ 0 := by
  have hsm : ContDiff ℝ ∞ nestedPath := contDiff_retimed contDiff_nestedSnake contDiff_nestedTime
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [show blend nestedPath risenPath 0 = nestedPath from funext fun u => by simp [blend]]
    exact retimed_embedded (N := nestedSnake) (φ := nestedTime) (c := 3 / 2) (k := 1) one_pos
      contDiff_nestedSnake contDiff_nestedTime injective_nestedSnake deriv_nestedSnake_ne
      strictMono_nestedTime one_le_deriv_nestedTime (fun u hu => nestedPath_of_le hu)
      (fun u hu => by norm_num; exact (nestedPath_core hu).2)
  have heq : ∀ u, 1 / 2 ≤ |u| → nestedPath u = risenPath u := fun u hu =>
    (nestedPath_of_le hu).trans (risenPath_of_le hu).symm
  have hG := contDiff_risenPath
  set g := blend nestedPath risenPath s with hg
  have hgsm : ContDiff ℝ ∞ g := (hsm.const_smul (1 - s)).add (hG.const_smul s)
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have re1 : ∀ u, (risenPath u).re = 1 - 2 * Real.smoothTransition (4 * u + 2) +
      3 * (2 * bridgeStep u - bridgeStep u ^ 2) := fun u => rfl
  -- the abscissa
  have hlo : StrictAntiOn (fun u => (g u).re) (Icc (-(1 / 2)) (-(1 / 4))) := fun a ha b hb hab => by
    simp only [hg, blend_re, re1, bridgeStep_of_le ha.2, bridgeStep_of_le hb.2]
    have h1 := antitoneOn_nestedPath_re ha.2 hb.2 hab.le
    have h2 := smoothTransition_strictMonoOn (a := 4 * a + 2)
        ⟨by linarith [ha.1], by linarith [ha.2]⟩
      (b := 4 * b + 2) ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hs1, mul_lt_mul_of_pos_left h2 hs0]
  have hhi : StrictMonoOn (fun u => (g u).re) (Icc (-(1 / 4)) (1 / 4)) := fun a ha b hb hab => by
    simp only [hg, blend_re, re1,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * a + 2 by linarith [ha.1]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * b + 2 by linarith [hb.1])]
    have h1 := monotoneOn_nestedPath_re ha.1 hb.1 hab.le
    have h2 : bridgeStep a < bridgeStep b := smoothTransition_strictMonoOn
      ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩
      (by linarith)
    have h3 : 2 * bridgeStep a - bridgeStep a ^ 2 < 2 * bridgeStep b - bridgeStep b ^ 2 := by
      nlinarith [(bridgeStep_mem a).2, (bridgeStep_mem b).2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hs1, mul_lt_mul_of_pos_left h3 hs0]
  have hright : StrictAntiOn (fun u => (g u).im) (Ici (1 / 4)) := fun a ha b hb hab => by
    have ha' : (1 / 4 : ℝ) ≤ a := ha
    have hb' : (1 / 4 : ℝ) ≤ b := hb
    have h1 : (nestedPath b).im < (nestedPath a).im := by
      rw [nestedPath_right (by linarith), nestedPath_right (by linarith)]
      have := strictMono_nestedTime hab
      have := plateau_le_plateau (u := a) (v := b)
        (by rw [abs_of_pos, abs_of_pos] <;> linarith)
      simp only
      linarith
    have h2 : hill b < hill a := strictAntiOn_hill (show (0 : ℝ) ≤ a by linarith)
      (show (0 : ℝ) ≤ b by linarith) hab
    simp only [hg, blend_im, risenPath]
    nlinarith [mul_le_mul_of_nonneg_left h1.le hs1, mul_lt_mul_of_pos_left h2 hs0]
  -- comparing the two sides of the turn
  have hside : ∀ u v, u < -(1 / 4) → -(1 / 4) < v → g u ≠ g v := fun u v hu hv e => by
    rcases le_or_gt v 0 with h0 | h0
    · have h1 : (g u).im < (g v).im := by
        have a1 := (nestedPath_left hu).2
        have a2 := nestedPath_top hv h0
        have a3 : hill u < hill v := strictMonoOn_hill (show u ≤ 0 by linarith) h0 (by linarith)
        simp only [hg, blend_im, risenPath]
        nlinarith [mul_lt_mul_of_pos_left a3 hs0, mul_le_mul_of_nonneg_left (a1.le.trans a2.le) hs1]
      exact h1.ne (congrArg Complex.im e)
    · have h1 : (g u).re < (g v).re := by
        have a1 := (nestedPath_left hu).1
        have a2 : (nestedPath v).re = 2 := by rw [nestedPath_right h0.le]
        have a3 : (risenPath u).re ≤ 1 := by
          rw [re1, bridgeStep_of_le hu.le]
          linarith [Real.smoothTransition.nonneg (4 * u + 2)]
        have a4 : 5 / 4 ≤ (risenPath v).re := by
          rw [re1, Real.smoothTransition.one_of_one_le (by linarith)]
          nlinarith [half_le_bridgeStep h0.le, (bridgeStep_mem v).2]
        simp only [hg, blend_re, a2]
        nlinarith [mul_le_mul_of_nonneg_left a1 hs1, mul_le_mul_of_nonneg_left a3 hs0.le]
      exact h1.ne (congrArg Complex.re e)
  have hfar : ∀ u, 1 / 2 ≤ |u| → g u = cap (3 / 2) 1 2 u := fun u hu => by
    rw [hg, blend_of_eq (heq u hu), risenPath_of_le hu]
  have hleft_re : ∀ u ≤ -(1 / 2), (g u).re = (g (-(1 / 2))).re := fun u hu => by
    rw [hfar u (le_abs'.2 (.inl hu)), hfar _ (by norm_num), cap_re_of_le hu, cap_re_of_le le_rfl]
  have key : ∀ u v, u < v → g u = g v → 1 / 2 ≤ |u| ∧ 1 / 2 ≤ |v| := by
    intro u v huv e
    rcases lt_or_ge u (-(1 / 4)) with hu | hu
    · rcases lt_or_ge (-(1 / 4)) v with hv | hv
      · exact absurd e (hside u v hu hv)
      · rcases le_or_gt v (-(1 / 2)) with hv' | hv'
        · exact ⟨le_abs'.2 (.inl (by linarith)), le_abs'.2 (.inl hv')⟩
        · have h1 : (g v).re < (g u).re := by
            rcases le_or_gt u (-(1 / 2)) with hu' | hu'
            · rw [hleft_re u hu']
              exact hlo ⟨le_rfl, by norm_num⟩ ⟨hv'.le, hv⟩ hv'
            · exact hlo ⟨hu'.le, hu.le⟩ ⟨hv'.le, hv⟩ huv
          exact absurd (congrArg Complex.re e) h1.ne'
    · rcases lt_or_ge u (1 / 4) with hu' | hu'
      · have h1 : (g u).re < (g v).re := by
          have hm : (g (min v (1 / 4))).re ≤ (g v).re := by
            rcases le_or_gt v (1 / 4) with h | h
            · rw [min_eq_left h]
            · rw [min_eq_right h.le]
              simp only [hg, blend_re, re1]
              have a1 := monotoneOn_nestedPath_re (show -(1 / 4) ≤ (1 / 4 : ℝ) by norm_num)
                (show -(1 / 4) ≤ v by linarith) h.le
              rw [bridgeStep_of_ge le_rfl, bridgeStep_of_ge h.le,
                Real.smoothTransition.one_of_one_le (by norm_num),
                Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * v + 2 by linarith)]
              nlinarith [mul_le_mul_of_nonneg_left a1 hs1]
          exact lt_of_lt_of_le (hhi ⟨hu, hu'.le⟩
            ⟨le_trans hu (le_min huv.le hu'.le), min_le_right _ _⟩ (lt_min huv hu')) hm
        exact absurd (congrArg Complex.re e) h1.ne
      · exact absurd (congrArg Complex.im e) (hright hu' (le_trans hu' huv.le) huv).ne'
  refine ⟨fun u v e => ?_, fun u h => ?_⟩
  · rcases lt_trichotomy u v with h | h | h
    · obtain ⟨hu, hv⟩ := key u v h e
      rw [hfar u hu, hfar v hv] at e
      exact injective_cap one_pos (by norm_num) e
    · exact h
    · obtain ⟨hv, hu⟩ := key v u h e.symm
      rw [hfar u hu, hfar v hv] at e
      exact injective_cap one_pos (by norm_num) e
  · rw [hg, (hasDerivAt_blend hsm hG s u).deriv] at h
    rcases le_or_gt (1 / 2) |u| with hu | hu
    · rw [deriv_eq_of_eq hsm hG heq hu, ← add_smul, sub_add_cancel, one_smul] at h
      rw [deriv_eq_of_eq hG (contDiff_cap _ _ _) (fun x hx => risenPath_of_le hx) hu] at h
      exact deriv_cap_ne one_pos (by norm_num) u h
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    have hx := congrArg Complex.re h
    have hz := congrArg Complex.im h
    simp only [deriv_risenPath, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, Complex.zero_re, Complex.zero_im] at hx hz
    have hP : HasDerivAt (fun x => (nestedPath x).re) ((deriv nestedPath u).re) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hsm.differentiable (by simp) u).hasDerivAt
    rcases lt_trichotomy u (-(1 / 4)) with hq | hq | hq
    · have a1 : (deriv nestedPath u).re ≤ 0 := by
        have := antitoneOn_nestedPath_re.derivWithin_nonpos (x := u)
        rwa [derivWithin_of_mem_nhds (Iic_mem_nhds hq), hP.deriv] at this
      have a2 := deriv_smoothTransition_pos (x := 4 * u + 2) (by linarith) (by linarith)
      have a3 : deriv Real.smoothTransition (2 * u + 1 / 2) = 0 :=
        IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
          rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u + 1 / 2 ≤ 0)]
          exact Real.smoothTransition.nonneg x)
      rw [a3] at hx
      nlinarith [mul_le_mul_of_nonneg_left a1 hs1, mul_pos hs0 a2]
    · subst hq
      have a1 : 0 < deriv hill (-(1 / 4)) := deriv_hill_pos (by norm_num)
      have a2 : 0 ≤ (deriv nestedPath (-(1 / 4))).im := by
        have hev : nestedPath =ᶠ[𝓝 (-(1 / 4))] fun x => (⟨-1, nestedTime x - 6⟩ : ℂ) := by
          have hopen : IsOpen (nestedTime ⁻¹' Ioo (13 / 2) (21 / 2) ∩ Ioo (-1) 1) :=
            (isOpen_Ioo.preimage contDiff_nestedTime.continuous).inter isOpen_Ioo
          filter_upwards [hopen.mem_nhds ⟨by rw [mem_preimage, nestedTime_values.1]; norm_num,
            by norm_num⟩] with x hx
          obtain ⟨⟨hx1, hx2⟩, hx3⟩ := hx
          apply Complex.ext
          · rw [nestedPath_re, nestedSnake_re, step_of_ge (by linarith), step_of_ge (by linarith),
              step_of_le (by linarith)]
            norm_num
          · rw [nestedPath_im, nestedSnake_im, turn_of_ge (by linarith), turn_of_ge (by linarith),
              turn_of_le (by linarith), plateau_of_le (abs_le.2 ⟨hx3.1.le, hx3.2.le⟩)]
            ring
        rw [hev.deriv_eq, (hasDerivAt_mk (hasDerivAt_const _ (-1 : ℝ))
          ((contDiff_nestedTime.differentiable (by simp) _).hasDerivAt.sub_const 6)).deriv]
        exact zero_le_one.trans (one_le_deriv_nestedTime _)
      nlinarith [mul_pos hs0 a1, mul_nonneg hs1 a2]
    rcases lt_or_ge u (1 / 4) with hq' | hq'
    · have a1 : 0 ≤ (deriv nestedPath u).re := by
        have := monotoneOn_nestedPath_re.derivWithin_nonneg (x := u)
        rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hq), hP.deriv] at this
      have a2 := deriv_smoothTransition_pos (x := 2 * u + 1 / 2) (by linarith) (by linarith)
      have a3 : deriv Real.smoothTransition (4 * u + 2) = 0 :=
        IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
          rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * u + 2)]
          exact Real.smoothTransition.le_one x)
      have a4 : bridgeStep u < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith)
      rw [a3] at hx
      nlinarith [mul_nonneg hs1 a1, mul_pos hs0 (mul_pos (sub_pos.2 a4) a2)]
    · have a1 : (deriv nestedPath u).im ≤ 0 := by
        have hev : nestedPath =ᶠ[𝓝 u] fun x => (⟨2, 14 + 2 * plateau x - nestedTime x⟩ : ℂ) := by
          filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < u by linarith)] with x hx
          exact nestedPath_right (le_of_lt hx)
        have hp : deriv plateau u = 0 := by
          refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
          rw [plateau_of_le (show |u| ≤ 1 by linarith)]
          exact Real.smoothTransition.le_one _
        have hd : HasDerivAt (fun x => (⟨2, 14 + 2 * plateau x - nestedTime x⟩ : ℂ)) _ u :=
          hasDerivAt_mk (hasDerivAt_const _ (2 : ℝ))
            ((((contDiff_plateau.differentiable (by simp) u).hasDerivAt.const_mul 2).const_add
              (14 : ℝ)).sub (contDiff_nestedTime.differentiable (by simp) u).hasDerivAt)
        rw [hev.deriv_eq, hd.deriv]
        simp only [hp, mul_zero, zero_sub, neg_nonpos]
        exact zero_le_one.trans (one_le_deriv_nestedTime _)
      have a2 := deriv_hill_neg (show 0 < u by linarith)
      nlinarith [mul_le_mul_of_nonneg_left a1 hs1, mul_lt_mul_of_pos_left a2 hs0]

/-- The straight family from the risen zigzag to the sloped one consists of embedded lines. -/
theorem blend_risenPath {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (blend risenPath slopedPath s) ∧
      ∀ u, deriv (blend risenPath slopedPath s) u ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [show blend risenPath slopedPath 0 = risenPath from funext fun u => by simp [blend],
      ← show blend nestedPath risenPath 1 = risenPath from funext fun u => by simp [blend]]
    exact blend_nestedPath ⟨zero_le_one, le_rfl⟩
  have him : ∀ u, (blend risenPath slopedPath s u).im = hill u := fun u => by
    simp [blend, risenPath, slopedPath]; ring
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hre : ∀ u v, u < 0 → 0 ≤ v →
      (blend risenPath slopedPath s u).re < (blend risenPath slopedPath s v).re := by
    intro u v hu hv
    have a1 := bridgeStep_lt_half hu
    have a2 := half_le_bridgeStep hv
    have a3 := bridgeStep_mem u
    have a4 := bridgeStep_mem v
    have e1 : (risenPath u).re ≤ 5 / 4 := by
      rcases le_or_gt u (-(1 / 4)) with h | h
      · simp [risenPath, bridgeStep_of_le h]
        linarith [Real.smoothTransition.nonneg (4 * u + 2)]
      · simp [risenPath, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u + 2 by linarith)]
        nlinarith [a3.1]
    have e2 : 5 / 4 ≤ (risenPath v).re := by
      simp [risenPath, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * v + 2 by linarith)]
      nlinarith [a4.2]
    have e3 : (slopedPath u).re < (slopedPath v).re := by
      simp [slopedPath]
      nlinarith [a3.1]
    simp only [blend_re]
    nlinarith [mul_le_mul_of_nonneg_left (e1.trans e2) hs1, mul_lt_mul_of_pos_left e3 hs0]
  refine ⟨fun u v e => ?_, fun u h => ?_⟩
  · have ez : hill u = hill v := (him u).symm.trans ((congrArg Complex.im e).trans (him v))
    rcases lt_or_ge u 0 with hu | hu <;> rcases lt_or_ge v 0 with hv | hv
    · exact strictMonoOn_hill.injOn hu.le hv.le ez
    · exact absurd (congrArg Complex.re e) (hre u v hu hv).ne
    · exact absurd (congrArg Complex.re e) (hre v u hv hu).ne'
    · exact strictAntiOn_hill.injOn hu hv ez
  · rw [(hasDerivAt_blend contDiff_risenPath contDiff_slopedPath s u).deriv] at h
    have hx := congrArg Complex.re h
    have hz := congrArg Complex.im h
    simp [deriv_risenPath, deriv_slopedPath] at hx hz
    have hz' : deriv hill u = 0 := by linear_combination hz
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · exact (deriv_hill_pos hu).ne' hz'
    · have a1 : deriv Real.smoothTransition (4 * (0 : ℝ) + 2) = 0 :=
        IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun x => by
          rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 * 0 + 2)]
          exact Real.smoothTransition.le_one x)
      have a2 : bridgeStep 0 = 1 / 2 := by
        rw [bridgeStep, mul_zero, zero_add, smoothTransition_half]
      have a3 := smoothTransition_hasDerivAt_half.deriv
      norm_num at a1
      norm_num [a1, a2, a3] at hx
      nlinarith
    · exact (deriv_hill_neg hu).ne hz'

/-- **The nested zigzag is isotopic to a cap on the right.** -/
theorem exists_isIsotopic_nestedPath {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, shadow x.proj ∉ box (-(9 / 8)) (17 / 8) (3 / 16) (41 / 8))
    {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' (range nestedPath ∩ upperRegion)) :
    ∃ L' : FramedLink (𝓡 3) E3,
      L'.support = R ∪ framedPoint '' (range (cap (3 / 2) 1 2) ∩ upperRegion) ∧
        L.IsIsotopic L' := by
  have htail : ∀ {G : ℝ → ℂ}, (∀ u, 1 / 2 ≤ |u| → G u = cap (3 / 2) 1 2 u) →
      ∀ u, 1 / 2 ≤ |u| → (G u).im ≤ 2 - |u| := fun hG u hu => by
    rw [hG u hu, (cap_side hu).2]
    linarith [show plateau u ≤ 1 from Real.smoothTransition.le_one _]
  have hbox : ∀ u, |u| < 1 / 2 → hill u ∈ Icc (1 : ℝ) 2 ∧
      (risenPath u).re ∈ Icc (-1 : ℝ) 2 ∧ (slopedPath u).re ∈ Icc (1 : ℝ) 2 := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    have h3 : 0 ≤ u * shoulder u := by
      rcases lt_trichotomy u 0 with h | rfl | h
      · have := shoulder_pos (show 0 < -u by linarith)
        rw [shoulder_neg] at this
        nlinarith
      · simp
      · exact (mul_pos h (shoulder_pos h)).le
    have h4 := abs_le.1 (abs_shoulder_le u)
    obtain ⟨b1, b2⟩ := bridgeStep_mem u
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hill, plateau_of_le (by linarith)]; nlinarith
    · rw [hill, plateau_of_le (by linarith)]; linarith
    · simp [risenPath]
      nlinarith [Real.smoothTransition.le_one (4 * u + 2)]
    · simp [risenPath]
      rcases le_or_gt u (-(1 / 4)) with h | h
      · rw [bridgeStep_of_le h]; linarith [Real.smoothTransition.nonneg (4 * u + 2)]
      · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * u + 2 by linarith)]; nlinarith
    · simp [slopedPath]; positivity
    · simp [slopedPath]; nlinarith
  have hR' : ∀ x ∈ R, shadow x.proj ∉
      box (-1 - 1 / 8) (2 + 1 / 8) (1 / 4 - 1 / 8 / 2) (5 + 1 / 8) := by
    norm_num; exact fun x hx => by simpa using hR x hx
  obtain ⟨L₁, hL₁, hiso₁⟩ := exists_isIsotopic_blend (S := nestedPath) (G := risenPath)
    (contDiff_retimed contDiff_nestedSnake contDiff_nestedTime) contDiff_risenPath (r := 1 / 2)
    (fun u hu => (nestedPath_of_le hu).trans (risenPath_of_le hu).symm) (C := 2)
    (htail fun u hu => risenPath_of_le hu) (fun s hs => blend_nestedPath hs) (ε := 1 / 8)
    (by norm_num) (a := 1 / 4) (b := 5) (by norm_num) (p := -1) (q := 2)
    (fun u hu => ⟨(nestedPath_core hu).1, ⟨(hbox u hu).2.1,
      ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans (hbox u hu).1.1,
        (hbox u hu).1.2.trans (by norm_num)⟩⟩⟩) hR' hL
  obtain ⟨L₂, hL₂, hiso₂⟩ := exists_isIsotopic_blend (S := risenPath) (G := slopedPath)
    contDiff_risenPath contDiff_slopedPath (r := 1 / 2)
    (fun u hu => (risenPath_of_le hu).trans (slopedPath_of_le hu).symm) (C := 2)
    (htail fun u hu => slopedPath_of_le hu) (fun s hs => blend_risenPath hs) (ε := 1 / 8)
    (by norm_num) (a := 1 / 4) (b := 5) (by norm_num) (p := -1) (q := 2)
    (fun u hu => ⟨⟨(hbox u hu).2.1, ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans (hbox u hu).1.1,
        (hbox u hu).1.2.trans (by norm_num)⟩⟩,
      ⟨⟨(by norm_num : (-1 : ℝ) ≤ 1).trans (hbox u hu).2.2.1, (hbox u hu).2.2.2⟩,
        ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans (hbox u hu).1.1,
          (hbox u hu).1.2.trans (by norm_num)⟩⟩⟩) hR' hL₁
  have hinj : Injective slopedPath ∧ ∀ u, deriv slopedPath u ≠ 0 := by
    have := blend_risenPath (s := 1) ⟨zero_le_one, le_rfl⟩
    rwa [show blend risenPath slopedPath 1 = slopedPath from funext fun u => by simp [blend]]
      at this
  have hmono : Monotone fun u => (slopedPath u).re := fun a b hab => by
    have := Real.smoothTransition.monotone (show 2 * a + 1 / 2 ≤ 2 * b + 1 / 2 by linarith)
    simp only [slopedPath, bridgeStep]
    nlinarith [Real.smoothTransition.nonneg (2 * a + 1 / 2)]
  have hcap : Monotone fun u => (cap (3 / 2) 1 2 u).re := fun a b hab => by
    have := Real.smoothTransition.monotone (show a + 1 / 2 ≤ b + 1 / 2 by linarith)
    simp [cap, shoulder]
    linarith
  obtain ⟨L₃, hL₃, hiso₃⟩ := exists_isIsotopic_monotone contDiff_slopedPath (contDiff_cap _ _ _)
    (fun u hu => slopedPath_of_le hu) hinj.1 hinj.2 (injective_cap one_pos (by norm_num))
    (deriv_cap_ne one_pos (by norm_num))
    (fun u => deriv_re contDiff_slopedPath u ▸ hmono.deriv_nonneg)
    (fun u => deriv_re (contDiff_cap _ _ _) u ▸ hcap.deriv_nonneg) (fun u hu => by
      rw [← deriv_re (contDiff_cap _ _ _) u]
      have h : HasDerivAt (fun x => (cap (3 / 2) 1 2 x).re) (1 * deriv shoulder u) u :=
        (((contDiff_shoulder.differentiable (by simp) u).hasDerivAt.const_mul 1).const_add (3 / 2))
      rw [h.deriv]
      linarith [deriv_shoulder_pos hu])
    (C := 2) (htail fun u _ => rfl) (ε := 1 / 8) (by norm_num) (a := 1 / 4) (b := 5)
    (by norm_num) (p := -1) (q := 2) (fun u hu => ⟨⟨⟨(by norm_num : (-1 : ℝ) ≤ 1).trans
      (hbox u hu).2.2.1, (hbox u hu).2.2.2⟩,
        ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans (hbox u hu).1.1,
          (hbox u hu).1.2.trans (by norm_num)⟩⟩, by
      obtain ⟨h1, h2, h3⟩ := cap_core (c := 3 / 2) (h := 2) (k := 1) one_pos hu
      obtain ⟨h4, h5⟩ := abs_lt.1 h1
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩) hR' hL₂
  exact ⟨L₃, hL₃, (hiso₁.trans _ _ _ hiso₂).trans _ _ _ hiso₃⟩

end Canon.Skein.PlanePicture

end
