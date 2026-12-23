import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AmbientExtension
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.CrossingChart
import Mathlib.Analysis.Complex.Basic

/-!
# The smoothings of a crossing as curves of the picture

In the chart of a crossing the two smoothings are a pair of arches, above and below the centre,
and a pair of nearly vertical strands. Straight families carry the arches to a standard shape and
the strands to vertical lines, moving nothing away from the centre.

## Main results

* `Canon.Skein.PlanePicture.isCurveSystem_arches`: the family of pairs of arches;
* `Canon.Skein.PlanePicture.isCurveSystem_sides`: the family of pairs of strands.
-/

noncomputable section

open Set Function Bool
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

/-- The height of an arch over the abscissa parameter `u`. -/
def arch (u : ℝ) : ℝ := √(u ^ 2 + 4 * bend (u ^ 2))

lemma arch_radicand_pos (u : ℝ) : 0 < u ^ 2 + 4 * bend (u ^ 2) := by
  have h0 := bend_nonneg (u ^ 2)
  rcases lt_or_ge (u ^ 2) (1 / 4) with h | h
  · have := bend_pos h; nlinarith
  · linarith

lemma contDiff_arch : ContDiff ℝ ∞ arch :=
  ((contDiff_id.pow 2).add (contDiff_const.mul (contDiff_bend.comp (contDiff_id.pow 2)))).sqrt
    fun u => (arch_radicand_pos u).ne'

lemma arch_pos (u : ℝ) : 0 < arch u := Real.sqrt_pos.2 (arch_radicand_pos u)

lemma arch_sq (u : ℝ) : arch u ^ 2 = u ^ 2 + 4 * bend (u ^ 2) :=
  Real.sq_sqrt (arch_radicand_pos u).le

lemma arch_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : arch u = |u| := by
  rw [arch, bend_eq_zero (by rw [← sq_abs]; nlinarith), mul_zero, add_zero, Real.sqrt_sq_eq_abs]

lemma abs_lt_arch {u : ℝ} (h : |u| < 1 / 2) : |u| < arch u := by
  have hb : 0 < bend (u ^ 2) := bend_pos (by rw [← sq_abs]; nlinarith [abs_nonneg u])
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

lemma abs_le_arch (u : ℝ) : |u| ≤ arch u :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [bend_nonneg (u ^ 2)])

lemma arch_lt_one {u : ℝ} (h : |u| < 1 / 2) : arch u < 1 := by
  refine Real.sqrt_lt' one_pos |>.2 ?_
  nlinarith [bend_le (u ^ 2), sq_abs u, abs_nonneg u]

lemma deriv_arch {u : ℝ} (h : 1 / 2 ≤ |u|) : deriv arch u = u / arch u := by
  have hb : deriv bend (u ^ 2) = 0 := by
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [bend_eq_zero (by rw [← sq_abs]; nlinarith)]
    exact bend_nonneg y
  have hd := (((hasDerivAt_id u).pow 2).add
    ((((contDiff_bend.differentiable (by simp) _).hasDerivAt).comp u
      ((hasDerivAt_id u).pow 2)).const_mul 4)).sqrt (arch_radicand_pos u).ne'
  refine hd.deriv.trans ?_
  have := arch_pos u
  simp [hb, arch]
  field_simp

/-- The standard shape of the two sides of an arch. -/
def shoulder (u : ℝ) : ℝ := Real.smoothTransition (u + 1 / 2) - 1 / 2

lemma contDiff_shoulder : ContDiff ℝ ∞ shoulder :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub contDiff_const

lemma shoulder_of_le {u : ℝ} (h : u ≤ -(1 / 2)) : shoulder u = -(1 / 2) := by
  rw [shoulder, Real.smoothTransition.zero_of_nonpos (by linarith), zero_sub]

lemma shoulder_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : shoulder u = 1 / 2 := by
  rw [shoulder, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

lemma abs_shoulder_le (u : ℝ) : |shoulder u| ≤ 1 / 2 := by
  rw [shoulder, abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg (u + 1 / 2),
    Real.smoothTransition.le_one (u + 1 / 2)]

lemma abs_shoulder_lt {u : ℝ} (h : |u| < 1 / 2) : |shoulder u| < 1 / 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [shoulder, abs_lt]
  constructor <;> linarith [Real.smoothTransition.pos_of_pos (show 0 < u + 1 / 2 by linarith),
    Real.smoothTransition.lt_one_of_lt_one (show u + 1 / 2 < 1 by linarith)]

lemma strictMonoOn_shoulder : StrictMonoOn shoulder (Icc (-(1 / 2)) (1 / 2)) := fun a ha b hb h =>
  sub_lt_sub_right (smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)) _

lemma deriv_shoulder_pos {u : ℝ} (h : |u| < 1 / 2) : 0 < deriv shoulder u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [show deriv shoulder u = deriv Real.smoothTransition (u + 1 / 2) from
    ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
      ((hasDerivAt_id u).add_const (1 / 2))).sub_const (1 / 2)).deriv.trans (mul_one _)]
  exact deriv_smoothTransition_pos (by linarith) (by linarith)

/-- Half the horizontal width, at height `z`, of the model point with parameter `a`. -/
def width (a z : ℝ) : ℝ := squash a / (2 * size z)

lemma abs_width_lt (a z : ℝ) : |width a z| < 1 := by
  have := half_le_size z
  rw [width, abs_div, abs_of_pos (by linarith : 0 < 2 * size z), div_lt_one (by linarith)]
  linarith [abs_squash_lt_one a]

/-- The abscissa of an arch, carried from the model shape to the standard one. -/
def archShape (s u : ℝ) : ℝ := (1 - s) * width u (arch u) + s * shoulder u

lemma contDiff_archShape : ContDiff ℝ ∞ fun p : ℝ × ℝ => archShape p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_squash.comp contDiff_snd).div
      (contDiff_const.mul (contDiff_size.comp (contDiff_arch.comp contDiff_snd)))
      fun _ => (mul_pos two_pos (size_pos _)).ne')).add
    (contDiff_fst.mul (contDiff_shoulder.comp contDiff_snd))

lemma width_arch_of_le {u : ℝ} (h : 1 / 2 ≤ |u|) : width u (arch u) = shoulder u := by
  rw [width, arch_of_le h, size_eq_of_le (by rwa [abs_abs]), abs_abs]
  have hp : 0 < squash |u| := squash_zero ▸ strictMono_squash (lt_of_lt_of_le (by norm_num) h)
  rcases le_abs'.1 h with h' | h'
  · rw [shoulder_of_le h', abs_of_nonpos (by linarith), squash_neg] at *
    field_simp
    rw [div_self (neg_pos.1 hp).ne]
  · rw [shoulder_of_ge h', abs_of_nonneg (by linarith)] at *
    field_simp

lemma archShape_of_le (s : ℝ) {u : ℝ} (h : 1 / 2 ≤ |u|) : archShape s u = shoulder u := by
  rw [archShape, width_arch_of_le h]; ring

lemma abs_archShape_lt {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {u : ℝ} (h : |u| < 1 / 2) :
    |archShape s u| < 1 / 2 := by
  have h1 : |width u (arch u)| < 1 / 2 := by
    have hN := size_pos (arch u)
    have h2 : squash |u| < size (arch u) := lt_of_lt_of_le (strictMono_squash (abs_lt_arch h))
      ((le_abs_self _).trans (abs_squash_le_size _))
    rw [width, abs_div, abs_squash, abs_of_pos (by linarith : 0 < 2 * size (arch u)),
      div_lt_iff₀ (by linarith)]
    linarith
  have h2 := abs_shoulder_lt h
  rw [abs_lt] at h1 h2 ⊢
  obtain ⟨hs0, hs1⟩ := hs
  rw [archShape]
  constructor <;> rcases eq_or_lt_of_le hs0 with rfl | hs' <;> nlinarith

/-- The point with parameter `u` of the upper or lower arch about the abscissa `c`. -/
def archPoint (c s : ℝ) (top : Bool) (u : ℝ) : ℂ :=
  ⟨c + archShape s u, cond top (arch u) (-arch u)⟩

/-- The point at height `z` of the right or left side about the abscissa `c`. -/
def sidePoint (c s : ℝ) (right : Bool) (z : ℝ) : ℂ :=
  ⟨c + cond right ((1 - s) * width (arch z) z + s / 2) (-((1 - s) * width (arch z) z + s / 2)), z⟩

lemma contDiff_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

lemma hasDerivAt_mk {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun x => (⟨f x, g x⟩ : ℂ)) ⟨f', g'⟩ t :=
  Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hf.prodMk hg)

lemma contDiff_archPoint (c : ℝ) (top : Bool) :
    ContDiff ℝ ∞ (uncurry fun s u => archPoint c (Real.smoothTransition s) top u) := by
  refine contDiff_mk (contDiff_const.add (contDiff_archShape.comp
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))) ?_
  cases top
  · exact (contDiff_arch.comp contDiff_snd).neg
  · exact contDiff_arch.comp contDiff_snd

lemma contDiff_sidePoint (c : ℝ) (right : Bool) :
    ContDiff ℝ ∞ (uncurry fun s z => sidePoint c (Real.smoothTransition s) right z) := by
  refine contDiff_mk (contDiff_const.add ?_) contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - Real.smoothTransition p.1) *
      width (arch p.2) p.2 + Real.smoothTransition p.1 / 2 :=
    ((contDiff_const.sub hs).mul ((contDiff_squash.comp (contDiff_arch.comp contDiff_snd)).div
      (contDiff_const.mul (contDiff_size.comp contDiff_snd))
      fun p => (mul_pos two_pos (size_pos _)).ne')).add (hs.div_const _)
  cases right
  · exact h.neg
  · exact h

/-- **The arches form a curve system at each stage.** -/
theorem isCurveSystem_arches (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsCurveSystem (fun _ : Bool => (0 : ℝ)) fun top => archPoint c s top := by
  have hsm : ∀ top, ContDiff ℝ ∞ (archPoint c s top) := fun top => by
    refine contDiff_mk (contDiff_const.add
      (contDiff_archShape.comp (contDiff_const.prodMk contDiff_id))) ?_
    cases top
    · exact contDiff_arch.neg
    · exact contDiff_arch
  refine ⟨hsm, fun i x => by simp, fun top u hu => ?_, fun i j a b h => ?_, fun i C hC => ?_⟩
  · have hX := (contDiff_archShape.comp (f := fun x : ℝ => (s, x))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u
    have hg := contDiff_arch.differentiable (by simp) u
    have hd : HasDerivAt (fun x => cond top (arch x) (-arch x))
        (cond top (deriv arch u) (-deriv arch u)) u := by
      cases top
      · exact hg.hasDerivAt.neg
      · exact hg.hasDerivAt
    have h := (hasDerivAt_mk (hX.hasDerivAt.const_add c) hd).deriv.symm.trans hu
    obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    replace h2 : deriv arch u = 0 := by cases top <;> simpa using h2
    rcases le_or_gt (1 / 2) |u| with hb | hb
    · rw [deriv_arch hb, div_eq_zero_iff, or_iff_left (arch_pos u).ne'] at h2
      norm_num [h2] at hb
    · have hN := size_pos (arch u)
      have hNd : HasDerivAt (fun x => 2 * size (arch x)) 0 u := by
        have := ((contDiff_size.differentiable (by simp) (arch u)).hasDerivAt.comp u
          hg.hasDerivAt).const_mul 2
        simpa [h2] using this
      have hsh := (contDiff_shoulder.differentiable (by simp) u).hasDerivAt
      have hv := (((hasDerivAt_squash u).div hNd (by positivity)).const_mul (1 - s)).add
        (hsh.const_mul s)
      have he : deriv (fun x => archShape s x) u = _ := hv.deriv
      replace h1 : deriv (fun x => archShape s x) u = 0 := h1
      rw [he] at h1
      simp at h1
      have := sqrt_one_add_pos u
      have hp : 0 < 3 / ((1 + 9 * u ^ 2) * √(1 + 9 * u ^ 2)) * (2 * size (arch u)) /
          (2 * size (arch u)) ^ 2 := by positivity
      have := deriv_shoulder_pos hb
      rcases eq_or_lt_of_le hs.1 with rfl | hs' <;> nlinarith [hs.2]
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    have hij : i = j := by
      have := arch_pos a; have := arch_pos b
      cases i <;> cases j <;> simp [archPoint] at h2 ⊢ <;> linarith
    subst hij
    refine ⟨rfl, 0, ?_⟩
    simp only [archPoint, add_right_inj] at h1
    replace h2 : arch a = arch b := by cases i <;> simpa [archPoint] using h2
    rcases le_or_gt (1 / 2) |a| with ha | ha <;> rcases le_or_gt (1 / 2) |b| with hb | hb
    · rw [archShape_of_le s ha, archShape_of_le s hb] at h1
      rw [arch_of_le ha, arch_of_le hb] at h2
      rcases abs_eq_abs.1 h2 with h3 | h3
      · simp [h3]
      · rcases le_abs'.1 hb with h4 | h4
        · rw [shoulder_of_le h4, shoulder_of_ge (by linarith)] at h1; norm_num at h1
        · rw [shoulder_of_ge h4, shoulder_of_le (by linarith)] at h1; norm_num at h1
    · have := abs_archShape_lt hs hb
      rw [← h1, archShape_of_le s ha] at this
      rcases le_abs'.1 ha with h4 | h4
      · rw [shoulder_of_le h4] at this; norm_num at this
      · rw [shoulder_of_ge h4] at this; norm_num at this
    · have := abs_archShape_lt hs ha
      rw [h1, archShape_of_le s hb] at this
      rcases le_abs'.1 hb with h4 | h4
      · rw [shoulder_of_le h4] at this; norm_num at this
      · rw [shoulder_of_ge h4] at this; norm_num at this
    · by_contra hne
      have key : ∀ x y, |x| < 1 / 2 → |y| < 1 / 2 → arch x = arch y → x < y →
          archShape s x < archShape s y := fun x y hx hy hxy hlt => by
        have hN := size_pos (arch y)
        have e1 : width x (arch x) < width y (arch y) := by
          rw [width, width, hxy]
          exact div_lt_div_of_pos_right (strictMono_squash hlt) (by positivity)
        have e2 := strictMonoOn_shoulder ⟨(abs_lt.1 hx).1.le, (abs_lt.1 hx).2.le⟩
          ⟨(abs_lt.1 hy).1.le, (abs_lt.1 hy).2.le⟩ hlt
        rw [archShape, archShape]
        rcases eq_or_lt_of_le hs.1 with rfl | hs' <;> nlinarith [hs.2]
      rcases lt_trichotomy a b with hlt | heq | hlt
      · exact absurd h1 (key a b ha hb h2 hlt).ne
      · simp [heq] at hne
      · exact absurd h1 (key b a hb ha h2.symm hlt).ne'
  · obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le.1 hC.isBounded)
    refine ⟨Icc (-r) r, isCompact_Icc, fun x hx => ⟨0, ?_⟩⟩
    have := (Complex.abs_im_le_norm _).trans (hr _ hx)
    have hle := abs_le_arch x
    simp only [Int.cast_zero, zero_mul, add_zero, mem_Icc]
    refine abs_le.1 (le_trans hle ?_)
    cases i <;> simpa [archPoint, abs_of_pos (arch_pos x)] using this

lemma width_side_of_le {z : ℝ} (h : 1 / 2 ≤ |z|) : width (arch z) z = 1 / 2 := by
  have hp : 0 < squash |z| := squash_zero ▸ strictMono_squash (lt_of_lt_of_le (by norm_num) h)
  rw [width, arch_of_le h, size_eq_of_le h]
  field_simp

lemma sideShape_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < (1 - s) * width (arch z) z + s / 2 := by
  have : 0 < width (arch z) z :=
    div_pos (squash_zero ▸ strictMono_squash (arch_pos z)) (mul_pos two_pos (size_pos z))
  rcases eq_or_lt_of_le hs.1 with rfl | hs' <;> nlinarith [hs.2]

/-- **The sides form a curve system at each stage.** -/
theorem isCurveSystem_sides (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsCurveSystem (fun _ : Bool => (0 : ℝ)) fun right => sidePoint c s right := by
  have hw : ContDiff ℝ ∞ fun z => (1 - s) * width (arch z) z + s / 2 :=
    (contDiff_const.mul ((contDiff_squash.comp contDiff_arch).div (contDiff_const.mul contDiff_size)
      fun z => (mul_pos two_pos (size_pos z)).ne')).add contDiff_const
  have hre : ∀ right, ContDiff ℝ ∞ fun z => c + cond right
      ((1 - s) * width (arch z) z + s / 2) (-((1 - s) * width (arch z) z + s / 2)) := fun right =>
          by
    cases right
    · exact contDiff_const.add hw.neg
    · exact contDiff_const.add hw
  refine ⟨fun i => contDiff_mk (hre i) contDiff_id, fun i x => by simp, fun i z hz => ?_,
    fun i j a b h => ?_, fun i C hC => ?_⟩
  · have h := (hasDerivAt_mk ((hre i).differentiable (by simp) z).hasDerivAt
      (hasDerivAt_id z)).deriv.symm.trans hz
    simpa using congrArg Complex.im h
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp only [sidePoint] at h1 h2
    subst h2
    refine ⟨?_, 0, by simp⟩
    have := sideShape_pos hs a
    cases i <;> cases j <;> simp at h1 ⊢ <;> linarith
  · obtain ⟨r, hr⟩ := (isBounded_iff_forall_norm_le.1 hC.isBounded)
    refine ⟨Icc (-r) r, isCompact_Icc, fun x hx => ⟨0, ?_⟩⟩
    simp only [Int.cast_zero, zero_mul, add_zero, mem_Icc]
    exact abs_le.1 ((Complex.abs_im_le_norm _).trans (hr _ hx))

end Canon.Skein.PlanePicture

end
