import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.CollarAction
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.HandlebodyChart
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The handlebody moved into its collar

The coordinates of the upper handlebody are moved down into the collar: first the levels are
pressed towards `0`, then the curved levels are flattened to horizontal ones over the half plane.
So a skein of the thickened twice-punctured disc becomes the skein of the half plane acting on the
empty one.

## Main results

* `Canon.PlatModel.map_handlebodyEmbedding_eq`
* `Canon.PlatModel.exists_collarAction_empty_eq`
-/

noncomputable section

open Set Function Module Real
open scoped Manifold ContDiff
open Canon.Skein (twicePuncturedDisc thickeningOrientation)
open Canon.Skein.TwicePuncturedDisc (discModel discRegion discToSpace discToSpace_mem spaceModel
  spaceToDisc discToSpace_spaceToDisc isOpen_discRegion contMDiff_discToSpace
  differential_discToSpace)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A map of space coordinates into the handlebody has on the thickened disc the differentials of
the map of space. -/
lemma injective_mfderiv_of_discToSpace {f : twicePuncturedDisc × openUnitInterval → upperHandlebody}
    (hf : ContMDiff discModel (𝓡 3) ∞ f) {G : (ℝ × ℝ) × ℝ → E}
    (hG : ∀ x, (f x : E) = G (discToSpace x)) (x : twicePuncturedDisc × openUnitInterval)
    (hd : DifferentiableAt ℝ G (discToSpace x)) (hinj : Injective (fderiv ℝ G (discToSpace x))) :
    Injective (mfderiv discModel (𝓡 3) f x) := by
  intro v w e
  have h1 := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞)).mdifferentiableAt (x := f x) (by simp))
    (hf.mdifferentiableAt (by simp)) (g := (Subtype.val : upperHandlebody → E))
  have h2 : differential discModel (𝓡 3) (G ∘ discToSpace) x = fderiv ℝ G (discToSpace x) := by
    rw [differential_comp hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      (contMDiff_discToSpace.mdifferentiableAt (by simp)), differential_discToSpace,
      ContinuousLinearMap.comp_id]
    exact mfderiv_eq_fderiv
  rw [show Subtype.val ∘ f = G ∘ discToSpace from funext hG] at h1
  have e' : mfderiv discModel (𝓡 3) (G ∘ discToSpace) x v =
      mfderiv discModel (𝓡 3) (G ∘ discToSpace) x w := by
    rw [h1]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → E) (f x)) e
  exact hinj ((DFunLike.congr_fun h2 v).symm.trans (e'.trans (DFunLike.congr_fun h2 w)))

/-! ### Pressing the levels down -/

/-- The sine of the angle of the low levels, at height `t / 16` for large radius. -/
def lowSine (x : (ℝ × ℝ) × ℝ) : ℝ := x.2 / (16 * (1 + exp (discStretch x.1).2))

/-- The level in `(0, 1)` of the low level `t`. -/
def lowLevel (x : (ℝ × ℝ) × ℝ) : ℝ := arcsin (lowSine x) / π

lemma lowSine_mem {x : (ℝ × ℝ) × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) : lowSine x ∈ Ioo (0 : ℝ) 1 := by
  have h := exp_pos (discStretch x.1).2
  refine ⟨div_pos hx.1 (by positivity), ?_⟩
  rw [lowSine, div_lt_one (by positivity)]
  linarith [hx.2]

lemma lowLevel_mem {x : (ℝ × ℝ) × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) : lowLevel x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, -⟩ := lowSine_mem hx
  refine ⟨div_pos (arcsin_pos.2 h0) pi_pos, (div_lt_one pi_pos).2 ?_⟩
  linarith [arcsin_le_pi_div_two (lowSine x), pi_pos]

lemma contDiffAt_lowLevel {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) :
    ContDiffAt ℝ ∞ lowLevel x := by
  obtain ⟨h0, h1⟩ := lowSine_mem hx.2
  have hS : ContDiffAt ℝ ∞ discStretch x.1 := contDiffOn_discStretch.contDiffAt
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (Skein.mem_twicePuncturedDisc.1 hx.1).1)
  have hs : ContDiffAt ℝ ∞ lowSine x :=
    contDiffAt_snd.div
        (contDiffAt_const.mul (contDiffAt_const.add (hS.comp x contDiffAt_fst).snd.exp))
      (by have := exp_pos (discStretch x.1).2; positivity)
  exact ((contDiffAt_arcsin (by linarith) h1.ne).comp x hs).div_const _

/-- The heights partly pressed down. -/
def pressMap (s : ℝ) (x : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (x.1, (1 - smoothTransition s) * x.2 + smoothTransition s * lowLevel x)

lemma pressMap_mem (s : ℝ) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) :
    pressMap s x ∈ discRegion :=
  ⟨hx.1, (convex_Ioo (0 : ℝ) 1) hx.2 (lowLevel_mem hx.2)
    (sub_nonneg.2 (smoothTransition.le_one s)) (smoothTransition.nonneg s) (sub_add_cancel _ _)⟩

lemma injOn_pressMap (s : ℝ) : InjOn (pressMap s) discRegion := by
  rintro ⟨p, t⟩ hx ⟨q, u⟩ hy h
  simp only [pressMap, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rcases lt_trichotomy t u with hlt | rfl | hlt
  on_goal 2 => rfl
  all_goals
    exfalso
    have hc : lowSine (p, t) < lowSine (p, u) ↔ t < u := by
      simp only [lowSine]
      exact div_lt_div_iff_of_pos_right (by have := exp_pos (discStretch p).2; positivity)
    obtain ⟨h0, h1⟩ := lowSine_mem (x := (p, t)) hx.2
    obtain ⟨k0, k1⟩ := lowSine_mem (x := (p, u)) hy.2
    have hmono : lowLevel (p, t) < lowLevel (p, u) ↔ t < u := by
      rw [lowLevel, lowLevel, div_lt_div_iff_of_pos_right pi_pos,
        strictMonoOn_arcsin.lt_iff_lt ⟨by linarith, h1.le⟩ ⟨by linarith, k1.le⟩, hc]
    have hmono' : lowLevel (p, u) < lowLevel (p, t) ↔ u < t := by
      rw [lowLevel, lowLevel, div_lt_div_iff_of_pos_right pi_pos,
        strictMonoOn_arcsin.lt_iff_lt ⟨by linarith, k1.le⟩ ⟨by linarith, h1.le⟩]
      simp only [lowSine]
      exact div_lt_div_iff_of_pos_right (by have := exp_pos (discStretch p).2; positivity)
    have hn := smoothTransition.nonneg s
    have hle := smoothTransition.le_one s
    rcases hn.eq_or_lt with h' | h'
    · rw [← h'] at h; linarith
    · first
        | nlinarith [mul_lt_mul_of_pos_left (hmono.2 hlt) h',
            mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hle)]
        | nlinarith [mul_lt_mul_of_pos_left (hmono'.2 hlt) h',
            mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hle)]

lemma contDiffAt_pressMap {q : ℝ × (ℝ × ℝ) × ℝ} (hq : q.2 ∈ discRegion) :
    ContDiffAt ℝ ∞ (fun r : ℝ × (ℝ × ℝ) × ℝ => pressMap r.1 r.2) q := by
  have hs : ContDiffAt ℝ ∞ (fun r : ℝ × (ℝ × ℝ) × ℝ => smoothTransition r.1) q :=
    smoothTransition.contDiff.contDiffAt.comp q contDiffAt_fst
  exact (contDiffAt_fst.comp q contDiffAt_snd).prodMk
    (((contDiffAt_const.sub hs).mul (contDiffAt_snd.comp q contDiffAt_snd)).add
      (hs.mul ((contDiffAt_lowLevel hq).comp q contDiffAt_snd)))

lemma injective_fderiv_pressMap (s : ℝ) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) :
    Injective (fderiv ℝ (pressMap s) x) := by
  have hd : DifferentiableAt ℝ lowLevel x := (contDiffAt_lowLevel hx).differentiableAt (by simp)
  have h : HasFDerivAt (pressMap s) _ x :=
    (hasFDerivAt_fst (p := x) (𝕜 := ℝ)).prodMk
      (((hasFDerivAt_snd (p := x) (𝕜 := ℝ)).const_mul (1 - smoothTransition s)).add
        (hd.hasFDerivAt.const_mul (smoothTransition s)))
  rw [h.fderiv, injective_iff_map_eq_zero]
  rintro ⟨v, w⟩ e
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at e
  obtain ⟨rfl, e⟩ := e
  have hz : 0 < fderiv ℝ lowLevel x ((0, 0), 1) := by
    obtain ⟨h0, h1⟩ := lowSine_mem hx.2
    have hline : HasDerivAt (fun u : ℝ => lowLevel (x.1, u))
        (fderiv ℝ lowLevel x ((0, 0), 1)) x.2 := by
      have := (hd.hasFDerivAt.comp (f := fun u : ℝ => (x.1, u)) x.2
        ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2))).hasDerivAt
      simpa [Prod.zero_eq_mk, Function.comp_def] using this
    have hval : HasDerivAt (fun u : ℝ => lowLevel (x.1, u))
        (1 / √(1 - lowSine x ^ 2) * (1 / (16 * (1 + exp (discStretch x.1).2))) / π) x.2 :=
      (HasDerivAt.comp (h := fun u : ℝ => u / (16 * (1 + exp (discStretch x.1).2))) x.2
        (hasDerivAt_arcsin (x := lowSine x) (by linarith) h1.ne)
        ((hasDerivAt_id x.2).div_const (16 * (1 + exp (discStretch x.1).2)))).div_const π
    rw [hline.unique hval]
    have := exp_pos (discStretch x.1).2
    have : 0 < √(1 - lowSine x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have hw : fderiv ℝ lowLevel x ((0, 0), w) = w * fderiv ℝ lowLevel x ((0, 0), 1) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  have hpos : 0 < (1 - smoothTransition s) + smoothTransition s * fderiv ℝ lowLevel x ((0, 0), 1) :=
      by
    rcases (smoothTransition.nonneg s).eq_or_lt with h' | h'
    · rw [← h']; norm_num
    · linarith [mul_pos h' hz, smoothTransition.le_one s]
  simp [Prod.zero_eq_mk, hw] at e
  have : w * ((1 - smoothTransition s) +
      smoothTransition s * fderiv ℝ lowLevel x ((0, 0), 1)) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · simp [h', Prod.zero_eq_mk]
  · exact absurd h' hpos.ne'

/-- The coordinates of the handlebody with the levels pressed down. -/
def pressedEmbedding (s : ℝ) (x : twicePuncturedDisc × openUnitInterval) : upperHandlebody :=
  ⟨handlebodyMap (pressMap s (discToSpace x)),
    image_handlebodyMap.le (mem_image_of_mem _ (pressMap_mem s (discToSpace_mem x)))⟩

lemma contMDiff_pressedEmbedding_family :
    ContMDiff (𝓘(ℝ).prod discModel) (𝓡 3) ∞
      fun p : ℝ × twicePuncturedDisc × openUnitInterval => pressedEmbedding p.1 p.2 := by
  refine contMDiff_upperHandlebody_iff.2 ?_
  have h : ContDiffOn ℝ ∞ (fun r : ℝ × (ℝ × ℝ) × ℝ => handlebodyMap (pressMap r.1 r.2))
      (univ ×ˢ discRegion) := fun r hr =>
    (ContDiffAt.comp r (g := handlebodyMap) (f := fun u : ℝ × (ℝ × ℝ) × ℝ => pressMap u.1 u.2)
      (contDiffOn_handlebodyMap.contDiffAt (isOpen_discRegion.mem_nhds (pressMap_mem r.1 hr.2)))
      (contDiffAt_pressMap hr.2)).contDiffWithinAt
  show ContMDiff _ _ ∞ ((fun r : ℝ × (ℝ × ℝ) × ℝ => handlebodyMap (pressMap r.1 r.2)) ∘
    fun p : ℝ × twicePuncturedDisc × openUnitInterval => (p.1, discToSpace p.2))
  exact h.contMDiffOn.comp_contMDiff
    (contMDiff_fst.prodMk_space (contMDiff_discToSpace.comp contMDiff_snd))
    fun p => ⟨mem_univ _, discToSpace_mem p.2⟩

lemma injective_pressedEmbedding (s : ℝ) : Injective (pressedEmbedding s) := fun x y h => by
  have := injOn_pressMap s (discToSpace_mem x) (discToSpace_mem y)
    (injOn_handlebodyMap (pressMap_mem s (discToSpace_mem x)) (pressMap_mem s (discToSpace_mem y))
      (congrArg Subtype.val h))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

lemma injective_mfderiv_pressedEmbedding (s : ℝ) (x : twicePuncturedDisc × openUnitInterval) :
    Injective (mfderiv discModel (𝓡 3) (pressedEmbedding s) x) := by
  have hm : DifferentiableAt ℝ (pressMap s) (discToSpace x) :=
    ((contDiffAt_pressMap (q := (s, discToSpace x)) (discToSpace_mem x)).comp (discToSpace x)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ handlebodyMap (pressMap s (discToSpace x)) :=
    (contDiffOn_handlebodyMap.contDiffAt (isOpen_discRegion.mem_nhds
      (pressMap_mem s (discToSpace_mem x)))).differentiableAt (by simp)
  refine injective_mfderiv_of_discToSpace
    (contMDiff_pressedEmbedding_family.comp (contMDiff_const.prodMk contMDiff_id))
    (G := handlebodyMap ∘ pressMap s) (fun _ => rfl) x (hh.comp _ hm) ?_
  rw [fderiv_comp _ hh hm]
  exact ((preservesOrientation_fderiv_handlebodyMap
    (pressMap_mem s (discToSpace_mem x))).bijective.1).comp
      (injective_fderiv_pressMap s (discToSpace_mem x))

lemma pressedEmbedding_zero : pressedEmbedding 0 = handlebodyEmbedding := funext fun x => by
  refine Subtype.ext ?_
  simp [pressedEmbedding, handlebodyEmbedding, pressMap]

/-! ### Flattening the low levels -/

/-- The height of a low level: `c = 0` for the pressed one, `c = 1` for a horizontal one. -/
def levelHeight (c : ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ :=
  x.2 * (((1 - c) * (exp (discStretch x.1).2 / (1 + exp (discStretch x.1).2)) + c) / 16)

/-- The low levels over the half plane, of curvature `κ` and height `c`. -/
def flatMap (κ c : ℝ) (x : (ℝ × ℝ) × ℝ) : E :=
  !₂[-√((exp (discStretch x.1).2 ^ 2 - (κ * levelHeight c x) ^ 2) /
      (1 - (κ * levelHeight c x) ^ 2)),
    (discStretch x.1).1, levelHeight c x]

variable {κ c : ℝ}

lemma levelHeight_mem (hc : c ∈ Icc (0 : ℝ) 1) {x : (ℝ × ℝ) × ℝ} (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    0 < levelHeight c x ∧ levelHeight c x < 1 / 16 := by
  have he := exp_pos (discStretch x.1).2
  set q := exp (discStretch x.1).2 / (1 + exp (discStretch x.1).2) with hq
  have hq0 : 0 < q := div_pos he (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hm0 : 0 < (1 - c) * q + c := by
    rcases hc.1.eq_or_lt with h | h
    · rw [← h]; simpa using hq0
    · linarith [mul_nonneg (sub_nonneg.2 hc.2) hq0.le]
  have hm1 : (1 - c) * q + c ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hq1.le (sub_nonneg.2 hc.2)]
  exact ⟨mul_pos hx.1 (div_pos hm0 (by norm_num)), by
    show x.2 * (((1 - c) * q + c) / 16) < _
    nlinarith [mul_lt_mul_of_pos_right hx.2 hm0]⟩

lemma mul_levelHeight_lt (hκ : κ ∈ Icc (0 : ℝ) 1) (h : κ * c = 0) {x : (ℝ × ℝ) × ℝ}
    (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    0 ≤ κ * levelHeight c x ∧ κ * levelHeight c x < exp (discStretch x.1).2 ∧
      κ * levelHeight c x < 1 / 16 := by
  have he := exp_pos (discStretch x.1).2
  rcases mul_eq_zero.1 h with h' | h'
  · simp [h', he]
  subst h'
  have hle : exp (discStretch x.1).2 / (1 + exp (discStretch x.1).2) ≤ exp (discStretch x.1).2 :=
    div_le_self he.le (by linarith)
  have hl := levelHeight_mem (c := 0) ⟨le_rfl, zero_le_one⟩ hx
  have h1 : levelHeight 0 x < exp (discStretch x.1).2 := by
    simp only [levelHeight, sub_zero, one_mul, add_zero]
    nlinarith [mul_le_of_le_one_left (div_pos he (by linarith : (0 : ℝ) <
      1 + exp (discStretch x.1).2)).le hx.2.le]
  exact ⟨mul_nonneg hκ.1 hl.1.le, lt_of_le_of_lt (mul_le_of_le_one_left hl.1.le hκ.2) h1,
    lt_of_le_of_lt (mul_le_of_le_one_left hl.1.le hκ.2) hl.2⟩

lemma sq_radius_pos (hκ : κ ∈ Icc (0 : ℝ) 1) (h : κ * c = 0) {x : (ℝ × ℝ) × ℝ}
    (hx : x.2 ∈ Ioo (0 : ℝ) 1) :
    0 < exp (discStretch x.1).2 ^ 2 - (κ * levelHeight c x) ^ 2 ∧
      0 < 1 - (κ * levelHeight c x) ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := mul_levelHeight_lt hκ h hx
  exact ⟨sub_pos.2 (pow_lt_pow_left₀ h1 h0 two_ne_zero), by nlinarith⟩

lemma flatMap_mem (hκ : κ ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (h : κ * c = 0)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) : flatMap κ c x ∈ upperHandlebody := by
  obtain ⟨hl0, hl1⟩ := levelHeight_mem hc hx.2
  refine mem_upperHandlebody_of_le (by simpa [flatMap] using hl0)
    (by simpa [flatMap] using by linarith) fun hmem => ?_
  obtain ⟨hlt, e, e'⟩ := Skein.mem_twicePuncturedDisc.1 hx.1
  obtain ⟨hn, hd⟩ := sq_radius_pos hκ h hx.2
  obtain ⟨h1, h2⟩ := hmem
  simp only [flatMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_sq] at h1 h2
  rw [Real.sq_sqrt (div_pos hn hd).le, div_eq_one_iff_eq hd.ne', sub_left_inj] at h1
  have h0 : (discStretch x.1).2 = 0 := (exp_eq_one_iff _).1
    ((pow_eq_one_iff_of_nonneg (exp_pos _).le two_ne_zero).1 h1)
  exact ((discStretch_eq_iff hlt).1 ⟨h2, h0⟩).elim e e'

lemma contDiffAt_flatMap {q : (ℝ × ℝ) × (ℝ × ℝ) × ℝ} (hκ : q.1.1 ∈ Icc (0 : ℝ) 1)
    (h : q.1.1 * q.1.2 = 0) (hx : q.2 ∈ discRegion) :
    ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => flatMap r.1.1 r.1.2 r.2) q := by
  have hS : ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => discStretch r.2.1) q :=
    (contDiffOn_discStretch.contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
      (Skein.mem_twicePuncturedDisc.1 hx.1).1)).comp q (contDiffAt_snd.fst)
  have he := hS.snd.exp
  have hk : ContDiffAt ℝ ∞ (fun r : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => levelHeight r.1.2 r.2) q :=
    contDiffAt_snd.snd.mul ((((contDiffAt_const.sub contDiffAt_fst.snd).mul
      (he.div (contDiffAt_const.add he) (by have := exp_pos (discStretch q.2.1).2; positivity))).add
        contDiffAt_fst.snd).div_const _)
  have hkk := (contDiffAt_fst.fst.mul hk).pow 2
  obtain ⟨hn, hd⟩ := sq_radius_pos hκ h hx.2
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [flatMap]
  · exact (((he.pow 2).sub hkk).div (contDiffAt_const.sub hkk) hd.ne').sqrt (div_pos hn hd).ne'
      |>.neg
  · exact hS.fst
  · exact hk

/-- The disc coordinates of a point of a low level. -/
def flatInverse (κ c : ℝ) (q : E) : (ℝ × ℝ) × ℝ :=
  let r := √(q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2)
  (discShrink (q 1, Real.log r), q 2 / (((1 - c) * (r / (1 + r)) + c) / 16))

lemma flatInverse_flatMap (hκ : κ ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (h : κ * c = 0)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) : flatInverse κ c (flatMap κ c x) = x := by
  obtain ⟨hn, hd⟩ := sq_radius_pos hκ h hx.2
  obtain ⟨hl0, -⟩ := levelHeight_mem hc hx.2
  have hr : √((flatMap κ c x) 0 ^ 2 * (1 - (κ * (flatMap κ c x) 2) ^ 2) +
      (κ * (flatMap κ c x) 2) ^ 2) = exp (discStretch x.1).2 := by
    simp only [flatMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val, neg_sq]
    rw [Real.sq_sqrt (div_pos hn hd).le, div_mul_cancel₀ _ hd.ne', sub_add_cancel,
      Real.sqrt_sq (exp_pos _).le]
  simp only [flatInverse, hr, Real.log_exp]
  simp only [flatMap, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val,
    show ((discStretch x.1).1, (discStretch x.1).2) = discStretch x.1 from rfl,
    discShrink_discStretch (Skein.mem_twicePuncturedDisc.1 hx.1).1]
  refine Prod.ext rfl ?_
  show levelHeight c x / _ = x.2
  unfold levelHeight at hl0 ⊢
  exact mul_div_cancel_right₀ _ (pos_of_mul_pos_right hl0 hx.2.1.le).ne'

lemma injective_fderiv_flatMap (hκ : κ ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (h : κ * c = 0)
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ discRegion) :
    Injective (fderiv ℝ (flatMap κ c) x) := by
  have hG : DifferentiableAt ℝ (flatMap κ c) x :=
    ((contDiffAt_flatMap (q := ((κ, c), x)) hκ h hx).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  obtain ⟨hn, hd⟩ := sq_radius_pos hκ h hx.2
  obtain ⟨hl0, -⟩ := levelHeight_mem hc hx.2
  set q := flatMap κ c x with hq
  have hpos : 0 < q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2 := by
    simp only [hq, flatMap, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val, neg_sq]
    rw [Real.sq_sqrt (div_pos hn hd).le, div_mul_cancel₀ _ hd.ne', sub_add_cancel]
    exact pow_pos (exp_pos _) 2
  have hH : DifferentiableAt ℝ (flatInverse κ c) q := by
    have hr : DifferentiableAt ℝ
        (fun p : E => √(p 0 ^ 2 * (1 - (κ * p 2) ^ 2) + (κ * p 2) ^ 2)) q :=
      DifferentiableAt.sqrt (by fun_prop) hpos.ne'
    have hr0 := Real.sqrt_pos.2 hpos
    have hm : 0 < (1 - c) * (√(q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2) /
        (1 + √(q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2))) + c := by
      rcases hc.1.eq_or_lt with e | e
      · rw [← e]; simpa using div_pos hr0 (by linarith)
      · linarith [mul_nonneg (sub_nonneg.2 hc.2) (div_pos hr0 (by linarith : (0 : ℝ) < 1 +
          √(q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2))).le]
    have hS : Differentiable ℝ discShrink := by
      unfold discShrink
      intro u
      have hsq : (0 : ℝ) < 3 + (u.1 ^ 2 + u.2 ^ 2) := by positivity
      have := (Real.sqrt_pos.2 hsq).ne'
      fun_prop (disch := first | exact hsq.ne' | assumption)
    refine DifferentiableAt.prodMk ((hS _).comp q (DifferentiableAt.prodMk (by fun_prop)
      (hr.log hr0.ne'))) ?_
    have hne : 1 + √(q 0 ^ 2 * (1 - (κ * q 2) ^ 2) + (κ * q 2) ^ 2) ≠ 0 := by positivity
    have hm' := (div_pos hm (by norm_num : (0 : ℝ) < 16)).ne'
    fun_prop (disch := first | exact hne | exact hm' | exact hpos.ne' | norm_num)
  have hcomp : flatInverse κ c ∘ flatMap κ c =ᶠ[nhds x] id := by
    filter_upwards [isOpen_discRegion.mem_nhds hx] with y hy
    exact flatInverse_flatMap hκ hc h hy
  have e := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hH hG, fderiv_id] at e
  exact HasLeftInverse.injective
    ⟨fderiv ℝ (flatInverse κ c) q, fun v => DFunLike.congr_fun e v⟩

/-- The curvature during the flattening. -/
def flatCurvature (s : ℝ) : ℝ := 1 - smoothTransition (2 * s)

/-- The height during the flattening. -/
def flatHeight (s : ℝ) : ℝ := smoothTransition (2 * s - 1)

lemma flatCurvature_mem (s : ℝ) : flatCurvature s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

lemma flatHeight_mem (s : ℝ) : flatHeight s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma flatCurvature_mul_flatHeight (s : ℝ) : flatCurvature s * flatHeight s = 0 := by
  rcases le_total s (1 / 2) with h | h
  · rw [flatHeight, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [flatCurvature, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

/-- The pressed coordinates being flattened. -/
def flattenedEmbedding (s : ℝ) (x : twicePuncturedDisc × openUnitInterval) : upperHandlebody :=
  ⟨flatMap (flatCurvature s) (flatHeight s) (discToSpace x), flatMap_mem (flatCurvature_mem s)
    (flatHeight_mem s) (flatCurvature_mul_flatHeight s) (discToSpace_mem x)⟩

lemma contMDiff_flattenedEmbedding_family :
    ContMDiff (𝓘(ℝ).prod discModel) (𝓡 3) ∞
      fun p : ℝ × twicePuncturedDisc × openUnitInterval => flattenedEmbedding p.1 p.2 := by
  refine contMDiff_upperHandlebody_iff.2 ?_
  have hb : ContDiff ℝ ∞ fun r : ℝ × (ℝ × ℝ) × ℝ =>
      ((flatCurvature r.1, flatHeight r.1), r.2) :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst))).prodMk
      (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk contDiff_snd
  have h : ContDiffOn ℝ ∞
      (fun r : ℝ × (ℝ × ℝ) × ℝ => flatMap (flatCurvature r.1) (flatHeight r.1) r.2)
      (univ ×ˢ discRegion) := fun r hr =>
    (ContDiffAt.comp r (g := fun u : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => flatMap u.1.1 u.1.2 u.2)
      (contDiffAt_flatMap (flatCurvature_mem r.1) (flatCurvature_mul_flatHeight r.1) hr.2)
      hb.contDiffAt).contDiffWithinAt
  show ContMDiff _ _ ∞ ((fun r : ℝ × (ℝ × ℝ) × ℝ =>
      flatMap (flatCurvature r.1) (flatHeight r.1) r.2) ∘
    fun p : ℝ × twicePuncturedDisc × openUnitInterval => (p.1, discToSpace p.2))
  exact h.contMDiffOn.comp_contMDiff
    (contMDiff_fst.prodMk_space (contMDiff_discToSpace.comp contMDiff_snd))
    fun p => ⟨mem_univ _, discToSpace_mem p.2⟩

lemma injective_flattenedEmbedding (s : ℝ) : Injective (flattenedEmbedding s) := fun x y h => by
  have := congrArg (flatInverse (flatCurvature s) (flatHeight s)) (congrArg Subtype.val h)
  simp only [flattenedEmbedding, flatInverse_flatMap (flatCurvature_mem s) (flatHeight_mem s)
    (flatCurvature_mul_flatHeight s) (discToSpace_mem x), flatInverse_flatMap (flatCurvature_mem s)
    (flatHeight_mem s) (flatCurvature_mul_flatHeight s) (discToSpace_mem y)] at this
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

lemma injective_mfderiv_flattenedEmbedding (s : ℝ) (x : twicePuncturedDisc × openUnitInterval) :
    Injective (mfderiv discModel (𝓡 3) (flattenedEmbedding s) x) :=
  injective_mfderiv_of_discToSpace
    (contMDiff_flattenedEmbedding_family.comp (contMDiff_const.prodMk contMDiff_id))
    (G := flatMap (flatCurvature s) (flatHeight s)) (fun _ => rfl) x
    (((contDiffAt_flatMap (q := ((flatCurvature s, flatHeight s), discToSpace x))
      (flatCurvature_mem s) (flatCurvature_mul_flatHeight s) (discToSpace_mem x)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (injective_fderiv_flatMap (flatCurvature_mem s) (flatHeight_mem s)
      (flatCurvature_mul_flatHeight s) (discToSpace_mem x))

lemma pressedEmbedding_one : pressedEmbedding 1 = flattenedEmbedding 0 := funext fun x => by
  refine Subtype.ext ?_
  obtain ⟨hs0, hs1⟩ := lowSine_mem (discToSpace_mem x).2
  set u := discToSpace x with hu
  have hsin : sin (π * lowLevel u) = lowSine u := by
    rw [lowLevel, mul_div_cancel₀ _ pi_ne_zero, sin_arcsin (by linarith) hs1.le]
  have hcos : cos (π * lowLevel u) = √(1 - lowSine u ^ 2) := by
    rw [lowLevel, mul_div_cancel₀ _ pi_ne_zero, cos_arcsin]
  have hz : exp (discStretch u.1).2 * lowSine u = levelHeight 0 u := by
    simp only [lowSine, levelHeight]
    field_simp
    ring
  have hl := levelHeight_mem (c := 0) ⟨le_rfl, zero_le_one⟩ (discToSpace_mem x).2
  show straighten (halfSpacePoint (discStretch (pressMap 1 u).1, (pressMap 1 u).2)) =
    flatMap (flatCurvature 0) (flatHeight 0) u
  simp only [pressMap, smoothTransition.one, sub_self, zero_mul, zero_add, one_mul,
    flatCurvature, flatHeight, mul_zero, smoothTransition.zero, sub_zero, zero_sub,
    smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  set r := exp (discStretch u.1).2 with hr
  have hr0 : 0 < r := exp_pos _
  have hlam : verticalStretch (levelHeight 0 u) = (√(1 - levelHeight 0 u ^ 2))⁻¹ := by
    rw [verticalStretch, heightCutoff_of_le (by nlinarith [hl.1, hl.2])]
  ext i
  fin_cases i <;> simp [straighten_apply, halfSpacePoint, flatMap, hsin, hcos, ← hr, hz, hlam]
  rw [Real.sqrt_div' _ (by nlinarith [hl.1, hl.2]), ← hz,
    show r ^ 2 - (r * lowSine u) ^ 2 = r ^ 2 * (1 - lowSine u ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
  ring

lemma flattenedEmbedding_one :
    flattenedEmbedding 1 = layerMap isLayer_collar ∘ Prod.map halfPlaneMap id := funext fun x => by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [flattenedEmbedding, flatMap, flatCurvature, flatHeight, levelHeight, layerMap, layerSpace,
      halfPlaneMap, halfPlaneCoordinates, discToSpace,
      smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_sq (exp_pos _).le]
  ring

/-! ### The skeins of the handlebody -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the empty link. -/
def handlebodyVacuum : SkeinModule upperOrientation R A :=
  SkeinModule.mk upperOrientation R A (FramedLink.emptyLink _ _)

lemma collarUnion_handlebodyVacuum (u : SkeinAlgebra planarOrientation R A) :
    collarUnion R A u (handlebodyVacuum R A) = SkeinModule.map R A
      (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
      (isOrientationPreserving_layerMap _) (u : SkeinModule _ R A) := by
  induction u using SkeinAlgebra.induction_on with
  | h0 =>
    rw [map_zero, LinearMap.zero_apply]
    exact (map_zero _).symm
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb]
    exact (map_add _ _ _).symm
  | hmk r L =>
    rw [map_smul, LinearMap.smul_apply, handlebodyVacuum, collarUnion_mk]
    refine Eq.trans (congrArg _ ?_) (map_smul _ _ _).symm
    refine (SkeinModule.mk_eq_mk_of_isIsotopic ?_).trans (SkeinModule.map_mk ..).symm
    refine .symm _ _ (FramedLink.isIsotopic_of_band_eq
      (L := L.map (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
        (isOrientationPreserving_layerMap _).injective_mfderiv)
      (finCongr (Nat.add_zero _).symm) fun i => ?_)
    refine Eq.trans ?_ (Fin.append_left (n := 0) (L.map (contMDiff_layerMap isLayer_collar)
      (injective_layerMap _) (isOrientationPreserving_layerMap _).injective_mfderiv).band
      ((FramedLink.emptyLink (𝓡 3) upperHandlebody).map (contMDiff_heightMap isHeightMap_pushHeight)
        (injective_heightMap _) (isOrientationPreserving_heightMap _).injective_mfderiv).band i)
    exact congrArg (Fin.append _ _) (Fin.ext rfl)

/-- A skein of the thickened twice-punctured disc in the handlebody is its image in the half plane
acting on the empty skein. -/
theorem map_handlebodyEmbedding_eq
    (v : SkeinAlgebra Skein.TwicePuncturedDisc.orientation R A) :
    SkeinModule.map R A contMDiff_handlebodyEmbedding injective_handlebodyEmbedding
        isOrientationPreserving_handlebodyEmbedding (v : SkeinModule _ R A) =
      collarUnion R A (SkeinAlgebra.inducedMap R A contMDiff_halfPlaneMap injective_halfPlaneMap
        isOrientationPreserving_halfPlaneMap v) (handlebodyVacuum R A) := by
  rw [collarUnion_handlebodyVacuum]
  induction v using SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]; exact map_zero _
  | hadd a b ha hb =>
    rw [map_add]
    exact (map_add _ _ _).trans ((congrArg₂ _ ha hb).trans (map_add _ _ _).symm)
  | hmk r L =>
    rw [map_smul, SkeinAlgebra.inducedMap_mk]
    refine (map_smul _ _ _).trans ((congrArg _ ?_).trans (map_smul _ _ _).symm)
    refine (SkeinModule.map_mk ..).trans
      (((SkeinModule.mk_eq_mk_of_isIsotopic ?_)).trans (SkeinModule.map_mk ..).symm)
    have hp := contMDiff_pressedEmbedding_family.comp
      ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
    have hf := contMDiff_flattenedEmbedding_family.comp
      ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
    have h₁ := L.isotopyStep_map_family (g := pressedEmbedding) contMDiff_pressedEmbedding_family
      injective_pressedEmbedding injective_mfderiv_pressedEmbedding pressedEmbedding_zero rfl
      contMDiff_handlebodyEmbedding hp injective_handlebodyEmbedding
      (injective_pressedEmbedding 1) isOrientationPreserving_handlebodyEmbedding.injective_mfderiv
      (injective_mfderiv_pressedEmbedding 1)
    have h₂ := L.isotopyStep_map_family (g := flattenedEmbedding)
      contMDiff_flattenedEmbedding_family injective_flattenedEmbedding
      injective_mfderiv_flattenedEmbedding pressedEmbedding_one.symm rfl hp hf
      (injective_pressedEmbedding 1) (injective_flattenedEmbedding 1)
      (injective_mfderiv_pressedEmbedding 1) (injective_mfderiv_flattenedEmbedding 1)
    refine .trans _ _ _ (.rel _ _ h₁) (.trans _ _ _ (.rel _ _ h₂)
      (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_))
    show tangentMap _ _ (layerMap isLayer_collar)
        (tangentMap _ _ (Prod.map halfPlaneMap id) (L.band i t)) =
      tangentMap _ _ (flattenedEmbedding 1) (L.band i t)
    rw [flattenedEmbedding_one]
    exact (tangentMap_comp_at _ ((contMDiff_layerMap _).mdifferentiableAt (by simp))
      ((Skein.contMDiff_thicken contMDiff_halfPlaneMap).mdifferentiableAt (by simp))).symm

/-- Every skein of the handlebody is one of the half plane acting on the empty skein. -/
theorem exists_collarAction_empty_eq (x : SkeinModule upperOrientation R A) :
    ∃ v : SkeinAlgebra Skein.TwicePuncturedDisc.orientation R A,
      collarAction R A (MulOpposite.op (SkeinAlgebra.inducedMap R A contMDiff_halfPlaneMap
        injective_halfPlaneMap isOrientationPreserving_halfPlaneMap v))
        (handlebodyVacuum R A) = x := by
  suffices h : Surjective (SkeinModule.map R A contMDiff_handlebodyEmbedding
      injective_handlebodyEmbedding isOrientationPreserving_handlebodyEmbedding) by
    obtain ⟨v, rfl⟩ := h x
    exact ⟨v, (collarAction_apply ..).trans (map_handlebodyEmbedding_eq R A v).symm⟩
  intro x
  induction x using SkeinModule.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hadd u v hu hv =>
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a + b, map_add _ _ _⟩
  | hmk r L =>
    obtain ⟨L', h⟩ := FramedLink.exists_map_eq contMDiff_handlebodyEmbedding
      injective_handlebodyEmbedding
      (fun y => (isOrientationPreserving_handlebodyEmbedding y).bijective) L
      (fun y _ => surjective_handlebodyEmbedding y)
    exact ⟨r • SkeinModule.mk _ R A L', by rw [map_smul, SkeinModule.map_mk, h]⟩

end Canon.PlatModel

end
