import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CriticalBox
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The arcs of a pushed saddle

Inside the square of a saddle `u² - v²` pushed up by `δ` times the bump, the levels near the old
critical one are two graphs over the first axis, one above it and one below. Each is parametrised
positively, the level first and the value second.

## Main definitions

* `saddleRadicand a δ`: the square of the height of the two graphs.
* `saddleArc a δ e`: the parametrisation of the graph on the side of sign `e`.

## Main results

* `signedSquares_saddleArc`: the arcs lie on their levels.
* `exists_saddleArc_eq`: in the window there is nothing else on these levels.
* `isLocalDiffeomorphAt_saddleArc`: the parametrisations are positive local diffeomorphisms.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- The square of the height of the level `u² - v² + δ b = s` over `u`, the bump being `b`. -/
def saddleRadicand (a δ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + δ * narrowBump a p.1 - p.2

/-- The level `s` over `u` on the side of sign `e`, the parameter running against `e` on the
first axis. -/
def saddleArc (a δ e : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(e * p.1), e * Real.sqrt (saddleRadicand a δ p))

/-- The inverse of an arc: the parameter and the value. -/
def saddleArcCoord (a δ e : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-(e * q.1), q.1 ^ 2 + δ * narrowBump a q.1 - q.2 ^ 2)

theorem narrowBump_neg (a u : ℝ) : narrowBump a (-u) = narrowBump a u := by
  simp [narrowBump]

/-- The parameters of the arcs. -/
def arcDomain (a η : ℝ) : Set (ℝ × ℝ) := Ioo (-(5 * a)) (5 * a) ×ˢ Ioo (-η) η

theorem isOpen_arcDomain (a η : ℝ) : IsOpen (arcDomain a η) := isOpen_Ioo.prod isOpen_Ioo

variable {a δ η : ℝ}

/-- Beyond the bump the arcs do not see `δ`. -/
theorem saddleArc_eq_of_le (ha : 0 < a) {e : ℝ} {p : ℝ × ℝ} (h : 4 * a ^ 2 ≤ p.1 ^ 2) :
    saddleArc a δ e p = (-(e * p.1), e * Real.sqrt (p.1 ^ 2 - p.2)) := by
  simp [saddleArc, saddleRadicand, narrowBump_eq_zero ha h]

variable (ha : 0 < a) (hη : η ≤ δ / 2) (hδ : 0 < δ) (hδa : δ ≤ a ^ 2)

include ha hη hδ hδa in
theorem saddleRadicand_mem {p : ℝ × ℝ} (hp : p ∈ arcDomain a η) :
    saddleRadicand a δ p ∈ Ioo 0 (27 * a ^ 2) := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hp
  obtain ⟨b₀, b₁⟩ := narrowBump_mem (a := a) p.1
  have hu : p.1 ^ 2 < 25 * a ^ 2 := by nlinarith
  refine ⟨?_, by rw [saddleRadicand]; nlinarith⟩
  rw [saddleRadicand]
  rcases le_or_gt (p.1 ^ 2) (a ^ 2) with h | h
  · rw [narrowBump_eq_one ha h]; nlinarith [sq_nonneg p.1]
  · nlinarith

include ha hη hδ hδa in
theorem saddleArc_mem {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ} (hp : p ∈ arcDomain a η) :
    saddleArc a δ e p ∈ Metric.ball (0 : ℝ × ℝ) (10 * a) := by
  obtain ⟨h₁, h₂⟩ := saddleRadicand_mem ha hη hδ hδa hp
  obtain ⟨⟨h₃, h₄⟩, -⟩ := hp
  rw [mem_square_iff]
  have habs : ∀ x : ℝ, |e * x| = |x| := fun x => by rcases he with rfl | rfl <;> simp
  simp only [saddleArc, abs_neg, habs]
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' (by linarith)]
  nlinarith

include ha hη hδ hδa in
/-- An arc lies on its level of the pushed saddle. -/
theorem signedSquares_saddleArc {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ}
    (hp : p ∈ arcDomain a η) :
    signedSquares 1 (-1) (saddleArc a δ e p) + δ * boxBump a (saddleArc a δ e p) = p.2 := by
  obtain ⟨h₁, h₂⟩ := saddleRadicand_mem ha hη hδ hδa hp
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hu : (-(e * p.1)) ^ 2 = p.1 ^ 2 := by rw [neg_sq, mul_pow, he2, one_mul]
  have hv : (e * Real.sqrt (saddleRadicand a δ p)) ^ 2 = saddleRadicand a δ p := by
    rw [mul_pow, he2, one_mul, Real.sq_sqrt h₁.le]
  have hb : narrowBump a (-(e * p.1)) = narrowBump a p.1 := by
    rw [narrowBump_neg]
    rcases he with rfl | rfl <;> simp [narrowBump_neg]
  have hw : δ * boxBump a (saddleArc a δ e p) = δ * narrowBump a p.1 := by
    simp only [boxBump, saddleArc, hb]
    rcases le_or_gt (4 * a ^ 2) (p.1 ^ 2) with h | h
    · simp [narrowBump_eq_zero ha h]
    · rw [wideBump_eq_one ha, mul_one]
      rw [hv, saddleRadicand]
      obtain ⟨-, h₃, h₄⟩ := hp
      nlinarith [(narrowBump_mem (a := a) p.1).2]
  rw [hw, signedSquares]
  simp only [saddleArc]
  rw [hu, hv, saddleRadicand]
  ring

include ha hη hδ hδa in
theorem saddleArcCoord_saddleArc {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ}
    (hp : p ∈ arcDomain a η) : saddleArcCoord a δ e (saddleArc a δ e p) = p := by
  obtain ⟨h₁, -⟩ := saddleRadicand_mem ha hη hδ hδa hp
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hb : narrowBump a (-(e * p.1)) = narrowBump a p.1 := by
    rw [narrowBump_neg]
    rcases he with rfl | rfl <;> simp [narrowBump_neg]
  refine Prod.ext ?_ ?_
  · simp only [saddleArcCoord, saddleArc]
    linear_combination p.1 * he2
  · simp only [saddleArcCoord, saddleArc, hb]
    rw [mul_pow, he2, one_mul, Real.sq_sqrt h₁.le, neg_sq, mul_pow, he2, one_mul, saddleRadicand]
    ring

include ha hη hδ hδa in
/-- The two arcs are disjoint. -/
theorem saddleArc_ne {p p' : ℝ × ℝ} (hp : p ∈ arcDomain a η) (hp' : p' ∈ arcDomain a η) :
    saddleArc a δ 1 p ≠ saddleArc a δ (-1) p' := fun h => by
  have h₁ := Real.sqrt_pos.2 (saddleRadicand_mem ha hη hδ hδa hp).1
  have h₂ := Real.sqrt_pos.2 (saddleRadicand_mem ha hη hδ hδa hp').1
  have := congrArg Prod.snd h
  simp only [saddleArc, one_mul, neg_mul] at this
  linarith

include ha hη hδ hδa in
/-- The levels near the old critical one meet the window only in the arcs. -/
theorem exists_saddleArc_eq {q : ℝ × ℝ} {s : ℝ} (hs : s ∈ Ioo (-η) η) (h₁ : |q.1| < 3 * a)
    (h : signedSquares 1 (-1) q + δ * boxBump a q = s) :
    ∃ e u : ℝ, (e = 1 ∨ e = -1) ∧ |u| < 3 * a ∧ q = saddleArc a δ e (u, s) := by
  obtain ⟨hs₁, hs₂⟩ := hs
  have hu : q.1 ^ 2 < 9 * a ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 h₁).1 (abs_lt.1 h₁).2
    linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]
  simp only [signedSquares, boxBump] at h
  obtain ⟨b₀, b₁⟩ := narrowBump_mem (a := a) q.1
  obtain ⟨c₀, c₁⟩ := wideBump_mem (a := a) q.2
  have hv : q.2 ^ 2 ≤ 12 * a ^ 2 := by
    by_contra! hcon
    nlinarith [mul_le_one₀ b₁ c₀ c₁, mul_nonneg b₀ c₀]
  rw [wideBump_eq_one ha hv, mul_one] at h
  have hR : ∀ e : ℝ, e = 1 ∨ e = -1 → saddleRadicand a δ (-(e * q.1), s) = q.2 ^ 2 := fun e he => by
    have hb : narrowBump a (-(e * q.1)) = narrowBump a q.1 := by
      rw [narrowBump_neg]
      rcases he with rfl | rfl <;> simp [narrowBump_neg]
    simp only [saddleRadicand, hb]
    rcases he with rfl | rfl <;> nlinarith
  rcases le_or_gt 0 q.2 with hq | hq
  · refine ⟨1, -q.1, .inl rfl, by rwa [abs_neg], ?_⟩
    have := hR 1 (.inl rfl)
    simp only [one_mul] at this
    simp [saddleArc, this, Real.sqrt_sq hq]
  · refine ⟨-1, q.1, .inr rfl, h₁, ?_⟩
    have := hR (-1) (.inr rfl)
    simp only [neg_mul, one_mul, neg_neg] at this
    simp [saddleArc, this, Real.sqrt_sq_eq_abs, abs_of_neg hq]

theorem contDiff_saddleArcCoord (a δ e : ℝ) : ContDiff ℝ ∞ (saddleArcCoord a δ e) :=
  (contDiff_const.mul contDiff_fst).neg.prodMk
    (((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_narrowBump.comp contDiff_fst))).sub
      (contDiff_snd.pow 2))

include ha hη hδ hδa in
theorem contDiffAt_saddleArc {e : ℝ} {p : ℝ × ℝ} (hp : p ∈ arcDomain a η) :
    ContDiffAt ℝ ∞ (saddleArc a δ e) p := by
  have hR : ContDiff ℝ ∞ (saddleRadicand a δ) :=
    ((contDiff_fst.pow 2).add
      (contDiff_const.mul (contDiff_narrowBump.comp contDiff_fst))).sub contDiff_snd
  exact ((contDiff_const.mul contDiff_fst).neg.contDiffAt).prodMk (contDiffAt_const.mul
    ((Real.contDiffAt_sqrt (saddleRadicand_mem ha hη hδ hδa hp).1.ne').comp p hR.contDiffAt))

include ha hη hδ hδa in
/-- Each parametrisation of an arc is a positive local diffeomorphism of the plane. -/
theorem isLocalDiffeomorphAt_saddleArc {e : ℝ} (he : e = 1 ∨ e = -1) {p : ℝ × ℝ}
    (hp : p ∈ arcDomain a η) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (saddleArc a δ e) p ∧
      PreservesOrientationAt planeOrientation planeOrientation (saddleArc a δ e) p := by
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨L, hL, hLd⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivAt (saddleArc a δ e) L p ∧ 0 < LinearMap.det L.toLinearMap := by
    have hT := (contDiffAt_saddleArc (e := e) ha hη hδ hδa hp).differentiableAt (by simp)
    refine ⟨_, hT.hasFDerivAt, ?_⟩
    set q := saddleArc a δ e p
    have hv : 0 < e * q.2 := by
      show 0 < e * (e * Real.sqrt _)
      rw [← mul_assoc, he2, one_mul]
      exact Real.sqrt_pos.2 (saddleRadicand_mem ha hη hδ hδa hp).1
    have hG := ((contDiff_saddleArcCoord a δ e).differentiable (by simp) q).hasFDerivAt
    have hid : (fderiv ℝ (saddleArcCoord a δ e) q).comp (fderiv ℝ (saddleArc a δ e) p) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      (hG.comp p hT.hasFDerivAt).unique ((hasFDerivAt_id p).congr_of_eventuallyEq
        (show saddleArcCoord a δ e ∘ saddleArc a δ e =ᶠ[𝓝 p] id from
          eventually_of_mem ((isOpen_arcDomain a η).mem_nhds hp)
            fun v hv => saddleArcCoord_saddleArc ha hη hδ hδa he hv))
    have hdet : 0 < LinearMap.det (fderiv ℝ (saddleArcCoord a δ e) q).toLinearMap := by
      have hn := ((contDiff_narrowBump (a := a)).differentiable (by simp) q.1).hasDerivAt
      have hd₁ : HasFDerivAt (saddleArcCoord a δ e)
          ((-(e • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
            ((2 * q.1 + δ * deriv (narrowBump a) q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (-(2 * q.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        refine ((hasFDerivAt_fst.const_mul e).neg).prodMk ?_
        refine ((((hasDerivAt_pow 2 q.1).comp_hasFDerivAt q hasFDerivAt_fst).add
          ((hn.const_mul δ).comp_hasFDerivAt q hasFDerivAt_fst)).sub
          ((hasDerivAt_pow 2 q.2).comp_hasFDerivAt q hasFDerivAt_snd)).congr_fderiv ?_
        ext <;> simp
      rw [hd₁.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
      linarith
    have hid' : (fderiv ℝ (saddleArcCoord a δ e) q).toLinearMap ∘ₗ
        (fderiv ℝ (saddleArc a δ e) p).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hid
    have := congrArg LinearMap.det hid'
    rw [LinearMap.det_comp, LinearMap.det_id] at this
    exact (mul_pos_iff_of_pos_left hdet).1 (one_pos.trans_eq this.symm)
  have hdiff : ∀ v, differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (saddleArc a δ e) v = fderiv ℝ (saddleArc a δ e) v := fun v => by
    rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  refine ⟨?_, ?_⟩
  · refine isLocalDiffeomorphAt_of_injOn (isOpen_arcDomain a η) ?_ ?_ ?_ hp
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact fun v hv =>
        ((contDiffAt_saddleArc ha hη hδ hδa hv).contMDiffAt).contMDiffWithinAt
    · exact fun v hv w hw h => by
        rw [← saddleArcCoord_saddleArc ha hη hδ hδa he hv, h,
          saddleArcCoord_saddleArc ha hη hδ hδa he hw]
    · intro v hv
      have hT := (contDiffAt_saddleArc (e := e) ha hη hδ hδa hv).differentiableAt (by simp)
      have hG := ((contDiff_saddleArcCoord a δ e).differentiable (by simp)
        (saddleArc a δ e v)).hasFDerivAt
      have hid := (hG.comp v hT.hasFDerivAt).unique ((hasFDerivAt_id v).congr_of_eventuallyEq
        (show saddleArcCoord a δ e ∘ saddleArc a δ e =ᶠ[𝓝 v] id from
          eventually_of_mem ((isOpen_arcDomain a η).mem_nhds hv)
            fun w hw => saddleArcCoord_saddleArc ha hη hδ hδa he hw))
      have hinj : Injective (fderiv ℝ (saddleArc a δ e) v).toLinearMap :=
        LeftInverse.injective (g := fderiv ℝ (saddleArcCoord a δ e) (saddleArc a δ e v))
          fun x => DFunLike.congr_fun hid x
      have hb : Bijective (fderiv ℝ (saddleArc a δ e) v) :=
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      rw [← hdiff v] at hb
      exact hb
  · unfold PreservesOrientationAt
    rw [hdiff p, hL.fderiv]
    show PreservesOrientation L.toLinearMap (planeOrientation.orient p)
      (planeOrientation.orient p)
    exact (preservesOrientation_self_iff_det_pos _ _).2 hLd

end Canon.TQFT
