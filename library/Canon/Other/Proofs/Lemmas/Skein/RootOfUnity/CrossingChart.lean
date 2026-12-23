import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TubeMoves
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A ball through the core in the coordinates of the tube

A ball whose second axis runs along the core of a tube is, near its centre and in the plane of
the first and third axes, a map to the coordinates of the tube whose disc part is to first order
a real linear isomorphism.

## Main definitions

* `Canon.SolidTorus.levelPoint`, `Canon.SolidTorus.IsCrossingChart`

## Main results

* `Canon.SolidTorus.exists_isCrossingChart`
* `Canon.SolidTorus.IsCrossingChart.exists_linear_bound`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon.SolidTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {τ : Circle × ℂ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The point of the box at the place `q.1` of the first axis and the height `q.2`. -/
def levelPoint (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[q.1, 0, q.2]

lemma contDiff_levelPoint : ContDiff ℝ ∞ levelPoint :=
  contDiff_euclidean.2 fun k => by fin_cases k <;> simp [levelPoint] <;> fun_prop

/-- The real linear map that sends the first unit to `1` and the second to `a`. -/
def planeMap (a : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a

@[simp] lemma planeMap_apply (a : ℂ) (q : ℝ × ℝ) : planeMap a q = q.1 + q.2 * a := by
  simp [planeMap]

variable (I) in
/-- A plane of a ball in the coordinates of the tube: the disc part is to first order `w` times
the linear map that sends the first unit to `1` and the second to `a`. -/
structure IsCrossingChart (τ : Circle × ℂ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (ψ : ℝ × ℝ → ℝ × ℂ) (w a : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  scale_ne_zero : w ≠ 0
  im_ne_zero : a.im ≠ 0
  smooth : ∀ q, ‖q‖ < δ → ContDiffAt ℝ ∞ ψ q
  point : ∀ q, ‖q‖ < δ → τ (cover (ψ q)) = φ (levelPoint q)
  frame : ∀ q, ‖q‖ < δ → tangentMap (𝓡 3) I φ ⟨levelPoint q, Skein.vertical⟩ =
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (ψ q) (fderiv ℝ ψ q (0, 1)))
  zero : (ψ 0).2 = 0
  deriv_zero : ∀ p, fderiv ℝ (fun q => (ψ q).2 / w) 0 p = planeMap a p

variable (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ τ) (hi : Injective τ)
  (hb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ p))
  (hφ : ContMDiff (𝓡 3) I ∞ φ) (hφd : ∀ p, Bijective (mfderiv (𝓡 3) I φ p))

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
include hτ hi hb hφ hφd in
/-- A ball whose second axis runs along the core has such coordinates. -/
theorem exists_isCrossingChart (hcore : ∀ y : ℝ, |y| < 1 →
      φ (EuclideanSpace.single 1 y) ∈ range fun u : Circle => τ (u, 0)) :
    ∃ ψ w a δ, IsCrossingChart I τ φ ψ w a δ := by
  obtain ⟨u₀, hu₀⟩ := hcore 0 (by simp)
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  rw [show (EuclideanSpace.single 1 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 by
    ext k; simp] at hu₀
  -- the inverse of the cover of the tube near the centre
  set P : ℝ × ℂ → M := τ ∘ cover with hPdef
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ P := hτ.comp contMDiff_cover
  have hPd : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) I P q) := fun q => by
    rw [hPdef, mfderiv_comp q (hτ.mdifferentiableAt (by simp))
      (contMDiff_cover.mdifferentiableAt (by simp))]
    exact (hb _).comp (bijective_differential_cover q)
  set U : Set (ℝ × ℂ) := Ioo (θ₀ - 1) (θ₀ + 1) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hinj : InjOn P U := fun p hp q hq e => by
    obtain ⟨m, hm⟩ := cover_eq_iff.1 (hi e)
    have h1 : |(m : ℝ) * (2 * Real.pi)| < 2 := by
      have : p.1 = q.1 + m * (2 * Real.pi) := congrArg Prod.fst hm
      rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    have hm0 : m = 0 := by
      by_contra h
      have h2 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.pi_gt_three]
    rw [hm, hm0]
    ext <;> simp
  have hθ : ((θ₀, 0) : ℝ × ℂ) ∈ U := ⟨⟨by simp, by simp⟩, trivial⟩
  have hinv := fun q (hq : q ∈ U) =>
    map_nhds_and_contMDiffAt_invFunOn hU hP.contMDiffOn hinj hq (hPd q)
  have hP0 : P (θ₀, 0) = φ 0 := by simp [hPdef, cover, ← hu₀]
  set Q : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := invFunOn P U ∘ φ
  -- near the centre the inverse is defined
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1
    (hφ.continuous.continuousAt.eventually_mem (show P '' U ∈ 𝓝 (φ 0) by
      rw [← hP0, ← (hinv _ hθ).1]; exact image_mem_map (hU.mem_nhds hθ)))
  have hQ : ∀ p, ‖p‖ < δ₁ → Q p ∈ U ∧ P (Q p) = φ p := fun p hp => by
    obtain ⟨q, hq, e⟩ := hball (by rwa [dist_zero_right] : dist p 0 < δ₁)
    exact ⟨invFunOn_mem ⟨q, hq, e⟩, invFunOn_eq ⟨q, hq, e⟩⟩
  have hQs : ∀ p, ‖p‖ < δ₁ → ContDiffAt ℝ ∞ Q p := fun p hp => by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp p ?_ (hφ p))
    rw [← (hQ p hp).2]
    exact (hinv _ (hQ p hp).1).2
  have hQ0 : Q 0 = (θ₀, 0) := by
    show invFunOn P U (φ 0) = _
    exact hinj ((hQ 0 (by simpa using hδ₁)).1) hθ ((hQ 0 (by simpa using hδ₁)).2.trans hP0.symm)
  have htan : ∀ p v, ‖p‖ < δ₁ → tangentMap (𝓡 3) I φ ⟨p, v⟩ =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I τ (coverPoint (Q p) (fderiv ℝ Q p v)) := fun p v hp => by
    have hev : φ =ᶠ[𝓝 p] P ∘ Q := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hp] with x hx
      exact (hQ x hx).2.symm
    rw [tangentMap_coverPoint hτ]
    refine Bundle.TotalSpace.ext (hQ p hp).2.symm (heq_of_eq ?_)
    have h := mfderiv_comp p (hP.mdifferentiableAt (by simp))
      (((hQs p hp).differentiableAt (by simp)).mdifferentiableAt)
    rw [← hev.mfderiv_eq, mfderiv_eq_fderiv] at h
    exact congrArg (fun f => f v) h
  set D := fderiv ℝ Q 0
  have hD : Injective D := fun u v e => by
    refine (hφd 0).injective ?_
    have hu := htan 0 u (by simpa using hδ₁)
    have hv := htan 0 v (by simpa using hδ₁)
    rw [show fderiv ℝ Q 0 u = fderiv ℝ Q 0 v from e, ← hv] at hu
    exact eq_of_heq (Bundle.TotalSpace.mk.inj hu).2
  -- the second axis has no disc part
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hzero : ∀ᶠ y : ℝ in 𝓝 0, (Q (y • e₁)).2 = 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ₁ one_pos)] with y hy
    rw [mem_ball_zero_iff, lt_min_iff] at hy
    have he : y • e₁ = EuclideanSpace.single 1 y := by ext k; simp [e₁]
    obtain ⟨u, hu⟩ := hcore y hy.2
    have h := (hQ (y • e₁) (by simpa [e₁, norm_smul] using hy.1)).2
    rw [he, ← hu] at h
    rw [he]
    exact congrArg Prod.snd (hi h)
  have hDe : (D e₁).2 = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => (Q (y • e₁)).2) (D e₁).2 0 := by
      have hs : HasDerivAt (fun y : ℝ => y • e₁) e₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁
      have hQd : HasFDerivAt Q D ((0 : ℝ) • e₁) := by
        rw [zero_smul]
        exact ((hQs 0 (by simpa using hδ₁)).differentiableAt (by simp)).hasFDerivAt
      exact ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hQd.comp_hasDerivAt (0 : ℝ) hs))
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  have hDe1 : (D e₁).1 ≠ 0 := fun h => by
    have h2 := hD ((Prod.ext h hDe : D e₁ = 0).trans (map_zero D).symm)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
    simp [e₁] at this
  set w := (D (levelPoint (1, 0))).2
  set v := (D (levelPoint (0, 1))).2
  have hindep : ∀ x h : ℝ, (x : ℂ) * w + (h : ℂ) * v = 0 → x = 0 ∧ h = 0 := fun x h e => by
    set u := D (x • levelPoint (1, 0) + h • levelPoint (0, 1))
    have hu : u.2 = 0 := by
      simpa [u, w, v, map_add, map_smul, Complex.real_smul] using e
    have := hD (a₁ := x • levelPoint (1, 0) + h • levelPoint (0, 1))
      (a₂ := (u.1 / (D e₁).1) • e₁) (by
        rw [map_smul]
        refine Prod.ext ?_ ?_
        · show u.1 = u.1 / (D e₁).1 * (D e₁).1
          rw [div_mul_cancel₀ _ hDe1]
        · show u.2 = (u.1 / (D e₁).1) • (D e₁).2
          rw [hu, hDe, smul_zero])
    exact ⟨by simpa [levelPoint, e₁] using congrArg (fun p => p 0) this,
      by simpa [levelPoint, e₁] using congrArg (fun p => p 2) this⟩
  have hw : w ≠ 0 := fun h => one_ne_zero (hindep 1 0 (by simp [h])).1
  have ha : (v / w).im ≠ 0 := fun h => by
    have e : v = ((v / w).re : ℂ) * w := by
      rw [show ((v / w).re : ℂ) = v / w from Complex.ext (by simp) (by simp [h]),
        div_mul_cancel₀ v hw]
    exact one_ne_zero (hindep (-(v / w).re) 1 (by push_cast; rw [one_mul]; nth_rw 2 [e]; ring)).2
  have hlev : ∀ q : ℝ × ℝ, ‖q‖ < δ₁ / 2 → ‖levelPoint q‖ < δ₁ := fun q hq => by
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hδ₁, Fin.sum_univ_three]
    have h1 := (norm_fst_le q).trans_lt hq
    have h2 := (norm_snd_le q).trans_lt hq
    have h3 : ‖q.1‖ ^ 2 ≤ (δ₁ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1.le 2
    have h4 : ‖q.2‖ ^ 2 ≤ (δ₁ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    simp [levelPoint] at h3 h4 ⊢
    nlinarith
  have hlin : IsLinearMap ℝ levelPoint :=
    ⟨fun p q => by ext k; fin_cases k <;> simp [levelPoint],
      fun c q => by ext k; fin_cases k <;> simp [levelPoint]⟩
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap hlin.mk'
  have hψd : ∀ q, ‖q‖ < δ₁ / 2 → HasFDerivAt (fun q => Q (levelPoint q))
      ((fderiv ℝ Q (levelPoint q)).comp L) q := fun q hq =>
    ((hQs _ (hlev q hq)).differentiableAt (by simp)).hasFDerivAt.comp q L.hasFDerivAt
  refine ⟨fun q => Q (levelPoint q), w, v / w, δ₁ / 2, half_pos hδ₁, hw, ha,
    fun q hq => (hQs _ (hlev q hq)).comp q contDiff_levelPoint.contDiffAt,
    fun q hq => (hQ _ (hlev q hq)).2, fun q hq => ?_, ?_, fun p => ?_⟩
  · refine (htan _ Skein.vertical (hlev q hq)).trans ?_
    rw [(hψd q hq).fderiv]
    rw [ContinuousLinearMap.comp_apply, show L (0, 1) = Skein.vertical from by
      show levelPoint (0, 1) = _
      ext k
      fin_cases k <;> simp [Skein.vertical, levelPoint]]
  · show (Q (levelPoint 0)).2 = 0
    rw [show levelPoint 0 = L 0 from rfl, map_zero, hQ0]
  · have h0 := hψd 0 (by simpa using half_pos hδ₁)
    have hz : HasFDerivAt (fun q : ℝ × ℝ => (Q (levelPoint q)).2 / w)
        ((w⁻¹ : ℂ) • ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
          ((fderiv ℝ Q (levelPoint 0)).comp L))) 0 := by
      have := ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (0 : ℝ × ℝ) h0).const_smul
        (w⁻¹ : ℂ)
      exact this.congr_of_eventuallyEq (.of_forall fun q => by simp [div_eq_inv_mul])
    rw [hz.fderiv]
    have hp : L p = p.1 • levelPoint (1, 0) + p.2 • levelPoint (0, 1) := by
      show levelPoint p = _
      ext k
      fin_cases k <;> simp [levelPoint]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [hp, show levelPoint 0 = (0 : EuclideanSpace ℝ (Fin 3)) from map_zero L]
    show w⁻¹ * (D (p.1 • levelPoint (1, 0) + p.2 • levelPoint (0, 1))).2 = _
    simp [map_add, map_smul, Complex.real_smul, w, v]
    field_simp [show (D (levelPoint (1, 0))).2 ≠ 0 from hw]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- Near the centre the disc part and its differential are close to the linear map. -/
theorem IsCrossingChart.exists_linear_bound {ψ : ℝ × ℝ → ℝ × ℂ} {w a : ℂ} {δ : ℝ}
    (h : IsCrossingChart I τ φ ψ w a δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r ≤ δ ∧ ∀ q, ‖q‖ < r →
      ‖(ψ q).2 / w - planeMap a q‖ ≤ ε * ‖q‖ ∧
      ∀ p, ‖fderiv ℝ (fun q => (ψ q).2 / w) q p - planeMap a p‖ ≤ ε * ‖p‖ := by
  set f : ℝ × ℝ → ℂ := fun q => (ψ q).2 / w
  have hs : ∀ q, ‖q‖ < δ → ContDiffAt ℝ ∞ f q := fun q hq => (h.smooth q hq).snd.div_const w
  have h0 : fderiv ℝ f 0 = planeMap a := ContinuousLinearMap.ext h.deriv_zero
  have hc : ContinuousAt (fderiv ℝ f) 0 :=
    ((hs 0 (by simpa using h.pos)).fderiv_right (m := ∞) le_rfl).continuousAt
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨min r δ, lt_min hr h.pos, min_le_right _ _, fun q hq => ⟨?_, fun p => ?_⟩⟩
  · have hd : ∀ x ∈ ball (0 : ℝ × ℝ) (min r δ), ‖fderiv ℝ f x - planeMap a‖ ≤ ε := fun x hx => by
      rw [mem_ball_zero_iff, lt_min_iff] at hx
      rw [← h0, ← dist_eq_norm]
      exact (hb (by simpa using hx.1)).le
    have := (convex_ball (0 : ℝ × ℝ) (min r δ)).norm_image_sub_le_of_norm_fderiv_le'
      (f := f) (fun x hx => (hs x (by
        rw [mem_ball_zero_iff, lt_min_iff] at hx; exact hx.2)).differentiableAt (by simp))
      hd (mem_ball_self (lt_min hr h.pos)) (mem_ball_zero_iff.2 hq)
    simpa [f, h.zero] using this
  · rw [← sub_apply, ← h0]
    refine ((fderiv ℝ f q - fderiv ℝ f 0).le_opNorm p).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg p))
    rw [← dist_eq_norm]
    exact (hb (by simpa using (lt_min_iff.1 hq).1)).le

end Canon.SolidTorus

end
