import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.TQFT.BHMV.Handlebody
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Pushing space outwards along the standard handlebodies

The union of standard handlebodies in space can be pushed slightly outwards by an isotopy of
space, so that afterwards only points of a compact subset land in it.
-/

noncomputable section

open Set Metric Filter
open scoped ContDiff Topology Manifold

namespace Canon

/-- The plane coordinate of a point of space. -/
def planeCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

lemma planeCoord_apply (p : EuclideanSpace ℝ (Fin 3)) : planeCoord p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [planeCoord]

lemma mem_standardHandlebodyUnion {genera : List ℕ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ standardHandlebodyUnion genera ↔ ∃ k : Fin genera.length,
      ‖planeCoord p‖ < 3 * genera.get k + 2 ∧
        (∀ i : Fin (genera.get k), 1 < ‖planeCoord p - 3 * ((i : ℂ) + 1)‖) ∧
          p 2 - 2 * k ∈ Ioo (0 : ℝ) 1 := by
  have hint : ∀ g : ℕ, interior (standardHandlebody g) =
      (ball (0 : ℂ) (3 * g + 2) \ ⋃ i : Fin g, closedBall (3 * ((i : ℂ) + 1)) 1) ×ˢ
        Ioo (0 : ℝ) 1 := fun g => by
    rw [standardHandlebody, interior_prod_eq, interior_Icc, discWithHoles, sdiff_eq,
      interior_inter, interior_closedBall (0 : ℂ) (by positivity : (3 * g + 2 : ℝ) ≠ 0),
      interior_compl, closure_iUnion_of_finite, sdiff_eq]
    simp [closure_ball]
  change p ∈ (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  simp only [standardHandlebodyUnion, TopologicalSpace.Opens.coe_mk, mem_iUnion, mem_preimage,
    standardHandlebodyInterior, hint,
    spaceToPlaneTimesLine]
  simp [planeCoord_apply, dist_eq_norm, and_assoc]

/-- A smooth plane field that points out of a disc with `g` holes along all its circles: it is
`z` outside the disc and `a - z` on the hole with centre `a`. -/
lemma exists_outwardField (g : ℕ) :
    ∃ w : ℂ → ℂ, ContDiff ℝ ∞ w ∧ (∀ z : ℂ, 3 * g + 2 ≤ ‖z‖ → w z = z) ∧
      ∀ (i : Fin g) (z : ℂ), ‖z - 3 * ((i : ℂ) + 1)‖ ≤ 1 → w z = 3 * ((i : ℂ) + 1) - z := by
  let a : Fin g → ℂ := fun i => 3 * ((i : ℂ) + 1)
  let B₀ : ContDiffBump (0 : ℂ) := ⟨3 * g + 1, 3 * g + 3 / 2, by positivity, by linarith⟩
  let B : ∀ i, ContDiffBump (a i) := fun i => ⟨1, 3 / 2, one_pos, by norm_num⟩
  have ha : ∀ i, ‖a i‖ ≤ 3 * g := fun i => by
    have : (i : ℕ) + 1 ≤ g := i.2
    have h : a i = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) := by simp [a]
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast Nat.mul_le_mul_left 3 this
  have hij : ∀ i j, i ≠ j → 3 ≤ ‖a i - a j‖ := fun i j h => by
    have h1 : a i - a j = ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) := by simp [a]; ring
    have hne : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne h)
    have h2 : (1 : ℝ) ≤ |(((i : ℕ) : ℤ) - (j : ℕ) : ℤ)| := by exact_mod_cast Int.one_le_abs hne
    push_cast at h2
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos three_pos]
    linarith
  refine ⟨fun z => (1 - B₀ z) • z + ∑ i, B i z • (a i - z), ?_, fun z hz => ?_, fun i z hz => ?_⟩
  · exact ((contDiff_const.sub B₀.contDiff).smul contDiff_id).add
      (ContDiff.sum fun i _ => (B i).contDiff.smul (contDiff_const.sub contDiff_id))
  · have h0 : B₀ z = 0 := B₀.zero_of_le_dist (by simp [B₀]; linarith)
    have hz' : ∀ i, B i z = 0 := fun i => (B i).zero_of_le_dist (by
      rw [dist_eq_norm]
      have := norm_sub_norm_le z (a i)
      have := ha i
      change (3 / 2 : ℝ) ≤ _
      linarith)
    simp [h0, hz']
  · have h0 : B₀ z = 1 := B₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      have := norm_le_norm_sub_add z (a i)
      have := ha i
      change ‖z‖ ≤ 3 * (g : ℝ) + 1
      linarith))
    have hi : B i z = 1 := (B i).one_of_mem_closedBall (mem_closedBall.2 (by rwa [dist_eq_norm]))
    have hj : ∀ j, j ≠ i → B j z = 0 := fun j hj => (B j).zero_of_le_dist (by
      rw [dist_eq_norm]
      change (3 / 2 : ℝ) ≤ _
      have h1 := norm_sub_le_norm_sub_add_norm_sub (a j) z (a i)
      have := hij j i hj
      rw [norm_sub_rev (a j) z] at h1
      linarith)
    dsimp only
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hj j hji]) (by simp)]
    simp [h0, hi, a]

/-- For a compact subset `C` of the standard handlebodies there is an isotopy of space that keeps
`C` inside them and after which only points of some compact subset land inside them. -/
theorem exists_handlebodyPush (genera : List ℕ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hCU : C ⊆ standardHandlebodyUnion genera) :
    ∃ (e : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (D : Set (standardHandlebodyUnion genera)),
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × _ => e p.1 p.2) ∧
      (∀ s, Function.Injective (e s)) ∧
      (∀ s p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e s) p)) ∧ e 0 = id ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (e 1) ∧
      (∀ s, ∀ p ∈ C, e s p ∈ standardHandlebodyUnion genera) ∧
      IsCompact D ∧ ∀ p, e 1 p ∈ standardHandlebodyUnion genera → p ∈ Subtype.val '' D := by
  choose w hw hwR hwa using exists_outwardField
  let n := genera.length
  let χ : ∀ k : Fin n, ContDiffBump (2 * (k : ℝ) + 1 / 2) := fun k =>
    ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let V₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    (∑ k, χ k (p 2) • (w (genera.get k) (planeCoord p)).re) • EuclideanSpace.single 0 (1 : ℝ) +
      (∑ k, χ k (p 2) • (w (genera.get k) (planeCoord p)).im) • EuclideanSpace.single 1 (1 : ℝ) -
      Real.cos (Real.pi * p 2) • EuclideanSpace.single 2 (1 : ℝ)
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ k : Fin n, {p | ‖planeCoord p‖ ≤ 3 * genera.get k +
      2 ∧
    (∀ i : Fin (genera.get k), 1 ≤ ‖planeCoord p - 3 * ((i : ℂ) + 1)‖) ∧
      p 2 - 2 * k ∈ Icc (0 : ℝ) 1}
  have hUQ : (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Q := fun p hp => by
    obtain ⟨k, h1, h2, h3⟩ := mem_standardHandlebodyUnion.1 hp
    exact mem_iUnion.2 ⟨k, h1.le, fun i => (h2 i).le, h3.1.le, h3.2.le⟩
  have hpc : Continuous planeCoord := planeCoord.continuous
  have hQc : IsClosed Q := isClosed_iUnion_of_finite fun k => by
    simp only [ofPred_and, ofPred_forall]
    refine (isClosed_le (continuous_norm.comp hpc) continuous_const).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_norm.comp (hpc.sub continuous_const))).inter ?_)
    exact isClosed_Icc.preimage (by fun_prop)
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 < B ∧ Q ⊆ closedBall 0 B := by
    refine ⟨∑ k : Fin n, (3 * (genera.get k : ℝ) + 3 + 2 * k) + 1, by positivity, fun p hp => ?_⟩
    obtain ⟨k, h1, -, h3, h4⟩ := mem_iUnion.1 hp
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    have hk := Finset.single_le_sum (f := fun k : Fin n => (3 * (genera.get k : ℝ) + 3 + 2 * k))
      (fun j _ => by positivity) (Finset.mem_univ k)
    have e : p 0 ^ 2 + p 1 ^ 2 = ‖planeCoord p‖ ^ 2 := by
      rw [planeCoord_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    refine ⟨by positivity, ?_⟩
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (planeCoord p), hk]
  let θ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨B + 1, B + 2, by linarith, by linarith⟩
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => θ p • V₀ p
  have hz2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hwk : ∀ k, ContDiff ℝ ∞ fun p => w (genera.get k) (planeCoord p) := fun k =>
    (hw _).comp planeCoord.contDiff
  have hv : ContDiff ℝ ∞ v :=
    θ.contDiff.smul ((((ContDiff.sum fun k _ => ((χ k).contDiff.comp hz2).smul
      (Complex.reCLM.contDiff.comp (hwk k))).smul contDiff_const).add
      ((ContDiff.sum fun k _ => ((χ k).contDiff.comp hz2).smul
      (Complex.imCLM.contDiff.comp (hwk k))).smul contDiff_const)).sub
      ((Real.contDiff_cos.comp (contDiff_const.mul hz2)).smul contDiff_const))
  have hvs : HasCompactSupport v := θ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hv.lipschitzWith_of_hasCompactSupport hvs (by simp)
  obtain ⟨M, hM⟩ := hvs.exists_bound_of_continuous hv.continuous
  obtain ⟨δ, hδ, hthick⟩ :=
      hC.exists_thickening_subset_open (standardHandlebodyUnion genera).isOpen hCU
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c * (max (K : ℝ) (max M (max Real.pi (max 1 (M / δ)))) +
      1) < 1 :=
    ⟨1 / (max (K : ℝ) (max M (max Real.pi (max 1 (M / δ)))) + 2), by positivity, by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith⟩
  have hmax : ∀ x, x ≤ max (K : ℝ) (max M (max Real.pi (max 1 (M / δ)))) → c * x < 1 := fun x hx =>
      by
    nlinarith
  have hcK : c * K < 1 := hmax _ (le_max_left _ _)
  have hcM : c * M < 1 := hmax _ ((le_max_left _ _).trans (le_max_right _ _))
  have hcπ : c * Real.pi < 1 :=
    hmax _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hc1 : c < 1 := by
    simpa using hmax 1 ((((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans
      (le_max_right _ _))
  have hcδ : c * M < δ := by
    have := hmax (M / δ) ((((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans
      (le_max_right _ _))
    rwa [← mul_div_assoc, div_lt_one hδ] at this
  let τ : ℝ → ℝ := fun s => Real.smoothTransition s * c
  have hτ : ∀ s, 0 ≤ τ s ∧ τ s ≤ c := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) hc0.le,
      mul_le_of_le_one_left hc0.le (Real.smoothTransition.le_one s)⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p => p + τ s • v p
  have he : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => e p.1 p.2 :=
    contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
      (hv.comp contDiff_snd))
  have hinj : ∀ s, Function.Injective (e s) := fun s p q hpq => by
    have h1 : p - q = τ s • (v q - v p) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add]; exact hpq.trans (add_comm _ _)
    have h2 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (hτ s).1, norm_sub_rev (v q)] at h2
    have h3 := mul_le_mul (hτ s).2 (hK.norm_sub_le p q) (norm_nonneg _) hc0.le
    rw [← h2] at h3
    have h4 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hd : ∀ s p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e s) p) := fun s p => by
    rw [mfderiv_eq_fderiv]
    have hf : HasFDerivAt (e s) (ContinuousLinearMap.id ℝ _ + τ s • fderiv ℝ v p) p :=
      (hasFDerivAt_id p).add ((hv.differentiable (by simp) p).hasFDerivAt.const_smul (τ s))
    show Function.Injective (fderiv ℝ (e s) p)
    rw [hf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    replace hx : x + τ s • fderiv ℝ v p x = 0 := hx
    have h1 : ‖x‖ = τ s * ‖fderiv ℝ v p x‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hx, norm_neg, norm_smul,
          Real.norm_of_nonneg (hτ s).1]
    have h2 : ‖fderiv ℝ v p x‖ ≤ K * ‖x‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _))
    have h3 := mul_le_mul (hτ s).2 h2 (norm_nonneg _) hc0.le
    rw [← h1] at h3
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
  have h0 : e 0 = id := funext fun p => by simp [e, τ]
  have h1 : τ 1 = c := by simp [τ]
  have hout : ∀ p, p ∉ standardHandlebodyUnion genera → e 1 p ∉ Q := fun p hp hq => by
    obtain ⟨k, hR, ha, hh⟩ := mem_iUnion.1 hq
    have hp1 : ‖p‖ ≤ B + 1 := by
      have := mem_closedBall_zero_iff.1 (hB hq)
      have := norm_le_norm_add_norm_sub' p (e 1 p)
      have hs : ‖p - e 1 p‖ ≤ c * M := by
        simp only [e, h1, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le]
        exact mul_le_mul_of_nonneg_left (hM p) hc0.le
      linarith
    have hθ : θ p = 1 := θ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp1)
    have h2 : e 1 p 2 = p 2 - c * Real.cos (Real.pi * p 2) := by
      simp [e, h1, v, hθ, V₀]; ring
    let η : ℝ → ℝ := fun h => h - c * Real.cos (Real.pi * h)
    have hη : StrictMono η := strictMono_of_hasDerivAt_pos
      (f' := fun h => 1 - c * (-Real.sin (Real.pi * h) * Real.pi))
      (fun h => (hasDerivAt_id h).sub
          ((((hasDerivAt_id h).const_mul Real.pi).cos.const_mul c).congr_deriv
        (by simp)))
      (fun h => by
        have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (Real.pi * h))
          (mul_pos hc0 Real.pi_pos).le
        nlinarith [neg_abs_le (Real.sin (Real.pi * h)), mul_pos hc0 Real.pi_pos])
    have hlo : η (2 * k) = 2 * k - c := by
      have : Real.pi * (2 * (k : ℝ)) = ((k : ℕ) : ℝ) * (2 * Real.pi) := by ring
      simp [η, this]
    have hhi : η (2 * k + 1) = 2 * k + 1 + c := by
      have : Real.pi * (2 * (k : ℝ) + 1) = ((k : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by ring
      simp [η, this]
    rw [h2] at hh
    have hk0 : 2 * (k : ℝ) < p 2 := hη.lt_iff_lt.1 (by
      rw [hlo]; show _ < p 2 - c * Real.cos (Real.pi * p 2); linarith [hh.1])
    have hk1 : p 2 < 2 * (k : ℝ) + 1 := hη.lt_iff_lt.1 (by
      rw [hhi]; show p 2 - c * Real.cos (Real.pi * p 2) < _; linarith [hh.2])
    have hχ : χ k (p 2) = 1 := (χ k).one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      show -(3 / 4 : ℝ) ≤ _ ∧ _ ≤ (3 / 4 : ℝ)
      constructor <;> linarith)
    have hχ' : ∀ j, j ≠ k → χ j (p 2) = 0 := fun j hj => (χ j).zero_of_le_dist (by
      show (1 : ℝ) ≤ _
      rw [Real.dist_eq, le_abs]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
      · left
        have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
        linarith
      · right
        have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        linarith)
    have hpl : planeCoord (e 1 p) = planeCoord p + c • w (genera.get k) (planeCoord p) := by
      have hsum : ∀ f : Fin n → ℝ, ∑ j, χ j (p 2) • f j = f k := fun f => by
        rw [Finset.sum_eq_single k (fun j _ hjk => by simp [hχ' j hjk]) (by simp), hχ, one_smul]
      simp only [planeCoord_apply, e, h1, v, hθ, one_smul, V₀, hsum]
      apply Complex.ext <;> simp
    by_cases hz : 3 * (genera.get k : ℝ) + 2 ≤ ‖planeCoord p‖
    · rw [hpl, hwR _ _ hz] at hR
      have : ‖planeCoord p + c • planeCoord p‖ = (1 + c) * ‖planeCoord p‖ := by
        rw [show planeCoord p + c • planeCoord p = (1 + c) • planeCoord p by module, norm_smul,
          Real.norm_of_nonneg (by linarith)]
      have h0' : (0 : ℝ) < ‖planeCoord p‖ := by
        have : (0 : ℝ) ≤ 3 * (genera.get k : ℝ) := by positivity
        linarith
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin (genera.get k), ‖planeCoord p - 3 * ((i : ℂ) + 1)‖ ≤ 1 := by
        by_contra hn
        push Not at hn
        exact hp (mem_standardHandlebodyUnion.2 ⟨k, not_le.1 hz, hn, by
          constructor <;> linarith⟩)
      have hb := ha i
      rw [hpl, hwa _ i _ hi, show planeCoord p + c • (3 * ((i : ℂ) + 1) - planeCoord p) -
          3 * ((i : ℂ) + 1) = (1 - c) • (planeCoord p - 3 * ((i : ℂ) + 1)) by module, norm_smul,
        Real.norm_of_nonneg (by linarith)] at hb
      nlinarith [norm_nonneg (planeCoord p - 3 * ((i : ℂ) + 1))]
  have hes : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => e p.1 p.2) := by
    exact he.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  refine ⟨e, Subtype.val ⁻¹' (e 1 ⁻¹' Q), hes, hinj, hd, h0, ?_, fun s p hp => ?_, ?_,
    fun p hp => ?_⟩
  · refine fun p => preservesOrientation_family (I := 𝓡 3) (J := 𝓡 3) (x := p)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => e q.1 q.2) (fun t => ?_)
      (fun t => ⟨hd t p, ?_⟩) _ (standardOrientation 3) ?_
    · exact (hes (t, p)).of_le (by simp)
    · exact (LinearMap.injective_iff_surjective
        (f := (differential (𝓡 3) (𝓡 3) (e t) p).toLinearMap)).1 (hd t p)
    · rw [show (fun z => e (0, z).1 (0, z).2) = id from h0, show e (0 : ℝ) p = p from congrFun h0 p]
      exact isOrientationPreserving_id _ p
  · refine hthick (mem_thickening_iff.2 ⟨p, hp, ?_⟩)
    rw [dist_eq_norm, show e s p - p = τ s • v p by simp [e], norm_smul,
      Real.norm_of_nonneg (hτ s).1]
    exact lt_of_le_of_lt (mul_le_mul (hτ s).2 (hM p) (norm_nonneg _) hc0.le) hcδ
  · rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
    · refine Metric.isCompact_of_isClosed_isBounded (hQc.preimage ?_) ?_
      · exact he.continuous.comp (Continuous.prodMk_right 1)
      · refine (isBounded_closedBall (x := 0) (r := B + 1)).subset fun p hp => ?_
        have := mem_closedBall_zero_iff.1 (hB hp)
        have := norm_le_norm_add_norm_sub' p (e 1 p)
        have hs : ‖p - e 1 p‖ ≤ c * M := by
          simp only [e, h1, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le]
          exact mul_le_mul_of_nonneg_left (hM p) hc0.le
        rw [mem_closedBall_zero_iff]
        linarith
    · intro p hp
      rw [Subtype.range_coe]
      by_contra hn
      exact hout p hn hp
  · refine ⟨⟨p, ?_⟩, hUQ hp, rfl⟩
    by_contra hn
    exact hout p hn (hUQ hp)

end Canon
