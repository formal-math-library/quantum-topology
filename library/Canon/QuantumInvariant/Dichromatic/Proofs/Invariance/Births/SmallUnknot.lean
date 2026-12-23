/-
The small unknot in space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Planar

/-!
# The small unknot in space

The circle of the planar tube, pushed into space by an embedding of the domain of a born unknot
and framed along the disc, bounds a disc in the image and has framing number zero: the framing
turns into the field across the disc.

## Main results

* `HandleCalculus.exists_small_unknot`
-/

noncomputable section

open Set Filter Function Metric Real
open scoped ContDiff Topology
open Canon (SpatialFramedLink rimPoint)

namespace HandleCalculus

open Cerf

/-- The domain of a born unknot is open. -/
theorem isOpen_unknotDomain : IsOpen unknotDomain :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)

/-- The flat disc of the domain, read through a smooth global coordinate, is an embedded disc in
the image of an embedding of the domain, its edge being the circle of the planar tube. -/
theorem exists_squashed_disc {G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiffOn ℝ ∞ G unknotDomain) (hinj : InjOn G unknotDomain)
    (himm : ∀ p ∈ unknotDomain, Injective (fderiv ℝ G p)) :
    ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
      (∀ z, Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
      (∀ z, ‖z‖ = 1 → d z = G (z, 0) ∧ ∀ v, ∃ v', fderiv ℝ d z v = fderiv ℝ G (z, 0) (v', 0)) ∧
      ∀ z, d z ∈ G '' unknotDomain := by
  let P : ℂ → ℂ × ℝ := fun z => (√2 • squash z, 0)
  have hPc : ContDiff ℝ ∞ P := (contDiff_squash.const_smul √2).prodMk contDiff_const
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  have hPm : ∀ z, P z ∈ unknotDomain := fun z => ⟨by
    show ‖√2 • squash z‖ < 4
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [norm_squash_lt_one z, norm_nonneg (squash z), Real.sq_sqrt (show (0 : ℝ) ≤ 2 by
      norm_num), Real.sqrt_nonneg 2], by simp [P]⟩
  have hPrim : ∀ z : ℂ, ‖z‖ = 1 → P z = (z, 0) := fun z hz => by
    simp only [P, squash, hz, smul_smul]
    norm_num
  obtain ⟨g, -, -, hgd, -, hg1, -, -⟩ := exists_narrowing
  have hsq : ∀ z, Injective (fderiv ℝ squash z) := fun z => hg1 1 le_rfl ▸ hgd 1 z
  have hPd : ∀ z, HasFDerivAt P ((√2 • fderiv ℝ squash z).prod 0) z := fun z => by
    have h : HasFDerivAt (fun z => √2 • squash z) (√2 • fderiv ℝ squash z) z :=
      (contDiff_squash.differentiable (by simp) z).hasFDerivAt.const_smul √2
    exact h.prodMk (hasFDerivAt_const (0 : ℝ) z)
  have hdd : ∀ z v, fderiv ℝ (G ∘ P) z v =
      fderiv ℝ G (P z) (√2 • fderiv ℝ squash z v, 0) := fun z v => by
    rw [(((hG.contDiffAt (isOpen_unknotDomain.mem_nhds (hPm z))).differentiableAt
      (by simp)).hasFDerivAt.comp z (hPd z)).fderiv]
    simp
  refine ⟨G ∘ P, hG.comp_contDiff hPc hPm, fun z a b e => ?_, fun a _ b _ e => ?_,
    fun z hz => ⟨congrArg G (hPrim z hz), fun v => ⟨_, by rw [hdd, hPrim z hz]⟩⟩,
    fun z => mem_image_of_mem G (hPm z)⟩
  · rw [hdd, hdd] at e
    exact hsq z (smul_right_injective ℂ h2 (congrArg Prod.fst (himm _ (hPm z) e)))
  · have h := congrArg Prod.fst (hinj (hPm a) (hPm b) e)
    rw [← unsquash_squash a, smul_right_injective ℂ h2 h, unsquash_squash]

/-- A vector along the disc turns into one across it through fields that are nowhere tangent to
the circle. -/
theorem isFraming_turning {G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiffOn ℝ ∞ G unknotDomain) (himm : ∀ p ∈ unknotDomain, Injective (fderiv ℝ G p)) :
    ContDiff ℝ ∞ (uncurry fun (a t : ℝ) => fderiv ℝ G (rimPoint t, 0)
        ((sin (π / 2 * a) / 8) • rimPoint t, cos (π / 2 * a))) ∧
      (∀ t, deriv (fun u => G (rimPoint u, 0)) t ≠ 0) ∧
      ∀ a : ℝ, Canon.IsFraming (fun t => G (rimPoint t, 0)) fun t => fderiv ℝ G (rimPoint t, 0)
        ((sin (π / 2 * a) / 8) • rimPoint t, cos (π / 2 * a)) := by
  have hmem : ∀ t, ((rimPoint t, 0) : ℂ × ℝ) ∈ unknotDomain := fun t =>
    ⟨by simp [Canon.norm_rimPoint], by simp⟩
  have hγd : ∀ t, deriv (fun u => G (rimPoint u, 0)) t =
      fderiv ℝ G (rimPoint t, 0) ((2 * π : ℝ) • (rimPoint t * Complex.I), 0) := fun t =>
    (((hG.contDiffAt (isOpen_unknotDomain.mem_nhds (hmem t))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((Canon.deriv_rimPoint t).prodMk (hasDerivAt_const t (0 : ℝ)))).deriv
  have hr : ∀ t, rimPoint t ≠ 0 := fun t h0 => by simpa [h0] using Canon.norm_rimPoint t
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => ((rimPoint x.2, 0) : ℂ × ℝ) :=
    (Canon.contDiff_rimPoint.comp contDiff_snd).prodMk contDiff_const
  have hW : ContDiff ℝ ∞ (uncurry fun (a t : ℝ) => fderiv ℝ G (rimPoint t, 0)
      ((sin (π / 2 * a) / 8) • rimPoint t, cos (π / 2 * a))) := by
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => fderiv ℝ G (rimPoint x.2, 0) :=
      (hG.fderiv_of_isOpen isOpen_unknotDomain (m := ∞) (by simp)).comp_contDiff h1
        fun x => hmem x.2
    exact h2.clm_apply ((((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).div_const
      8).smul (Canon.contDiff_rimPoint.comp contDiff_snd)).prodMk
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
  have hWa : ∀ a : ℝ, ContDiff ℝ ∞ ((uncurry fun (a t : ℝ) => fderiv ℝ G (rimPoint t, 0)
      ((sin (π / 2 * a) / 8) • rimPoint t, cos (π / 2 * a))) ∘ fun t : ℝ => (a, t)) := fun a =>
    hW.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hW, fun t h => ?_, fun a => ⟨hWa a,
    fun t => by simp [Canon.periodic_rimPoint t], fun t c h => ?_⟩⟩
  · rw [hγd, ← map_zero (fderiv ℝ G (rimPoint t, 0))] at h
    have h1 := congrArg Prod.fst (himm _ (hmem t) h)
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hr t] at h1
  · rw [hγd, ← map_smul] at h
    have h' := himm _ (hmem t) h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp only [Prod.smul_fst, Prod.smul_snd, smul_zero] at h1 h2
    have hs : sin (π / 2 * a) ≠ 0 := fun hs => by
      have := sin_sq_add_cos_sq (π / 2 * a)
      rw [hs, h2] at this
      norm_num at this
    rw [smul_smul, mul_comm (rimPoint t), Complex.real_smul, Complex.real_smul, ← mul_assoc] at h1
    have h3 := congrArg Complex.re (mul_right_cancel₀ (hr t) h1)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero] at h3
    exact hs (by linarith)

/-- The circle of the planar tube, embedded in space with its radial framing, is a framed loop of
framing number zero that bounds a disc in the image of the domain. -/
theorem exists_small_unknot {G : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiffOn ℝ ∞ G unknotDomain) (hinj : InjOn G unknotDomain)
    (himm : ∀ p ∈ unknotDomain, Injective (fderiv ℝ G p)) :
    ∃ L : SpatialFramedLink, L.numComponents = 1 ∧
      (∀ i t, L.curve i t = G (planarTube (2 * π * t) 0)) ∧
      (∀ i t, L.framing i t = fderiv ℝ G (planarTube (2 * π * t) 0)
        ((1 / 8 : ℝ) • rimPoint t, 0)) ∧
      (∀ i, L.framingNumber i = 0) ∧
      ∃ d : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ d ∧
        (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
        (∀ i t, L.curve i t = d (rimPoint t)) ∧ ∀ z, d z ∈ G '' unknotDomain := by
  obtain ⟨d, hd, hdimm, hdinj, hdrim, hdG⟩ := exists_squashed_disc hG hinj himm
  obtain ⟨hW, hne, hWf⟩ := isFraming_turning hG himm
  have hc0 : ∀ t : ℝ, planarTube (2 * π * t) 0 = ((rimPoint t, 0) : ℂ × ℝ) := fun t => by
    simp [planarTube, Canon.rimPoint_eq, Circle.coe_exp]
  have hmem : ∀ t, ((rimPoint t, 0) : ℂ × ℝ) ∈ unknotDomain := fun t =>
    ⟨by simp [Canon.norm_rimPoint], by simp⟩
  have hγs : ContDiff ℝ ∞ fun t => G (rimPoint t, 0) :=
    hG.comp_contDiff (Canon.contDiff_rimPoint.prodMk contDiff_const) hmem
  have hγp : Periodic (fun t => G (rimPoint t, 0)) 1 := fun t => by
    simp [Canon.periodic_rimPoint t]
  have hγinj : ∀ s t, G (rimPoint s, 0) = G (rimPoint t, 0) → ∃ k : ℤ, t = s + k := fun s t e =>
    Canon.rimPoint_eq_imp (congrArg Prod.fst (hinj (hmem s) (hmem t) e))
  have hγeq : (fun t => G (rimPoint t, 0)) = fun t => d (rimPoint t) :=
    funext fun t => ((hdrim _ (Canon.norm_rimPoint t)).1).symm
  let L : SpatialFramedLink :=
    { numComponents := 1
      curve := fun _ t => G (rimPoint t, 0)
      smooth := fun _ => hγs
      periodic := fun _ => hγp
      deriv_ne_zero := fun _ => hne
      eq_imp := fun i j s t e => ⟨Subsingleton.elim i j, hγinj s t e⟩
      framing := fun _ t => fderiv ℝ G (rimPoint t, 0)
        ((sin (π / 2 * 1) / 8) • rimPoint t, cos (π / 2 * 1))
      isFraming := fun _ => hWf 1 }
  refine ⟨L, rfl, fun i t => ?_, fun i t => ?_, fun i => ?_, d, hd, fun z _ => hdimm z, hdinj,
    fun i => ?_, hdG⟩
  · rw [hc0]
  · simp [L, hc0]
  · refine L.framingNumber_eq_of_hasPushOffLinking i
      (Canon.HasPushOffLinking.of_family (Γ := fun _ t => G (rimPoint t, 0))
        (W := fun a t => fderiv ℝ G (rimPoint t, 0)
          ((sin (π / 2 * a) / 8) • rimPoint t, cos (π / 2 * a)))
        (hγs.comp contDiff_snd) hW (fun _ => hγp) (fun _ => hγinj) (fun _ => hne) hWf ?_)
    rw [hγeq]
    refine Canon.hasPushOffLinking_rim_zero hd (fun z _ => hdimm z) hdinj (hWf 0).smooth
      (hWf 0).periodic fun t w h => ?_
    obtain ⟨v', hv'⟩ := (hdrim _ (Canon.norm_rimPoint t)).2 w
    rw [hv'] at h
    have h' := congrArg Prod.snd (himm _ (hmem t) h)
    simp at h'
  · exact fun t => congrFun hγeq t

end HandleCalculus

end
