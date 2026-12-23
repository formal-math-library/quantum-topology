/-
The framed cores of the axis and the fibres, and the exteriors of their tubes.
-/
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.PlanarProduct.SphereTubes

/-!
# Framed cores and exteriors

In a tube of the axis the straight core of the tube of the axis is the core, and that of a fibre
over `c > 0` is a meridian at the angle zero framed along the core.  The exterior of the tubes of
the axis and of the first fibres is a planar piece times the circle.

## Main results

* `TuraevViro.PlanarProduct.tangentMap_tubes_zero`
* `TuraevViro.PlanarProduct.exists_tangentMap_tubes_succ`
* `TuraevViro.PlanarProduct.nonempty_homeomorph_exterior`
-/

noncomputable section

open Set Function Metric Topology Real
open Canon (SphereThree squeeze)
open Canon.SolidTorus (coverPoint coreLink cover windingCurve windingFraming turn)
open scoped Manifold ContDiff

namespace TuraevViro.PlanarProduct

variable (N : ℕ)

/-- The tube of the axis inside the radius `R`, with the slope `√2` at the core. -/
def innerTube (R : ℝ) (q : Circle × ℂ) : SphereThree := axisTube (q.1, squeeze R ((√2 / R) • q.2))

theorem isLocalDiffeomorph_innerTube {R : ℝ} (hR : 0 < R) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (innerTube R) := fun p => by
  have hk : √2 / R ≠ 0 := by positivity
  have hs : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => squeeze R ((√2 / R) • z) :=
    fun z => ((LinearEquiv.smulOfUnit (Units.mk0 (√2 / R) hk) : ℂ ≃ₗ[ℝ] ℂ).toContinuousLinearEquiv
      |>.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_squeeze hR _)
  exact (isLocalDiffeomorph_discMap hs p).comp _ _ (isLocalDiffeomorph_axisTube _)

theorem injective_innerTube {R : ℝ} (hR : 0 < R) : Injective (innerTube R) := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (isOpenEmbedding_axisTube.injective h)
  exact Prod.ext h1 (smul_right_injective ℂ (by positivity : √2 / R ≠ 0)
    (Canon.squeeze_injective h2))

/-- The fibres over the points nearer the origin than `1 / R` miss the inner tube. -/
theorem fibre_notMem_range_innerTube {R : ℝ} (hR : 0 < R) {i : Fin N} (h : centre N i * R < 1)
    (a : Circle) : fibreTube (a, (centre N i : ℂ)) ∉ range (innerTube R) := by
  rintro ⟨q, hq⟩
  have he : axisTube (q.1, squeeze R ((√2 / R) • q.2)) = fibreTube (a, (centre N i : ℂ)) := hq
  have h1 := lt_norm_of_axisTube_eq he
  have hc : 0 < centre N i := by linarith [centre_sub_pos N i, width_pos N]
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at h1
  nlinarith [norm_squeeze_lt hR ((√2 / R) • q.2)]

/-- The differential of a map read in the cover of a tube of the axis. -/
theorem tangentMap_axisCover_comp {G : ℝ × ℂ → ℝ × ℂ} {L : ℝ × ℂ →L[ℝ] ℝ × ℂ} {x : ℝ × ℂ}
    (h : HasFDerivAt G L x) (v : ℝ × ℂ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ((axisTube ∘ cover) ∘ G) ⟨x, v⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (axisTube ∘ cover)
        (⟨G x, L v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) := by
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (axisTube ∘ cover) :=
    isLocalDiffeomorph_axisTube.contMDiff.comp Canon.SolidTorus.contMDiff_cover
  rw [tangentMap_comp_at _ (hA.mdifferentiableAt (by simp))
    h.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (axisTube ∘ cover))
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G x v = L v
  rw [mfderiv_eq_fderiv, h.fderiv]
  rfl

/-- A point and a vector of the cover carried by the inner tube. -/
theorem tangentMap_innerTube_coverPoint {R : ℝ} (hR : 0 < R) (x v : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (innerTube R) (coverPoint x v) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        ((axisTube ∘ cover) ∘ fun q : ℝ × ℂ => (q.1, squeeze R ((√2 / R) • q.2))) ⟨x, v⟩ := by
  show _ = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (innerTube R ∘ cover) ⟨x, v⟩
  rw [tangentMap_comp_at _ ((isLocalDiffeomorph_innerTube hR).contMDiff.mdifferentiableAt (by simp))
    (Canon.SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))]
  rfl

/-- **The straight core of the tube of the axis.** -/
theorem tangentMap_tubes_zero {R : ℝ} (hR : 0 < R) (u : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes N 0 ∘ Canon.Link.tubeCover)
        ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ =
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (innerTube R)
        ((coreLink 0).band (0 : Fin 1) u) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hl : HasFDerivAt (fun q : ℝ × ℂ => (2 * π * q.1, squeeze √2 q.2))
      (((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((√2 • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      ((u, 0) : ℝ × ℂ) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).const_mul (2 * π)).prodMk
      (HasFDerivAt.comp (g := squeeze √2) ((u, 0) : ℝ × ℂ) (hasFDerivAt_squeeze h2) hasFDerivAt_snd)
  have hk : HasFDerivAt (fun z : ℂ => squeeze R ((√2 / R) • z))
      (√2 • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h := HasFDerivAt.comp (g := squeeze R) (0 : ℂ)
      (by simpa using hasFDerivAt_squeeze hR) ((hasFDerivAt_id (0 : ℂ)).fun_const_smul (√2 / R))
    refine h.congr_fderiv ?_
    ext z
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]
    rw [mul_div_cancel₀ _ hR.ne']
  have hr : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze R ((√2 / R) • q.2)))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((√2 • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      (windingCurve 1 0 0 u) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun z : ℂ => squeeze R ((√2 / R) • z))
      (windingCurve 1 0 0 u) (by simpa [windingCurve] using hk) hasFDerivAt_snd)
  rw [show tubes N 0 ∘ Canon.Link.tubeCover =
      (axisTube ∘ cover) ∘ fun q : ℝ × ℂ => (2 * π * q.1, squeeze √2 q.2) from rfl,
    tangentMap_axisCover_comp hl,
    show (coreLink 0).band (0 : Fin 1) u =
      coverPoint (windingCurve 1 0 0 u) (windingFraming 0 0 1 u) from rfl,
    tangentMap_innerTube_coverPoint hR, tangentMap_axisCover_comp hr]
  refine congrArg _ (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · simp [windingCurve, Canon.squeeze_zero, turn]
  · simp [windingFraming, turn]
    rfl

/-- **The straight core of the tube of a fibre.**  In an inner tube reaching beyond it, it is a
meridian at the angle zero framed along the core. -/
theorem exists_tangentMap_tubes_succ (i : Fin N) {R : ℝ} (hR : 0 < R) (h : 1 < centre N i * R) :
    ∃ ρ η : ℝ, 0 < ρ ∧ η ≠ 0 ∧ ∀ u : ℝ,
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubes N i.succ ∘ Canon.Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (innerTube R)
          (coverPoint (windingCurve 0 1 ρ u) (windingFraming 1 η 0 u)) := by
  set c := centre N i with hc
  have hc0 : 0 < c := by linarith [centre_sub_pos N i, width_pos N]
  have hδ := width_pos N
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (c * R)⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s < 1 := hs ▸ inv_lt_one_of_one_lt₀ h
  have hd : 0 < 1 - s ^ 2 := by nlinarith
  set ρ : ℝ := R / √2 * (s / √(1 - s ^ 2)) with hρdef
  have hρ : 0 < ρ := mul_pos (by positivity) (div_pos hs0 (Real.sqrt_pos.2 hd))
  refine ⟨ρ, width N / c, hρ, (by positivity), fun u => ?_⟩
  -- the fibre
  let G : ℝ × ℂ → ℝ × ℂ := fun q => ((Complex.log (fibrePoint N i q.2)).im,
    Complex.exp ((2 * π * q.1 : ℝ) * Complex.I - ((Complex.log (fibrePoint N i q.2)).re : ℝ)))
  have hG : tubes N i.succ ∘ Canon.Link.tubeCover = (axisTube ∘ cover) ∘ G := funext fun q => by
    have hp : fibrePoint N i q.2 ≠ 0 := fun h0 => by
      have := re_fibrePoint_pos N i q.2
      rw [h0, Complex.zero_re] at this
      exact lt_irrefl _ this
    show fibreTube (Circle.exp (2 * π * q.1), fibrePoint N i q.2) = axisTube (cover (G q))
    rw [fibreTube_eq_axisTube _ hp]
    refine congrArg axisTube (Prod.ext ?_ ?_)
    · simp [cover, G, Complex.log_im]
    · show _ = Complex.exp _
      rw [Complex.exp_sub, ← Circle.coe_exp, ← Complex.ofReal_exp, Complex.log_re,
        Real.exp_log (norm_pos_iff.2 hp), Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hfp : HasFDerivAt (fun q : ℝ × ℂ => fibrePoint N i q.2)
      ((Complex.I • (width N • ContinuousLinearMap.id ℝ ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) ((u, 0) : ℝ × ℂ) :=
    HasFDerivAt.comp (g := fibrePoint N i) ((u, 0) : ℝ × ℂ)
      (((hasFDerivAt_squeeze hδ).const_smul Complex.I).const_add (c : ℂ)) hasFDerivAt_snd
  have hp0 : fibrePoint N i 0 = (c : ℂ) := by simp [fibrePoint, Canon.squeeze_zero, hc]
  have hlog : HasFDerivAt (fun q : ℝ × ℂ => Complex.log (fibrePoint N i q.2))
      (((c : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp ((Complex.I • (width N • ContinuousLinearMap.id ℝ ℂ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ))) ((u, 0) : ℝ × ℂ) := by
    have h' : HasStrictFDerivAt Complex.log ((c : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (c : ℂ) :=
      Complex.hasStrictFDerivAt_log_real (by simp [Complex.mem_slitPlane_iff, hc0])
    exact HasFDerivAt.comp (g := Complex.log) ((u, 0) : ℝ × ℂ)
      (by simpa [hp0] using h'.hasFDerivAt) hfp
  set D := ((c : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp
    ((Complex.I • (width N • ContinuousLinearMap.id ℝ ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    with hD
  have hE : HasFDerivAt
      (fun q : ℝ × ℂ => (2 * π * q.1 : ℝ) * Complex.I -
        ((Complex.log (fibrePoint N i q.2)).re : ℝ))
      ((Complex.ofRealCLM.comp ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight Complex.I -
        Complex.ofRealCLM.comp (Complex.reCLM.comp D)) ((u, 0) : ℝ × ℂ) := by
    refine HasFDerivAt.sub ?_ (Complex.ofRealCLM.hasFDerivAt.comp _
      (Complex.reCLM.hasFDerivAt.comp _ hlog))
    exact (Complex.ofRealCLM.hasFDerivAt.comp _
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).const_mul (2 * π))).mul_const' Complex.I
  have hGd := (Complex.imCLM.hasFDerivAt.comp _ hlog).prodMk hE.cexp
  have hre : (D ((0 : ℝ), (1 : ℂ))).re = 0 ∧ (D ((0 : ℝ), (1 : ℂ))).im = width N / c := by
    have : D ((0 : ℝ), (1 : ℂ)) = ((width N / c : ℝ) : ℂ) * Complex.I := by
      simp [hD, Complex.real_smul]
      field_simp
    rw [this]
    simp
  -- the inner tube
  have hk : DifferentiableAt ℝ (fun z : ℂ => squeeze R ((√2 / R) • z)) (windingCurve 0 1 ρ u).2 :=
    ((contDiff_squeeze hR).comp (contDiff_id.const_smul (√2 / R))).differentiable (by simp) _
  have hr : HasFDerivAt (fun q : ℝ × ℂ => (q.1, squeeze R ((√2 / R) • q.2)))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (fun z : ℂ => squeeze R ((√2 / R) • z)) (windingCurve 0 1 ρ u).2).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) (windingCurve 0 1 ρ u) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := fun z : ℂ => squeeze R ((√2 / R) • z))
      (windingCurve 0 1 ρ u) hk.hasFDerivAt hasFDerivAt_snd)
  rw [hG, tangentMap_axisCover_comp (G := G) hGd, tangentMap_innerTube_coverPoint hR,
    tangentMap_axisCover_comp hr]
  refine congrArg _ (Bundle.TotalSpace.ext (Prod.ext ?_ ?_) (heq_of_eq (Prod.ext ?_ ?_)))
  · simp [G, hp0, windingCurve, Complex.log_im, Complex.arg_ofReal_of_nonneg hc0.le]
  · show Complex.exp _ = squeeze R ((√2 / R) • ((ρ : ℂ) * turn 1 u))
    have hn : ‖turn 1 u‖ = 1 := by
      simp [turn, Complex.norm_exp]
    rw [Canon.squeeze_eq hR, norm_smul, norm_mul, hn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg (by positivity), smul_smul,
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    have hk' : √2 / R * ρ = s / √(1 - s ^ 2) := by
      rw [hρdef]; field_simp
    have hden : √(1 + (√2 / R * ρ) ^ 2) = (√(1 - s ^ 2))⁻¹ := by
      rw [hk', Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, inv_pow,
        Real.sq_sqrt hd.le]
      field_simp
      ring
    rw [hden, inv_inv, show R * √(1 - s ^ 2) * (√2 / R) * ρ = c⁻¹ by
      have := Real.sqrt_pos.2 hd
      rw [mul_assoc _ (√2 / R), hk', show R * √(1 - s ^ 2) * (s / √(1 - s ^ 2)) = R * s by
        field_simp, hs]
      field_simp]
    rw [hp0, Complex.exp_sub, ← Complex.ofReal_exp, Complex.log_re, Complex.norm_real,
      Real.norm_of_nonneg hc0.le, Real.exp_log hc0, Complex.ofReal_inv,
      div_eq_inv_mul, turn]
    congr 2
    push_cast
    ring
  · show (D ((0 : ℝ), (1 : ℂ))).im = _
    rw [hre.2]
    simp [windingFraming]
  · simp [hre.1, windingFraming]

/-- The planar piece over which the exterior of the first tubes lies. -/
def piece (n : ℕ) (hn : n ≤ N) : Set ℂ :=
  closedBall 0 1 \ ⋃ i : Fin n, ball (centre N (Fin.castLE hn i) : ℂ) (width N / √2)

/-- A point of the first tube is in the unit tube of the axis exactly over the outside of the unit
disc. -/
theorem fibreTube_mem_tubes_zero_iff (a : Circle) (p : ℂ) :
    fibreTube (a, p) ∈ tubes N 0 '' {q | ‖q.2‖ < 1} ↔ 1 < ‖p‖ := by
  have him : squeeze √2 '' {z | ‖z‖ < 1} = {z | ‖z‖ < 1} := by
    rw [image_squeeze_ball (by positivity), div_self (by positivity)]
  constructor
  · rintro ⟨q, hq, he⟩
    have hz : ‖squeeze √2 q.2‖ < 1 := him.subset (mem_image_of_mem _ hq)
    have := lt_norm_of_axisTube_eq (he : axisTube (q.1, squeeze √2 q.2) = fibreTube (a, p))
    by_contra! hp
    nlinarith [norm_nonneg (squeeze √2 q.2), norm_nonneg p]
  · intro hp
    obtain ⟨z, hz, hze⟩ : (‖p‖⁻¹ • (a : ℂ)) ∈ squeeze √2 '' {z | ‖z‖ < 1} := by
      rw [him, mem_ofPred_eq, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ hp
    refine ⟨(Circle.exp p.arg, z), hz, ?_⟩
    rw [fibreTube_eq_axisTube a (norm_pos_iff.1 (by linarith))]
    show axisTube _ = _
    rw [hze]

/-- A point of the first tube is in the unit tube of a fibre exactly over the disc about its
centre. -/
theorem fibreTube_mem_tubes_succ_iff (i : Fin N) (a : Circle) (p : ℂ) :
    fibreTube (a, p) ∈ tubes N i.succ '' {q | ‖q.2‖ < 1} ↔
      p ∈ ball (centre N i : ℂ) (width N / √2) := by
  rw [mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨q, hq, he⟩
    have h := (Prod.ext_iff.1 (isOpenEmbedding_fibreTube.injective he)).2
    have hz := (image_squeeze_ball (width_pos N)).subset (mem_image_of_mem _ hq)
    have h' : fibrePoint N i q.2 = p := h
    rw [← h', fibrePoint, add_sub_cancel_left, norm_mul, Complex.norm_I,
      one_mul]
    exact hz
  · intro hp
    obtain ⟨z, hz, hze⟩ : -Complex.I * (p - centre N i) ∈ squeeze (width N) '' {z | ‖z‖ < 1} := by
      rw [image_squeeze_ball (width_pos N), mem_ofPred_eq, norm_mul, norm_neg, Complex.norm_I,
        one_mul]
      exact hp
    refine ⟨(a, z), hz, congrArg fibreTube (Prod.ext rfl ?_)⟩
    show fibrePoint N i z = p
    rw [fibrePoint, hze, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      add_sub_cancel]

/-- **The exteriors are products.** -/
theorem nonempty_homeomorph_exterior (n : ℕ) (hn : n ≤ N) :
    Nonempty (↥(piece N n hn) × Circle ≃ₜ
      ↥(⋃ i : Fin (n + 1), tubes N (Fin.castLE (Nat.succ_le_succ hn) i) '' {q | ‖q.2‖ < 1})ᶜ) := by
  have hcast : ∀ i : Fin n, Fin.castLE (Nat.succ_le_succ hn) i.succ = (Fin.castLE hn i).succ :=
    fun i => Fin.ext rfl
  have hmem : ∀ (a : Circle) (p : ℂ), fibreTube (a, p) ∈
      (⋃ i : Fin (n + 1), tubes N (Fin.castLE (Nat.succ_le_succ hn) i) '' {q | ‖q.2‖ < 1})ᶜ ↔
        p ∈ piece N n hn := fun a p => by
    simp only [mem_compl_iff, mem_iUnion, piece, Set.mem_sdiff, mem_closedBall_zero_iff]
    rw [Fin.exists_fin_succ, not_or, not_exists, not_exists,
      show Fin.castLE (Nat.succ_le_succ hn) 0 = 0 from rfl, fibreTube_mem_tubes_zero_iff, not_lt]
    exact and_congr Iff.rfl (forall_congr' fun i => by rw [hcast, fibreTube_mem_tubes_succ_iff])
  let Ψ : ↥(piece N n hn) × Circle → ↥(⋃ i : Fin (n + 1),
      tubes N (Fin.castLE (Nat.succ_le_succ hn) i) '' {q | ‖q.2‖ < 1})ᶜ := fun x =>
    ⟨fibreTube (x.2, x.1), (hmem _ _).2 x.1.2⟩
  have hcl : IsClosed (piece N n hn) :=
    isClosed_closedBall.sdiff (isOpen_iUnion fun _ => isOpen_ball)
  have : CompactSpace ↥(piece N n hn) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).of_isClosed_subset hcl sdiff_subset)
  refine ⟨(show Continuous Ψ from (isOpenEmbedding_fibreTube.continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _)
    |>.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨fun x y h => ?_, fun y => ?_⟩)⟩
  · have h' := Prod.ext_iff.1 (isOpenEmbedding_fibreTube.injective (congrArg Subtype.val h))
    exact Prod.ext (Subtype.ext h'.2) h'.1
  · have hu : (⟨y.1.1 0, y.1.1 1⟩ : ℂ) ≠ 0 := fun h0 => y.2 (mem_iUnion.2 ⟨0, ?_⟩)
    · obtain ⟨a, ha⟩ := exists_fibreTube_eq hu
      exact ⟨(⟨_, (hmem a _).1 (ha.symm ▸ y.2)⟩, a), Subtype.ext ha⟩
    · have hv : ‖(⟨y.1.1 2, y.1.1 3⟩ : ℂ)‖ = 1 := by
        have hs := Canon.SphereThree.sq_sum_eq_one y.1
        rw [Complex.ext_iff] at h0
        simp only [Complex.zero_re, Complex.zero_im] at h0
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        rw [h0.1, h0.2] at hs
        linarith
      refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 hv⟩, 0), by simp, ?_⟩
      show axisTube (_, squeeze √2 0) = y.1
      rw [Canon.squeeze_zero]
      refine ext_coords ?_ ?_
      · rw [(coords_axisTube _ _).1, smul_zero, h0]
      · rw [(coords_axisTube _ _).2]
        simp

end TuraevViro.PlanarProduct

end
