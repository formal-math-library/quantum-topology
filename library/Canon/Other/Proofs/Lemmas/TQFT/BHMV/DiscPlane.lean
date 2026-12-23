import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Round coordinates on a meridian disc

A meridian disc of a boundary collar is parametrised by the plane so that high in the collar the
circles round the origin are the levels of the collar and the rays are its vertical segments: the
point `exp (2π (σ + s I))` is at the parameter `s` of the curve and at a height increasing with
`σ`.

## Main definitions

* `Canon.DiscPlane hc γ d`: such a parametrisation.

## Main results

* `Canon.IsMeridianDisc.nonempty_discPlane`: every meridian disc has one.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- The point of the plane at the height `σ` and the parameter `s` of polar coordinates. -/
def polarExp (σ s : ℝ) : ℂ := Complex.exp (2 * π * (σ + s * Complex.I))

/-- The radius of the circle of height `σ`. -/
lemma norm_polarExp (σ s : ℝ) : ‖polarExp σ s‖ = Real.exp (2 * π * σ) := by
  simp [polarExp, Complex.norm_exp]

/-- A parametrisation of a meridian disc by the plane whose circles are, from the unit circle
outwards, the levels of the collar. -/
structure DiscPlane (hc : IsBoundaryCollar oP oU c) (γ : SimpleClosedCurve I F)
    (d : openUnitDisc → U) where
  /-- The parametrisation. -/
  toFun : ℂ → U
  /-- The height of the circle of radius `exp (2π σ)`. -/
  height : ℝ → openUnitInterval
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ toFun
  injective : Injective toFun
  injective_mfderiv : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) toFun z)
  range_eq : range toFun = range d
  contDiff_height : ContDiff ℝ ∞ fun σ => (height σ : ℝ)
  deriv_height_pos : ∀ σ, 0 < deriv (fun σ => (height σ : ℝ)) σ
  exists_height : ∀ h, height 0 < h → ∃ σ, 0 < σ ∧ height σ = h
  mem_range_of_lt : ∀ p, height 0 < p.2 → c p ∈ range d → p.1 ∈ γ.range
  apply_polarExp : ∀ σ s, 0 ≤ σ → toFun (polarExp σ s) = c (γ s, height σ)

/-- The height of the circles depends smoothly on them. -/
lemma DiscPlane.contMDiff_height {hc : IsBoundaryCollar oP oU c} {γ : SimpleClosedCurve I F}
    {d : openUnitDisc → U} (D : DiscPlane hc γ d) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ D.height :=
  Skein.contMDiff_iff_val.2 D.contDiff_height.contMDiff

/-- The differential of the height of the circles is multiplication by its derivative. -/
lemma DiscPlane.mfderiv_height {hc : IsBoundaryCollar oP oU c} {γ : SimpleClosedCurve I F}
    {d : openUnitDisc → U} (D : DiscPlane hc γ d) (σ a : ℝ) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height σ a = (deriv (fun u => (D.height u : ℝ)) σ * a : ℝ) := by
  have hc' := mfderiv_comp σ ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
    (D.height σ)) (D.contMDiff_height.mdifferentiable (by simp) σ)
  rw [mfderiv_opens_val, mfderiv_eq_fderiv,
    show (Subtype.val ∘ D.height) = fun u => (D.height u : ℝ) from rfl,
    (D.contDiff_height.differentiable (by simp) σ).hasDerivAt.hasFDerivAt.fderiv] at hc'
  refine ((congrArg (fun L => L a) hc').trans rfl).symm.trans ?_
  show a • deriv (fun u => (D.height u : ℝ)) σ = _
  rw [smul_eq_mul, mul_comm]

/-- Every meridian disc has round coordinates. -/
theorem IsMeridianDisc.nonempty_discPlane {hc : IsBoundaryCollar oP oU c}
    {γ : SimpleClosedCurve I F} {d : openUnitDisc → U} (hd : IsMeridianDisc hc γ d) :
    Nonempty (DiscPlane hc γ d) := by
  obtain ⟨hds, hdimm, hdemb, t₀, ht₀⟩ := hd
  set e : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set f₀ : ℂ → U := fun w => d (DiscChart.squeeze (e w))
  have hf₀U : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ f₀ :=
    hds.comp (DiscChart.contMDiff_squeeze.comp e.contDiff.contMDiff)
  have hf₀ : ContDiff ℝ ∞ fun w => (f₀ w : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_subtype_val.comp hf₀U).contDiff
  have hf₀emb : IsEmbedding fun w => (f₀ w : EuclideanSpace ℝ (Fin 3)) :=
    IsEmbedding.subtypeVal.comp (hdemb.isEmbedding.comp
      (DiscChart.isEmbedding_squeeze.1.comp e.toHomeomorph.isEmbedding))
  have hf₀imm : ∀ w, Injective (fderiv ℝ (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) w) := by
    intro w
    have h := (((contMDiff_subtype_val.comp (hds.comp DiscChart.contMDiff_squeeze)).contDiff
      ).differentiable (by simp) (e w)).hasFDerivAt.comp w e.hasFDerivAt
    show Injective (fderiv ℝ ((Subtype.val ∘ d ∘ DiscChart.squeeze) ∘ e) w)
    rw [h.fderiv]
    exact (DiscChart.injective_fderiv_disc hds hdimm _).comp e.injective
  -- heights above `t₀`
  set u : ℝ → ℝ := fun σ => t₀ + (1 - t₀) * (1 / 2 + Real.arctan σ / π)
  have hu : ∀ σ, u σ ∈ Ioo (t₀ : ℝ) 1 := fun σ => by
    have h1 : Real.arctan σ / π < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two σ]
    have h2 : -(1 / 2) < Real.arctan σ / π := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith [Real.neg_pi_div_two_lt_arctan σ]
    have h0 : (0 : ℝ) < 1 - t₀ := sub_pos.2 t₀.2.2
    constructor <;> simp only [u] <;> nlinarith
  let m : ℝ → openUnitInterval := fun σ => ⟨u σ, t₀.2.1.trans (hu σ).1, (hu σ).2⟩
  have hud : ∀ σ, HasDerivAt u ((1 - t₀) * (1 / (1 + σ ^ 2) / π)) σ := fun σ =>
    ((((Real.hasDerivAt_arctan σ).div_const π).const_add (1 / 2)).const_mul _).const_add _
  have hus : ContDiff ℝ ∞ u :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.add (Real.contDiff_arctan.div_const π)))
  have hupos : ∀ σ, 0 < deriv u σ := fun σ => by
    rw [(hud σ).deriv]
    have : (0 : ℝ) < 1 - t₀ := sub_pos.2 t₀.2.2
    positivity
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ m := Skein.contMDiff_iff_val.2 hus.contMDiff
  have hmono : StrictMono u := strictMono_of_deriv_pos hupos
  -- the annulus of the disc in the collar, read in the plane
  set G : ℝ × ℝ → U := fun p => c (γ p.2, m p.1)
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G :=
    hc.contMDiff.comp ((γ.contMDiff_toFun.comp contDiff_snd.contMDiff).prodMk
      (hm.comp contDiff_fst.contMDiff))
  have hGd : ∀ p, G p ∈ range f₀ := fun p => by
    have : G p ∈ c '' (γ.range ×ˢ Ioi t₀) :=
      ⟨(γ p.2, m p.1), ⟨⟨p.2, rfl⟩, (hu p.1).1⟩, rfl⟩
    rw [← ht₀] at this
    obtain ⟨y, hy⟩ := this.1
    obtain ⟨x, rfl⟩ := DiscChart.isEmbedding_squeeze.2 y
    exact ⟨e.symm x, by simpa [f₀] using hy⟩
  choose J hJ using hGd
  have hJs : ContDiff ℝ ∞ J := DiscChart.contDiff_of_comp_immersion hf₀ hf₀imm
    (hf₀emb.continuous_iff.2 (by
      rw [show (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) ∘ J = Subtype.val ∘ G from
        funext fun p => congrArg Subtype.val (hJ p)]
      exact continuous_subtype_val.comp hG.continuous))
    (by
      rw [show (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) ∘ J = Subtype.val ∘ G from
        funext fun p => congrArg Subtype.val (hJ p)]
      exact (contMDiff_subtype_val.comp hG).contDiff)
  have hJimm : ∀ p, Injective (fderiv ℝ J p) := fun p => by
    refine Injective.of_comp
      (f := fderiv ℝ (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) (J p)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp p (hf₀.differentiable (by simp) _)
      (hJs.differentiable (by simp) _),
      show (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) ∘ J = Subtype.val ∘ G from
        funext fun p => congrArg Subtype.val (hJ p)]
    intro v w hvw
    have e1 : ∀ v, fderiv ℝ (Subtype.val ∘ G) p v = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) G p v := fun v =>
      (congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) mfderiv_eq_fderiv.symm).trans
        (DiscChart.mfderiv_val hG p v)
    rw [e1, e1] at hvw
    have hin : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) (fun q : ℝ × ℝ => (γ q.2, m q.1)) p
        (((mfderiv 𝓘(ℝ) I γ.toFun p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          ((mfderiv 𝓘(ℝ) 𝓘(ℝ) m p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
      ((γ.contMDiff_toFun.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
        hasFDerivAt_snd.hasMFDerivAt).prodMk
        ((hm.mdifferentiable (by simp) p.1).hasMFDerivAt.comp p hasFDerivAt_fst.hasMFDerivAt)
    rw [show G = c ∘ fun q : ℝ × ℝ => (γ q.2, m q.1) from rfl,
      ((hc.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp p hin).mfderiv] at hvw
    have h2 := Prod.ext_iff.1 (hc.injective_mfderiv _ hvw)
    have hγd : Injective (mfderiv 𝓘(ℝ) I γ.toFun p.2) := fun (a b : ℝ) h => by
      by_contra hne
      apply γ.immersion p.2
      have h3 : mfderiv 𝓘(ℝ) I γ.toFun p.2 (a - b) = 0 :=
        ((mfderiv 𝓘(ℝ) I γ.toFun p.2).map_sub a b).trans (sub_eq_zero.2 h)
      have h4 : (a - b) • mfderiv 𝓘(ℝ) I γ.toFun p.2 (1 : ℝ) = 0 :=
        ((mfderiv 𝓘(ℝ) I γ.toFun p.2).map_smul (a - b) (1 : ℝ)).symm.trans
          ((congrArg _ (mul_one (a - b))).trans h3)
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne)
    have hmd : ∀ a : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) m p.1 a = (deriv u p.1 * a : ℝ) := fun a => by
      have hc' := mfderiv_comp p.1 ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
        (m p.1)) (hm.mdifferentiable (by simp) p.1)
      rw [mfderiv_opens_val, show Subtype.val ∘ m = u from rfl, mfderiv_eq_fderiv,
        (hud p.1).differentiableAt.hasDerivAt.hasFDerivAt.fderiv] at hc'
      refine ((congrArg (fun L => L a) hc').trans rfl).symm.trans ?_
      show a • deriv u p.1 = _
      rw [smul_eq_mul, mul_comm]
    refine Prod.ext ?_ (hγd h2.1)
    have h5 := h2.2
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) m p.1 v.1 = mfderiv 𝓘(ℝ) 𝓘(ℝ) m p.1 w.1 at h5
    rw [hmd, hmd] at h5
    exact mul_left_cancel₀ (hupos p.1).ne' h5
  have hJinj : ∀ p q, J p = J q → p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k := fun p q h => by
    have h1 := congrArg f₀ h
    rw [hJ, hJ] at h1
    have h2 := Prod.ext_iff.1 (hc.injective h1)
    exact ⟨hmono.injective (congrArg Subtype.val h2.2), γ.injective_mod _ _ h2.1⟩
  have hJper : ∀ σ s (k : ℤ), J (σ, s + k) = J (σ, s) := fun σ s k => by
    refine (Injective.of_comp (f := Subtype.val) hf₀emb.injective) ?_
    rw [hJ, hJ]
    have hper : Function.Periodic γ.toFun 1 := γ.periodic
    exact congrArg (fun x => c (x, m σ)) (by simpa using (hper.int_mul k) s)
  -- the same map read from the punctured plane
  set g : ℂ → ℂ := fun z =>
    J ((Complex.log z).re / (2 * π), (Complex.log z).im / (2 * π))
  set lin : ℂ →L[ℝ] ℝ × ℝ := (2 * π)⁻¹ • Complex.reCLM.prod Complex.imCLM
  have hlin : ∀ w, lin w = (w.re / (2 * π), w.im / (2 * π)) := fun w => by
    simp [lin, div_eq_inv_mul]
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hexp : ∀ w, g (Complex.exp w) = J (lin w) := fun w => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero w))
    show J _ = _
    rw [hlin, hk]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    rw [← hJper (w.re / (2 * π)) (w.im / (2 * π)) k]
    congr 2
    · ring
    · field_simp
      ring
  have hbranch : ∀ z : ℂ, z ≠ 0 → ∃ b : ℂ → ℂ, ContDiffAt ℝ ∞ b z ∧
      Injective (fderiv ℝ b z) ∧ g =ᶠ[𝓝 z] fun z' => J (lin (b z')) := fun z hz => by
    set b : ℂ → ℂ := fun z' => Complex.log z + Complex.log (z' / z)
    have hb : ContDiffAt ℝ ∞ b z := contDiffAt_const.add (((Complex.contDiffAt_log (n := ∞)
      (by simp [hz] : z / z ∈ Complex.slitPlane)).restrict_scalars ℝ).comp
        (f := fun z' => z' / z) z (contDiffAt_id.div_const z))
    have hev : ∀ᶠ z' in 𝓝 z, Complex.exp (b z') = z' := by
      filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
      rw [Complex.exp_add, Complex.exp_log hz, Complex.exp_log (div_ne_zero hz' hz),
        mul_div_cancel₀ _ hz]
    refine ⟨b, hb, ?_, ?_⟩
    · have h1 := ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).differentiable (by simp)
        (b z)).hasFDerivAt.comp z (hb.differentiableAt (by simp)).hasFDerivAt
      have h2 := (h1.congr_of_eventuallyEq (f₁ := id) (hev.mono fun z' h => h.symm)).unique
        (hasFDerivAt_id z)
      refine Injective.of_comp (f := fderiv ℝ Complex.exp (b z)) ?_
      rw [← ContinuousLinearMap.coe_comp, h2]
      exact injective_id
    · filter_upwards [hev] with z' hz'
      rw [← hexp, hz']
  have hgs : ContDiffOn ℝ ∞ g {z | 0 < ‖z‖} := fun z hz => by
    obtain ⟨b, hb, -, hev⟩ := hbranch z (norm_pos_iff.1 hz)
    exact ((hJs.contDiffAt.comp z (lin.contDiff.contDiffAt.comp z hb)).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hgdet : ∀ z : ℂ, 0 < ‖z‖ → (fderiv ℝ g z).det ≠ 0 := fun z hz => by
    obtain ⟨b, hb, hbinj, hev⟩ := hbranch z (norm_pos_iff.1 hz)
    have h1 : HasFDerivAt g ((fderiv ℝ J (lin (b z))).comp (lin.comp (fderiv ℝ b z))) z :=
      (((hJs.differentiable (by simp) _).hasFDerivAt).comp z
        (lin.hasFDerivAt.comp z (hb.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq
        hev
    rw [h1.fderiv]
    refine fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 ?_)
    refine (hJimm _).comp (Injective.comp (g := lin) ?_ hbinj)
    intro a b hab
    rw [hlin, hlin, Prod.ext_iff, div_left_inj' hπ, div_left_inj' hπ] at hab
    exact Complex.ext hab.1 hab.2
  have hgexp : ∀ z : ℂ, z ≠ 0 → g z = J (lin (Complex.log z)) := fun z hz => by
    rw [← hexp, Complex.exp_log hz]
  have hginj : InjOn g {z | 0 < ‖z‖} := fun z hz w hw h => by
    have hz' := norm_pos_iff.1 hz
    have hw' := norm_pos_iff.1 hw
    rw [hgexp z hz', hgexp w hw'] at h
    obtain ⟨h1, k, h2⟩ := hJinj _ _ h
    simp only [hlin] at h1 h2
    rw [← Complex.exp_log hz', ← Complex.exp_log hw']
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    rw [div_left_inj' hπ] at h1
    field_simp at h2
    apply Complex.ext
    · simpa using h1
    · simp; linarith
  have hgtop : Tendsto g (cocompact ℂ) (cocompact ℂ) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    obtain ⟨t, ht⟩ := hc.exists_disjoint (f₀ '' K) (hK.image hf₀U.continuous)
    obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁, (t : ℝ) < u σ₁ ∨ (t : ℝ) ≤ t₀ := by
      by_cases h : (t : ℝ) ≤ t₀
      · exact ⟨0, .inr h⟩
      refine ⟨Real.tan (π * ((((t : ℝ) + 1) / 2 - t₀) / (1 - t₀) - 1 / 2)), .inl ?_⟩
      have h0 : (0 : ℝ) < 1 - t₀ := sub_pos.2 t₀.2.2
      have hq : (((t : ℝ) + 1) / 2 - t₀) / (1 - t₀) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [t.2.2]) h0, (div_lt_one h0).2 (by linarith [t.2.2])⟩
      simp only [u]
      rw [Real.arctan_tan (by nlinarith [Real.pi_pos, hq.1]) (by nlinarith [Real.pi_pos, hq.2])]
      field_simp
      linarith [t.2.2]
    refine mem_cocompact.2 ⟨Metric.closedBall 0 (Real.exp (2 * π * σ₁)),
      isCompact_closedBall _ _, fun z hz hzK => ?_⟩
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
    refine disjoint_left.1 ht (mem_image_of_mem f₀ hzK) ?_
    rw [hgexp z hz0, hJ]
    refine ⟨_, ⟨mem_univ _, ?_⟩, rfl⟩
    show (t : ℝ) < u _
    rcases hσ₁ with h | h
    · refine h.trans (hmono ?_)
      rw [hlin]
      show σ₁ < (Complex.log z).re / (2 * π)
      rw [lt_div_iff₀ (by positivity), Complex.log_re, Real.lt_log_iff_exp_lt
        (norm_pos_iff.2 hz0), mul_comm]
      exact hz
    · exact h.trans_lt (hu _).1
  obtain ⟨h, R, hR, hhg⟩ := exists_diffeomorph_eqOn_exterior_complex hgs hgdet hginj hgtop
  set σ₀ : ℝ := Real.log (R + 1) / (2 * π)
  have hρR : R < Real.exp (2 * π * σ₀) := by
    rw [mul_div_cancel₀ _ hπ, Real.exp_log (by linarith)]
    linarith
  let mulρ : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (2 * π * σ₀))
    (Real.exp_pos _).ne')
  have hf₀inj : Injective f₀ := Injective.of_comp (f := Subtype.val) hf₀emb.injective
  have hΦ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun z => f₀ (h (mulρ z)) :=
    hf₀U.comp (h.contMDiff_toFun.comp mulρ.contDiff.contMDiff)
  refine ⟨⟨fun z => f₀ (h (mulρ z)), fun σ => m (σ + σ₀), hΦ,
    hf₀inj.comp (h.injective.comp mulρ.injective), fun z => ?_, ?_,
    hus.comp (contDiff_id.add contDiff_const), fun σ => ?_, fun a ha => ?_, fun p hp hpd => ?_,
    fun σ s hσ => ?_⟩⟩
  · intro v w hvw
    rw [← DiscChart.mfderiv_val hΦ, ← DiscChart.mfderiv_val hΦ, mfderiv_eq_fderiv] at hvw
    have h1 : HasFDerivAt (fun z => (f₀ (h (mulρ z)) : EuclideanSpace ℝ (Fin 3)))
        ((fderiv ℝ (fun w => (f₀ w : EuclideanSpace ℝ (Fin 3))) (h (mulρ z))).comp
          ((fderiv ℝ h (mulρ z)).comp mulρ.toContinuousLinearMap)) z :=
      ((hf₀.differentiable (by simp) _).hasFDerivAt).comp z
        ((((h.contMDiff_toFun.contDiff).differentiable (by simp) _).hasFDerivAt).comp z
          mulρ.hasFDerivAt)
    rw [h1.fderiv] at hvw
    have h2 : Injective (fderiv ℝ h (mulρ z)) := by
      refine Injective.of_comp (f := fderiv ℝ h.symm (h (mulρ z))) ?_
      rw [← ContinuousLinearMap.coe_comp, ← fderiv_comp (f := h) (g := h.symm) (mulρ z)
        ((h.symm.contMDiff.contDiff).differentiable (by simp) _)
        ((h.contMDiff.contDiff).differentiable (by simp) _),
        show h.symm ∘ h = id from funext h.symm_apply_apply, fderiv_id]
      exact injective_id
    exact ((hf₀imm _).comp (h2.comp mulρ.injective)) hvw
  · rw [show (fun z => f₀ (h (mulρ z))) = f₀ ∘ (h ∘ mulρ) from rfl,
      ((EquivLike.surjective h).comp mulρ.surjective).range_comp f₀,
      show f₀ = d ∘ (DiscChart.squeeze ∘ e) from rfl,
      (DiscChart.isEmbedding_squeeze.2.comp e.surjective).range_comp d]
  · rw [deriv_comp_add_const (f := u) (a := σ₀)]
    exact hupos _
  · have h0 : (0 : ℝ) < 1 - t₀ := sub_pos.2 t₀.2.2
    change (u (0 + σ₀) : ℝ) < a at ha
    have hq : (((a : ℝ) - t₀) / (1 - t₀)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [(hu (0 + σ₀)).1]) h0, (div_lt_one h0).2 (by linarith [a.2.2])⟩
    set τ := Real.tan (π * ((((a : ℝ) - t₀) / (1 - t₀)) - 1 / 2))
    have hτ : u τ = a := by
      simp only [u, τ]
      rw [Real.arctan_tan (by nlinarith [Real.pi_pos, hq.1]) (by nlinarith [Real.pi_pos, hq.2])]
      field_simp
      ring
    refine ⟨τ - σ₀, ?_, Subtype.ext ?_⟩
    · have : σ₀ < τ := hmono.lt_iff_lt.1 (by rw [hτ]; simpa using ha)
      linarith
    · show u (τ - σ₀ + σ₀) = a
      rw [sub_add_cancel, hτ]
  · have hp' : t₀ < p.2 := (hu (0 + σ₀)).1.trans hp
    obtain ⟨q, hq, e⟩ := ht₀.subset ⟨hpd, p, ⟨mem_univ _, hp'⟩, rfl⟩
    rw [← hc.injective e]
    exact hq.1
  · have e1 : mulρ (polarExp σ s) =
        Complex.exp (((2 * π : ℝ) : ℂ) * (((σ + σ₀ : ℝ) : ℂ) + s * Complex.I)) := by
      show Real.exp (2 * π * σ₀) • polarExp σ s = _
      rw [Complex.real_smul, Complex.ofReal_exp, polarExp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    show f₀ (h (mulρ (polarExp σ s))) = _
    rw [hhg _ ?_, e1, hexp, hJ]
    · have e2 : lin (((2 * π : ℝ) : ℂ) * (((σ + σ₀ : ℝ) : ℂ) + s * Complex.I)) = (σ + σ₀, s) := by
        rw [hlin]
        ext <;> simp [Real.pi_ne_zero]
      rw [e2]
    · rw [e1, Complex.norm_exp]
      simp
      refine hρR.trans_le (Real.exp_le_exp.2 ?_)
      nlinarith [Real.pi_pos]

end Canon
