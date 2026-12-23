import Canon.Other.Proofs.Lemmas.Knot.Tube.Meridian
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Meridians as framed links

The framed meridian of a smooth tube about a knot, and the fact that every link in the complement
of a knot with a tube can have a meridian added.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

namespace Knot

variable {K : Knot} {f : Circle × ℂ → SphereThree}

/-- The inclusion of the complement of a knot in the sphere is an immersion. -/
theorem injective_mfderiv_val (K : Knot) (x : K.sphereComplement) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : K.sphereComplement → SphereThree) x) :=
  (ManifoldOrientation.isOrientationPreserving_restrict (ManifoldOrientation.sphere 3)
    K.sphereComplement).injective_mfderiv x

/-- The tangent map of the inclusion of the complement is injective. -/
theorem injective_tangentMap_val (K : Knot) :
    Function.Injective (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : K.sphereComplement → SphereThree)) :=
  injective_tangentMap Subtype.val_injective K.injective_mfderiv_val

namespace IsSmoothTube

/-- The parametrisation `u ↦ f (1, exp u / 2)` of a punctured meridian disc. -/
def discMap (hf : K.IsSmoothTube f) (u : ℂ) : K.sphereComplement :=
  ⟨f (1, (1 / 2 : ℂ) * Complex.exp u), hf.mem_sphereComplement (by simp)⟩

private def slice (u : ℂ) : Circle × ℂ := (1, (1 / 2 : ℂ) * Complex.exp u)

private theorem contMDiff_slice :
    ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ slice :=
  contMDiff_const.prodMk (contDiff_const.mul Complex.contDiff_exp).contMDiff

private theorem injective_mfderiv_slice (u : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) slice u) := by
  intro (v : ℂ) (w : ℂ) h
  have hh : HasFDerivAt (fun u : ℂ => (1 / 2 : ℂ) * Complex.exp u)
      ((((1 / 2 : ℂ) * Complex.exp u) • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ) u := by
    have := ((Complex.hasDerivAt_exp u).const_mul (1 / 2 : ℂ)).hasFDerivAt
    refine (this.restrictScalars ℝ).congr_fderiv ?_
    ext
    simp [mul_comm]
  have hm := (hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 1) (1 : Circle) u).prodMk
    hh.hasMFDerivAt
  rw [show slice = fun u : ℂ => ((1 : Circle), (1 / 2 : ℂ) * Complex.exp u) from rfl,
    hm.mfderiv] at h
  have h2 : (1 / 2 : ℂ) * Complex.exp u * (v : ℂ) = (1 / 2 : ℂ) * Complex.exp u * (w : ℂ) :=
    congrArg Prod.snd h
  exact (mul_left_cancel₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero u)) h2 : v = w)

/-- The parametrised disc is smooth. -/
theorem contMDiff_discMap (hf : K.IsSmoothTube f) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ hf.discMap :=
  (ContMDiff.subtypeVal_comp_iff K.sphereComplement hf.discMap).1
    (hf.2.1.comp contMDiff_slice : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (f ∘ slice))

/-- The parametrised disc is an immersion, read in the sphere. -/
theorem injective_mfderiv_comp_discMap (hf : K.IsSmoothTube f) (u : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ slice) u) := by
  rw [mfderiv_comp u (hf.2.1.mdifferentiableAt (by simp))
    (contMDiff_slice.mdifferentiableAt (by simp))]
  exact (hf.2.2.1 _).comp (injective_mfderiv_slice u)

/-- The framed meridian at radius one half, framed radially. -/
def meridianBand (hf : K.IsSmoothTube f) (t : ℝ) : TangentBundle (𝓡 3) K.sphereComplement :=
  tangentMap 𝓘(ℝ, ℂ) (𝓡 3) hf.discMap ⟨((2 * Real.pi * t : ℝ) : ℂ) * Complex.I, (1 : ℂ)⟩

private theorem tangentMap_val_band (hf : K.IsSmoothTube f) (t : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val (hf.meridianBand t) =
      tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ slice)
        ⟨((2 * Real.pi * t : ℝ) : ℂ) * Complex.I, (1 : ℂ)⟩ :=
  (tangentMap_comp_at (⟨_, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hf.contMDiff_discMap.mdifferentiableAt (by simp))).symm

private theorem exists_int_of_exp_eq {s t : ℝ}
    (h : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.symm
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp at this
  nlinarith [Real.pi_pos]

/-- The meridian band is that of a framed link. -/
theorem isFramedLinkBand_meridianBand (hf : K.IsSmoothTube f) :
    IsFramedLinkBand fun _ : Fin 1 => hf.meridianBand := by
  have hsm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ).tangent ∞ fun t : ℝ =>
      (⟨((2 * Real.pi * t : ℝ) : ℂ) * Complex.I, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
      (contMDiff_iff_contDiff.2 ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_id)).mul contDiff_const |>.prodMk contDiff_const) :
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ _)
  refine IsFramedLinkBand.of_map (J := 𝓡 3)
    (fun _ => (hf.contMDiff_discMap.contMDiff_tangentMap (by simp)).comp hsm)
    contMDiff_subtype_val Subtype.val_injective K.injective_mfderiv_val ?_
  simp only [tangentMap_val_band]
  refine ⟨fun _ => ((hf.2.1.comp contMDiff_slice).contMDiff_tangentMap (by simp)).comp hsm,
    fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
  · have hshift : (f ∘ slice) ∘ (fun u : ℂ => u + (2 * Real.pi : ℂ) * Complex.I) = f ∘ slice :=
      funext fun u => by simp [slice, Complex.exp_add]
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂ => u + (2 * Real.pi : ℂ) * Complex.I)
        (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) (ContinuousLinearMap.id ℝ ℂ) :=
      ((hasFDerivAt_id _).add_const _).hasMFDerivAt
    have hc := ((hf.2.1.comp contMDiff_slice).mdifferentiableAt (by simp)
      (x := ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I)).hasMFDerivAt.comp
        (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) hd
    rw [hshift] at hc
    rw [show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + (2 * Real.pi : ℂ) * Complex.I by push_cast; ring]
    exact Bundle.TotalSpace.ext (congrFun hshift _) (heq_of_eq
      (congrArg (fun A => A (1 : ℂ)) hc.mfderiv).symm)
  · have h2 := congrArg Prod.snd (hf.1.injective
      (show f (slice _) = f (slice _) from h))
    exact exists_int_of_exp_eq (mul_left_cancel₀ (by norm_num) h2)
  · have hv : curveVelocity (𝓡 3) ((f ∘ slice) ∘ fun t : ℝ =>
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) t =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ slice) (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hl : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
      rw [curveVelocity, mfderiv_comp t ((hf.2.1.comp contMDiff_slice).mdifferentiableAt (by simp))
        hl.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv]
      exact congrArg _ (one_smul ℝ _)
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) ((f ∘ slice) ∘ fun t : ℝ =>
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) t,
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ slice) (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) (1 : ℂ)]
    rw [hv]
    have hi : LinearIndependent ℝ ![((2 * Real.pi : ℝ) : ℂ) * Complex.I, (1 : ℂ)] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 := congrArg Complex.im hab
      have h2 := congrArg Complex.re hab
      simp at h1 h2
      exact ⟨h1, h2⟩
    let A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f ∘ slice)
      (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).toLinearMap
    have := hi.map' A (LinearMap.ker_eq_bot.2 (hf.injective_mfderiv_comp_discMap _))
    have e : (A ∘ ![((2 * Real.pi : ℝ) : ℂ) * Complex.I, (1 : ℂ)]) =
        ![A (((2 * Real.pi : ℝ) : ℂ) * Complex.I), A 1] := by
      funext j
      fin_cases j <;> rfl
    rw [e] at this
    exact this

/-- The framed meridian of a tube. -/
def meridianLink (hf : K.IsSmoothTube f) : FramedLink (𝓡 3) K.sphereComplement :=
  ⟨1, fun _ => hf.meridianBand, hf.isFramedLinkBand_meridianBand⟩

/-- The underlying curve of the framed meridian is the meridian curve. -/
theorem curve_meridianLink (hf : K.IsSmoothTube f) (i : Fin 1) (t : ℝ) :
    hf.meridianLink.curve i t = hf.meridianCurve t := by
  refine Subtype.ext ?_
  show f (1, _) = f (1, _)
  simp [Circle.coe_exp]

/-- The framed points of the meridian are those asked of a meridian extension. -/
theorem image_support_meridianLink (hf : K.IsSmoothTube f) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' hf.meridianLink.support =
      (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v)) ⟨w, w⟩) ''
        Metric.sphere 0 (1 / 2) := by
  have key : ∀ t : ℝ, tangentMap (𝓡 3) (𝓡 3) Subtype.val (hf.meridianBand t) =
      tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v))
        ⟨(1 / 2 : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I),
          (1 / 2 : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)⟩ := by
    intro t
    rw [tangentMap_val_band, show f ∘ slice = (fun v => f (1, v)) ∘
      fun u : ℂ => (1 / 2 : ℂ) * Complex.exp u from rfl]
    refine (tangentMap_comp_at (⟨_, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
      ((hf.2.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((contDiff_const.mul Complex.contDiff_exp).contMDiff.mdifferentiableAt (n := ∞)
        (by simp))).trans (congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
    have h := (((Complex.hasDerivAt_exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).const_mul
      (1 / 2 : ℂ)).hasFDerivAt.restrictScalars ℝ).fderiv
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) _ _ (1 : ℂ) = _
    rw [mfderiv_eq_fderiv, h]
    exact one_smul ℂ ((1 / 2 : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
  have hs : hf.meridianLink.support = range hf.meridianBand :=
    iUnion_const (ι := Fin 1) (range hf.meridianBand)
  rw [hs, ← range_comp]
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, by simp [Complex.norm_exp], (key t).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hw
    refine ⟨w.arg / (2 * Real.pi), (key _).trans ?_⟩
    have e : (1 / 2 : ℂ) * Complex.exp (((2 * Real.pi * (w.arg / (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.I) = w := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw]
      norm_num
    rw [e]

/-- Any meridian of a tube in a meridian extension is isotopic to the framed meridian. -/
theorem isIsotopic_meridianLink (hf : K.IsSmoothTube f)
    {μ : FramedLink (𝓡 3) K.sphereComplement}
    (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support =
      (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v)) ⟨w, w⟩) ''
        Metric.sphere 0 (1 / 2)) : μ.IsIsotopic hf.meridianLink :=
  FramedLink.isIsotopic_of_support_eq
    (K.injective_tangentMap_val.image_injective (hμ.trans hf.image_support_meridianLink.symm))

/-- A tube stays one when its discs are shrunk. -/
theorem shrink (hf : K.IsSmoothTube f) {r : ℝ} (hr : 0 < r) :
    K.IsSmoothTube fun p => f (p.1, r • p.2) := by
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, r • p.2)
  have hg : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g :=
    contMDiff_fst.prodMk ((contDiff_id.const_smul r).contMDiff.comp contMDiff_snd)
  refine ⟨hf.1.comp ((Homeomorph.refl Circle).prodCongr
    (Homeomorph.smulOfNeZero r hr.ne')).isOpenEmbedding, hf.2.1.comp hg, fun p => ?_, ?_⟩
  · rw [show (fun p : Circle × ℂ => f (p.1, r • p.2)) = f ∘ g from rfl,
      mfderiv_comp p (hf.2.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    refine (hf.2.2.1 _).comp ?_
    have h : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g p
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((r • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ _ _))) :=
      (hasMFDerivAt_fst p).prodMk
        (((hasFDerivAt_id p.2).const_smul r).hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    rw [h.mfderiv]
    intro v w hvw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (smul_right_injective ℂ hr.ne' h2)
  · simp only [smul_zero]
    exact hf.2.2.2

/-- A tube squeezed radially into a thin open tube is a tube. -/
theorem squash (hf : K.IsSmoothTube f) {r : ℝ} (hr : 0 < r) :
    K.IsSmoothTube fun p => f (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) r p.2) := by
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hs : b.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hbc : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  let g : Circle × ℂ → Circle × ℂ := fun p => (p.1, b p.2)
  have hg : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ g :=
    contMDiff_fst.prodMk (hbc.contMDiff.comp contMDiff_snd)
  have hb : ∀ z, Function.Injective (fderiv ℝ b z) := fun z => by
    have hz : b z ∈ Metric.ball (0 : ℂ) r := by
      rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
      exact b.map_source (hs ▸ mem_univ z)
    have h1 : HasFDerivAt b.symm (fderiv ℝ b.symm (b z)) (b z) :=
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
        (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
    have h2 := h1.comp z (hbc.differentiable (by simp) z).hasFDerivAt
    rw [show b.symm ∘ b = id from funext fun y => b.left_inv (hs ▸ mem_univ y)] at h2
    have h3 := h2.unique (hasFDerivAt_id z)
    intro v w hvw
    have hv := DFunLike.congr_fun h3 v
    have hw := DFunLike.congr_fun h3 w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, hvw]
  refine ⟨hf.1.comp (IsOpenEmbedding.id.prodMap (b.isOpenEmbedding hs)), hf.2.1.comp hg,
    fun p => ?_, ?_⟩
  · rw [show (fun p : Circle × ℂ => f (p.1, b p.2)) = f ∘ g from rfl,
      mfderiv_comp p (hf.2.1.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
    refine (hf.2.2.1 _).comp ?_
    have h : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) g p
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((fderiv ℝ b p.2).comp (ContinuousLinearMap.snd ℝ _ _))) :=
      (hasMFDerivAt_fst p).prodMk
        ((hbc.differentiable (by simp) p.2).hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    rw [h.mfderiv]
    intro v w hvw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (hb p.2 h2)
  · simp only [b, OpenPartialHomeomorph.univBall_apply_zero]
    exact hf.2.2.2

/-- Every link in the complement of a knot with a tube has a meridian extension. -/
theorem exists_isMeridianExtension (hf : K.IsSmoothTube f)
    (L : FramedLink (𝓡 3) K.sphereComplement) : ∃ U, K.IsMeridianExtension L U := by
  have hcl : IsClosed (Subtype.val '' L.image) := by
    refine (IsCompact.image ?_ continuous_subtype_val).isClosed
    rw [L.image_eq_iUnion]
    exact isCompact_iUnion fun i =>
      Function.Periodic.compact_of_continuous (L.periodic_curve i) one_ne_zero
        (L.contMDiff_curve i).continuous
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hcl.isOpen_compl.preimage hf.1.continuous) fun p hp => by
      rintro ⟨x, -, hx⟩
      have hp0 : p.2 = 0 := hp.2
      refine x.2 ?_
      rw [hx, show p = (p.1, 0) from Prod.ext rfl hp0]
      exact hf.2.2.2 ▸ ⟨p.1, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  have hfr := hf.squash hε
  have hdisj : Disjoint (Subtype.val '' L.image)
      (range fun p : Circle × ℂ => f (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2)) := by
    refine disjoint_left.2 fun x hx ⟨p, hpx⟩ => ?_
    refine huv (show (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) ∈ u ×ˢ v from
      ⟨hu (mem_univ p.1), hball ?_⟩) ?_
    swap
    · exact (show f (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) = x from hpx) ▸ hx
    rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hε]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hd : Disjoint L.image hfr.meridianLink.image := by
    refine disjoint_left.2 fun x hx hxμ => ?_
    rw [hfr.meridianLink.image_eq_iUnion, mem_iUnion] at hxμ
    obtain ⟨i, t, rfl⟩ := hxμ
    refine hdisj.notMem_of_mem_left ⟨_, hx, rfl⟩ ?_
    rw [show hfr.meridianLink.curve i t = _ from hfr.curve_meridianLink i t]
    exact ⟨_, rfl⟩
  exact ⟨_, _, hfr, hdisj, _, L.isDisjointUnion_union _ hd, hfr.image_support_meridianLink⟩

end IsSmoothTube

end Knot

end Canon

end
