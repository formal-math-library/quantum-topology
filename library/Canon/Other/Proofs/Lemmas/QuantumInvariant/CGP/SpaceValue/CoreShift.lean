import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CircleFramings
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMeridianLinking
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.StraightCores
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryPresentation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# New cores pushed along their tubes

A small translation of the discs of tubes in the sphere moves the new cores of a surgery off a link
along them. The parallel that is carried onto the old place of a core is, seen in the source, a
round meridian circle of the component with framing zero. As the exchange of circle factors
reverses orientation, the tube in the source is negative, and a positive copy of space about the
meridian circle has the component running downwards.

## Main results

* `Canon.SpatialFramedLink.isCarriedBy_inSphere`
* `Canon.SphereSurgery.exists_coreShift`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open SolidTorus Link.IsOpenTubeFamily

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map into the sphere carries a framed link onto one from space when it carries the curves,
and the pushed framings are the images of fields homotopic to the framings there. -/
theorem SpatialFramedLink.isCarriedBy_inSphere {f : E3 → SphereThree} (L L' : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hcur : ∀ i t, f (L.curve i t) = toSphereThree (L'.curve (e i) t))
    (hfr : ∀ i, ∃ v, AreFramingsHomotopic (L'.curve (e i)) v (L'.framing (e i)) ∧ ∀ t,
      (mfderiv (𝓡 3) (𝓡 3) f (L.curve i t) (L.framing i t) : E3) =
        mfderiv (𝓡 3) (𝓡 3) toSphereThree (L'.curve (e i) t) (v t))
    (c : Fin L'.numComponents → UnrolledWeightModule r) :
    EmbeddedRibbonGraph.IsCarriedBy f (L.toFramedLink.toRibbonGraph (c ∘ e)).1
      (SpaceRibbonGraph.inSphere (L'.toFramedLink.toRibbonGraph c)) := by
  refine ⟨e, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun i => i.elim0,
    fun d => d.elim0, fun d => d.elim0, fun i => ?_, fun i => i.elim0⟩
  change Fin L.numComponents at i
  obtain ⟨v, ⟨W, hW, hWf, hW0, hW1⟩, hv⟩ := hfr i
  let Φ : ℝ × ℝ → TangentBundle (𝓡 3) SphereThree := fun q =>
    tangentMap (𝓡 3) (𝓡 3) toSphereThree ⟨L'.curve (e i) q.2, W q.1 q.2⟩
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ Φ := by
    refine (contMDiff_toSphereThree.contMDiff_tangentMap (by simp)).comp ?_
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, E3).prod 𝓘(ℝ, E3)) ∞
        fun q : ℝ × ℝ => (L'.curve (e i) q.2, uncurry W q) :=
      ((L'.smooth (e i)).comp contDiff_snd).contMDiff.prodMk hW.contMDiff
    rw [chartedSpaceSelf_prod] at h2
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (I := 𝓘(ℝ, E3)) (n := ∞)).comp h2
  refine ⟨CircleReparam.id, Φ, ⟨fun t _ => hcur i t, hΦ.contMDiffOn,
    fun u _ t _ => ⟨rfl, ?_⟩, fun t _ => ⟨?_, ?_⟩, fun u _ t ht => ht.elim⟩, fun u t => ?_⟩
  · show LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (𝓡 3) (toSphereThree ∘ L'.curve (e i)) univ t
      (1 : ℝ) : E3), mfderiv (𝓡 3) (𝓡 3) toSphereThree (L'.curve (e i) t) (W u t)]
    rw [mfderivWithin_univ, mfderiv_comp t (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((L'.smooth (e i)).contMDiff.mdifferentiableAt (by simp))]
    set A : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) toSphereThree (L'.curve (e i) t) with hA
    have hd : (mfderiv 𝓘(ℝ) (𝓡 3) (L'.curve (e i)) t (1 : ℝ) : E3) = deriv (L'.curve (e i)) t := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (L'.curve (e i)) t (1 : ℝ) = _
      exact fderiv_apply_one_eq_deriv
    show LinearIndependent ℝ ![A (mfderiv 𝓘(ℝ) (𝓡 3) (L'.curve (e i)) t (1 : ℝ)), A (W u t)]
    rw [hd]
    have hAi : Injective A := mfderiv_toSphereThree_injective _
    refine (LinearIndependent.pair_iff' fun h0 =>
      L'.deriv_ne_zero (e i) t (hAi (h0.trans A.map_zero.symm))).2 fun a ha => ?_
    rw [← map_smul] at ha
    exact (hWf u).ne_smul_deriv t a (hAi ha).symm
  · show mfderiv (𝓡 3) (𝓡 3) toSphereThree (L'.curve (e i) t) (W 0 t) = _
    rw [hW0]
    exact (hv t).symm
  · show mfderiv (𝓡 3) (𝓡 3) toSphereThree (L'.curve (e i) t) (W 1 t) = _
    rw [hW1]
    rfl
  · show tangentMap (𝓡 3) (𝓡 3) toSphereThree ⟨L'.curve (e i) (t + 1), W u (t + 1)⟩ = Φ (u, t)
    rw [L'.periodic (e i) t, (hWf u).periodic t]

/-- A small translation of the plane near the origin, supported in a given disc. -/
private theorem exists_translation {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, 4 * ρ < δ ∧ ∃ Ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ w : ℂ, ‖w‖ ≤ 2 * ρ → Ψ w = w - ρ) ∧ ∀ w : ℂ, δ / 2 ≤ ‖w‖ → Ψ w = w := by
  let b : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨B, hB⟩ := ((b.contDiff (n := ⊤)).continuous_fderiv (by simp)
    ).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set ρ := min (δ / 16) (1 / (2 * (B + 1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρδ : ρ ≤ δ / 16 := min_le_left _ _
  set X : ℂ → ℂ := fun w => b w • (-(ρ : ℂ))
  have hX : ContDiff ℝ ∞ X := b.contDiff.smul contDiff_const
  have hsmall : ∀ w, ‖fderiv ℝ X w‖₊ ≤ 1 / 2 := fun w => by
    have hd := ((b.contDiff (n := ⊤)).differentiable (by simp) w).hasFDerivAt.smul_const (-(ρ : ℂ))
    rw [← NNReal.coe_le_coe, coe_nnnorm, hd.fderiv, ContinuousLinearMap.norm_smulRight_apply]
    simp only [norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    refine (mul_le_mul (hB w) (min_le_right _ _) hρ.le hB0).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  obtain ⟨T, U, hT, hU, hUT, hTU, hTx⟩ := exists_displacement_family hX hsmall
  let Ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := ⟨T 1, U 1, hUT 1, hTU 1⟩
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hΨ : ∀ w, Ψ w = w + X w := fun w => by
    show T 1 w = _
    rw [hTx, Real.smoothTransition.one, one_smul]
  refine ⟨ρ, hρ, by linarith, Ψ, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hΨ]
    simp only [X, b.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      (show ‖w‖ ≤ δ / 4 by linarith)), one_smul, sub_eq_add_neg]
  · rw [hΨ]
    simp only [X, b.zero_of_le_dist (show δ / 2 ≤ dist w 0 by simpa using hw), zero_smul, add_zero]

namespace SphereSurgery

variable (P : SphereSurgery)

/-- The circle at radius `ρ` of a disc of a tube, framed along the tube, has framing zero. -/
private theorem hasPushOffLinking_discCircle (i : Fin P.link.numComponents) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasPushOffLinking (fun t => P.tube i (0, (ρ : ℂ) * unitPoint t))
      (fun t => fderiv ℝ (P.tube i) (0, (ρ : ℂ) * unitPoint t) (1, 0)) 0 := by
  have hT := P.tubes.1
  set η : ℂ → E3 := fun z => P.tube i (0, (ρ : ℂ) * z)
  have hm : ContDiff ℝ ∞ fun z : ℂ => ((0 : ℝ), (ρ : ℂ) * z) :=
    contDiff_const.prodMk (contDiff_const.mul contDiff_id)
  have hd : ∀ z w, fderiv ℝ η z w = fderiv ℝ (P.tube i) (0, (ρ : ℂ) * z) (0, (ρ : ℂ) * w) :=
    fun z w => by
      have h1 : HasFDerivAt (fun z : ℂ => ((0 : ℝ), (ρ : ℂ) * z))
          ((0 : ℂ →L[ℝ] ℝ).prod ((ρ : ℂ) • ContinuousLinearMap.id ℝ ℂ)) z :=
        (hasFDerivAt_const (0 : ℝ) z).prodMk ((hasFDerivAt_id z).const_mul (ρ : ℂ))
      rw [show η = P.tube i ∘ fun z : ℂ => ((0 : ℝ), (ρ : ℂ) * z) from rfl,
        (((hT.smooth i).differentiable (by simp) _).hasFDerivAt.comp z h1).fderiv]
      simp
  have hu : ∀ t, rimPoint t = unitPoint t := fun t => by
    rw [rimPoint_eq, unitPoint_eq_exp]
  simp only [← hu]
  refine hasPushOffLinking_rim_zero (η := η) ((hT.smooth i).comp hm) (fun z _ a b e => ?_)
    (fun a _ b _ e => ?_) ?_ (fun t => ?_) fun t w e => ?_
  · rw [hd, hd] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ)
      (congrArg Prod.snd ((hT.deriv_bijective i _).1 e))
  · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ) (hT.eq_imp i i _ _ e).2.1
  · exact (((hT.smooth i).fderiv_right (by norm_num)).comp (hm.comp contDiff_rimPoint)).clm_apply
      contDiff_const
  · simp only [periodic_rimPoint t]
  · rw [hd] at e
    exact zero_ne_one (congrArg Prod.fst ((hT.deriv_bijective i _).1 e))

/-- A tube with a positive new solid torus is negative. -/
private theorem preservesOrientationAt_tube_neg {n : ℕ} {σ : Fin n → Circle × ℂ → SphereThree}
    (hpos : IsFramedLinkTubes (ManifoldOrientation.sphere 3) σ) (j : Fin n)
    (i : Fin P.link.numComponents) (hi : ∀ p, P.core i p = σ j (Link.tubeCover p)) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3) (P.tube i) p :=
  haveI : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  PreservesOrientationAt.of_comp_left
    (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_toSphereThree _))
    (P.gluing.isSurgeryExchange.symm.negative_of_positive
      (fun q => (hpos.preservesOrientationAt_tubeCover j q).congr (.of_forall hi)) p)
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    ((P.tubes.1.smooth i).differentiable (by simp) _).mdifferentiableAt

/-- A copy of space about the circle at radius `ρ` of a disc of a negative tube, inside the part of
the tube of radius `√2 ρ`: it is positive, and the component runs downwards on its axis. -/
private theorem exists_discCircleChart {i : Fin P.link.numComponents}
    (hneg : PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3) (P.tube i) 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (φ : E3 → E3) (s : ℝ → ℝ), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
      Injective φ ∧ IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
      StrictAnti s ∧ Continuous s ∧ (∀ x, φ x ∈ P.link.toLink.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∀ x, ∃ (q : ℝ) (z : ℂ), φ x = P.tube i (q, z) ∧ ‖z‖ < √2 * ρ ∧
        (z = 0 → x 0 = 0 ∧ x 1 = 0)) ∧
      (∀ z, φ !₂[0, 0, z] = P.link.curve i (s z)) ∧
      ∀ t, P.tube i (0, (ρ : ℂ) * unitPoint t) =
        φ !₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0] := by
  have hR : 0 < √2 * ρ := by positivity
  set T : Fin P.link.numComponents → ℝ × ℂ → E3 :=
    fun k p => P.tube k (p.1, squeeze (√2 * ρ) p.2) with hTdef
  have hT : P.link.toLink.IsOpenTubeFamily T := P.tubes.1.shrink fun _ => hR
  have hnegT : PreservesOrientationAt coverManifoldOrientation (-standardOrientation 3)
      (T i) 0 :=
    PreservesOrientationAt.comp (g := P.tube i)
      (f := fun p : ℝ × ℂ => (p.1, squeeze (√2 * ρ) p.2))
      (show PreservesOrientationAt _ _ (P.tube i) ((0 : ℝ), squeeze (√2 * ρ) (0 : ℂ)) by
        rw [squeeze_zero]; exact hneg) (preservesOrientationAt_squeeze_zero hR)
      ((P.tubes.1.smooth i).differentiable (by simp) _).mdifferentiableAt
      ((isLocalDiffeomorphAt_squeeze hR 0).mdifferentiableAt (by simp))
  obtain ⟨ε, hε, hdet⟩ := hT.exists_det_pos i
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain rfl : ε = -1 := hε.resolve_left fun h => by
    subst h
    obtain ⟨γ, hγ, hw⟩ := hT.isMeridianLoop_tube i one_ne_zero hdet
    have e : (fun t => (γ (Circle.exp (2 * π * t)) : E3)) = fun t => T i (0, unitPoint t) :=
      funext fun t => by rw [hw]; simp [unitPoint]
    have hd := hT.areDisjointLoops_tubeMeridian i i
    have h1 := Link.linkingNumber_isMeridianLoop hγ i (e ▸ hd)
    have h2 := hT.linkingNumber_tubeMeridian_of_negative hnegT hd
    rw [show Canon.linkingNumber (e ▸ hd : AreDisjointLoops _ (P.link.toLink.curve i)) =
      Canon.linkingNumber hd by simp only [Canon.linkingNumber, e]] at h1
    simp [h1] at h2
  obtain ⟨hloc, hinj, hor, hmem, haxis⟩ := hT.axisChart_tube i hε0 hdet
  set φ₀ : E3 → E3 := fun x => T i (Real.arctan (x 2) / (2 * π), ⟨x 0, (-1) * x 1⟩) with hφ₀
  let A : E3 ≃L[ℝ] E3 := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 0, -v 1, -v 2]
      invFun := fun v => !₂[v 0, -v 1, -v 2]
      map_add' := fun v w => by ext k; fin_cases k <;> simp <;> ring
      map_smul' := fun a v => by ext k; fin_cases k <;> simp
      left_inv := fun v => by ext k; fin_cases k <;> simp
      right_inv := fun v => by ext k; fin_cases k <;> simp }
  have hA : ∀ v, A v = !₂[v 0, -v 1, -v 2] := fun _ => rfl
  have hφ : ∀ x, φ₀ (A x) =
      P.tube i (-(Real.arctan (x 2) / (2 * π)), squeeze (√2 * ρ) ⟨x 0, x 1⟩) := fun x => by
    simp [hφ₀, hTdef, hA, Real.arctan_neg, neg_div]
  refine ⟨φ₀ ∘ A, fun z => -(Real.arctan z / (2 * π)), fun x => ?_, hinj.comp A.injective,
    fun x => ?_, (Real.arctan_strictMono.div_const Real.two_pi_pos).neg, by fun_prop,
    fun x => ?_, fun x => ⟨_, _, hφ x, norm_squeeze_lt hR _, fun h => ?_⟩, fun z => ?_,
    fun t => ?_⟩
  · exact (A.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := E3) (hloc _)
  · refine PreservesOrientationAt.comp (g := φ₀) (f := A) (hor _) ?_
      ((hloc _).mdifferentiableAt (by simp)) A.differentiableAt.mdifferentiableAt
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv, A.fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hA]
  · rw [comp_apply, hmem (A x), hA]
    simp
  · have h0 := squeeze_injective (h.trans (squeeze_zero _).symm)
    exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
  · rw [comp_apply, hφ, ← P.tubes.1.core]
    simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl, squeeze_zero]
  · have hu : (⟨Real.cos (2 * π * t), Real.sin (2 * π * t)⟩ : ℂ) = unitPoint t := by
      rw [unitPoint_eq_exp]
      apply Complex.ext
      · exact (Complex.exp_ofReal_mul_I_re _).symm
      · exact (Complex.exp_ofReal_mul_I_im _).symm
    rw [comp_apply, hφ]
    refine congrArg (P.tube i) (Prod.ext (by simp) ?_)
    show (ρ : ℂ) * unitPoint t =
      squeeze (√2 * ρ) ⟨Real.cos (2 * π * t), Real.sin (2 * π * t)⟩
    rw [hu, squeeze_eq hR, norm_unitPoint, Complex.real_smul, one_pow, one_add_one_eq_two]
    congr 2
    field_simp

/-- The chosen new cores are pushed along their tubes off the link they come from, fixing a closed
set off that link. Seen in the source, the old place of such a core is a meridian circle of the
component with framing zero, about which the component runs downwards. -/
theorem exists_coreShift (F : SpatialFramedLink)
    (idx : Fin F.numComponents → Fin P.link.numComponents) (hidx : Injective idx)
    {τ : Fin F.numComponents → ℝ × ℂ → E3} (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hpos : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube τ))
    (hcore : ∀ j p, P.core (idx j) p = toSphereThree (τ j p))
    {S : Set SphereThree} (hS : IsClosed S) (hFS : Disjoint (toSphereThree '' F.toLink.image) S) :
    ∃ (h : Diffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞) (C : SpatialFramedLink)
      (e : Fin C.numComponents ≃ Fin F.numComponents),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) h ∧
      (∀ᶠ x in 𝓝ˢ S, h x = x) ∧
      (∀ j t, h (P.core (idx j) (t, 0)) ∉ toSphereThree '' F.toLink.image) ∧
      (∀ j, ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ w' : ℂ,
        (∀ t, h (P.core (idx j) (t, w)) = toSphereThree (τ j (t, w'))) ∧
        ∀ t v, ‖v‖ ≤ ‖w'‖ → toSphereThree (τ j (t, v)) ∉ S) ∧
      (∀ j, C.framingNumber j = 0) ∧ Disjoint P.link.toLink.image C.toLink.image ∧
      (∀ j t, h (P.glue (toSphereThree (C.curve j t))) = toSphereThree (F.curve (e j) t)) ∧
      (∀ c : Fin F.numComponents → UnrolledWeightModule r,
        EmbeddedRibbonGraph.IsCarriedBy (h ∘ P.glue ∘ toSphereThree)
          (C.toFramedLink.toRibbonGraph (c ∘ e)).1
          (SpaceRibbonGraph.inSphere (F.toFramedLink.toRibbonGraph c))) ∧
      ∀ j, ∃ (φ : E3 → E3) (s : ℝ → ℝ), (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧
        Function.Injective φ ∧
        IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ ∧
        StrictAnti s ∧ Continuous s ∧
        (∀ x, φ x ∈ P.link.toLink.image ∪ (P.glue ∘ toSphereThree) ⁻¹' S ∪
          (⋃ (k) (_ : k ≠ j), range (C.curve k)) ↔ x 0 = 0 ∧ x 1 = 0) ∧
        (∀ z, φ !₂[0, 0, z] = P.link.curve (idx (e j)) (s z)) ∧
        ∀ t, C.curve j t = φ !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0] := by
  have hT := P.tubes.1
  -- tubes of one radius that miss the closed set
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j t v, ‖v‖ < δ → toSphereThree (τ j (t, v)) ∉ S := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨δ, hδ, hsub⟩ := hτ.1.exists_thin j (hS.preimage continuous_toSphereThree)
      fun t ht => disjoint_left.1 hFS ⟨_, mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩ ht
    filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hδ)] with a ha t v hv
    exact hsub t v (hv.trans_le ha)
  obtain ⟨δ, hδS, hδ : 0 < δ⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨ρ, hρ, hρδ, Ψ, hΨin, hΨout⟩ := exists_translation hδ
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hnρ : ∀ s, ‖(ρ : ℂ) * unitPoint s‖ = ρ := fun s => by
    rw [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  obtain ⟨h, ho, hh, hfix⟩ := hpos.exists_diffeomorph_supported
    (fun _ => (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr Ψ)
    (fun _ => ⟨δ / 2, fun q hq => Prod.ext rfl (hΨout q.2 hq)⟩)
  have hst : ∀ j p, sphereTube τ j (Link.tubeCover p) = toSphereThree (τ j p) := fun j p =>
    congrArg toSphereThree (Link.onSolidTorus_tubeCover (hτ.1.periodic j) p)
  have hhτ : ∀ j t v, h (toSphereThree (τ j (t, v))) = toSphereThree (τ j (t, Ψ v)) :=
    fun j t v => by
      rw [← hst, hh, ← hst]
      rfl
  have hcore' : ∀ j t w, ‖w‖ ≤ 2 * ρ →
      h (P.core (idx j) (t, w)) = toSphereThree (τ j (t, w - ρ)) := fun j t w hw => by
    rw [hcore, hhτ, hΨin w hw]
  -- the circles in the source
  have hC : ∀ i t, toSphereThree (P.tube i (0, (ρ : ℂ) * unitPoint t)) ∉
      P.link.toLink.sphereImage := fun i t hm => by
    obtain ⟨x, hx, hxe⟩ := hm
    obtain ⟨k, s, hks⟩ := mem_iUnion.1 hx
    rw [← hT.core, ← toSphereThree_injective hxe.symm] at hks
    exact mul_ne_zero hρ' (Circle.coe_ne_zero _) (hT.eq_imp k i _ _ hks).2.1.symm
  have hder : ∀ i t, HasDerivAt (fun t => P.tube i (0, (ρ : ℂ) * unitPoint t))
      (fderiv ℝ (P.tube i) (0, (ρ : ℂ) * unitPoint t)
        (0, (ρ : ℂ) * (2 * π * Complex.I * unitPoint t))) t := fun i t =>
    ((hT.smooth i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_unitPoint t).const_mul (ρ : ℂ)))
  have hw₀ : ∀ t, (ρ : ℂ) * (2 * π * Complex.I * unitPoint t) ≠ 0 := fun t => by
    simp [hρ', Real.pi_ne_zero, unitPoint]
  let C : SpatialFramedLink :=
    { numComponents := F.numComponents
      curve := fun j t => P.tube (idx j) (0, (ρ : ℂ) * unitPoint t)
      smooth := fun j => (hT.smooth _).comp
        (contDiff_const.prodMk (contDiff_const.mul contDiff_unitPoint))
      periodic := fun j t => by simp only [unitPoint_add_one]
      deriv_ne_zero := fun j t e => by
        rw [(hder _ t).deriv, ← map_zero (fderiv ℝ (P.tube (idx j)) (0, (ρ : ℂ) * unitPoint t))]
          at e
        exact hw₀ t (congrArg Prod.snd ((hT.deriv_bijective _ _).1 e))
      eq_imp := fun j k s t e => by
        obtain ⟨hjk, hz, -⟩ := hT.eq_imp _ _ _ _ e
        refine ⟨hidx hjk, rimPoint_eq_imp ?_⟩
        rw [rimPoint_eq, rimPoint_eq, ← unitPoint_eq_exp, ← unitPoint_eq_exp]
        exact mul_left_cancel₀ hρ' hz
      framing := fun j t => fderiv ℝ (P.tube (idx j)) (0, (ρ : ℂ) * unitPoint t) (1, 0)
      isFraming := fun j =>
        { smooth := (((hT.smooth _).fderiv_right (by norm_num)).comp
            (contDiff_const.prodMk (contDiff_const.mul contDiff_unitPoint))).clm_apply
              contDiff_const
          periodic := fun t => by simp only [unitPoint_add_one]
          ne_smul_deriv := fun t a e => by
            rw [(hder _ t).deriv, ← map_smul] at e
            simpa using congrArg Prod.fst ((hT.deriv_bijective _ _).1 e) } }
  have hglue : ∀ j t q, P.glue (toSphereThree (P.tube (idx j) (q, (ρ : ℂ) * unitPoint t))) =
      P.core (idx j) (t, (ρ : ℂ) * unitPoint q) := fun j t q =>
    (P.gluing.gluing (idx j) t q ρ hρ).symm
  have hgoal : ∀ j t, h (P.glue (toSphereThree (C.curve j t))) =
      toSphereThree (F.curve j t) := fun j t => by
    show h (P.glue (toSphereThree (P.tube (idx j) (0, _)))) = _
    rw [hglue, hcore' j t _ (by rw [hnρ]; linarith), ← hτ.1.core]
    simp [unitPoint]
  refine ⟨h, C, Equiv.refl _, ho, ?_, fun j t hm => ?_, fun j => ?_, fun j => ?_, ?_, hgoal,
    fun c => ?_, fun j => ?_⟩
  · -- the support is a compact set off `S`
    set K := ⋃ j, sphereTube τ j '' (univ ×ˢ Metric.closedBall (0 : ℂ) (δ / 2))
    have hK : IsClosed K := (isCompact_iUnion fun j => (isCompact_univ.prod
      (isCompact_closedBall _ _)).image (hτ.1.isOpenEmbedding_sphereTube j).continuous).isClosed
    refine eventually_nhdsSet_iff_exists.2 ⟨Kᶜ, hK.isOpen_compl, fun x hx hxK => ?_,
      fun x hx => ?_⟩
    · obtain ⟨j, q, ⟨-, hq⟩, rfl⟩ := mem_iUnion.1 hxK
      exact hδS j _ q.2 ((mem_closedBall_zero_iff.1 hq).trans_lt (half_lt_self hδ)) hx
    · by_cases hxr : ∀ j, x ∉ range (sphereTube τ j)
      · exact hfix x hxr
      · obtain ⟨j, q, rfl⟩ : ∃ j q, sphereTube τ j q = x := by simpa using hxr
        rw [hh]
        refine congrArg _ (Prod.ext rfl (hΨout q.2 (le_of_not_gt fun hq => hx ?_)))
        exact mem_iUnion.2 ⟨j, q, ⟨mem_univ _, mem_closedBall_zero_iff.2 hq.le⟩, rfl⟩
  · -- the new cores leave the link
    rw [hcore' j t 0 (by simp; linarith)] at hm
    obtain ⟨k, s, hks⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 hm)
    rw [← hτ.1.core] at hks
    exact hρ' (neg_eq_zero.1 (by simpa using (hτ.1.eq_imp k j _ _ hks).2.1))
  · -- the punctured neighbourhoods of the new cores
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hρ)] with w hw
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨w - ρ, fun t => hcore' j t w (by linarith), fun t v hv => hδS j t v ?_⟩
    have := norm_sub_le w (ρ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.le] at this
    linarith
  · exact C.framingNumber_eq_of_hasPushOffLinking j (P.hasPushOffLinking_discCircle (idx j) hρ.ne')
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx'
    exact hC (idx j) t (mem_image_of_mem _ hx)
  · -- the framings
    set a : ℂ := (ρ : ℂ) * (2 * π * Complex.I * unitPoint 0)
    refine C.isCarriedBy_inSphere F (Equiv.refl _) hgoal (fun j =>
      ⟨fun t => fderiv ℝ (τ j) (t, 0) (0, a), ?_, fun t => ?_⟩) c
    · refine (show AreFramingsHomotopic (F.curve j) _ (Link.tubeVector τ j) from ?_).trans
        (areFramingsHomotopic_of_hasPushOffLinking (F.smooth j) (F.periodic j) (F.deriv_ne_zero j)
          (fun s t e => (F.eq_imp j j s t e).2) (hτ.1.isFraming_tubeVector j) (F.isFraming j)
          (hτ.hasPushOffLinking j) (F.hasPushOffLinking_framingNumber j))
      refine ⟨fun u t => fderiv ℝ (τ j) (t, 0) (0, Complex.exp ((1 - u : ℝ) * Complex.log a)), ?_,
        fun u => hτ.1.isFraming_transversal j (Complex.exp_ne_zero _), ?_, ?_⟩
      · exact (((hτ.1.smooth j).fderiv_right (by norm_num)).comp
          (contDiff_snd.prodMk contDiff_const)).clm_apply (contDiff_const.prodMk
            (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
              contDiff_const).cexp))
      · funext t
        simp [Complex.exp_log (hw₀ 0), a]
      · funext t
        simp [Link.tubeVector]
    · -- the pushed framing, from the exchanged circles
      show (mfderiv (𝓡 3) (𝓡 3) (h ∘ P.glue ∘ toSphereThree) (C.curve j t) (C.framing j t) : E3) =
        mfderiv (𝓡 3) (𝓡 3) toSphereThree (F.curve j t) (fderiv ℝ (τ j) (t, 0) (0, a))
      set f := h ∘ P.glue ∘ toSphereThree
      set γ : ℝ → E3 := fun q => P.tube (idx j) (q, (ρ : ℂ) * unitPoint t) with hγdef
      set ξ : ℝ → E3 := fun q => τ j (t, (ρ : ℂ) * unitPoint q - ρ) with hξdef
      have hγ : HasDerivAt γ (C.framing j t) 0 :=
        ((hT.smooth (idx j)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ((ρ : ℂ) * unitPoint t)))
      have hξ : HasDerivAt ξ (fderiv ℝ (τ j) (t, 0) (0, a)) 0 := by
        have h1 := ((hτ.1.smooth j).differentiable (by simp)
          ((t, (ρ : ℂ) * unitPoint 0 - ρ) : ℝ × ℂ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            ((hasDerivAt_const (0 : ℝ) t).prodMk
              (((hasDerivAt_unitPoint 0).const_mul (ρ : ℂ)).sub_const (ρ : ℂ)))
        rw [show (ρ : ℂ) * unitPoint 0 - ρ = 0 by simp [unitPoint]] at h1
        exact h1
      have he : f ∘ γ = toSphereThree ∘ ξ := funext fun q => by
        show h (P.glue (toSphereThree (P.tube (idx j) _))) = _
        rw [hglue, hcore' j t _ (by rw [hnρ]; linarith)]
        rfl
      have hξ0 : ξ 0 = F.curve j t := by simp [ξ, unitPoint, ← hτ.1.core]
      have hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (γ 0) :=
        (h.mdifferentiable (by simp) _).comp (γ 0)
          (((P.gluing.exterior_localDiffeomorph _ (hC (idx j) t)).mdifferentiableAt (by simp)).comp
            (γ 0) (contMDiff_toSphereThree.mdifferentiableAt (by simp)))
      have e1 := mfderiv_comp_apply (I := 𝓘(ℝ)) (x := (0 : ℝ)) (f := γ) hf
        hγ.differentiableAt.mdifferentiableAt (1 : ℝ)
      have e2 := mfderiv_comp_apply (I := 𝓘(ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (x := (0 : ℝ)) (f := ξ)
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        hξ.differentiableAt.mdifferentiableAt (1 : ℝ)
      have k : ∀ {l : ℝ → E3} {v : E3}, HasDerivAt l v 0 →
          (mfderiv 𝓘(ℝ) (𝓡 3) l 0 (1 : ℝ) : E3) = v := fun hl => by
        rw [mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (F := E3)).trans hl.deriv
      rw [he, e2, k hγ, k hξ, hξ0] at e1
      exact e1.symm
  · -- the copies of space about the circles
    obtain ⟨φ, s, hloc, hinj, hor, hs, hsc, hmem, hin, hax, hcirc⟩ := P.exists_discCircleChart
      (P.preservesOrientationAt_tube_neg hpos j (idx j) (fun p => by rw [hcore, hst]) 0) hρ
    refine ⟨φ, s, hloc, hinj, hor, hs, hsc, fun x => ⟨fun hx => ?_, fun hx =>
      Or.inl (Or.inl ((hmem x).2 hx))⟩, hax, hcirc⟩
    obtain ⟨q, z, hφ, hz, hz0⟩ := hin x
    rcases hx with (hx | hx) | hx
    · exact (hmem x).1 hx
    · refine hz0 (by_contra fun hne => ?_)
      have hlt : ‖z‖ < δ := hz.trans (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two])
      rw [mem_preimage, comp_apply, hφ, ← norm_mul_unitPoint_arg z,
        ← P.gluing.gluing _ _ _ _ (norm_pos_iff.2 hne), hcore] at hx
      exact hδS j _ _ (by rwa [norm_mul, norm_unitPoint, mul_one, Complex.norm_real, norm_norm]) hx
    · obtain ⟨k, hk, t, ht⟩ := mem_iUnion₂.1 hx
      exact absurd (hidx (hT.eq_imp _ _ _ _ (ht.trans hφ)).1) hk

end SphereSurgery

end Canon

end
