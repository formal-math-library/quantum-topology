/-
The strands as a framed link, and the sign of their tubes.
-/
import Canon.Other.Proofs.Lemmas.Knot.Framing.HomotopicNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes

/-!
# The strands as a framed link

The derivative of a tube in the imaginary direction of the cross section frames its core as the
real one does, up to homotopy.  Where a tube runs with a ribbon tube its frame is positive.

## Main definitions

* `HandleCalculus.ChainMail.tubeLink`: the link framed by the imaginary direction of its tubes.

## Main results

* `HandleCalculus.ChainMail.framingNumber_tubeLink`
* `HandleCalculus.ChainMail.frameDet_pos_of_ribbon`
-/

open Set Metric Function Topology Filter
open scoped Real ContDiff
open Canon (SpatialFramedLink IsFraming AreFramingsHomotopic)
open Canon.CraneYetter Canon.Link Canon.Link.IsOpenTubeFamily

noncomputable section

namespace HandleCalculus.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → E}

/-- Tubes with their cross sections turned by a unit number are tubes. -/
theorem isOpenTubeFamily_turned (h : L.IsOpenTubeFamily τ) (c : Circle) :
    L.IsOpenTubeFamily fun i p => τ i (p.1, (c : ℂ) * p.2) where
  smooth i := (h.smooth i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  periodic i t z := h.periodic i t _
  deriv_bijective i p := by
    let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.mul ℝ ℂ (c : ℂ))
    have hA : Bijective A := by
      refine ⟨fun p q e => ?_, fun q => ⟨(q.1, (c : ℂ)⁻¹ * q.2), ?_⟩⟩
      · exact Prod.ext (congrArg Prod.fst e :)
          (mul_left_cancel₀ (Circle.coe_ne_zero c) (congrArg Prod.snd e :))
      · exact Prod.ext rfl (mul_inv_cancel_left₀ (Circle.coe_ne_zero c) q.2)
    have hd : HasFDerivAt (fun q : ℝ × ℂ => τ i (q.1, (c : ℂ) * q.2))
        ((fderiv ℝ (τ i) (A p)).comp A) p :=
      ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp p A.hasFDerivAt
    rw [hd.fderiv]
    exact (h.deriv_bijective i _).comp hA
  eq_imp i j p q e := by
    obtain ⟨h1, h2, h3⟩ := h.eq_imp i j _ _ e
    exact ⟨h1, mul_left_cancel₀ (Circle.coe_ne_zero c) h2, h3⟩
  core i t := by simpa using h.core i t

/-- The derivative in any unit direction of the cross section is a framing. -/
theorem isFraming_normalField (h : L.IsOpenTubeFamily τ) (c : Circle) (i : Fin L.numComponents) :
    IsFraming (L.curve i) (normalField τ (c : ℂ) i) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.mul ℝ ℂ (c : ℂ))
  have e : normalField (fun i p => τ i (p.1, (c : ℂ) * p.2)) 1 i = normalField τ (c : ℂ) i :=
    funext fun t => by
      have hd : HasFDerivAt (fun q : ℝ × ℂ => τ i (q.1, (c : ℂ) * q.2))
          ((fderiv ℝ (τ i) (A (t, 0))).comp A) (t, 0) :=
        ((h.smooth i).differentiable (by simp) _).hasFDerivAt.comp (t, (0 : ℂ)) A.hasFDerivAt
      simp [normalField, hd.fderiv, A]
  exact e ▸ (isOpenTubeFamily_turned h c).isFraming_normalField i

/-- The link framed by the derivative of its tubes in the imaginary direction. -/
def tubeLink (h : L.IsOpenTubeFamily τ) : SpatialFramedLink where
  toLink := L
  framing := normalField τ Complex.I
  isFraming i := isFraming_normalField h ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩ i

/-- It has the framings of the tubes. -/
theorem framingNumber_tubeLink {f : Fin L.numComponents → ℤ} (h : L.HasTubeFramings τ f)
    (i : Fin L.numComponents) : (tubeLink h.1).framingNumber i = f i := by
  rw [← h.framingNumber_eq i]
  refine (SpatialFramedLink.framingNumber_eq_of_areFramingsHomotopic
    ⟨fun u => normalField τ (Circle.exp (u * (π / 2)) : ℂ) i, ?_,
      fun u => isFraming_normalField h.1 _ i, ?_, ?_⟩).symm
  · refine (((h.1.smooth i).fderiv_right (by simp)).comp
      (contDiff_snd.prodMk contDiff_const)).clm_apply (contDiff_const.prodMk ?_)
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul
      contDiff_const).cexp
  · simp
  · simp [Complex.exp_pi_div_two_mul_I]

/-- Where a tube runs with a ribbon tube its velocity and the two derivatives across it are a
positive frame. -/
theorem frameDet_pos_of_ribbon (h : L.IsOpenTubeFamily τ) {j : Fin L.numComponents}
    (B : BlockArcs) (a : Fin 10) (c : E)
    (hblock : ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ e : ℂ, ‖e‖ ≤ 1 →
      ∃ b : Circle, onSolidTorus (τ j) (b, e) = c + ribbonTube (B.arc a) (s, e))
    (hrun : L.RunsAlong (fun s => c + B.arc a s) (Ioo (-1) 2) true) (t : ℝ) :
    0 < frameDet (deriv (L.curve j) t) (normalField τ 1 j t) (normalField τ Complex.I j t) := by
  set γ := B.arc a
  set s : ℝ := 1 / 2
  have hs : s ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num [s]
  obtain ⟨b, hb⟩ := hblock s hs 0 (by simp)
  set u : ℝ := Complex.arg b / (2 * π)
  have hu : τ j (u, 0) = c + ribbonTube γ (s, 0) := hb
  obtain ⟨r, hr, hvel⟩ := hrun j u s hs (by rw [← h.core, hu, ribbonTube_zero])
  replace hr : 0 < r := by simpa using hr
  rw [deriv_const_add] at hvel
  -- the ribbon tube read in the tube
  set Dτ := fderiv ℝ (τ j) (u, 0)
  let e := (LinearEquiv.ofBijective Dτ.toLinearMap (h.deriv_bijective j _)).toContinuousLinearEquiv
  have hst : HasStrictFDerivAt (τ j) (e : ℝ × ℂ →L[ℝ] E) (u, 0) :=
    ((h.smooth j).contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨-, D, hD, -, -⟩ := ribbonTube_deriv B a s (e := 0) (by norm_num)
  set Λ : ℝ × ℂ → ℝ × ℂ :=
    fun p => hst.localInverse (τ j) _ _ (c + ribbonTube γ p)
  have hΛ : HasFDerivAt Λ ((e.symm : E →L[ℝ] ℝ × ℂ).comp D) (s, 0) := by
    have h1 := hst.to_localInverse.hasFDerivAt
    rw [hu] at h1
    exact h1.comp (s, 0) (hD.const_add c)
  have hright : ∀ᶠ p in 𝓝 (s, (0 : ℂ)), τ j (Λ p) = c + ribbonTube γ p := by
    have h1 := hst.eventually_right_inverse
    rw [hu] at h1
    exact (continuousAt_const.add hD.continuousAt).eventually h1
  have hsnd : (fun p => (Λ p).2) =ᶠ[𝓝 (s, 0)] Prod.snd := by
    filter_upwards [hright, (isOpen_Ioo.preimage continuous_fst).mem_nhds (show (s, (0 : ℂ)).1 ∈ _
      from hs), (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        (show ‖(s, (0 : ℂ)).2‖ < 1 by simp)] with p hp hp1 hp2
    obtain ⟨b', hb'⟩ := hblock p.1 hp1 p.2 (le_of_lt hp2)
    exact (h.eq_imp j j _ _ (hb'.trans hp.symm)).2.1.symm
  have hM : ∀ v, (e.symm (D v)).2 = v.2 := fun v => congrFun (congrArg DFunLike.coe
    (((hasFDerivAt_snd (𝕜 := ℝ)).comp (s, (0 : ℂ)) hΛ).unique
      (hasFDerivAt_snd.congr_of_eventuallyEq hsnd))) v
  have hDτ : ∀ v, D v = (e.symm (D v)).1 • Dτ (1, 0) + Dτ (0, v.2) := fun v => by
    rw [← map_smul, ← map_add, show (e.symm (D v)).1 • ((1 : ℝ), (0 : ℂ)) + (0, v.2) =
      e.symm (D v) from Prod.ext (by simp) (by simp [hM])]
    exact (e.apply_symm_apply _).symm
  -- the derivatives of the ribbon tube
  have hline : ∀ z : ℂ, D (0, z) = (tubeRadius * z.re) • shadowNormal (deriv γ s) +
      (tubeRadius * z.im) • !₂[0, 0, 1] := fun z => by
    have hl : HasDerivAt (fun x : ℝ => ((s, x • z) : ℝ × ℂ)) (0, z) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const z).congr_deriv (one_smul _ _))
    have h1 : HasDerivAt (fun x : ℝ => ribbonTube γ (s, x • z)) (D (0, z)) 0 :=
      hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have e : (fun x : ℝ => ribbonTube γ (s, x • z)) = fun x => γ s + x •
        ((tubeRadius * z.re) • shadowNormal (deriv γ s) +
          (tubeRadius * z.im) • (!₂[0, 0, 1] : E)) := funext fun x => by
      simp [ribbonTube, smul_add, smul_smul, add_assoc]
      ring_nf
    rw [e] at h1
    exact h1.unique
      ((((hasDerivAt_id (0 : ℝ)).smul_const _).congr_deriv (one_smul _ _)).const_add (γ s))
  have hcore : deriv (L.curve j) u = Dτ (1, 0) := by
    have h1 := h.fderiv_core j u
    simp [Dτ, h1, frameMap_apply]
  have hvel' : deriv γ s = r⁻¹ • Dτ (1, 0) := by
    rw [← hcore, hvel, inv_smul_smul₀ hr.ne']
  have hfield : ∀ z : ℂ, normalField τ z j u =
      (tubeRadius * z.re) • shadowNormal (deriv γ s) + (tubeRadius * z.im) • !₂[0, 0, 1] -
        ((e.symm (D (0, z))).1 * r) • deriv γ s := fun z => by
    rw [← hline, hvel', mul_smul, smul_inv_smul₀ hr.ne']
    exact eq_sub_of_add_eq' (hDτ (0, z)).symm
  have hpos : 0 < frameDet (deriv (L.curve j) u) (normalField τ 1 j u)
      (normalField τ Complex.I j u) := by
    have hq : 0 < deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2 := by
      rcases B.shadow_regular a s with h | h <;> positivity
    rw [hvel, hfield, hfield]
    simp [frameDet, Matrix.det_fin_three, shadowNormal, Matrix.vecHead, Matrix.vecTail]
    have hsq := Real.sqrt_pos.2 hq
    have ht : (0 : ℝ) < tubeRadius := by norm_num [tubeRadius]
    have hgoal : 0 < r * tubeRadius ^ 2 * (√(deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2))⁻¹ *
        (deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) := by positivity
    refine lt_of_lt_of_eq hgoal ?_
    ring
  have h1 := h.frameDet_mul_pos j u
  have h2 := h.frameDet_mul_pos j t
  exact (mul_pos_iff_of_pos_left ((mul_pos_iff_of_pos_right hpos).1 h1)).1 h2

end HandleCalculus.ChainMail

end
