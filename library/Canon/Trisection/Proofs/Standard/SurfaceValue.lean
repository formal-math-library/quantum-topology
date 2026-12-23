/-
Curves of the standard surface as framed loops of the surgered manifold.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PairValue
import Canon.Trisection.Proofs.Standard.Bands
import Canon.Trisection.Proofs.Standard.Surgered

/-!
# Curves of the standard surface as framed loops

Curves of the standard surface, framed by the decrease of its function, are framed loops in space;
in the manifold surgered along pushed meridians they are the curves framed by the collar.

## Main definitions and results

* `HandleCalculus.Standard.squeezedCollar`: the collar of the standard surface in space, squeezed
  and turned round.
* `HandleCalculus.Standard.surfaceBand_squeezedCollar`: its framing of a curve.
* `HandleCalculus.Standard.exists_surfaceFramedLink`: the framed link of disjoint curves.
* `HandleCalculus.Standard.isPairPresentation_surfaceLink`: the link is read in the surgered
  manifold as the curves framed by the collar.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Standard

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl)

variable {G k : ℕ} (m : HandleModel G)

/-- The collar of the standard surface in space, squeezed and increasing towards the negative
values of the function. -/
def squeezedCollar (z : m.f.ZeroSet × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  m.collar.layerCollar.toFun (z.1, Real.arctan (-z.2) / π)

/-- The squeezed collar starts at the surface. -/
theorem squeezedCollar_zero (p : m.f.ZeroSet) : squeezedCollar m (p, 0) = incl p := by
  show m.collar.toFun (p, Real.arctan (-0) / π) = incl p
  rw [neg_zero, Real.arctan_zero, zero_div, m.collar.apply_zero]

/-- The squeezed collar is smooth. -/
theorem contMDiff_squeezedCollar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (squeezedCollar m) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.arctan (-t) / π :=
    (Real.contDiff_arctan.comp contDiff_neg).div_const _
  exact m.collar.isLocalDiffeomorph.contMDiff.comp
    (contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd))

/-- A curve framed by the squeezed collar has the decrease of the function as its framing, with the
factor `π⁻¹`. -/
theorem surfaceBand_squeezedCollar (γ : ℝ → m.f.ZeroSet) (t : ℝ) :
    surfaceBand (squeezedCollar m) γ t = ⟨incl (γ t), -π⁻¹ •
      differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar.toFun (γ t, 0) (0, 1)⟩ := by
  set σ : m.f.ZeroSet × ℝ → m.f.ZeroSet × ℝ := Prod.map id fun s => Real.arctan (-s) / π
  have hd : HasDerivAt (fun s : ℝ => Real.arctan (-s) / π) (-π⁻¹) 0 := by
    simpa [neg_div, one_div] using ((hasDerivAt_neg (0 : ℝ)).arctan).div_const π
  have hσ : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) σ (γ t, 0)
      (((ContinuousLinearMap.id ℝ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (-π⁻¹)).comp (ContinuousLinearMap.snd ℝ _ _))) :=
    ((hasMFDerivAt_id _).comp (I' := 𝓡 2) (γ t, (0 : ℝ)) (hasMFDerivAt_fst _)).prodMk
      ((hd.hasFDerivAt).hasMFDerivAt.comp (γ t, (0 : ℝ)) (hasMFDerivAt_snd _))
  refine Bundle.TotalSpace.ext (squeezedCollar_zero m (γ t)) (heq_of_eq ?_)
  show differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (m.collar.toFun ∘ σ) (γ t, 0) (0, 1) = _
  rw [differential_comp (m.collar.isLocalDiffeomorph.mdifferentiable (by simp) _)
    hσ.mdifferentiableAt, ContinuousLinearMap.comp_apply,
    show differential ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) σ (γ t, 0) = _ from hσ.mfderiv]
  have hσ0 : σ (γ t, 0) = (γ t, 0) := by simp [σ]
  rw [hσ0, ← map_smul]
  congr 1
  exact Prod.ext (show (0 : EuclideanSpace ℝ (Fin 2)) = -π⁻¹ • 0 from (smul_zero _).symm)
    (show ((1 : ℝ) • -π⁻¹ : ℝ) = -π⁻¹ • (1 : ℝ) by simp)

variable {g : ℕ}

/-- Disjoint curves of the surface with the framings of the squeezed collar are a framed link. -/
theorem exists_surfaceFramedLink (γ : Fin g → SimpleClosedCurve (𝓡 2) m.f.ZeroSet)
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) :
    ∃ (K : SpatialFramedLink) (e : Fin g ≃ Fin K.numComponents),
      ∀ i t, K.toFramedLink.band (e i) t = surfaceBand (squeezedCollar m) (γ i) t := by
  let v : Fin g → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t =>
    (surfaceBand (squeezedCollar m) (γ i) t).2
  have hv : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => squeezedCollar m (γ i q.1, q.2) := fun i => by
    refine ContMDiff.contDiff ?_
    exact (contMDiff_squeezedCollar m).comp
      (((γ i).contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  have hev : ∀ i t, v i t = fderiv ℝ (fun q : ℝ × ℝ => squeezedCollar m (γ i q.1, q.2)) (t, 0)
      (0, 1) := fun i t => by
    have hp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ))
        (fun q : ℝ × ℝ => (γ i q.1, q.2)) (t, 0)
        (((differential 𝓘(ℝ) (𝓡 2) (γ i) t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      ((((γ i).contMDiff_toFun.mdifferentiable (by simp) t).hasMFDerivAt).comp (t, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).hasMFDerivAt).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).hasMFDerivAt
    show differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (squeezedCollar m) (γ i t, 0) (0, 1) = _
    rw [← mfderiv_eq_fderiv,
      show (fun q : ℝ × ℝ => squeezedCollar m (γ i q.1, q.2)) =
        squeezedCollar m ∘ fun q : ℝ × ℝ => (γ i q.1, q.2) from rfl,
      mfderiv_comp (t, (0 : ℝ)) ((contMDiff_squeezedCollar m).mdifferentiable (by simp) _)
        hp.mdifferentiableAt, hp.mfderiv]
    show _ = differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (squeezedCollar m) (γ i t, 0)
      (differential 𝓘(ℝ) (𝓡 2) (γ i) t 0, 1)
    rw [map_zero]
  refine ⟨
    { numComponents := g
      curve := fun i t => incl (γ i t)
      smooth := fun i => (RegularFunction.contMDiff_incl.comp (γ i).contMDiff_toFun).contDiff
      periodic := fun i t => congrArg incl ((γ i).periodic t)
      deriv_ne_zero := fun i t h => (γ i).immersion t
        (RegularFunction.injective_differential_incl (γ i t)
          ((RegularFunction.differential_incl_velocity (γ i) t).trans (h.trans (map_zero _).symm)))
      eq_imp := fun i j s t h => by
        have e := RegularFunction.isEmbedding_incl.injective h
        obtain rfl : i = j := by_contra fun hne =>
          disjoint_left.1 (hγ hne) ⟨s, rfl⟩ ⟨t, e.symm⟩
        exact ⟨rfl, (γ i).injective_mod s t e⟩
      framing := v
      isFraming := fun i => ⟨?_, fun t => ?_, fun t r h => ?_⟩ },
    Equiv.refl _, fun i t => Bundle.TotalSpace.ext (squeezedCollar_zero m (γ i t)).symm HEq.rfl⟩
  · rw [show v i = fun t => fderiv ℝ (fun q : ℝ × ℝ => squeezedCollar m (γ i q.1, q.2)) (t, 0)
      (0, 1) from funext (hev i)]
    exact (((hv i).fderiv_right (m := ∞) le_rfl).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  · show (surfaceBand (squeezedCollar m) (γ i) (t + 1)).2 = _
    rw [show surfaceBand (squeezedCollar m) (γ i) (t + 1) = surfaceBand (squeezedCollar m) (γ i) t
      from congrArg (fun p => tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (squeezedCollar m)
        ⟨(p, 0), (0, 1)⟩) ((γ i).periodic t)]
  · have hb := congrArg (fun T : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) => T.2)
      (surfaceBand_squeezedCollar m (γ i) t)
    have hd : deriv (fun s => incl (γ i s)) t =
        differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) m.collar.toFun (γ i t, 0)
          ((γ i).velocity t, 0) := by
      rw [← RegularFunction.differential_incl_velocity,
        show (incl (f := m.f)) = m.collar.toFun ∘ fun p => (p, (0 : ℝ)) from
          funext fun p => (m.collar.apply_zero p).symm,
        differential_comp (f := fun p => (p, (0 : ℝ)))
          (m.collar.isLocalDiffeomorph.mdifferentiable (by simp) _)
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)]
      show differential _ _ m.collar.toFun (γ i t, 0) _ = _
      congr 1
      show mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun p => (p, (0 : ℝ))) (γ i t) _ = _
      rw [show mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun p : m.f.ZeroSet => (p, (0 : ℝ))) (γ i t) =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0 from
          ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)).mfderiv]
      rfl
    have e : (-π⁻¹ : ℝ) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = r • ((γ i).velocity t, 0) :=
      (bijective_differential (m.collar.isLocalDiffeomorph (γ i t, 0)) (by simp)).1 <| by
        rw [map_smul, map_smul, ← hd]
        exact hb.symm.trans h
    simpa using congrArg Prod.snd e

/-- **The pushed meridians and the curves of the surface present the surgered manifold with the
curves framed by the collar.** -/
theorem isPairPresentation_surfaceLink {N : ClosedOrientedManifold 3}
    {b : Fin k → SignedBand m.f.ZeroSet}
    (hb : Pairwise (Disjoint on fun i => range (b i).band)) {ψ : SphereThree → N.carrier}
    {τ : Fin k → ℝ × ℂ → N.carrier}
    (g₀ : (surfaceLink m.collar.layerCollar b hb).toLink.IsSurgeryGluing N.orientation
      (surfaceTube m.collar.layerCollar b) ψ τ)
    (γ : Fin g → ℝ → m.f.ZeroSet) (K : SpatialFramedLink) (e : Fin g ≃ Fin K.numComponents)
    (hK : ∀ i t, K.toFramedLink.band (e i) t = surfaceBand (squeezedCollar m) (γ i) t) :
    IsPairPresentation N (fun i => surfaceBand (turnedCollar m ψ) (γ i))
      (surfaceLink m.collar.layerCollar b hb) K e := by
  set c := m.collar.layerCollar
  set L := surfaceLink c b hb
  have hside : ∀ p t, toSphereThree (c.toFun (p, t)) ∈ (toSphereThree '' m.f.lowSide)ᶜ ↔ 0 ≤ t :=
    m.collar.sphereCollar_mem_high_iff
  have hcurve : ∀ i t, K.curve (e i) t = incl (γ i t) := fun i t =>
    (congrArg Bundle.TotalSpace.proj (hK i t)).trans (squeezedCollar_zero m (γ i t))
  have hoff : ∀ p, toSphereThree (incl p) ∉ L.toLink.sphereImage := fun p =>
    disjoint_left.1 (disjoint_sphereImage_surfaceLink c b hb hside)
      (.inr ⟨p, congrArg toSphereThree (m.collar.apply_zero p)⟩)
  refine ⟨disjoint_left.2 fun x hx hxL => ?_, surfaceTube c b, ψ, τ,
    hasTubeFramings_surfaceTube c b hb, g₀, fun i t => ?_⟩
  · obtain ⟨p, s, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    refine hoff (γ (e.symm p) s) ?_
    rw [← hcurve (e.symm p) s, show e (e.symm p) = p from e.apply_symm_apply _]
    exact ⟨_, image_toFramedLink L ▸ hxL, rfl⟩
  · rw [hK]
    have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        (squeezedCollar m (γ i t, 0)) := by
      rw [squeezedCollar_zero]
      exact (g₀.isLocalDiffeomorphAt_comp_toSphereThree fun h =>
        hoff _ ⟨_, h, rfl⟩).mdifferentiableAt (by simp)
    exact (tangentMap_comp_at _ hmd ((contMDiff_squeezedCollar m).mdifferentiable (by simp) _)).symm

end HandleCalculus.Standard

end
