import Canon.Bridge.Proofs.SpinModular.Pair.DualReading
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Clear
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.ModelChart
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Space coordinates about the site of a slide

The chart of a slide lifts to every copy of the level.  Any surgery link glued onto the copy,
with the framed circles of the tubes read beside it, may be glued anew with the same reading so
that the plane of the chart, less a disc inside the circle slid over, has coordinates in space off
the link.

## Main results

* `HandleCalculus.Detour.slideBand_eq`: the framed core of a tube given in coordinates.
* `HandleCalculus.Detour.exists_slide_coordinates`
-/

noncomputable section

open Set Filter Function Real Module
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus.Detour

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- The coordinates of the model read in the product of the complex line with a line. -/
def planeModel : Model ≃L[ℝ] ℂ × ℝ :=
  Complex.equivRealProdCLM.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The coordinates in components. -/
theorem planeModel_apply (p : Model) : planeModel p = (⟨p.1.1, p.1.2⟩, p.2) := rfl

/-- The region of the model is the domain of a slide. -/
theorem planeModel_mem_slideDomain {p : Model} : planeModel p ∈ slideDomain ↔ p ∈ slideRegion := by
  rw [planeModel_apply]
  show 1 / 2 < ‖(⟨p.1.1, p.1.2⟩ : ℂ)‖ ∧ _ ↔ 1 / 4 < p.1.1 ^ 2 + p.1.2 ^ 2 ∧ _
  rw [Complex.norm_def, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.normSq_mk]
  norm_num [pow_two]

/-- The domain of a slide is open. -/
theorem isOpen_slideDomain : IsOpen slideDomain := by
  simp only [slideDomain, ofPred_and]
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt (by fun_prop)
    continuous_const).inter ((isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const)))

/-- A planar tube in the coordinates of the model. -/
theorem planeModel_symm_planarTube (s : ℝ) (w : ℂ) :
    planeModel.symm (planarTube s w) =
      (((1 + w.re / 8) * cos s, (1 + w.re / 8) * sin s), w.im / 8) := by
  refine planeModel.injective ?_
  rw [planeModel.apply_symm_apply, planeModel_apply, planarTube, Circle.coe_exp]
  simp [Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube which near a point of its core is a map `Φ` after a map `P` into the model has there
the framed core read off these. -/
theorem slideBand_eq {N : Cerf.Node M} {a : Fin N.count} {t : ℝ} {Φ : Model → M}
    {P : ℝ × ℂ → Model} (hP : DifferentiableAt ℝ P (2 * π * t, 0))
    (hΦ : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 4) Φ (P (2 * π * t, 0)))
    (hev : ∀ᶠ x in 𝓝 (2 * π * t, (0 : ℂ)), N.tube a x = Φ (P x)) {v : Model}
    (hv : HasDerivAt (fun r : ℝ => P (2 * π * t, (r : ℂ))) v 0) :
    nodeBand N a t = tangentMap 𝓘(ℝ, Model) (𝓡 4) Φ
      (⟨P (2 * π * t, 0), v⟩ : TangentBundle 𝓘(ℝ, Model) Model) := by
  have hline : HasDerivAt (fun r : ℝ => ((2 * π * t, (r : ℂ)) : ℝ × ℂ)) ((0 : ℝ), (1 : ℂ)) 0 :=
    (hasDerivAt_const (0 : ℝ) _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
  have hD : fderiv ℝ P (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)) = v :=
    (hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique hv
  have hPm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Model) P (2 * π * t, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hP.mdifferentiableAt
  have e2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Model) P (2 * π * t, 0) =
      fderiv ℝ P (2 * π * t, 0) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
  refine Bundle.TotalSpace.ext hev.self_of_nhds (heq_of_eq ?_)
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube a) (2 * π * t, 0) ((0 : ℝ), (1 : ℂ)) =
    mfderiv 𝓘(ℝ, Model) (𝓡 4) Φ (P (2 * π * t, 0)) v
  rw [Filter.EventuallyEq.mfderiv_eq (f₁ := N.tube a) (f := Φ ∘ P) hev, mfderiv_comp _ hΦ hPm,
    ← hD]
  show mfderiv 𝓘(ℝ, Model) (𝓡 4) Φ _ (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Model) P _ _) = _
  rw [e2]
  rfl

variable {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
  {N : Cerf.Node M}

/-- An embedded region in the level is an embedded part of every copy of the level. -/
theorem exists_region_lift (hN : N.IsRegular) (hj : IsLevelCopy N o Y j) {Φ : ℂ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ slideDomain) (hΦi : InjOn Φ slideDomain)
    (hΦd : ∀ p ∈ slideDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hΦl : MapsTo Φ slideDomain N.level) :
    ∃ Ψ : Model → Y.carrier,
      (∀ p ∈ slideRegion, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ p) ∧
      InjOn Ψ slideRegion ∧ ∀ p ∈ slideRegion, j (Ψ p) = Φ (planeModel p) := by
  have hm : MapsTo planeModel slideRegion slideDomain := fun p hp =>
    planeModel_mem_slideDomain.2 hp
  have hs : ContMDiffOn 𝓘(ℝ, Model) (𝓡 4) ∞ (Φ ∘ planeModel) slideRegion :=
    hΦ.comp planeModel.contDiff.contMDiff.contMDiffOn hm
  let U : TopologicalSpace.Opens Model := ⟨slideRegion, isOpen_slideRegion⟩
  obtain ⟨g, hg, hjg⟩ := hj.exists_lift hN
    (hs.comp_contMDiff contMDiff_subtype_val fun x : U => x.2) (fun x : U => hΦl (hm x.2))
  set Ψ : Model → Y.carrier :=
    Function.extend Subtype.val g fun _ => g ⟨((1, 0), 0), by simp [U, slideRegion]; norm_num⟩
  have hΨ : ∀ x : U, Ψ x = g x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hjΨ : ∀ p ∈ slideRegion, j (Ψ p) = Φ (planeModel p) := fun p hp => by
    rw [show Ψ p = g ⟨p, hp⟩ from hΨ ⟨p, hp⟩]
    exact hjg _
  have hΨs : ∀ p ∈ slideRegion, ContMDiffAt 𝓘(ℝ, Model) (𝓡 3) ∞ Ψ p := fun p hp =>
    (contMDiffAt_subtype_iff (U := U) (x := ⟨p, hp⟩)).1
      ((hg _).congr_of_eventuallyEq (Eventually.of_forall hΨ))
  refine ⟨Ψ, fun p hp => ?_, fun a ha b hb e =>
    planeModel.injective (hΦi (hm ha) (hm hb) (by rw [← hjΨ a ha, e, hjΨ b hb])), hjΨ⟩
  have hinj : Injective (mfderiv 𝓘(ℝ, Model) (𝓡 3) Ψ p) := fun a b e => by
    have he : (j ∘ Ψ) =ᶠ[𝓝 p] Φ ∘ planeModel :=
      eventually_of_mem (isOpen_slideRegion.mem_nhds hp) hjΨ
    have hc : mfderiv 𝓘(ℝ, Model) (𝓡 4) (j ∘ Ψ) p a =
        mfderiv 𝓘(ℝ, Model) (𝓡 4) (j ∘ Ψ) p b := by
      rw [mfderiv_comp p (hj.1.mdifferentiableAt (by simp) (x := Ψ p))
        ((hΨs p hp).mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 3) (𝓡 4) j (Ψ p)) e
    rw [he.mfderiv_eq, mfderiv_comp p (((hΦ _ (hm hp)).contMDiffAt
      (isOpen_slideDomain.mem_nhds (hm hp))).mdifferentiableAt (by simp))
      planeModel.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      planeModel.fderiv] at hc
    exact planeModel.injective (hΦd _ (hm hp) hc)
  let D : Model →L[ℝ] E3 := mfderiv 𝓘(ℝ, Model) (𝓡 3) Ψ p
  have hrk : finrank ℝ Model = finrank ℝ E3 := by simp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_slideRegion.mem_nhds hp) hΨs)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk
      (f := D.toLinearMap)).1 hinj⟩

/-- **Coordinates about the site.** A surgery link glued onto the copy of the level, the framed
circles of the tubes being read as loops beside it, may be glued anew, reading alike, so that a
neighbourhood of the plate of the chart of a slide has coordinates in space off it. -/
theorem exists_slide_coordinates {N' : Cerf.Node M} (hN : N.IsRegular) (hj : IsLevelCopy N o Y j)
    {F K : SpatialFramedLink} (hKF : Disjoint K.toFramedLink.image F.toFramedLink.image)
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
    {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) (e₀ : Fin N.count ≃ Fin K.numComponents)
    (hread : ∀ a t, tangentMap (𝓡 3) (𝓡 4) j
      (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.toFramedLink.band (e₀ a) t)) =
        nodeBand N a t)
    {e : Fin N.count ≃ Fin N'.count} {i i₂ : Fin N.count} {Φ : ℂ × ℝ → M}
    (h : N.IsSlideAlong N' e i i₂ Φ) :
    ∃ (ψ' : SphereThree → Y.carrier) (σ' : Fin F.numComponents → ℝ × ℂ → Y.carrier) (η : ℝ)
      (O : Set Model) (q₀ : Model → E3),
      F.toLink.IsSurgeryGluing Y.orientation τ ψ' σ' ∧
      (∀ a t, tangentMap (𝓡 3) (𝓡 4) j
        (tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (K.toFramedLink.band (e₀ a) t)) =
          nodeBand N a t) ∧
      0 < η ∧ η ≤ 1 / 4 ∧ IsOpen O ∧ O ⊆ slideRegion ∧ ContDiffOn ℝ ∞ q₀ O ∧ InjOn q₀ O ∧
      (∀ p ∈ O, Injective (fderiv ℝ q₀ p)) ∧ (∀ P ∈ plate η, ((P, 0) : Model) ∈ O) ∧
      ∀ p ∈ O, q₀ p ∉ F.toLink.image ∧ ∀ v : Model, tangentMap (𝓡 3) (𝓡 4) j
        (tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree)
          (⟨q₀ p, fderiv ℝ q₀ p v⟩ : TangentBundle (𝓡 3) E3)) =
        tangentMap 𝓘(ℝ, Model) (𝓡 4) (Φ ∘ planeModel)
          (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Model) Model) := by
  obtain ⟨-, hΦ, hΦi, hΦd, hΦl, hdis, -, htubej, hin, hline, -⟩ := h
  obtain ⟨Ψ, hΨ, hΨi, hjΨ⟩ := exists_region_lift hN hj hΦ hΦi hΦd hΦl
  set χ := ψ ∘ toSphereThree
  have hKoff : ∀ b t, K.curve b t ∉ F.toLink.image := fun b t hm => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
    have hs : F.curve i s ∈ F.toFramedLink.image := F.toFramedLink.proj_band_mem_image i s
    rw [e] at hs
    exact disjoint_left.1 hKF (K.toFramedLink.proj_band_mem_image b t) hs
  have hχd : ∀ {x}, x ∉ F.toLink.image → ContinuousAt χ x := fun hx =>
    (isLocalDiffeomorphAt_gluing g hx).contMDiffAt.continuousAt
  set B : Set Y.carrier := χ '' K.toLink.image
  have hKsub : K.toLink.image ⊆ F.toLink.imageᶜ := fun x hx => by
    obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
    exact hKoff b t
  have hB : IsCompact B := K.toLink.isCompact_image.image_of_continuousOn fun x hx =>
    (hχd (hKsub hx)).continuousWithinAt
  have hpt : ∀ a t, j (χ (K.curve (e₀ a) t)) = N.tube a (2 * π * t, 0) := fun a t =>
    congrArg Bundle.TotalSpace.proj (hread a t)
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have haxes : ∀ p ∈ slideRegion, Ψ p ∈ B ↔ p ∈ siteAxes := by
    intro p hp
    have hinjp : ∀ q ∈ slideRegion, j (Ψ p) = Φ (planeModel q) → p = q := fun q hq e' => by
      rw [hjΨ p hp] at e'
      exact planeModel.injective (hΦi (planeModel_mem_slideDomain.2 hp)
        (planeModel_mem_slideDomain.2 hq) e')
    constructor
    · rintro ⟨x, hx, hxp⟩
      obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨a, rfl⟩ := e₀.surjective b
      have hp' : j (Ψ p) = N.tube a (2 * π * t, 0) := by rw [← hxp]; exact hpt a t
      by_cases ha₂ : a = i₂
      · rw [ha₂, htubej _ _ h0, ← planeModel.apply_symm_apply (planarTube (2 * π * t) 0)] at hp'
        have hmem : planeModel.symm (planarTube (2 * π * t) 0) ∈ slideRegion := by
          rw [planeModel_symm_planarTube]
          refine ⟨?_, ?_, ?_, by simp⟩ <;> simp only [Complex.zero_re, zero_div, add_zero, one_mul]
          · linarith [cos_sq_add_sin_sq (2 * π * t)]
          · linarith [abs_cos_le_one (2 * π * t)]
          · linarith [abs_sin_le_one (2 * π * t)]
        rw [hinjp _ hmem hp', planeModel_symm_planarTube]
        exact ⟨by simp, .inl (by simp)⟩
      have hin' : N.tube a (2 * π * t, 0) ∈ Φ '' slideDomain :=
        ⟨_, planeModel_mem_slideDomain.2 hp, (hjΨ p hp).symm.trans hp'⟩
      by_cases ha : a = i
      · subst ha
        obtain ⟨y, m, hy, hs⟩ := hin _ _ h0 hin'
        have hper : N.tube a (y / 16 + m * (2 * π), 0) = N.tube a (y / 16, 0) :=
          (show Periodic (fun s => N.tube a (s, (0 : ℂ))) (2 * π) from
            fun s => hN.isTubeSystem.periodic a s 0).int_mul m (y / 16)
        rw [hs, hper, (hline y 0 hy h0).1] at hp'
        have hpl : planeModel ((y, -3), 0) =
            ((⟨y, -3 + (0 : ℂ).re / 8⟩ : ℂ), (0 : ℂ).im / 8) := by
          simp [planeModel_apply]
        rw [← hpl] at hp'
        have hmem : (((y, -3), 0) : Model) ∈ slideRegion :=
          ⟨by nlinarith [sq_nonneg y], hy, by norm_num, by norm_num⟩
        rw [hinjp _ hmem hp']
        exact ⟨rfl, .inr rfl⟩
      · exact absurd ⟨_, ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩, rfl⟩
          (disjoint_left.1 (hdis a ha ha₂) hin')
    · rintro ⟨hz, hc | hl⟩
      · obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, p.1.1 = cos θ ∧ p.1.2 = sin θ := by
          have hn : ‖(⟨p.1.1, p.1.2⟩ : ℂ)‖ = 1 := by
            rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hc, sqrt_one]
          obtain ⟨z, hz'⟩ : ∃ z : Circle, (z : ℂ) = ⟨p.1.1, p.1.2⟩ :=
            ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
          obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
          rw [Circle.coe_exp] at hz'
          exact ⟨θ, by simpa [Complex.exp_ofReal_mul_I_re] using (congrArg Complex.re hz').symm,
            by simpa [Complex.exp_ofReal_mul_I_im] using (congrArg Complex.im hz').symm⟩
        refine ⟨K.curve (e₀ i₂) (θ / (2 * π)), mem_iUnion.2 ⟨_, _, rfl⟩, hj.2.1.injective ?_⟩
        rw [hpt, htubej _ _ h0, hjΨ p hp, mul_div_cancel₀ _ two_pi_pos.ne',
          ← planeModel.apply_symm_apply (planarTube θ 0), planeModel_symm_planarTube]
        refine congrArg (fun q => Φ (planeModel q)) (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
          simp [hθ.1, hθ.2, hz]
      · refine ⟨K.curve (e₀ i) (p.1.1 / (32 * π)), mem_iUnion.2 ⟨_, _, rfl⟩,
          hj.2.1.injective ?_⟩
        rw [hpt, show 2 * π * (p.1.1 / (32 * π)) = p.1.1 / 16 by field_simp; ring,
          (hline _ 0 hp.2.1 h0).1, hjΨ p hp]
        simp [planeModel_apply, hl, hz]
  obtain ⟨ψ', σ', η, g', ⟨W, hW, hBW, hWeq⟩, hη, hη', hplate⟩ :=
    exists_cleared_gluing g hΨ hΨi hB (image_mono hKsub) haxes
  set χ' := ψ' ∘ toSphereThree
  have hread' : ∀ a t, tangentMap (𝓡 3) (𝓡 4) j
      (tangentMap (𝓡 3) (𝓡 3) χ' (K.toFramedLink.band (e₀ a) t)) = nodeBand N a t := fun a t => by
    rw [← hread a t]
    refine congrArg _ (Canon.RibbonValue.tangentMap_congr_nhds ?_)
    show χ' =ᶠ[𝓝 (K.curve (e₀ a) t)] χ
    filter_upwards [(hχd (hKoff _ _)).eventually_mem
      (hW.mem_nhds (hBW ⟨_, mem_iUnion.2 ⟨_, _, rfl⟩, rfl⟩))] with x hx
    exact hWeq (toSphereThree x) hx
  have hloc : ∀ x ∈ F.toLink.imageᶜ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ' x :=
    fun x hx => isLocalDiffeomorphAt_gluing g' hx
  have hinjχ : InjOn χ' F.toLink.imageᶜ := fun x hx y hy e' => Canon.toSphereThree_injective
    (g'.exterior_injective (fun hm => hx (Canon.toSphereThree_injective.mem_set_image.1 hm))
      (fun hm => hy (Canon.toSphereThree_injective.mem_set_image.1 hm)) e')
  have hFc : IsOpen F.toLink.imageᶜ := F.toLink.isCompact_image.isClosed.isOpen_compl
  set O : Set Model := slideRegion ∩ Ψ ⁻¹' (χ' '' F.toLink.imageᶜ)
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hΨ p hp).contMDiffAt.continuousAt.continuousWithinAt) isOpen_slideRegion
    (isOpen_image_of_isLocalDiffeomorphAt hFc hloc)
  set q₀ : Model → E3 := invFunOn χ' F.toLink.imageᶜ ∘ Ψ
  have hq : ∀ p ∈ O, q₀ p ∈ F.toLink.imageᶜ ∧ χ' (q₀ p) = Ψ p := fun p hp =>
    ⟨invFunOn_mem hp.2, invFunOn_eq hp.2⟩
  have hq' : ∀ p ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡 3) ∞ q₀ p := fun p hp => by
    obtain ⟨hm, he⟩ := hq p hp
    refine (hΨ p hp.1).comp (K := 𝓡 3) (P := E3) ?_
    rw [← he]
    exact isLocalDiffeomorphAt_invFunOn hFc hinjχ hm (hloc _ hm)
  have hq'' : ∀ p ∈ O, ContDiffAt ℝ ∞ q₀ p := fun p hp =>
    contMDiffAt_iff_contDiffAt.1 (hq' p hp).contMDiffAt
  refine ⟨ψ', σ', η, O, q₀, g', hread', hη, hη', hO, inter_subset_left,
    fun p hp => (hq'' p hp).contDiffWithinAt,
    fun p hp p' hp' e' => hΨi hp.1 hp'.1 (by rw [← (hq p hp).2, e', (hq p' hp').2]),
    fun p hp => ?_, fun P ⟨h1, h2, h3⟩ => ?_, fun p hp => ⟨(hq p hp).1, fun v => ?_⟩⟩
  · rw [← mfderiv_eq_fderiv]
    exact ((hq' p hp).mfderivToContinuousLinearEquiv (by simp)).injective
  · obtain ⟨x, hx, hxP⟩ := hplate (P, 0) rfl h1 h2 h3
    exact ⟨⟨by show 1 / 4 < P.1 ^ 2 + P.2 ^ 2; linarith, h2.trans_lt (by norm_num),
      h3.trans_lt (by norm_num), by norm_num⟩, x, hx, hxP⟩
  have hd : MDifferentiableAt 𝓘(ℝ, Model) (𝓡 3) q₀ p := (hq' p hp).mdifferentiableAt (by simp)
  have hT : (⟨q₀ p, fderiv ℝ q₀ p v⟩ : TangentBundle (𝓡 3) E3) =
      tangentMap 𝓘(ℝ, Model) (𝓡 3) q₀ (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Model) Model) := by
    rw [tangentMap, mfderiv_eq_fderiv]
    rfl
  have hχ' : MDifferentiableAt (𝓡 3) (𝓡 3) χ' (q₀ p) :=
    (hloc _ (hq p hp).1).mdifferentiableAt (by simp)
  rw [hT, ← tangentMap_comp_at (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Model) Model) hχ' hd,
    ← tangentMap_comp_at (⟨p, v⟩ : TangentBundle 𝓘(ℝ, Model) Model)
      (hj.1.mdifferentiableAt (by simp)) (hχ'.comp p hd)]
  refine Canon.RibbonValue.tangentMap_congr_nhds ?_
  show (j ∘ (χ' ∘ q₀)) =ᶠ[𝓝 p] Φ ∘ planeModel
  filter_upwards [hO.mem_nhds hp] with x hx
  simp only [comp_apply]
  show j (χ' (q₀ x)) = _
  rw [(hq x hx).2, hjΨ x hx.1]

end HandleCalculus.Detour

end
