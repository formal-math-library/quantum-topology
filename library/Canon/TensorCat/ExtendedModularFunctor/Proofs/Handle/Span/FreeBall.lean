/-
A small cube moved in the complement of a graph.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Spanning.Finger.Move
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.RibbonGraph.Replace
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Cubes in the complement of a graph

The interior of a bordism without the points of a graph is connected in every component of the
bordism.  By the disc theorem two positively oriented cubes there, in one component, are carried
onto each other by an identification of the bordism which does not move the graph.

## Main results

* `BordismPresentation.ModularFunctor.exists_freeDomain`.
* `BordismPresentation.ModularFunctor.exists_moveCube`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram DGGPR Set Filter
  Metric
open Function (invFun invFun_eq leftInverse_invFun)
open Knot (coords3)
open Skein (ofCoords3)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A positively oriented embedding of space into a neighbourhood of the closed cube whose open
unit ball covers the closed cube. -/
theorem exists_ball_closedCube {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hcU : closedCube ⊆ U) :
    ∃ j : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ, ContDiff ℝ ∞ j ∧ Function.Injective j ∧
      (∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j v) ∧
      (∀ v, j v ∈ U) ∧ ∀ p ∈ closedCube, ∃ v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, j v = p := by
  have hcube : IsCompact closedCube := by
    have : closedCube = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      Set.ext fun p => and_assoc
    rw [this]
    exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨ε, hε, hsub⟩ := hcube.exists_cthickening_subset_open hU hcU
  set κ : ℝ := 1 / 2 + ε
  have hκ : 0 < κ := by positivity
  set σ : ℝ → ℝ := fun t => 1 / 2 + κ * (2 / Real.pi) * Real.arctan t with hσ
  set sq : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (σ p.1, σ p.2.1, σ p.2.2) with hsq
  have hσd : ∀ t, HasDerivAt σ (κ * (2 / Real.pi) * (1 / (1 + t ^ 2))) t := fun t =>
    ((Real.hasDerivAt_arctan t).const_mul _).const_add _
  have hσi : Function.Injective σ := fun s t h =>
    Real.arctan_injective (mul_left_cancel₀ (by positivity) (add_left_cancel h))
  have hσb : ∀ t, σ t ∈ Ioo (-ε) (1 + ε) := fun t => by
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have e : κ * (2 / Real.pi) * (Real.pi / 2) = κ := by field_simp
    have hp : 0 < κ * (2 / Real.pi) := by positivity
    refine ⟨?_, ?_⟩ <;> simp only [σ, κ] at * <;> nlinarith
  have hsqs : ContDiff ℝ ∞ sq := by
    have : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
    exact (this.comp contDiff_fst).prodMk
      ((this.comp contDiff_snd.fst).prodMk (this.comp contDiff_snd.snd))
  have hsqo : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) sq p := fun p => by
    refine preservesAt_space_of_det3_pos ?_
    have hy : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have hz : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
      hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ))
    have hx := (hσd p.1).comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
    have h : HasFDerivAt sq _ p := hx.prodMk
      (((hσd p.2.1).comp_hasFDerivAt (f := fun x : ℝ × ℝ × ℝ => x.2.1) p hy).prodMk
        ((hσd p.2.2).comp_hasFDerivAt (f := fun x : ℝ × ℝ × ℝ => x.2.2) p hz))
    rw [h.fderiv]
    simp [det3]
    positivity
  set τ : ℝ → ℝ := fun s => Real.tan ((s - 1 / 2) * (Real.pi / 2 / κ))
  have hI : ∀ s ∈ Icc (0 : ℝ) 1,
      (s - 1 / 2) * (Real.pi / 2 / κ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun s hs => by
    have e : κ * (Real.pi / 2 / κ) = Real.pi / 2 := by field_simp
    have hp : 0 < Real.pi / 2 / κ := by positivity
    constructor <;> nlinarith [hs.1, hs.2, show 1 / 2 < κ by simp only [κ]; linarith]
  have hτc : ContinuousOn τ (Icc 0 1) :=
    Real.continuousOn_tan_Ioo.comp (by fun_prop) hI
  have hστ : ∀ s ∈ Icc (0 : ℝ) 1, σ (τ s) = s := fun s hs => by
    simp only [σ, τ, Real.arctan_tan (hI s hs).1 (hI s hs).2]
    field_simp
    ring
  set g : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ofCoords3 (τ p.1, τ p.2.1, τ p.2.2)
  have hg : ContinuousOn g closedCube := ofCoords3.continuous.comp_continuousOn
    ((hτc.comp continuousOn_fst fun p hp => hp.1.1).prodMk
      ((hτc.comp (by fun_prop) fun p hp => hp.1.2).prodMk
        (hτc.comp (by fun_prop) fun p hp => hp.2)))
  obtain ⟨R, hR, hb⟩ := (hcube.image_of_continuousOn hg).isBounded.subset_ball_lt 0 0
  set j : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun v => sq (coords3 (R • v))
  have hsm : ∀ v : EuclideanSpace ℝ (Fin 3), (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (fun v => R • v) v := fun v => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => R • v) v =
      R • ContinuousLinearMap.id ℝ _ from (R • ContinuousLinearMap.id ℝ _).fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, pow_pos hR]
  refine ⟨j, hsqs.comp (coords3.contDiff.comp (contDiff_const_smul R)), fun v w e => ?_,
    fun v => ?_, fun v => hsub ?_, fun p hp => ⟨R⁻¹ • g p, ?_, ?_⟩⟩
  · simp only [j, sq, Prod.mk.injEq] at e
    exact smul_right_injective _ hR.ne' (Knot.coords3_injective
      (Prod.ext (hσi e.1) (Prod.ext (hσi e.2.1) (hσi e.2.2))))
  · exact (hsqo _).comp
      ((Manifold.Orientation.preserves_iff_forall_preservesAt.1 CGP.UnitBall.preserves_coords3
        (R • v)).comp (hsm v) coords3.differentiableAt.mdifferentiableAt
        (differentiableAt_id.const_smul R).mdifferentiableAt)
      (hsqs.differentiable (by simp) _).mdifferentiableAt
      ((coords3.differentiable.comp (differentiable_id.const_smul R)) v).mdifferentiableAt
  · have hd : ∀ t, |σ t - projIcc (0 : ℝ) 1 zero_le_one (σ t)| ≤ ε := fun t => by
      rcases le_total (σ t) 0 with h0 | h0
      · rw [projIcc_of_le_left _ h0, sub_zero, abs_of_nonpos h0]
        linarith [(hσb t).1]
      rcases le_total (σ t) 1 with h1 | h1
      · rw [projIcc_of_mem _ ⟨h0, h1⟩, sub_self, abs_zero]
        exact hε.le
      · rw [projIcc_of_right_le _ h1, abs_of_nonneg (by linarith)]
        linarith [(hσb t).2]
    set x := coords3 (R • v)
    refine mem_cthickening_of_dist_le _ ((projIcc (0 : ℝ) 1 zero_le_one (σ x.1) : ℝ),
      (projIcc (0 : ℝ) 1 zero_le_one (σ x.2.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (σ x.2.2) : ℝ))
      ε _ ⟨⟨Subtype.coe_prop _, Subtype.coe_prop _⟩, Subtype.coe_prop _⟩ ?_
    simp only [Prod.dist_eq, Real.dist_eq]
    exact max_le (hd _) (max_le (hd _) (hd _))
  · have := mem_ball_zero_iff.1 (hb (mem_image_of_mem g hp))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
      inv_mul_lt_iff₀ hR]
    linarith
  · simp only [j, sq, g, smul_inv_smul₀ hR.ne', Skein.coords3_ofCoords3, hστ _ hp.1.1,
      hστ _ hp.1.2, hστ _ hp.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {B : BordismB S.surface S'.surface}

/-- **The room about a graph.**  The interior points of a component off the graph lie in one open
connected set of such points. -/
theorem exists_freeDomain (T : CobordismGraph (S := S) (S' := S') B) (hne : T.nhd.Nonempty)
    {x : B.carrier} (hx : x ∈ (𝓡∂ (2 + 1)).interior B.carrier) :
    ∃ Ω : Set B.carrier, IsOpen Ω ∧ IsPreconnected Ω ∧
      Ω ⊆ (𝓡∂ (2 + 1)).interior B.carrier ∧ Disjoint Ω T.support ∧
      ∀ y ∈ (𝓡∂ (2 + 1)).interior B.carrier, y ∈ connectedComponent x → y ∉ T.support → y ∈ Ω := by
  obtain ⟨V, hVo, hVc, hVi, hVp, hVmem⟩ := T.exists_interior_domain hne hx
  obtain ⟨N, _, _, _, _, ι, hι, he, hr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ (2 + 1)) B.carrier (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
  have : Nonempty N := ⟨(hr.symm ▸ hx : x ∈ range ι).choose⟩
  set Γ := ⋃ ρ, T.diagram.strand ρ '' Icc (0 : ℝ) 1
  set S₀ := Γ ∩ openCube
  have hΓ : IsClosed Γ := isClosed_iUnion_of_finite fun ρ =>
    (isCompact_Icc.image (T.diagram.strand_contDiff ρ).continuous).isClosed
  have hSN : S₀ ⊆ T.nhd := fun z hz => T.support_subset_nhd ⟨Or.inl hz.1, hz.2⟩
  set L := T.chart hne '' S₀
  have hLsupp : L ⊆ T.support := by
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inl (Or.inl (mem_iUnion.2 ⟨hne, z, ⟨Or.inl hz.1, hz.2⟩, rfl⟩))
  have hsupp : ∀ y ∈ (𝓡∂ (2 + 1)).interior B.carrier, y ∈ T.support →
      y ∈ L ∨ ∃ c, ∃ q ∈ unitSquare, T.chart hne (T.diagram.plaque c q) = y := by
    intro y hy hys
    rcases hys with (hys | ⟨s, -, rfl⟩) | ⟨s, -, rfl⟩
    · obtain ⟨_, z, ⟨hz, hzc⟩, rfl⟩ := mem_iUnion.1 hys
      rcases hz with hz | hz
      · exact Or.inl ⟨z, ⟨hz, hzc⟩, rfl⟩
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
        exact Or.inr ⟨c, q, hq, rfl⟩
    all_goals
      refine absurd ?_ ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hy)
      show _ ∈ (𝓡∂ (2 + 1)).boundary B.carrier
      rw [B.boundary_eq]
      first
        | exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
        | exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hloc : ∀ z ∈ T.nhd,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart hne) z := fun z hz =>
    (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart hne) (T.preservesAt_chart hne)
      hz).1
  -- the ribbons are closed in the interior
  have hK : IsClosed (ι ⁻¹' L) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hyL : ι y ∈ closure L := he.continuous.closure_preimage_subset _ hy
    have hys : ι y ∈ T.support := closure_minimal hLsupp T.isClosed_support hyL
    rcases hsupp _ (hr ▸ mem_range_self y) hys with h | ⟨c, q, hq, e⟩
    · exact h
    set z := T.diagram.plaque c q
    have hzc : z ∈ openCube := T.diagram.plaque_mem_openCube c q hq
    have hzN : z ∈ T.nhd := T.support_subset_nhd ⟨T.diagram.plaque_mem_support c hq, hzc⟩
    have hz : z ∈ closure S₀ := mem_closure_iff.2 fun O hO hzO => by
      have ho : IsOpen (T.chart hne '' (O ∩ T.nhd)) :=
        Manifold.isOpen_image_of_isLocalDiffeomorphAt (hO.inter T.isOpen_nhd)
          fun w hw => hloc w hw.2
      obtain ⟨_, ⟨w, hw, rfl⟩, s, hs, hsw⟩ :=
        mem_closure_iff.1 hyL _ ho ⟨z, ⟨hzO, hzN⟩, e⟩
      exact ⟨s, T.injOn_chart hne (hSN hs) hw.2 hsw ▸ hw.1, hs⟩
    exact ⟨z, ⟨closure_minimal inter_subset_left hΓ hz, hzc⟩, e⟩
  have hU : IsPreconnected (ι ⁻¹' V \ ι ⁻¹' L) := by
    have hVr : V ⊆ range ι := hr ▸ hVi
    refine Canon.isPreconnected_diff_of_subset_curveImages (I := 𝓡 3)
      (γ := fun ρ t => invFun ι (T.chart hne (T.diagram.strand ρ t)))
      (s := fun ρ => {t | T.diagram.strand ρ t ∈ T.nhd}) (by simp) (hVo.preimage he.continuous)
      (he.toIsEmbedding.isInducing.isPreconnected_image.1
        (by rwa [image_preimage_eq_of_subset hVr]))
      (fun ρ t ht => ?_) hK ?_
    · set γ := fun t => invFun ι (T.chart hne (T.diagram.strand ρ t))
      have hev : (ι ∘ γ) =ᶠ[𝓝 t] T.chart hne ∘ T.diagram.strand ρ := by
        filter_upwards [(T.isOpen_nhd.preimage
          (T.diagram.strand_contDiff ρ).continuous).mem_nhds ht] with u hu
        exact invFun_eq (hr.symm ▸ MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
          (T.mdifferentiableAt_chart hne hu) (T.bijective_mfderiv_chart hne hu).surjective
          BoundarylessManifold.isInteriorPoint : _ ∈ range ι)
      have hs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (ι ∘ γ) t :=
        (((T.contMDiffOn_chart hne).contMDiffAt (T.isOpen_nhd.mem_nhds ht)).comp t
          (T.diagram.strand_contDiff ρ).contMDiff.contMDiffAt).congr_of_eventuallyEq hev
      exact ((hι _).contMDiffAt_of_comp_o (g := γ)
        (he.toIsEmbedding.isInducing.continuousAt_iff.2 hs.continuousAt) hs).of_le (by simp)
    · rintro y ⟨z, hz, e⟩
      obtain ⟨ρ, t, -, rfl⟩ := mem_iUnion.1 hz.1
      exact mem_iUnion.2 ⟨ρ, t, hSN hz, by
        show invFun ι _ = y
        rw [e, leftInverse_invFun he.injective y]⟩
  refine ⟨ι '' (ι ⁻¹' V \ ι ⁻¹' L), he.isOpenMap _ ((hVo.preimage he.continuous).sdiff hK),
    hU.image _ he.continuous.continuousOn, ?_, ?_, fun y hy hyx hys => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hVi hy.1
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hys
    rcases hsupp _ (hVi hy.1) hys with h | ⟨c, q, hq, e⟩
    exacts [hy.2 h, hVp c q hq (e ▸ hy.1)]
  · obtain ⟨w, rfl⟩ : y ∈ range ι := hr ▸ hy
    exact ⟨w, ⟨hVmem _ hy hyx fun c q hq e => hys (e ▸ Or.inl (Or.inl (mem_iUnion.2
      ⟨hne, _, ⟨T.diagram.plaque_mem_support c hq, T.diagram.plaque_mem_openCube c q hq⟩, rfl⟩))),
      fun h => hys (hLsupp h)⟩, rfl⟩

/-- **A cube moved off the graph.**  Two charts whose closed cubes avoid a graph, in one
component, differ near these cubes by an identification of the bordism which keeps the figure of
the graph. -/
theorem exists_moveCube (T : CobordismGraph (S := S) (S' := S') B) (hne : T.nhd.Nonempty)
    {χ χ' : ℝ × ℝ × ℝ → B.carrier} {U U' : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hcU : closedCube ⊆ U)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U) (hinj : InjOn χ U)
    (hpos : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ p)
    (hfree : ∀ p ∈ closedCube, χ p ∉ T.support)
    (hU' : IsOpen U') (hcU' : closedCube ⊆ U')
    (hχ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ' U') (hinj' : InjOn χ' U')
    (hpos' : ∀ p ∈ U', (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.orientation χ' p)
    (hfree' : ∀ p ∈ closedCube, χ' p ∉ T.support)
    (hcomp : χ' (1 / 2, 1 / 2, 1 / 2) ∈ connectedComponent (χ (1 / 2, 1 / 2, 1 / 2))) :
    ∃ g : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv B B g ∧ T.figure.map g = T.figure ∧
        ∀ p ∈ closedCube, g ∘ χ =ᶠ[𝓝 p] χ' := by
  set c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  have hc : c ∈ closedCube := by norm_num [c, closedCube, unitSquare]
  obtain ⟨Ω, hΩo, hΩc, hΩi, hΩd, hΩmem⟩ :=
    exists_freeDomain T hne ((isLocalDiffeomorphAt_chart hU hχ hpos (hcU hc)).2)
  -- a ball about each cube in this set
  have ball : ∀ (χ : ℝ × ℝ × ℝ → B.carrier) (U : Set (ℝ × ℝ × ℝ)), IsOpen U →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U → InjOn χ U →
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        B.orientation χ p) → ∀ j : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ, ContDiff ℝ ∞ j →
      Function.Injective j → (∀ v, (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j v) →
      (∀ v, j v ∈ U) →
      IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ (χ ∘ j) ∧ Function.Injective (χ ∘ j) ∧
        (Manifold.Orientation.euclidean 3).Preserves B.orientation (χ ∘ j) := by
    intro χ U hU hχ hinj hpos j hj hji hjo hjU
    have ho : ∀ v, (Manifold.Orientation.euclidean 3).PreservesAt B.orientation (χ ∘ j) v :=
      fun v => (hpos _ (hjU v)).comp (hjo v)
        ((hχ.contMDiffAt (hU.mem_nhds (hjU v))).mdifferentiableAt (by simp))
        (hj.differentiable (by simp) v).mdifferentiableAt
    refine ⟨fun v => ?_, fun v w e => hji (hinj (hjU v) (hjU w) e),
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 ho⟩
    obtain ⟨A, hA, -⟩ := ho v
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun z =>
        (hχ.contMDiffAt (hU.mem_nhds (hjU z))).comp z hj.contMDiff.contMDiffAt) ?_
    rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (χ ∘ j) v) = A from funext fun u => (hA u).symm]
    exact A.bijective
  have hs := T.isClosed_support.isOpen_compl
  obtain ⟨j, hj, hji, hjo, hjU, hjc⟩ := exists_ball_closedCube
    ((hχ.continuousOn.isOpen_inter_preimage hU hs).inter
      (hχ'.continuousOn.isOpen_inter_preimage hU' hs))
    fun p hp => ⟨⟨hcU hp, hfree p hp⟩, hcU' hp, hfree' p hp⟩
  obtain ⟨hi, hii, hio⟩ := ball χ U hU hχ hinj hpos j hj hji hjo fun v => (hjU v).1.1
  obtain ⟨hi', hii', hio'⟩ := ball χ' U' hU' hχ' hinj' hpos' j hj hji hjo fun v => (hjU v).2.1
  obtain ⟨v₀, -, hv₀⟩ := hjc c hc
  have hmem : ∀ v, χ (j v) ∈ Ω := fun v => hΩmem _
    (isLocalDiffeomorphAt_chart hU hχ hpos (hjU v).1.1).2
    ((isPreconnected_range hi.contMDiff.continuous).subset_connectedComponent
      ⟨v₀, congrArg χ hv₀⟩ (mem_range_self v)) (hjU v).1.2
  have hmem' : ∀ v, χ' (j v) ∈ Ω := fun v => hΩmem _
    (isLocalDiffeomorphAt_chart hU' hχ' hpos' (hjU v).2.1).2
    (connectedComponent_eq hcomp ▸
      (isPreconnected_range hi'.contMDiff.continuous).subset_connectedComponent
        ⟨v₀, congrArg χ' hv₀⟩ (mem_range_self v)) (hjU v).2.2
  obtain ⟨g, hgo, ⟨K, hK, hKΩ, hfix⟩, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    B.orientation hΩo hΩc (fun y hy => hΩi hy) hi hii hio hmem hi' hii' hio' hmem'
  have hoff : ∀ y ∈ T.support, g =ᶠ[𝓝 y] id := fun y hy =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds
      fun h => disjoint_left.1 hΩd (hKΩ h) hy) fun z hz => hfix z hz
  refine ⟨g, isBordismEquiv_of_eq_off g (hgo _) hK (hKΩ.trans hΩi) hfix, ?_, fun p hp => ?_⟩
  · refine Prod.ext ((image_congr fun z hz => BordismFigure.map_point_eq_self z
      (hoff _ (T.fst_mem_of_mem_figure hz).1)).trans (image_id' _))
      ((image_congr fun w hw => ?_).trans (image_id' _))
    refine Prod.ext (funext fun q => (hoff _ (Or.inl (Or.inl ?_))).self_of_nhds) rfl
    rw [T.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)
  · obtain ⟨v, hv, rfl⟩ := hjc p hp
    have hjl : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j := fun v => by
      obtain ⟨A, hA, -⟩ := hjo v
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun z => hj.contMDiff.contMDiffAt) ?_
      rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) j v) = A from funext fun u => (hA u).symm]
      exact A.bijective
    filter_upwards [hjl.isOpenMap.image_mem_nhds (isOpen_ball.mem_nhds hv)] with q ⟨w, hw, hwq⟩
    rw [← hwq]
    exact hg w (ball_subset_closedBall hw)

end BordismPresentation.ModularFunctor

end
