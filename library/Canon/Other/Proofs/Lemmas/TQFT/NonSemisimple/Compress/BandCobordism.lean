import Canon.Other.Proofs.Lemmas.Manifold.Tube.Meridian
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.BandSurgery
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CoreLink
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# The surgered identity cylinder with a coloured core

The surgery on a band in the identity cylinder, with the vertical arcs carried along, the new core
coloured by a module of the degree of the band and the class carried along, is a decorated
cobordism of the surface with itself.

## Main definitions

* `Canon.DecoratedSurface.BandSurgery.coreLoop`
* `Canon.DecoratedSurface.BandSurgery.cylinder`

## Main results

* `Canon.DecoratedSurface.BandSurgery.mem_image_cylinder`
* `Canon.DecoratedSurface.BandSurgery.loopHomologyClass_meridian`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon.DecoratedSurface.BandSurgery

open Link (tubeCover)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)

theorem band_mem_compl_points (p : ℝ × ℝ) : B.band p ∈ S.pointsᶜ := fun h =>
  B.range_band (mem_range_self p) (Or.inl h)

private theorem exists_coreLoop : ∃ γ : C(Circle, S.Punctured),
    ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : S.surface.carrier) = B.band (t, 0) :=
  exists_circleLoop (B.isAnnularBand.contMDiff.continuous.comp (by fun_prop))
    (fun t => B.isAnnularBand.periodic t 0) fun _ => B.band_mem_compl_points _

/-- The core of the band, as a loop off the points. -/
def coreLoop : C(Circle, S.Punctured) := B.exists_coreLoop.choose

theorem coreLoop_exp (t : ℝ) :
    (B.coreLoop (Circle.exp (2 * π * t)) : S.surface.carrier) = B.band (t, 0) :=
  B.exists_coreLoop.choose_spec t

theorem mem_exterior_of_mem_points {p : S.Tube} (h : p.1 ∈ S.points) :
    p ∈ B.exterior :=
  B.mem_exterior_of_notMem_band fun hb => B.range_band hb (Or.inl h)

theorem strandBand_mem_exterior (i : Fin S.numPoints) (t : ℝ) :
    (S.strandBand i t).proj ∈ B.exterior :=
  B.mem_exterior_of_mem_points ⟨i, rfl⟩

theorem tube_mem_exterior {q : Circle × ℂ} (hq : q.2 ≠ 0) : B.tube q ∈ B.exterior :=
  (B.isSurgery.gluing.link.tube 0).notMem hq

theorem coreTube_eq_glue {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    B.coreTube q = B.glue (B.tube (exchangeCircles (discConj q))) := by
  have h : (discConj q).2 ≠ 0 := (map_ne_zero_iff _ Complex.conjCLE.injective).2 hq
  rw [B.isSurgery.gluing.gluing 0 _ _ (exchangeCircles_snd_ne_zero h), Prod.mk.eta,
    exchangeCircles_exchangeCircles h]
  rfl

/-- The vertical arcs carried along, with the new core coloured by `U`. -/
@[reducible]
def graph (U : UnrolledWeightModule r) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) B.manifold.carrier where
  numLoops := 1
  numEdges := S.numPoints
  numCoupons := 0
  numEnds := S.numPoints + S.numPoints
  loop _ := B.manifold.straightCore B.coreTube
  edge i t := tangentMap (collarModel 2) (collarModel 2) B.glue (S.strandBand i t)
  coupon := Fin.elim0
  loopColour _ := U
  edgeColour := S.colour
  label := Fin.elim0
  endpoint := S.verticalGraph.endpoint
  isFramedLinkBand := B.manifold.isFramedLinkBand_straightCore
    (fun i => (B.isFramedLinkTubes_coreTube.tube i).isLocalDiffeomorph)
    (fun i => (B.isFramedLinkTubes_coreTube.tube i).isOpenEmbedding.injective)
    B.isFramedLinkTubes_coreTube.disjoint
  smooth_edge i := by
    have h := (B.isSurgery.gluing.contMDiffOn.mono B.exterior_eq.le).contMDiffOn_tangentMapWithin
      (m := ∞) le_rfl B.isOpen_exterior.uniqueMDiffOn
    refine (h.comp (S.contMDiffOn_strandBand i)
      fun t _ => B.strandBand_mem_exterior i t).congr fun t _ => ?_
    exact (tangentMapWithin_eq_tangentMap
      (B.isOpen_exterior.uniqueMDiffWithinAt (B.strandBand_mem_exterior i t))
      ((B.isLocalDiffeomorphAt_glue (B.strandBand_mem_exterior i t)).mdifferentiableAt
        (by simp))).symm
  independent_edge i t ht := by
    have hd := B.isLocalDiffeomorphAt_glue (B.strandBand_mem_exterior i t)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
    have hγ := S.verticalGraph.mdifferentiableWithinAt_edge i ht
    have hli := (S.verticalGraph.independent_edge i t ht).map'
      (mfderiv (collarModel 2) (collarModel 2) B.glue (S.strandBand i t).proj).toLinearMap
      (LinearMap.ker_eq_bot.2 (bijective_differential hd (by simp)).1)
    show LinearIndependent ℝ
      (M := TangentSpace (collarModel 2) (B.glue (S.strandBand i t).proj))
      ![mfderivWithin 𝓘(ℝ) (collarModel 2) (B.glue ∘ fun u => (S.strandBand i u).proj)
          (Icc 0 1) t (1 : ℝ),
        mfderiv (collarModel 2) (collarModel 2) B.glue (S.strandBand i t).proj
          (S.strandBand i t).2]
    rw [mfderiv_comp_mfderivWithin t (hd.mdifferentiableAt (by simp)) hγ hu]
    convert hli using 1
    all_goals first | rfl | (funext j; fin_cases j <;> rfl)
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge := fun p hp q hq h => S.verticalGraph.injOn_edge hp hq
    (B.injOn_glue (B.strandBand_mem_exterior _ _) (B.strandBand_mem_exterior _ _) h)
  injOn_coupon p := p.1.elim0
  loop_ne_edge _ j s t _ h :=
    B.glue_notMem_core (B.strandBand_mem_exterior j t)
      ⟨Circle.exp (2 * π * s), h⟩
  loop_notMem_coupon _ _ i := i.elim0
  edge_notMem_coupon _ _ _ i := i.elim0
  end_notMem_coupon _ _ _ _ i := i.elim0
  attached _ _ i := i.elim0

theorem mem_image_graph {U : UnrolledWeightModule r} {x : B.manifold.carrier} :
    x ∈ (B.graph U).image ↔ x ∈ coreCircle B.coreTube ∨ x ∈ B.glue '' S.verticalGraph.image := by
  constructor
  · rintro (h | h)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
      rcases e with e | e
      · exact .inl ⟨Circle.exp (2 * π * t), rfl⟩
      · exact .inr ⟨_, S.verticalGraph.edge_mem_image e ht, rfl⟩
    · exact Fin.elim0 (mem_iUnion.1 h).choose
  · rintro (⟨z, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨⟨t, w⟩, htw⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
      refine Or.inl (mem_iUnion.2 ⟨.inl 0, t, mem_univ _, ?_⟩)
      show B.coreTube (tubeCover (t, 0)) = B.coreTube (z, 0)
      exact congrArg B.coreTube (Prod.ext (congrArg Prod.fst htw :) rfl)
    · rcases hp with h | h
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 h
        rcases e with e | e
        · exact Fin.elim0 e
        · exact Or.inl (mem_iUnion.2 ⟨.inr e, t, ht, rfl⟩)
      · exact Fin.elim0 (mem_iUnion.1 h).choose

theorem coreTube_mem_image_graph {U : UnrolledWeightModule r} (q : Circle × ℂ) :
    B.coreTube q ∈ (B.graph U).image ↔ q.2 = 0 := by
  rw [B.mem_image_graph]
  constructor
  · intro h
    by_contra hq
    rcases h with h | ⟨p, hp, he⟩
    · exact (B.isFramedLinkTubes_coreTube.tube 0).notMem hq h
    · have hp' := S.mem_image_verticalGraph.1 hp
      rw [B.coreTube_eq_glue hq] at he
      have hx := B.injOn_glue (B.mem_exterior_of_mem_points hp')
        (B.tube_mem_exterior (exchangeCircles_snd_ne_zero
          ((map_ne_zero_iff _ Complex.conjCLE.injective).2 hq))) he
      exact B.range_band (B.tube_mem _).1 (Or.inl (hx ▸ hp'))
  · exact fun hq => .inl ⟨q.1, congrArg B.coreTube (Prod.ext rfl hq.symm)⟩

theorem notMem_core_of_notMem_image {U : UnrolledWeightModule r} {x : B.manifold.carrier}
    (h : x ∉ (B.graph U).image) : x ∈ (coreCircle B.coreTube)ᶜ :=
  fun hx => h (B.mem_image_graph.2 (.inl hx))

/-- The complement of the graph seen on the surface off its points. -/
def projection (U : UnrolledWeightModule r) : C(↥(B.graph U).imageᶜ, S.Punctured) where
  toFun x := ⟨(B.unglue x).1, fun h => x.2 (B.mem_image_graph.2 (.inr
    ⟨_, S.mem_image_verticalGraph.2 h, (B.glue_unglue (B.notMem_core_of_notMem_image x.2)).2⟩))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.comp (continuous_iff_continuousAt.2 fun x => ?_)) _
    exact (B.isLocalDiffeomorphAt_unglue
      (B.notMem_core_of_notMem_image x.2)).contMDiffAt.continuousAt.comp
        continuous_subtype_val.continuousAt

theorem mapsTo_projection (U : UnrolledWeightModule r) : MapsTo (B.projection U)
    (Subtype.val ⁻¹' (B.manifold.inFace '' range S.basePoint ∪
      B.manifold.outFace '' range S.basePoint)) S.baseSet := by
  rintro x (⟨y, hy, e⟩ | ⟨y, hy, e⟩) <;> show (B.unglue x).1 ∈ range S.basePoint
  · rw [← e, B.unglue_inFace]
    exact hy
  · rw [← e, B.unglue_outFace]
    exact hy

/-- The class of a carried vertical arc or of the new core read on the surface. -/
private theorem toHomologyHom_projection {U : UnrolledWeightModule r}
    (γ : C(Circle, ↥(B.graph U).imageᶜ)) :
    RelativeCohomologyOne.toHomologyHom
        (RelativeCohomologyOne.map (B.projection U) (B.mapsTo_projection U) S.omega)
        (loopHomologyClass γ) =
      RelativeCohomologyOne.toHomologyHom S.omega
        (loopHomologyClass ((B.projection U).comp γ)) :=
  (RelativeCohomologyOne.toHomologyHom_map (B.projection U) (B.mapsTo_projection U) S.omega
    (loopHomologyClass γ)).trans (congrArg _ (singularHomologyMap_loopHomologyClass _ γ))

private theorem edge_meridian {U : UnrolledWeightModule r} {i : Fin S.numPoints}
    {γ : C(Circle, ↥(B.graph U).imageᶜ)}
    (hγ : IsMeridianLoop B.manifold.orientation (B.graph U).image
      ((B.graph U).curve (.inr i)) ((B.graph U).domain (.inr i)) γ) :
    UnrolledWeightModule.weightDegree (RelativeCohomologyOne.toHomologyHom S.omega
      (loopHomologyClass ((B.projection U).comp γ))) (S.colour i) := by
  obtain ⟨φ, hl, hi, ho, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hoff : ∀ x, φ x ∈ (coreCircle B.coreTube)ᶜ := fun x hx => by
    obtain ⟨h0, h1⟩ := (hK x).1 (B.mem_image_graph.2 (.inl hx))
    have hx' : x = !₂[0, 0, x 2] := by
      ext k; fin_cases k <;> simp [h0, h1]
    rw [hx', (hsa (x 2)).2] at hx
    exact B.glue_notMem_core (B.strandBand_mem_exterior i _) hx
  have hun : ∀ x, B.unglue (φ x) ∈ B.exterior ∧ B.glue (B.unglue (φ x)) = φ x := fun x =>
    B.glue_unglue (hoff x)
  have hmem : ∀ w, B.unglue (γ w) ∈ S.verticalGraph.imageᶜ := fun w h =>
    (γ w).2 (B.mem_image_graph.2 (.inr ⟨_, h, by rw [hw]; exact (hun _).2⟩))
  let γ₀ : C(Circle, ↥S.verticalGraph.imageᶜ) :=
    ⟨fun w => ⟨B.unglue (γ w), hmem w⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2
      fun w => ContinuousAt.comp (g := B.unglue) (f := fun v => (γ v).1)
        (B.isLocalDiffeomorphAt_unglue
          (B.notMem_core_of_notMem_image (γ w).2)).contMDiffAt.continuousAt
        (continuous_subtype_val.comp γ.continuous).continuousAt) _⟩
  have hor : ∀ x, PreservesOrientationAt (standardOrientation 3) S.surface.cylinderOrientation
      (B.unglue ∘ φ) x := fun x =>
    PreservesOrientationAt.comp (g := B.unglue) (f := φ) (o'' := S.surface.cylinderOrientation)
      (B.isSurgeryAlong_unglue.gluing.orientation _ fun j hj => hoff x (by
        rwa [Subsingleton.elim j 0] at hj))
      (ho x) ((B.isLocalDiffeomorphAt_unglue (hoff x)).mdifferentiableAt (by simp))
      ((hl x).mdifferentiableAt (by simp))
  have h₀ : IsMeridianLoop S.identityBordism.orientation S.verticalGraph.image
      (S.verticalGraph.curve (.inr i)) (S.verticalGraph.domain (.inr i)) γ₀ := by
    refine ⟨B.unglue ∘ φ, fun x => (hl x).comp _ _ (B.isLocalDiffeomorphAt_unglue (hoff x)),
      fun x y e => hi ((hun x).2.symm.trans ((congrArg B.glue e).trans (hun y).2)), hor,
      fun x => ⟨fun h => (hK x).1 (B.mem_image_graph.2 (.inr ⟨_, h, (hun x).2⟩)), fun h => ?_⟩,
      ⟨s, hs, hsc, fun z => ⟨(hsa z).1, ?_⟩⟩, fun w => congrArg B.unglue (hw w)⟩
    · rcases B.mem_image_graph.1 ((hK x).2 h) with h' | ⟨p, hp, he⟩
      · exact absurd h' (hoff x)
      · show B.unglue (φ x) ∈ _
        rwa [← he, B.unglue_glue (B.mem_exterior_of_mem_points (S.mem_image_verticalGraph.1 hp))]
    · show B.unglue (φ !₂[0, 0, z]) = _
      rw [(hsa z).2]
      exact B.unglue_glue (B.strandBand_mem_exterior i _)
  have h := S.identityCylinder.omega_meridian (.inr i) γ₀ h₀
  exact (congrArg (UnrolledWeightModule.weightDegree · (S.colour i))
    ((RelativeCohomologyOne.toHomologyHom_map S.tubeProjection S.mapsTo_tubeProjection S.omega
      (loopHomologyClass γ₀)).trans (congrArg _ ((singularHomologyMap_loopHomologyClass
        S.tubeProjection γ₀).trans rfl)))).mp h

/-- A meridian of the new core, seen on the surface, runs against the core of the band. -/
theorem loopHomologyClass_meridian (γ : C(Circle, S.Punctured))
    (hγ : ∀ w : Circle,
      (γ w : S.surface.carrier) = (B.unglue (B.coreTube (tubeCover (0, (w : ℂ))))).1) :
    loopHomologyClass γ = -loopHomologyClass B.coreLoop := by
  rw [eq_neg_iff_add_eq_zero, ← neg_neg (loopHomologyClass B.coreLoop), ← sub_eq_add_neg,
    sub_eq_zero, eq_comm, neg_eq_iff_eq_neg, ← loopHomologyClass_inv, eq_comm]
  refine loopHomologyClass_eq_of_periodic (Y := S.surface.carrier)
    (H := fun u t => B.band (t, 1 - u))
    (B.isAnnularBand.contMDiff.continuous.comp (by fun_prop))
    (fun u t => B.isAnnularBand.periodic t _) (fun _ _ t => B.band_mem_compl_points _)
    (fun t => ?_) fun t => ?_
  · set w : Circle := (Circle.exp (2 * π * t))⁻¹
    have hw : (discConj (tubeCover (0, (w : ℂ)))).2 ≠ 0 :=
      (map_ne_zero_iff _ Complex.conjCLE.injective).2 (Circle.coe_ne_zero w)
    refine (hγ w).trans ?_
    show (B.unglue (B.coreTube (tubeCover (0, (w : ℂ))))).1 = B.band (t, 1 - 0)
    rw [B.coreTube_eq_glue (Circle.coe_ne_zero w),
      B.unglue_glue (B.tube_mem_exterior (exchangeCircles_snd_ne_zero hw)),
      show exchangeCircles (discConj (tubeCover (0, (w : ℂ)))) = tubeCover (t, 1) from ?_,
      B.tube_apply]
    · simp
    refine Prod.ext ?_ ?_
    · show Circle.exp (Complex.conjCLE (w : ℂ)).arg = Circle.exp (2 * π * t)
      rw [Complex.conjCLE_apply, ← Circle.coe_inv_eq_conj, inv_inv, Circle.exp_arg]
    · show ((‖Complex.conjCLE (w : ℂ)‖ : ℝ) : ℂ) * ((Circle.exp (2 * π * 0) : Circle) : ℂ) = 1
      simp [Circle.norm_coe]
  · show _ = B.band (t, 1 - 1)
    rw [sub_self]
    exact B.coreLoop_exp t

private theorem core_meridian {U : UnrolledWeightModule r}
    {γ : C(Circle, ↥(B.graph U).imageᶜ)}
    (hγ : IsMeridianLoop B.manifold.orientation (B.graph U).image
      ((B.graph U).curve (.inl (0 : Fin 1))) univ γ) :
    loopHomologyClass ((B.projection U).comp γ) = -loopHomologyClass B.coreLoop := by
  let δ : C(Circle, ↥(B.graph U).imageᶜ) :=
    ⟨fun w => ⟨B.coreTube (tubeCover (0, (w : ℂ))), fun h =>
        Circle.coe_ne_zero w ((B.coreTube_mem_image_graph _).1 h)⟩,
      ((B.isFramedLinkTubes_coreTube.tube 0).isOpenEmbedding.continuous.comp
        ((continuous_const (y := Circle.exp (2 * π * 0))).prodMk
          continuous_subtype_val)).subtype_mk _⟩
  have hcls := (B.isFramedLinkTubes_coreTube.tube 0).loopHomologyClass_meridian_eq
    (C := (B.graph U).image) (t := 0) B.coreTube_mem_image_graph hγ (δ := δ) fun _ => rfl
  rw [← singularHomologyMap_loopHomologyClass, hcls, singularHomologyMap_loopHomologyClass]
  exact B.loopHomologyClass_meridian _ fun _ => rfl

/-- Every point of the surgered cylinder shares its component with the incoming surface. -/
theorem not_disjoint_inBoundary (x : B.manifold.carrier) :
    ¬ Disjoint (connectedComponent x) B.manifold.inBoundary := by
  intro hdis
  have key : ∀ p ∈ B.exterior, ∃ y, B.manifold.inFace y ∈ connectedComponent (B.glue p) := by
    intro p hp
    have hmove : ∀ A : Set S.Tube, IsPreconnected A → A ⊆ B.exterior →
        ∀ a ∈ A, ∀ b ∈ A, B.glue b ∈ connectedComponent (B.glue a) := fun A hA hAs a ha b hb =>
      (hA.image B.glue (fun q hq => (B.isLocalDiffeomorphAt_glue
        (hAs hq)).contMDiffAt.continuousAt.continuousWithinAt)).subset_connectedComponent
          (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    obtain ⟨y, t⟩ := p
    have hmid : ((middleTime 0 : Icc (0 : ℝ) 1) : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
      middleTime_mem_Ioo 0
    by_cases hcase : ∀ u : Icc (0 : ℝ) 1, (u : ℝ) ≤ t → (y, u) ∈ B.exterior
    · refine ⟨y, B.glue_inFace y ▸ hmove ((fun u => (y, u)) '' Iic t)
        (isPreconnected_Iic.image _ (continuous_const.prodMk continuous_id).continuousOn)
        (by rintro _ ⟨u, hu, rfl⟩; exact hcase u hu) _ ⟨t, Set.mem_Iic.2 le_rfl, rfl⟩ _
        ⟨0, ?_, rfl⟩⟩
      exact t.2.1
    push Not at hcase
    obtain ⟨u, hut, hu⟩ := hcase
    obtain ⟨s, hs⟩ := B.mem_coreCircle_tube.1 (not_not.1 hu)
    obtain ⟨rfl, rfl⟩ : y = B.band (s, 0) ∧ u = middleTime 0 :=
      ⟨congrArg Prod.fst hs, congrArg Prod.snd hs⟩
    have hlt : middleTime 0 < t := lt_of_le_of_ne hut fun e =>
      hp (B.mem_coreCircle_tube.2 ⟨s, by rw [← (e : middleTime 0 = t)]⟩)
    have hup : (fun v => (B.band (s, 0), v)) '' Ici t ⊆ B.exterior := by
      rintro _ ⟨v, hv, rfl⟩ hm
      obtain ⟨s', hs'⟩ := B.mem_coreCircle_tube.1 hm
      exact (lt_of_lt_of_le hlt hv).ne' (congrArg Prod.snd hs')
    have h1 := hmove _ (isPreconnected_Ici.image _
      (continuous_const.prodMk continuous_id).continuousOn) hup _ ⟨t, le_refl t, rfl⟩
      (B.band (s, 0), 1) ⟨1, t.2.2, rfl⟩
    have h2 := hmove ((fun v : ℝ => (B.band (s, v), (1 : Icc (0 : ℝ) 1))) '' univ)
      (isPreconnected_univ.image _ ((B.isAnnularBand.contMDiff.continuous.comp
        (by fun_prop)).prodMk continuous_const).continuousOn)
      (by rintro _ ⟨v, -, rfl⟩; exact B.mk_mem_exterior_of_eq (.inr rfl))
      (B.band (s, 0), 1) ⟨0, mem_univ _, rfl⟩ (B.band (s, 1), 1) ⟨1, mem_univ _, rfl⟩
    have h3 := hmove ((fun v => (B.band (s, 1), v)) '' univ)
      (isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn)
      (by
        rintro _ ⟨v, -, rfl⟩ hm
        obtain ⟨s', hs'⟩ := B.mem_coreCircle_tube.1 hm
        exact one_ne_zero (B.isAnnularBand.injective_mod _ _ (congrArg Prod.fst hs')).1)
      (B.band (s, 1), 1) ⟨1, mem_univ _, rfl⟩ (B.band (s, 1), 0) ⟨0, mem_univ _, rfl⟩
    refine ⟨B.band (s, 1), B.glue_inFace (B.band (s, 1)) ▸ ?_⟩
    exact (connectedComponent_eq h1).ge ((connectedComponent_eq h2).ge h3)
  by_cases hx : x ∈ coreCircle B.coreTube
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨p, hp, he⟩ := B.image_glue.ge (show B.coreTube (z, 1) ∈ (coreCircle B.coreTube)ᶜ from
      (B.isFramedLinkTubes_coreTube.tube 0).notMem one_ne_zero)
    obtain ⟨y, hy⟩ := key p hp
    refine disjoint_left.1 hdis ?_ ⟨y, rfl⟩
    have hc : B.glue p ∈ connectedComponent (B.coreTube (z, 0)) := by
      rw [he]
      exact (isPreconnected_range (f := fun v : ℂ => B.coreTube (z, v))
        ((B.isFramedLinkTubes_coreTube.tube 0).isOpenEmbedding.continuous.comp
          (continuous_const.prodMk continuous_id))).subset_connectedComponent ⟨0, rfl⟩ ⟨1, rfl⟩
    rw [connectedComponent_eq hc]
    exact hy
  · obtain ⟨p, hp, rfl⟩ := B.image_glue.ge hx
    obtain ⟨y, hy⟩ := key p hp
    exact disjoint_left.1 hdis hy ⟨y, rfl⟩

private theorem isMarkedEnd_glue {U : UnrolledWeightModule r}
    {face : S.surface.carrier → S.Tube}
    {face' : S.surface.carrier → B.manifold.carrier} (hf : ∀ x, B.glue (face x) = face' x)
    (hfd : ContMDiff (𝓡 2) (collarModel 2) ∞ face) {p : TangentBundle (𝓡 2) S.surface.carrier}
    (hmem : face p.proj ∈ B.exterior) {s : Bool} {c : UnrolledWeightModule r}
    {i : Fin S.numPoints} {b : Fin 2} (h : IsMarkedEnd S.verticalGraph face p s c i b) :
    IsMarkedEnd (B.graph U) face' p s c i b := by
  obtain ⟨hc, hproj, hvel, a, ha, hfr⟩ := h
  set t : ℝ := ((b : ℕ) : ℝ)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, Nat.cast_le_one.2 (Nat.le_of_lt_succ b.isLt)⟩
  have hd := B.isLocalDiffeomorphAt_glue (B.strandBand_mem_exterior i t)
  set L := differential (collarModel 2) (collarModel 2) B.glue (S.strandBand i t).proj
  have hD : ∀ v, differential (𝓡 2) (collarModel 2) face' p.proj v =
      L (differential (𝓡 2) (collarModel 2) face p.proj v) := fun v => by
    rw [show face' = B.glue ∘ face from funext fun x => (hf x).symm, differential_comp
      ((B.isLocalDiffeomorphAt_glue hmem).mdifferentiableAt (by simp))
      (hfd.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
    show _ = differential (collarModel 2) (collarModel 2) B.glue (S.strandBand i t).proj _
    rw [show (S.strandBand i t).proj = face p.proj from hproj]
  refine ⟨hc, (congrArg B.glue hproj).trans (hf _), ?_, a, ha, ?_⟩
  · rintro ⟨v, hv⟩
    refine hvel ⟨v, (bijective_differential hd (by simp)).1 ?_⟩
    refine ((hD v).symm.trans hv).trans ?_
    show mfderivWithin 𝓘(ℝ) (collarModel 2) (B.glue ∘ fun u => (S.strandBand i u).proj)
      (Icc 0 1) t (1 : ℝ) = _
    rw [mfderiv_comp_mfderivWithin t (hd.mdifferentiableAt (by simp))
      (S.verticalGraph.mdifferentiableWithinAt_edge i ht)
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt]
    rfl
  · exact (congrArg L hfr).trans ((map_smul L _ _).trans (congrArg (a • ·) (hD _).symm))

/-- The surgered identity cylinder with the carried arcs and the new core coloured by `U`, of
weight zero. The colour has the degree opposite to the value on the core of the band. -/
@[reducible]
def cylinder (U : UnrolledWeightModule r)
    (hU : UnrolledWeightModule.weightDegree
      (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass B.coreLoop)) U) :
    DecoratedCobordism S S where
  bordism := B.manifold
  weight := 0
  graph := B.graph U
  endEquiv := S.identityCylinder.endEquiv
  isMarkedEnd i b e h := by
    have h' := S.identityCylinder.isMarkedEnd i b e h
    revert h'
    rcases S.identityCylinder.endEquiv e with p | p <;> rintro ⟨hm, hb⟩ <;> refine ⟨?_, hb⟩
    · refine B.isMarkedEnd_glue (fun x => ?_) ?_ ?_ hm
      · rw [S.identityBordism_inFace]; exact B.glue_inFace x
      · rw [show S.identityBordism.inFace = fun x => (x, 0) from funext S.identityBordism_inFace]
        exact contMDiff_id.prodMk contMDiff_const
      · rw [S.identityBordism_inFace]; exact B.mk_mem_exterior_of_eq (.inl rfl)
    · refine B.isMarkedEnd_glue (fun x => ?_) ?_ ?_ hm
      · rw [S.identityBordism_outFace]; exact B.glue_outFace x
      · rw [show S.identityBordism.outFace = fun x => (x, 1) from funext S.identityBordism_outFace]
        exact contMDiff_id.prodMk contMDiff_const
      · rw [S.identityBordism_outFace]; exact B.mk_mem_exterior_of_eq (.inr rfl)
  image_inter_boundary := by
    have hin : ∀ x, B.glue (S.identityBordism.inFace x) = B.manifold.inFace x := fun x => by
      rw [S.identityBordism_inFace]; exact B.glue_inFace x
    have hout : ∀ x, B.glue (S.identityBordism.outFace x) = B.manifold.outFace x := fun x => by
      rw [S.identityBordism_outFace]; exact B.glue_outFace x
    ext y
    constructor
    · rintro ⟨hy, hb⟩
      rcases B.mem_image_graph.1 hy with ⟨z, rfl⟩ | ⟨p, hp, rfl⟩
      · exact absurd hb (disjoint_left.1 (collarModel 2).disjoint_interior_boundary
          (B.isSurgery.range_newTube_subset 0 ⟨discConj (z, 0), rfl⟩))
      · have hpb : p ∈ (collarModel 2).boundary S.Tube :=
          ((B.isLocalDiffeomorphAt_glue (B.mem_exterior_of_mem_points
            (S.mem_image_verticalGraph.1 hp))).isBoundaryPoint_iff (by simp)).2 hb
        rcases S.identityCylinder.image_inter_boundary.le ⟨hp, hpb⟩ with
          ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · exact .inl ⟨x, hx, (hin x).symm⟩
        · exact .inr ⟨x, hx, (hout x).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨B.mem_image_graph.2 (.inr ⟨_, (S.identityCylinder.image_inter_boundary.ge
          (.inl ⟨x, hx, rfl⟩)).1, hin x⟩), B.manifold.inFace_mem_boundary x⟩
      · exact ⟨B.mem_image_graph.2 (.inr ⟨_, (S.identityCylinder.image_inter_boundary.ge
          (.inr ⟨x, hx, rfl⟩)).1, hout x⟩), B.manifold.outFace_mem_boundary x⟩
  omega := RelativeCohomologyOne.map (B.projection U) (B.mapsTo_projection U) S.omega
  omega_inFace f h hf := by
    rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_congr
      (g := ContinuousMap.id S.Punctured) (ContinuousMap.ext fun x => Subtype.ext ?_) _
      (mapsTo_id _), RelativeCohomologyOne.map_id]
    show (B.unglue (f x)).1 = x.1
    rw [hf, B.unglue_inFace]
  omega_outFace f h hf := by
    rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_congr
      (g := ContinuousMap.id S.Punctured) (ContinuousMap.ext fun x => Subtype.ext ?_) _
      (mapsTo_id _), RelativeCohomologyOne.map_id]
    show (B.unglue (f x)).1 = x.1
    rw [hf, B.unglue_outFace]
  omega_meridian e γ hγ := by
    rw [B.toHomologyHom_projection γ]
    rcases e with e | i
    · obtain rfl : e = (0 : Fin 1) := Subsingleton.elim _ _
      rw [B.core_meridian hγ, map_neg]
      exact hU
    · exact B.edge_meridian hγ
  admissible x hx := absurd hx (B.not_disjoint_inBoundary x)

theorem mem_image_cylinder {U : UnrolledWeightModule r} {hU} {x : B.manifold.carrier} :
    x ∈ (B.cylinder U hU).graph.image ↔
      x ∈ coreCircle B.coreTube ∨ x ∈ B.glue '' S.verticalGraph.image :=
  B.mem_image_graph

end Canon.DecoratedSurface.BandSurgery

end
