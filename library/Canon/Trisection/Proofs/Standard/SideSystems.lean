/-
Systems of curves bounding discs in one smooth handlebody.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Maximal

/-!
# Systems of curves bounding discs in one smooth handlebody

Two smooth handlebodies of one genus with collars of their frontiers are carried onto one another
by a map which is a diffeomorphism of the frontiers.  So a statement about the side below a middle
surface of the sphere holds in every smooth handlebody, wherever it lies: curves of a cut system
need only singular discs, and two such systems are joined by neutral steps.

## Main results

* `HandleCalculus.Standard.exists_sideTransfer`: the map of one handlebody to another.
* `HandleCalculus.Standard.nonempty_cutVertex`: the frontier has a maximal cut system of as many
  curves as the genus.
* `HandleCalculus.Standard.isNeutralChain_of_discs`: systems bounding discs in one handlebody are
  joined by neutral steps.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Standard

open Canon Manifold3 Surface.StandardModel

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  {C : F × ℝ → M} {C' : F' × ℝ → M'} {U H : Set M} {U' H' : Set M'} {g : ℕ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The frontier of the closure of a side with a collar is the middle of the collar. -/
theorem frontier_eq_range (hC : IsSideCollar C U) (hU : closure U = H) :
    frontier H = range fun p => C (p, 0) := by
  have hr : (range fun p => C (p, 0)) = C '' (univ ×ˢ {0}) := by
    ext x
    exact ⟨fun ⟨p, e⟩ => ⟨(p, 0), ⟨mem_univ _, rfl⟩, e⟩,
      fun ⟨⟨p, t⟩, ⟨_, (ht : t = 0)⟩, e⟩ => ⟨p, by rw [← e, ht]⟩⟩
  rw [hr, ← hC.frontier_eq, ← hU]
  refine subset_antisymm frontier_closure_subset fun x hx => ⟨?_, fun hi => ?_⟩
  · rw [closure_closure]
    exact frontier_subset_closure hx
  obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hC.frontier_eq.le hx
  set O := C '' (univ ×ˢ Ioi 0)
  have hO : IsOpen O :=
    hC.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hd : Disjoint O (closure U) := by
    refine Disjoint.closure_right (disjoint_left.2 ?_) hO
    rintro _ ⟨⟨q, s⟩, ⟨-, hs⟩, rfl⟩ hm
    exact lt_asymm hs ((hC.mem_iff q s).1 hm)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, C (p, s) ∈ interior (closure U) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((hC.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right p)).tendsto 0)
      |>.eventually (isOpen_interior.mem_nhds hi)
  obtain ⟨s, hs, hs'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact disjoint_left.1 hd ⟨(p, s), ⟨mem_univ _, hs'⟩, rfl⟩ (interior_subset hs)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of a model map of a handlebody is continuous on it. -/
theorem continuousOn_invFunOn {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hinj : InjOn f (smoothHandlebody g)) :
    ContinuousOn (invFunOn f (smoothHandlebody g)) (f '' smoothHandlebody g) := by
  rw [continuousOn_iff_isClosed]
  intro s hs
  refine ⟨f '' (s ∩ smoothHandlebody g), (((isCompact_smoothHandlebody g).inter_left
    hs).image_of_continuousOn
    (hf.contMDiffOn.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, q, hq, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hq] at hy
    exact ⟨⟨q, ⟨hy, hq⟩, rfl⟩, q, hq, rfl⟩
  · rintro ⟨⟨q, ⟨hqs, hq⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, hinj.leftInvOn_invFunOn hq], q, hq, rfl⟩

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- The middle of a collar is carried smoothly to that of another by model maps. -/
theorem exists_levelMap {f : EuclideanSpace ℝ (Fin 3) → M}
    {f' : EuclideanSpace ℝ (Fin 3) → M'}
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (smoothHandlebody g))
    (hinj : InjOn f (smoothHandlebody g))
    (hf' : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f' (smoothHandlebody g))
    (hinj' : InjOn f' (smoothHandlebody g))
    (hC : IsSideCollar C U) (hU : closure U = f '' smoothHandlebody g)
    (hC' : IsSideCollar C' U') (hU' : closure U' = f' '' smoothHandlebody g) :
    ∃ α : F → F', ContMDiff (𝓡 2) (𝓡 2) ∞ α ∧
      ∀ p, C' (α p, 0) = f' (invFunOn f (smoothHandlebody g) (C (p, 0))) := by
  have hfr := frontier_eq_range hC hU
  have hfr' := frontier_eq_range hC' hU'
  rw [IsSmoothHandlebody.frontier_eq hf hinj] at hfr
  rw [IsSmoothHandlebody.frontier_eq hf' hinj'] at hfr'
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  set q : F → EuclideanSpace ℝ (Fin 3) :=
    fun p => invFunOn f (smoothHandlebody g) (C (p, 0))
  have hq : ∀ p, q p ∈ carrier g ∧ f (q p) = C (p, 0) := fun p => by
    obtain ⟨v, hv, e⟩ := hfr.ge (mem_range_self p)
    have : q p = v := by
      show invFunOn f _ (C (p, 0)) = v
      rw [← e, hinj.leftInvOn_invFunOn (hcar hv)]
    exact this ▸ ⟨hv, e⟩
  have hex : ∀ p, ∃ p', C' (p', 0) = f' (q p) := fun p => hfr'.le (mem_image_of_mem f' (hq p).1)
  choose α hα using hex
  refine ⟨α, fun p₀ => ?_, hα⟩
  have : Nonempty (F' × ℝ) := ⟨(α p₀, 0)⟩
  have hCs : ContMDiff (𝓡 2) (𝓡 3) ∞ fun p => C (p, 0) :=
    hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hqc : Continuous q :=
    (continuousOn_invFunOn hf hinj).comp_continuous hCs.continuous fun p =>
      (hq p).2 ▸ mem_image_of_mem f (hcar (hq p).1)
  have hqs : ContMDiffAt (𝓡 2) (𝓡 3) ∞ q p₀ := by
    obtain ⟨Φ, hΦ, he⟩ := hf ⟨q p₀, hcar (hq p₀).1⟩
    have hev : ∀ᶠ p in 𝓝 p₀, q p ∈ Φ.source :=
      hqc.continuousAt.eventually (Φ.open_source.mem_nhds hΦ)
    have hmem : C (p₀, 0) ∈ Φ.target := by
      rw [← (hq p₀).2, he hΦ]
      exact Φ.map_source' hΦ
    refine (((Φ.contMDiffOn_invFun _ hmem).contMDiffAt (Φ.open_target.mem_nhds hmem)).comp p₀
      hCs.contMDiffAt).congr_of_eventuallyEq (hev.mono fun p hp => ?_)
    show q p = Φ.toPartialEquiv.symm (C (p, 0))
    rw [← (hq p).2, he hp]
    exact (Φ.toPartialEquiv.left_inv hp).symm
  have hf's : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun p => f' (q p)) p₀ :=
    (hf' ⟨q p₀, hcar (hq p₀).1⟩).contMDiffAt.comp p₀ hqs
  set Φ' := hC'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hC'.injective
  have hmem' : f' (q p₀) ∈ range C' := ⟨_, hα p₀⟩
  refine (contMDiffAt_fst.comp p₀ ((Φ'.contMDiffOn_invFun.contMDiffAt
    (hC'.isLocalDiffeomorph.isOpen_range.mem_nhds hmem')).comp p₀ hf's)).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
  show α p = (invFun C' (f' (q p))).1
  rw [← hα p, leftInverse_invFun hC'.injective]

/-- Two smooth handlebodies of one genus with collars are carried onto one another by a continuous
map which is a diffeomorphism of their frontiers. -/
theorem exists_sideTransfer (h : IsSmoothHandlebody g H) (hC : IsSideCollar C U)
    (hU : closure U = H) (h' : IsSmoothHandlebody g H') (hC' : IsSideCollar C' U')
    (hU' : closure U' = H') :
    ∃ (α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F') (G : M → M'), ContinuousOn G H ∧ InjOn G H ∧ MapsTo G H H' ∧
      ∀ p, G (C (p, 0)) = C' (α p, 0) := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  obtain ⟨f', hf', hinj', rfl⟩ := h'
  obtain ⟨α, hα, hαe⟩ := exists_levelMap hf hinj hf' hinj' hC hU hC' hU'
  obtain ⟨β, hβ, hβe⟩ := exists_levelMap hf' hinj' hf hinj hC' hU' hC hU
  set S := smoothHandlebody g
  have hCm : ∀ p, C (p, 0) ∈ f '' S := fun p =>
    hU ▸ frontier_subset_closure (hC.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  have hCm' : ∀ p, C' (p, 0) ∈ f' '' S := fun p =>
    hU' ▸ frontier_subset_closure (hC'.frontier_eq.ge ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
  refine ⟨{ toFun := α, invFun := β, left_inv := fun p => ?_, right_inv := fun p => ?_,
            contMDiff_toFun := hα, contMDiff_invFun := hβ },
    f' ∘ invFunOn f S, (hf'.contMDiffOn.continuousOn).comp (continuousOn_invFunOn hf hinj)
      fun y hy => invFunOn_mem hy, ?_, fun y hy => mem_image_of_mem f' (invFunOn_mem hy),
    fun p => (hαe p).symm⟩
  · refine congrArg Prod.fst (hC.injective (a₁ := (β (α p), 0)) (a₂ := (p, 0)) ?_)
    rw [hβe, hαe, hinj'.leftInvOn_invFunOn (invFunOn_mem (hCm p)), invFunOn_eq (hCm p)]
  · refine congrArg Prod.fst (hC'.injective (a₁ := (α (β p), 0)) (a₂ := (p, 0)) ?_)
    rw [hαe, hβe, hinj.leftInvOn_invFunOn (invFunOn_mem (hCm' p)), invFunOn_eq (hCm' p)]
  · intro y hy z hz e
    have := hinj' (invFunOn_mem hy) (invFunOn_mem hz) e
    rw [← invFunOn_eq (s := S) hy, ← invFunOn_eq (s := S) hz, this]

/-- The standard side of the sphere of any genus, with its collar. -/
theorem exists_sphereSide (g : ℕ) :
    ∃ (S : HeegaardFlow orientedSphereThree) (m : S.MiddleSurface),
      IsSmoothHandlebody g (closure m.lowSide) ∧ Nonempty (Fin g ≃ S.zeros 1) := by
  obtain ⟨T⟩ := exists_standardSetting g
  have hg : SplittingNode.genus ⟨T.flow, T.middle⟩ = g := by
    simpa [SplittingNode.genus] using (Fintype.card_congr T.lowIndex).symm
  have h := (Bridge.isSmoothHeegaardSplitting_node ⟨T.flow, T.middle⟩).isSmoothHandlebody_fst
  rw [hg] at h
  exact ⟨T.flow, T.middle, h, ⟨T.lowIndex⟩⟩

/-- The frontier of a smooth handlebody of genus `g` has a maximal cut system of `g` curves. -/
theorem nonempty_cutVertex (h : IsSmoothHandlebody g H) (hC : IsSideCollar C U)
    (hU : closure U = H) : Nonempty (CutVertex g F) := by
  obtain ⟨S, m, hm, ⟨e⟩⟩ := exists_sphereSide g
  obtain ⟨α, -⟩ := exists_sideTransfer h hC hU hm m.isSideCollar rfl
  obtain ⟨B⟩ := m.nonempty_saddleBands
  exact ⟨(B.cutVertex e).map α.symm⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The transported system bounds smooth discs below the middle surface. -/
theorem boundsSmoothDiscIn_of_transfer {N : ClosedOrientedManifold 3} {S : HeegaardFlow N}
    (m : S.MiddleSurface) {α : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier} {G : M → N.carrier}
    (hG : ContinuousOn G H) (hGi : InjOn G H) (hGm : MapsTo G H (closure m.lowSide))
    (hGe : ∀ p, G (C (p, 0)) = m.collar (α p, 0)) (γ : SimpleClosedCurve (𝓡 2) F)
    (hd : ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) H ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => C (p, 0)) '' γ.range) :
    BoundsSmoothDiscIn m.lowSide
      ((fun p => m.collar (p, 0)) '' (γ.mapDiffeomorph α).range) := by
  obtain ⟨D, hD, hDm, hDi, hDr⟩ := hd
  set γ' := γ.mapDiffeomorph α
  obtain ⟨b, hb, hbt, hbs, -, -⟩ := m.isSideCollar.exists_bandMap m.surface.orientation γ'
  obtain ⟨D', hD', hsub, heq⟩ := exists_disc_eqOn_sphere (hG.comp hD hDm)
    (fun z hz w hw e => hDi hz hw (hGi (hDm (sphere_subset_closedBall hz))
      (hDm (sphere_subset_closedBall hw)) e))
    (a := fun z => m.collar (b z, 0))
    (hbs.continuousOn.mono fun z hz => ne_of_mem_sphere hz one_ne_zero) (by
      rw [image_comp, hDr, ← image_image (fun p => m.collar (p, 0)) b, hb,
        SimpleClosedCurve.range_mapDiffeomorph, image_image, image_image]
      simp only [hGe, subset_rfl])
  refine m.isSideCollar.boundsSmoothDiscIn_of_singularDisc m.surface.orientation γ' hD'
    (fun z hz => ?_) fun t => (heq ?_).trans (congrArg (fun p => m.collar (p, 0)) (hbt t))
  · obtain ⟨w, hw, e⟩ := hsub (mem_image_of_mem D' hz)
    exact e ▸ hGm (hDm hw)
  · simp [Complex.norm_exp]

/-- Two cut systems of the frontier of a smooth handlebody whose curves bound discs in it are joined
by neutral steps. -/
theorem isNeutralChain_of_discs (h : IsSmoothHandlebody g H) (hC : IsSideCollar C U)
    (hU : closure U = H) (x y : CutVertex g F)
    (hx : ∀ i, ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) H ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => C (p, 0)) '' (x.curve i).range)
    (hy : ∀ i, ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) H ∧
      InjOn D (sphere 0 1) ∧ D '' sphere 0 1 = (fun p => C (p, 0)) '' (y.curve i).range) :
    x.IsNeutralChain y := by
  obtain ⟨S, m, hm, ⟨e⟩⟩ := exists_sphereSide g
  obtain ⟨α, G, hG, hGi, hGm, hGe⟩ := exists_sideTransfer h hC hU hm m.isSideCollar rfl
  have hchain := (m.isNeutralChain_of_boundsSmoothDiscIn e (x.map α) (y.map α)
    (fun i => boundsSmoothDiscIn_of_transfer m hG hGi hGm hGe _ (hx i))
    (fun i => boundsSmoothDiscIn_of_transfer m hG hGi hGm hGe _ (hy i))).map α.symm
  have hback : ∀ v : CutVertex g F, ((v.map α).map α.symm).IsNeutralChain v := fun v =>
    .of_range_eq fun i => by
      simp only [CutVertex.range_map_curve, image_image, Diffeomorph.symm_apply_apply, image_id']
  exact ((hback x).symm.trans hchain).trans (hback y)

end HandleCalculus.Standard

end
