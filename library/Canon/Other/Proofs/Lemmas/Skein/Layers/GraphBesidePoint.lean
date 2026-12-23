import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Exists
import Canon.Other.Proofs.Lemmas.Skein.Layers.BandSides
import Canon.Other.Proofs.Lemmas.Skein.Layers.GraphTransport
import Canon.Other.Proofs.Lemmas.Skein.Layers.OneBandGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.OpenSurjective
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A band graph for the loops of a surface without a point beside it

A connected surface of finite type has a band graph and a point beside the middle line of one of
its bands such that the graph carries the loops of the surface without that point.

## Main results

* `Canon.Skein.BandModel.exists_bandGraph_carriesLoops_avoiding`.
-/

noncomputable section

open Set Function Filter Module TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A band graph in an open subset is one in the surface. -/
lemma IsBandGraph.map_val (o : ManifoldOrientation I F) {U : Opens F} {G : BandData U}
    (hG : IsBandGraph (o.restrict U) G) :
    IsBandGraph o
      (G.withMaps (fun v p => (G.disc v p : F)) fun e p => (G.band e p : F)) := by
  have hp : ∀ {s : Set Plane} {f : Plane → U}, IsOpen s → IsPositivePatch (o.restrict U) s f →
      IsPositivePatch o s fun p => (f p : F) := fun {s f} hs hf => by
    refine ⟨contMDiff_subtype_val.comp_contMDiffOn hf.smooth,
      fun a ha b hb h => hf.injOn ha hb (Subtype.ext h), fun p hp => ?_, fun p hp => ?_⟩
    · have h := hf.mapsTo hp
      rw [ModelWithCorners.interior_open] at h
      exact h
    · exact PreservesOrientationAt.comp (g := (Subtype.val : U → F))
        (ManifoldOrientation.isOrientationPreserving_restrict o U (f p)) (hf.positive p hp)
        (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
        ((hf.smooth.contMDiffAt (hs.mem_nhds hp)).mdifferentiableAt (by simp))
  have hdisj : ∀ {f g : Plane → U} {s t : Set Plane}, Disjoint (f '' s) (g '' t) →
      Disjoint ((fun p => (f p : F)) '' s) ((fun p => (g p : F)) '' t) := fun {f g s t} h => by
    rw [show (fun p => (f p : F)) '' s = Subtype.val '' (f '' s) from (image_image _ _ _).symm,
      show (fun p => (g p : F)) '' t = Subtype.val '' (g '' t) from (image_image _ _ _).symm]
    exact (disjoint_image_iff Subtype.val_injective).2 h
  refine ⟨hG.width_pos, hG.width_le, hG.one_le_length,
    fun v => hp isOpen_vertexBox (hG.disc_patch v), fun v v' h => hdisj (hG.disc_disjoint h),
    fun e => hp (isOpen_bandBox _) (hG.band_patch e), fun e e' h => hdisj (hG.band_disjoint h),
    fun e p h h' => congrArg Subtype.val (hG.band_start e p h h'),
    fun e p h h' => congrArg Subtype.val (hG.band_end e p h h'), fun e v p h h' => ?_⟩
  obtain ⟨z, hz, hzp⟩ := h'
  exact hG.band_square e v p h ⟨z, hz, Subtype.ext hzp⟩

/-- Other maps that are images give the images of the middle lines. -/
lemma BandData.withMaps_edgePoint {X Y : Type*} (G : BandData X) (g : X → Y)
    (e : Fin G.numEdges) (t : ℝ) :
    (G.withMaps (fun v p => g (G.disc v p)) fun e p => g (G.band e p)).edgePoint e t =
      g (G.edgePoint e t) := by
  simp only [BandData.edgePoint]
  split_ifs <;> rfl

variable [I.Boundaryless] [T2Space F]

/-- A connected open set of a surface stays connected without a point. -/
lemma isPreconnected_diff_singleton (o : ManifoldOrientation I F) (hE : finrank ℝ E = 2)
    {U : Set F} (hU : IsOpen U) (hc : IsPreconnected U) (x : F) :
    IsPreconnected (U \ {x}) := by
  by_cases hx : x ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hx]
  obtain ⟨o', φ, -, hsrc, hφ0, hφU⟩ := Canon.ManifoldOrientation.exists_planeChart_univ o hE
    (hU.mem_nhds hx) (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  have hemb := φ.isOpenEmbedding hsrc
  set P := φ '' ({0}ᶜ : Set Plane)
  have hP : IsPreconnected P := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected.image _
      hemb.continuous.continuousOn
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hPU : P ⊆ U \ {x} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hφU (mem_range_self p), fun h => hp (hemb.injective (h.trans hφ0.symm))⟩
  intro u v hu hv hcov hnu hnv
  by_contra hnone
  wlog h : P ∩ v = ∅ generalizing u v
  · refine this v u hv hu (by rwa [union_comm] at hcov) hnv hnu (by rwa [inter_comm v u]) ?_
    by_contra h'
    obtain ⟨y, hy, hy'⟩ := hP u v hu hv (hPU.trans hcov) (nonempty_iff_ne_empty.2 h')
      (nonempty_iff_ne_empty.2 h)
    exact hnone ⟨y, hPU hy, hy'⟩
  have hPu : P ⊆ u := fun y hy => (hcov (hPU hy)).resolve_right fun hy' =>
    (h ▸ (⟨hy, hy'⟩ : y ∈ P ∩ v) : y ∈ (∅ : Set F)).elim
  obtain ⟨a, ha⟩ := hnu
  obtain ⟨b, hb⟩ := hnv
  obtain ⟨z, hzU, hz | hz, hzv, hzx⟩ := hc (u ∪ range φ) (v \ {x}) (hu.union hemb.isOpen_range)
    (hv.sdiff isClosed_singleton) (fun y hy => by
      by_cases hyx : y = x
      · exact .inl (.inr ⟨0, by rw [hyx, hφ0]⟩)
      · exact (hcov ⟨hy, hyx⟩).imp Or.inl fun h => ⟨h, hyx⟩)
    ⟨a, ha.1.1, .inl ha.2⟩ ⟨b, hb.1.1, hb.2, hb.1.2⟩
  · exact hnone ⟨z, ⟨hzU, hzx⟩, hz, hzv⟩
  · obtain ⟨p, rfl⟩ := hz
    exact hnone ⟨φ p, ⟨hzU, hzx⟩, hPu ⟨p, fun h => hzx (by
      rw [mem_singleton_iff.1 h, hφ0]; rfl), rfl⟩, hzv⟩

/-- A connected surface stays connected without finitely many points. -/
lemma isPreconnected_compl_of_finite [PreconnectedSpace F] (o : ManifoldOrientation I F)
    (hE : finrank ℝ E = 2) {S : Set F} (hS : S.Finite) : IsPreconnected Sᶜ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert x s _ hs ih =>
    rw [show (insert x s)ᶜ = sᶜ \ {x} by ext; simp [and_comm]]
    exact isPreconnected_diff_singleton o hE hs.isClosed.isOpen_compl ih x

omit [T2Space F] in
/-- A component of the complement of the skeleton of a band graph with a band contains a point
beside a middle line. -/
theorem exists_sidePoint_mem_component [T2Space F] [PreconnectedSpace F] [LocallyConnectedSpace F]
    (hE : finrank ℝ E = 2) {o : ManifoldOrientation I F} {G : BandData F} (hG : IsBandGraph o G)
    (e₀ : Fin G.numEdges) {r : F} (hr : r ∉ G.skeleton) :
    ∃ e above, G.sidePoint e (1 / 2) above ∈ connectedComponentIn G.skeletonᶜ r := by
  set C := connectedComponentIn G.skeletonᶜ r
  have hTc : IsClosed G.skeleton := by
    refine (finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e => ?_)
    exact (isCompact_Icc.image_of_continuousOn (continuousOn_edgePoint hG e)).isClosed
  have hC : IsOpen C := hTc.isOpen_compl.connectedComponentIn
  have hrC : r ∈ C := mem_connectedComponentIn hr
  have hside : ∀ e above, G.stripMap e !₂[1 / 2, sideHeight above] = G.sidePoint e (1 / 2) above ∧
      (!₂[1 / 2, sideHeight above] : Plane) ∈ G.sideCell e above := fun e above => by
    have hl := hG.one_le_length e
    have hm : (!₂[1 / 2, sideHeight above] : Plane) ∈ bandBox (G.length e) :=
      ⟨by norm_num, by simp; linarith, by cases above <;> norm_num [sideHeight]⟩
    refine ⟨hG.stripMap_eq_band hm, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      cases above <;> simp [sideHeight] <;> (try norm_num) <;> linarith
  by_contra hnone
  push Not at hnone
  have hne : (G.sidePoint e₀ (1 / 2) true) ∉ G.skeleton := (hside e₀ true).1 ▸
    hG.mapsTo_sideCell e₀ true (hside e₀ true).2
  -- the component is closed away from the middle points
  have hclosed : ∀ x ∈ closure C, x ∉ range G.center → x ∈ C := by
    intro x hx hxc
    by_cases hxT : x ∈ G.skeleton
    · obtain ⟨e, t, ht, rfl⟩ : ∃ e, ∃ t ∈ Icc (-1) (G.length e + 1), G.edgePoint e t = x := by
        rcases hxT with h | h
        · exact absurd h hxc
        · obtain ⟨e, he⟩ := mem_iUnion.1 h
          exact ⟨e, he⟩
      have hend : ∀ b, G.stripMap e (G.endPoint e b) = G.center (G.sideSquare (e, b)) := fun b => by
        have hs : G.endPoint e b ∈ G.strip e := by
          have := hG.one_le_length e
          refine ⟨⟨?_, ?_⟩, ?_⟩ <;> cases b <;> simp [BandData.endPoint] <;> linarith
        rw [hG.stripMap_eq_disc hs (b := b) (by
          cases b <;> simp [BandData.endPoint]), BandData.endPort_endPoint]
        rfl
      have ht' : t ∈ Ioo (-1) (G.length e + 1) := by
        refine ⟨ht.1.lt_of_ne fun h => hxc ?_, ht.2.lt_of_ne fun h => hxc ?_⟩
        · rw [G.edgePoint_eq_stripMap, ← h]
          exact ⟨_, (hend false).symm⟩
        · rw [G.edgePoint_eq_stripMap, h]
          exact ⟨_, (hend true).symm⟩
      obtain ⟨_, ⟨p, hp, rfl⟩, hpC⟩ :=
        mem_closure_iff_nhds.1 hx _ (hG.image_sideCell_mem_nhds e ht')
      have hcell : ∀ above, p ∈ G.sideCell e above → False := fun above h => by
        refine hnone e above ?_
        rw [← (hside e above).1]
        have hsub : G.stripMap e '' G.sideCell e above ⊆ connectedComponentIn G.skeletonᶜ r := by
          rw [connectedComponentIn_eq hpC]
          exact ((G.convex_sideCell e above).isPreconnected.image _
            ((hG.continuousOn_stripMap e).mono fun q hq => (G.sideCell_subset hq).1)
            ).subset_connectedComponentIn (mem_image_of_mem _ h)
              (image_subset_iff.2 (hG.mapsTo_sideCell e above))
        exact hsub (mem_image_of_mem _ (hside e above).2)
      rcases hp with (h | h) | h
      · exact (hcell true h).elim
      · exact (hcell false h).elim
      · refine absurd (connectedComponentIn_subset _ _ hpC) (not_not.2 (.inr ?_))
        refine mem_iUnion.2 ⟨e, p 0, h.1, ?_⟩
        rw [G.edgePoint_eq_stripMap]
        congr 1
        ext i; fin_cases i <;> simp [h.2]
    · obtain ⟨y, hy, hyC⟩ := mem_closure_iff.1 hx _ (hTc.isOpen_compl.connectedComponentIn)
        (mem_connectedComponentIn hxT)
      show x ∈ connectedComponentIn G.skeletonᶜ r
      rw [connectedComponentIn_eq hyC, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hxT
  have hpre := isPreconnected_compl_of_finite o hE (finite_range G.center)
  obtain ⟨z, hz, hzC, hzn⟩ := hpre C (closure C)ᶜ hC isClosed_closure.isOpen_compl
    (fun x hx => (em (x ∈ closure C)).imp (fun h => hclosed x h hx) id)
    ⟨r, fun h => hr (.inl h), hrC⟩
    ⟨_, fun h => hne (.inl h), fun h => hnone e₀ true (hclosed _ h fun h' => hne (.inl h'))⟩
  exact hzn (subset_closure hzC)

/-- A connected surface of finite type has a band graph and a point beside one of its middle lines
such that the graph carries the loops of the surface without that point. -/
theorem exists_bandGraph_carriesLoops_avoiding [ConnectedSpace F]
    (hF : IsFiniteTypeSurface I F) (o : ManifoldOrientation I F) :
    ∃ (G : BandData F) (e : Fin G.numEdges) (q : ℝ) (above : Bool)
      (c : ({G.sidePoint e q above}ᶜ : Set F)), IsBandGraph o G ∧
        q ∈ Icc (1 / 8) (G.length e - 1 / 8) ∧ CarriesLoops (G.avoiding c) (G.src e) := by
  obtain ⟨hE, S, _, _, _, _, -, -, V, ⟨φ⟩⟩ := hF
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyPathConnectedSpace F :=
      (V.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    φ.isOpenEmbedding).locallyPathConnectedSpace
  -- the surface without a point
  obtain ⟨r₀⟩ := (inferInstance : Nonempty F)
  let U : Opens F := ⟨{r₀}ᶜ, isClosed_singleton.isOpen_compl⟩
  set V' : Set S := insert (φ r₀ : S) (V : Set S)
  let ψ : U ≃ₜ ↥V'ᶜ :=
    { toFun := fun x => ⟨φ x, by
        rintro (h | h)
        · exact x.2 (φ.injective (Subtype.ext h))
        · exact (φ x).2 h⟩
      invFun := fun y => ⟨φ.symm ⟨y, fun h => y.2 (.inr h)⟩, fun h => y.2 (.inl (by
        rw [← mem_singleton_iff.1 h, φ.apply_symm_apply]))⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun y => by
        refine Subtype.ext ?_
        show (φ (φ.symm _) : S) = y
        rw [φ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  have hUne : (U : Set F).Nonempty := by
    obtain ⟨o', χ, -, hsrc, hχ0, -⟩ := Canon.ManifoldOrientation.exists_planeChart_univ o hE
      (univ_mem (f := 𝓝 r₀)) (BoundarylessManifold.isInteriorPoint (I := I) (x := r₀))
    refine ⟨χ axisVec, fun h => ?_⟩
    have h' := χ.injOn (hsrc ▸ mem_univ _) (hsrc ▸ mem_univ _)
        ((mem_singleton_iff.1 h).trans hχ0.symm)
    simpa [axisVec] using congrArg (fun p : Plane => p 0) h'
  have : ConnectedSpace U := Subtype.connectedSpace
    ⟨hUne, isPreconnected_compl_of_finite o hE (finite_singleton r₀)⟩
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  have hfg := fundamentalGroup_fg_of_homeomorph_compl_finite (EuclideanSpace ℝ (Fin 2))
    (V.finite_toSet.insert (φ r₀ : S)) ψ x₀
  obtain ⟨G₀, v, hG₀, hv⟩ := exists_bandGraph_carriesLoops (o.restrict U) hE hfg
  -- at least one band, the loops carried at every start
  obtain ⟨G₁, hG₁, hcar, ⟨e₁⟩⟩ : ∃ G₁ : BandData U, IsBandGraph (o.restrict U) G₁ ∧
      (∀ e, CarriesLoops G₁ (G₁.src e)) ∧ Nonempty (Fin G₁.numEdges) := by
    obtain ⟨G₁, hG₁, hcar, hnone⟩ := exists_selectEdges_carriesLoops hG₀ hv
    by_cases h0 : G₁.numEdges = 0
    swap
    · exact ⟨G₁, hG₁, hcar, ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩⟩
    obtain ⟨G₂, hG₂, hpos⟩ := exists_bandGraph_one (o.restrict U) hE x₀
    refine ⟨G₂, hG₂, fun e γ => .refl γ ?_, ⟨⟨0, hpos⟩⟩⟩
    obtain ⟨d⟩ := PathConnectedSpace.joined (G₀.center v) (G₂.center (G₂.src e))
    have h := hnone h0 (d.trans (γ.trans d.symm))
    simp only [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h ⊢
    have h' := congrArg (fun z => Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk d))
      (Path.Homotopic.Quotient.trans z (Path.Homotopic.Quotient.mk d))) h
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h'
    rwa [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h'
  -- push the missing point beside a middle line
  set G := G₁.withMaps (fun v p => (G₁.disc v p : F)) fun e p => (G₁.band e p : F)
  have hG : IsBandGraph o G := hG₁.map_val o
  have hval : ∀ (e : Fin G₁.numEdges) t, G.edgePoint e t = G₁.edgePoint e t := fun e t =>
    G₁.withMaps_edgePoint Subtype.val e t
  have hr₀ : r₀ ∉ G.skeleton := by
    rintro (⟨v', hv'⟩ | h)
    · exact (G₁.center v').2 hv'
    · obtain ⟨e, t, -, ht⟩ := mem_iUnion.1 h
      rw [hval] at ht
      exact (G₁.edgePoint e t).2 ht
  obtain ⟨e, above, hmem⟩ := exists_sidePoint_mem_component hE hG e₁ hr₀
  set r' := G.sidePoint e (1 / 2) above
  set C := connectedComponentIn G.skeletonᶜ r₀
  have hC : IsOpen C := by
    refine IsOpen.connectedComponentIn ?_
    refine IsClosed.isOpen_compl (self := ⟨?_⟩)
    exact ((finite_range _).isClosed.union (isClosed_iUnion_of_finite fun e =>
      (isCompact_Icc.image_of_continuousOn (continuousOn_edgePoint hG e)).isClosed)).isOpen_compl
  obtain ⟨Φ, -, -, hfix, hΦ⟩ := Skein.isPushedWithin_of_isPreconnected (I := I) hE hC
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hr₀) hmem
  have hfixT : ∀ x ∈ G.skeleton, Φ 1 x = x := fun x hx =>
    hfix 1 x fun h => connectedComponentIn_subset _ _ h hx
  have hr' : r' ∉ G.skeleton := connectedComponentIn_subset _ _ hmem
  let h : U ≃ₜ ({r'}ᶜ : Set F) := (Φ 1).toHomeomorph.subtype fun x => by
    show x ≠ r₀ ↔ Φ 1 x ≠ r'
    rw [← hΦ]
    exact (Φ 1).injective.ne_iff.symm
  have hcn : ∀ v', G.center v' ≠ r' := fun v' h' => hr' (.inl ⟨v', h'⟩)
  have hl := hG.one_le_length e
  refine ⟨G, e, 1 / 2, above, ⟨G.center (G.src e), hcn _⟩, hG, ⟨by norm_num, by linarith⟩, ?_⟩
  refine CarriesLoops.of_homeomorph h (d := (G.avoiding (r := r') ⟨_, hcn _⟩).disc)
    (b := (G.avoiding (r := r') ⟨_, hcn _⟩).band)
    (fun e => by linarith [hG₁.one_le_length e]) (fun v' => ?_) (fun e' t ht => ?_) (hcar e)
  · refine Subtype.ext ?_
    show Φ 1 (G₁.center v' : F) = _
    exact (hfixT _ (.inl ⟨v', rfl⟩)).trans (G.val_avoiding_center (hcn v')).symm
  · refine Subtype.ext ?_
    have hmemT : G.edgePoint e' t ∈ G.skeleton := .inr (mem_iUnion.2 ⟨e', t, ht, rfl⟩)
    show Φ 1 (G₁.edgePoint e' t : F) = _
    rw [← hval]
    exact (hfixT _ hmemT).trans
      (G.val_avoiding_edgePoint (c := ⟨_, hcn _⟩) fun h' => hr' (by rwa [← h'])).symm

end Canon.Skein.BandModel
