/-
Smooth structures in which a tame link is straight.
-/
import Canon.Bridge.Proofs.TQFT.Copies
import Canon.Lemmas.Knot.TubeNeighbourhood
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Other.Proofs.Lemmas.Manifold.CircleSphereTori
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryExists
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Smooth structures in which a tame link is straight

Small open tubes of the components of a tame link in a closed topological 3-manifold carry the
smooth structure of the solid torus, which extends over the manifold by the straightening of
handles. In the smooth structure so obtained the link has smooth tubes, so it is the axis of a
chart about each of its points.

## Main definitions

* `QuantumHyperbolic.IsStraightLink`: about each point of the set a smooth chart makes it an axis.

## Main results

* `QuantumHyperbolic.IsTameLink.exists_openTubes`
* `QuantumHyperbolic.exists_disjoint_solidTori`
* `QuantumHyperbolic.IsTameLink.exists_smoothTubes`
* `QuantumHyperbolic.IsTameLink.exists_straight`
-/

noncomputable section

open Set Function Topology TopologicalSpace Metric OpenPartialHomeomorph
open scoped Manifold ContDiff

namespace QuantumHyperbolic

open Canon

variable {W : Type*} [TopologicalSpace W]

/-- A tame link has disjoint open tubes `Circle × ℂ → W` whose cores make up the link. -/
theorem IsTameLink.exists_openTubes [T2Space W] {L : Set W} (hL : IsTameLink L) :
    ∃ (k : ℕ) (σ : Fin k → Circle × ℂ → W), (∀ i, IsOpenEmbedding (σ i)) ∧
      (Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) ∧
      (⋃ i, σ i '' {p | p.2 = 0}) = L := by
  classical
  obtain ⟨k, K, hd, hLK, ht⟩ := hL
  choose ν hν using ht
  have hcore : ∀ i, IsCompact (K i) := fun i => by
    rw [← (hν i).2.1]
    exact ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
      ).image (hν i).1.continuous
  -- disjoint neighbourhoods of the components
  have hsep : ∀ i j, ∃ U V : Set W, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      (i ≠ j → Disjoint U V) := fun i j => by
    rcases eq_or_ne i j with h | h
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h' => absurd h h'⟩
    · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hcore i) (hcore j) (hd h)
      exact ⟨U, V, hU, hV, hiU, hjV, fun _ => hUV⟩
  choose U V hU hV hiU hjV hUV using hsep
  let O : Fin k → Set W := fun i => interior (range (ν i)) ∩ ⋂ j, U i j ∩ V j i
  have hO : ∀ i, IsOpen (O i) := fun i =>
    isOpen_interior.inter (isOpen_iInter_of_finite fun j => (hU i j).inter (hV j i))
  have hKO : ∀ i, K i ⊆ O i := fun i p hp =>
    ⟨mem_interior_iff_mem_nhds.2 (nhds_le_nhdsSet hp (hν i).2.2),
      mem_iInter.2 fun j => ⟨hiU i j hp, hjV j i hp⟩⟩
  -- a radius at which the shrunk tube lies in its neighbourhood
  have hr : ∀ i, ∃ r > 0, ∀ p : Circle × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ < r → ν i p ∈ O i := by
    intro i
    let A : Set (Circle × closedBall (0 : ℂ) 1) := (ν i ⁻¹' O i)ᶜ
    have hA : IsCompact A := ((hO i).preimage (hν i).1.continuous).isClosed_compl.isCompact
    have hcont : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖ := by fun_prop
    rcases A.eq_empty_or_nonempty with hA0 | hA0
    · exact ⟨1, one_pos, fun p _ => by_contra fun h => (hA0 ▸ h : p ∈ (∅ : Set _))⟩
    obtain ⟨q, hqA, hq⟩ := hA.exists_isMinOn hA0 hcont.continuousOn
    refine ⟨‖(q.2 : ℂ)‖, norm_pos_iff.2 fun h => hqA (hKO i ?_), fun p hp => ?_⟩
    · rw [← (hν i).2.1]
      exact mem_image_of_mem _ h
    · by_contra h
      exact not_le.2 hp (isMinOn_iff.1 hq p h)
  choose r hr hrO using hr
  -- the squeeze into the closed unit disc, below the radius
  let s : Fin k → ℂ → ℂ := fun i w =>
    min (r i) 1 • (OpenPartialHomeomorph.univUnitBall w : ℂ)
  have hs : ∀ i w, ‖s i w‖ < min (r i) 1 := fun i w => by
    have h1 : ‖(OpenPartialHomeomorph.univUnitBall w : ℂ)‖ < 1 := mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
    have h0 : 0 < min (r i) 1 := lt_min (hr i) one_pos
    rw [show s i w = min (r i) 1 • (OpenPartialHomeomorph.univUnitBall w : ℂ) from rfl, norm_smul,
      Real.norm_of_nonneg h0.le]
    exact mul_lt_of_lt_one_right h0 h1
  let e : Fin k → Circle × ℂ → Circle × closedBall (0 : ℂ) 1 := fun i p =>
    (p.1, ⟨s i p.2, mem_closedBall_zero_iff.2 ((hs i p.2).le.trans (min_le_right _ _))⟩)
  have hse : ∀ i, IsOpenEmbedding (s i) := fun i =>
    (Homeomorph.smulOfNeZero (min (r i) 1) (lt_min (hr i) one_pos).ne').isOpenEmbedding.comp
      ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).isOpenEmbedding rfl)
  have he : ∀ i, IsOpenEmbedding (e i) := fun i => by
    have hmem : ∀ w, s i w ∈ closedBall (0 : ℂ) 1 := fun w =>
      mem_closedBall_zero_iff.2 ((hs i w).le.trans (min_le_right _ _))
    show IsOpenEmbedding (Prod.map id fun w => (⟨s i w, hmem w⟩ : closedBall (0 : ℂ) 1))
    refine IsOpenEmbedding.prodMap .id (IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((hse i).continuous.subtype_mk _) (fun a b h => (hse i).injective (congrArg Subtype.val h))
      fun S hS => ?_)
    exact isOpen_induced_iff.2 ⟨_, (hse i).isOpenMap S hS, Set.ext fun x =>
      ⟨fun ⟨w, hw, hwx⟩ => ⟨w, hw, Subtype.ext hwx⟩,
        fun ⟨w, hw, hwx⟩ => ⟨w, hw, congrArg Subtype.val hwx⟩⟩⟩
  have hσO : ∀ i p, ν i (e i p) ∈ O i := fun i p =>
    hrO i _ ((hs i p.2).trans_le (min_le_left _ _))
  refine ⟨k, fun i => ν i ∘ e i, fun i => ?_, fun i j hij => ?_, ?_⟩
  · refine .of_continuous_injective_isOpenMap ((hν i).1.continuous.comp (he i).continuous)
      ((hν i).1.injective.comp (he i).injective) fun S hS => ?_
    obtain ⟨T, hT, hTS⟩ := (hν i).1.isInducing.isOpen_iff.1 ((he i).isOpenMap S hS)
    have : ν i ∘ e i '' S = O i ∩ T ∩ (ν i ∘ e i '' S) ∪ O i ∩ T := by
      refine Set.ext fun y => ⟨?_, ?_⟩
      · rintro ⟨p, hp, rfl⟩
        exact Or.inr ⟨hσO i p, (hTS.symm.subset (mem_image_of_mem _ hp) : _ ∈ ν i ⁻¹' T)⟩
      · rintro (⟨-, h⟩ | ⟨hyO, hyT⟩)
        · exact h
        · obtain ⟨x, rfl⟩ := interior_subset hyO.1
          obtain ⟨p, hp, rfl⟩ := hTS.subset (show x ∈ ν i ⁻¹' T from hyT)
          exact ⟨p, hp, rfl⟩
    rw [image_comp] at this ⊢
    rw [this, inter_eq_left.2 ?_]
    · simpa using (hO i).inter hT
    · intro y hy
      exact (this.superset (Or.inr hy) :)
  · refine disjoint_left.2 fun y ⟨p, hp⟩ ⟨q, hq⟩ => ?_
    have h1 : y ∈ O i := hp ▸ hσO i p
    have h2 : y ∈ O j := hq ▸ hσO j q
    exact disjoint_left.1 (hUV i j hij) (mem_iInter.1 h1.2 j).1 (mem_iInter.1 h2.2 i).2
  · have hs0 : ∀ i w, s i w = 0 ↔ w = 0 := fun i w => by
      have h0 : s i 0 = 0 := by simp [s, OpenPartialHomeomorph.univUnitBall_apply]
      exact ⟨fun h => (hse i).injective (h.trans h0.symm), fun h => h ▸ h0⟩
    rw [← hLK]
    refine iUnion_congr fun i => ?_
    rw [← (hν i).2.1, image_comp]
    refine congrArg _ (Set.ext fun x => ⟨?_, fun hx => ⟨(x.1, 0), rfl, Prod.ext rfl
      (Subtype.ext (((hs0 i 0).2 rfl).trans (show (x.2 : ℂ) = 0 from hx).symm))⟩⟩)
    rintro ⟨p, hp, rfl⟩
    exact (hs0 i p.2).2 hp

/-- A set of a smooth 3-manifold is straight when about each of its points a smooth chart makes it
the axis `x₀ = x₁ = 0`. -/
def IsStraightLink [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] (L : Set W) : Prop :=
  ∀ p ∈ L, ∃ c : OpenPartialHomeomorph W (Fin 3 → ℝ),
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ c.symm c.target ∧
    p ∈ c.source ∧ c p 0 = 0 ∧ c p 1 = 0 ∧
    ∀ q ∈ c.source, q ∈ L ↔ c q 0 = 0 ∧ c q 1 = 0

/-- The coordinates in which the axis `0` becomes the last one. -/
def axisLast : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).trans
    (LinearEquiv.funCongrLeft ℝ ℝ (finRotate 3)).toContinuousLinearEquiv

/-- Any finite number of disjoint smooth solid tori lie in one closed manifold: in copies of the
product of the circle and the sphere. -/
theorem exists_disjoint_solidTori (k : ℕ) :
    ∃ (T : ClosedOrientedManifold 3) (σ : Fin k → Circle × ℂ → T.carrier),
      (∀ i, IsOpenEmbedding (σ i)) ∧
      (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i)) ∧
      Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)) := by
  let A := CircleSurgery.circleTimesSphereManifold
  have hσ : ∀ i : Fin k, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun p => A.copiesIncl i (CircleSurgery.farTube p) := fun i p =>
    (CircleSurgery.isLocalDiffeomorph_farTube p).comp (𝓡 3) _
      (A.isLocalDiffeomorph_copiesIncl i _)
  refine ⟨A.copies k, _, fun i => ?_, hσ, fun i j hij => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ =>
    hij ((A.copiesIncl_inj).1 (hp.trans hq.symm)).1⟩
  exact .of_continuous_injective_isOpenMap (hσ i).contMDiff.continuous
    (fun _ _ h => CircleSurgery.farTube_injective ((A.copiesIncl_inj).1 h).2) (hσ i).isOpenMap

/-- The squeeze of the plane onto the open unit disc is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univBall_complex :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (univBall (0 : ℂ) 1) := fun w =>
  ⟨{ (univBall (0 : ℂ) 1).toPartialEquiv with
      open_source := (univBall (0 : ℂ) 1).open_source
      open_target := (univBall (0 : ℂ) 1).open_target
      contMDiffOn_toFun := (contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (univBall (0 : ℂ) 1).symm (univBall (0 : ℂ) 1).target
        rw [univBall_target _ one_pos]
        exact (contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn },
    (univBall_source (0 : ℂ) 1).symm ▸ mem_univ w, fun _ _ => rfl⟩

/-- The core of the open solid torus is compact. -/
theorem isCompact_solidTorusCore : IsCompact {p : Circle × ℂ | p.2 = 0} := by
  rw [show {p : Circle × ℂ | p.2 = 0} = univ ×ˢ {0} by ext p; simp]
  exact isCompact_univ.prod isCompact_singleton

/-- The cores of finitely many tubes form a closed set. -/
theorem isClosed_tubeCores {M : Type*} [TopologicalSpace M] [T2Space M] {k : ℕ}
    {σ : Fin k → Circle × ℂ → M} (hσ : ∀ i, IsOpenEmbedding (σ i)) :
    IsClosed (⋃ i, σ i '' {p | p.2 = 0}) :=
  isClosed_iUnion_of_finite fun i => (isCompact_solidTorusCore.image (hσ i).continuous).isClosed

/-- A tame link of a closed topological 3-manifold has disjoint smooth open tubes in some smooth
structure of the manifold. -/
theorem IsTameLink.exists_smoothTubes {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (hM : ∀ y : M, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {L : Set M} (hL : IsTameLink L) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (k : ℕ) (σ : Fin k → Circle × ℂ → M),
      IsManifold (𝓡 3) ∞ M ∧ (∀ i, IsOpenEmbedding (σ i)) ∧
        (∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i)) ∧
        (Pairwise fun i j => Disjoint (range (σ i)) (range (σ j))) ∧
        (⋃ i, σ i '' {p | p.2 = 0}) = L := by
  classical
  obtain ⟨k, σ, hσ, hd, rfl⟩ := hL.exists_openTubes
  obtain ⟨T, far, hfe, hfar, hfd⟩ := exists_disjoint_solidTori k
  let all : (Σ _ : Fin k, Circle × ℂ) → T.carrier := fun x => far x.1 x.2
  have hall : IsOpenEmbedding all := .of_continuous_injective_isOpenMap
    (continuous_sigma fun i => (hfe i).continuous)
    (fun ⟨i, p⟩ ⟨j, q⟩ h => by
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hfd hne) ⟨p, h⟩ ⟨q, rfl⟩
      rw [(hfe i).injective (a₁ := p) (a₂ := q) h])
    (isOpenMap_sigma.2 fun i => (hfe i).isOpenMap)
  have htubes : IsOpenEmbedding fun x : Σ _ : Fin k, Circle × ℂ => σ x.1 x.2 :=
    .of_continuous_injective_isOpenMap (continuous_sigma fun i => (hσ i).continuous)
    (fun ⟨i, p⟩ ⟨j, q⟩ h => by
      obtain rfl : i = j := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨p, h⟩ ⟨q, rfl⟩
      rw [(hσ i).injective (a₁ := p) (a₂ := q) h])
    (isOpenMap_sigma.2 fun i => (hσ i).isOpenMap)
  let P : Opens T.carrier := ⟨range all, hall.isOpen_range⟩
  let toP : (Σ _ : Fin k, Circle × ℂ) ≃ₜ P := hall.isEmbedding.toHomeomorph
  let j : P → M := fun y => σ (toP.symm y).1 (toP.symm y).2
  have hj : IsOpenEmbedding j := htubes.comp toP.symm.isOpenEmbedding
  let K : Set P := toP '' ⋃ i, Sigma.mk i '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hK : IsCompact K := (isCompact_iUnion fun i =>
    (isCompact_univ.prod (isCompact_closedBall _ _)).image continuous_sigmaMk).image toP.continuous
  obtain ⟨O, csO, hmfd, hO, V, g, hKV, hg, hgl⟩ :=
    Smoothing.exists_smoothNeighbourhood Smoothing.handleStraightens hj hK
      (isCompact_univ (X := M)) fun y _ => hM y
  let e : M ≃ₜ O := (Homeomorph.Set.univ M).symm.trans
    (Homeomorph.setCongr (univ_subset_iff.1 hO).symm)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := e.chartedSpacePullback
  have hcs : IsManifold (𝓡 3) ∞ M := e.isManifold_pullback (𝓡 3) ∞
  -- the discs are squeezed into the unit disc
  let s := univBall (0 : ℂ) 1
  have hs : s.source = univ := univBall_source _ _
  have hsball : ∀ w, s w ∈ ball (0 : ℂ) 1 := fun w => by
    rw [← univBall_target (0 : ℂ) one_pos]
    exact s.map_source (hs ▸ mem_univ w)
  have hsl := isLocalDiffeomorph_univBall_complex
  have hτV : ∀ i (p : Circle × ℂ), toP ⟨i, (p.1, s p.2)⟩ ∈ V := fun i p => hKV
    (mem_image_of_mem _ (mem_iUnion.2 ⟨i, mem_image_of_mem _
      ⟨mem_univ _, ball_subset_closedBall (hsball p.2)⟩⟩))
  refine ⟨cs, k, fun i p => σ i (p.1, s p.2), hcs,
    fun i => (hσ i).comp (.prodMap .id (s.isOpenEmbedding hs)), fun i p => ?_,
    fun i j hij => (hd hij).mono (range_comp_subset_range _ (σ i))
      (range_comp_subset_range _ (σ j)), iUnion_congr fun i => ?_⟩
  · have h₁ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun p : Circle × ℂ => far i (p.1, s p.2)) p :=
      (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap (hsl p.2)).comp
        (𝓡 3) _ (g := far i) (hfar i _)
    have hc : Continuous fun p : Circle × ℂ => toP ⟨i, (p.1, s p.2)⟩ :=
      (toP.continuous.comp continuous_sigmaMk).comp
        (IsOpenEmbedding.id.prodMap (s.isOpenEmbedding hs)).continuous
    have h₂ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun p : Circle × ℂ => toP ⟨i, (p.1, s p.2)⟩) p :=
      (P.isLocalDiffeomorph_val _).of_comp hc.continuousAt h₁
    have h₃ : IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        (fun p : Circle × ℂ => (⟨_, hτV i p⟩ : V)) p :=
      (V.isLocalDiffeomorph_val _).of_comp (hc.subtype_mk _).continuousAt h₂
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((h₃.comp (𝓡 3) O (hgl _)).comp
      (𝓡 3) M ((e.diffeomorphPullback (𝓡 3) ∞).symm.isLocalDiffeomorph _))
      (Filter.Eventually.of_forall fun q => ?_)
    show (e.symm (g ⟨_, hτV i q⟩) : M) = σ i (q.1, s q.2)
    refine (show _ = ((g ⟨_, hτV i q⟩ : O) : M) from rfl).trans ((hg _).trans ?_)
    show σ (toP.symm (toP ⟨i, (q.1, s q.2)⟩)).1 (toP.symm (toP ⟨i, (q.1, s q.2)⟩)).2 = _
    rw [toP.symm_apply_apply]
  · have hs0 : s 0 = 0 := univBall_apply_zero _ _
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, s p.2), show s p.2 = 0 by rw [show p.2 = 0 from hp, hs0], rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, congrArg (σ i) (Prod.ext rfl (show s p.2 = p.2 by
        rw [show p.2 = 0 from hp, hs0]))⟩

/-- A tame link of a closed topological 3-manifold is straight in some smooth structure of it. -/
theorem IsTameLink.exists_straight [T2Space W] [CompactSpace W]
    (hW : ∀ y : W, ∃ φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3)), y ∈ φ.source)
    {L : Set W} (hL : IsTameLink L) :
    ∃ (O : Opens W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) O),
      IsManifold (𝓡 3) ∞ O ∧ (O : Set W) = univ ∧ IsClosed L ∧
        IsStraightLink (Subtype.val ⁻¹' L : Set O) := by
  obtain ⟨cs, k, σ, hm, hσ, hσl, hd, rfl⟩ := hL.exists_smoothTubes hW
  refine ⟨⊤, inferInstance, inferInstance, rfl, isClosed_tubeCores hσ, fun p hp => ?_⟩
  obtain ⟨i, x, hx, hxp⟩ := mem_iUnion.1 hp
  obtain ⟨v, rfl⟩ := IsOrientedTube.exists_solidTorusCoord x
  -- the covering coordinates of the tube as a diffeomorphism of an open set of space
  obtain ⟨D, hvD, hD⟩ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun w => (⟨σ i (solidTorusCoord w), trivial⟩ : (⊤ : Opens W))) v :=
    ((⊤ : Opens W).isLocalDiffeomorph_val _).of_comp
      (((hσ i).continuous.comp
        TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous).subtype_mk
          _).continuousAt
      ((TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp (𝓡 3) W (g := σ i) (hσl i _))
  let c : OpenPartialHomeomorph (⊤ : Opens W) (Fin 3 → ℝ) :=
    D.symm.toOpenPartialHomeomorph.transHomeomorph axisLast.toHomeomorph
  have hpD : p = D v := Subtype.ext (hxp.symm.trans (congrArg Subtype.val (hD hvD)))
  refine ⟨c, axisLast.contDiff.contMDiff.comp_contMDiffOn D.contMDiffOn_invFun,
    D.contMDiffOn_toFun.comp axisLast.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy,
    hpD ▸ D.map_source hvD, ?_, ?_, fun q hq => ?_⟩
  · show D.symm p 1 = 0
    rw [hpD, show D.symm (D v) = v from D.left_inv hvD]
    exact (Complex.ext_iff.1 hx).1
  · show D.symm p 2 = 0
    rw [hpD, show D.symm (D v) = v from D.left_inv hvD]
    exact (Complex.ext_iff.1 hx).2
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ D.source, D w = q := ⟨_, D.map_target hq, D.right_inv hq⟩
  show _ ↔ D.symm (D w) 1 = 0 ∧ D.symm (D w) 2 = 0
  rw [show D.symm (D w) = w from D.left_inv hw,
    show w 1 = 0 ∧ w 2 = 0 ↔ (solidTorusCoord w).2 = 0 from
      (Complex.ext_iff (z := (solidTorusCoord w).2) (w := 0)).symm, mem_preimage, ← hD hw]
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, _, h, rfl⟩⟩
  obtain ⟨i', y, hy, e⟩ := mem_iUnion.1 h
  obtain rfl : i' = i := by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨y, e⟩ ⟨_, rfl⟩
  exact (hσ i').injective e ▸ hy

end QuantumHyperbolic

end
