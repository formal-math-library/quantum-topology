/-
Compact pieces of a covering cut out by the lifts of closed discs.
-/
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Walls
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cells of a covering

Let closed discs cover a space, each open disc open.  In a covering any compact connected set is
then in one whose frontier is in finitely many pieces, each lying over one boundary circle and
projecting injectively.  Unbounded walls which separate two points
of such a set cross its frontier, so they are no more than the points over their set there.

## Main results

* `NormalSurfaces.Conjugacy.exists_compact_frontier_cover`: the compact set.
* `NormalSurfaces.Conjugacy.exists_ncard_sepWalls_le_encard`: one bound for all translates.
-/

noncomputable section

open Set Function Filter Topology Metric Canon

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] {p : E → X}

/-- A lift of a closed disc with open interior is injective, has compact range and sends the open
disc to an open set. -/
theorem isOpen_image_lift_ball {Φ : ℂ → X} (hc : ContinuousOn Φ (closedBall 0 1))
    (hi : InjOn Φ (closedBall 0 1)) (hU : IsOpen (Φ '' ball 0 1)) (hp : IsCoveringMap p)
    (L : C(closedBall (0 : ℂ) 1, E)) (hL : ∀ w, p (L w) = Φ w) :
    IsOpen (L '' {w | (w : ℂ) ∈ ball 0 1}) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hemb : IsEmbedding ((closedBall (0 : ℂ) 1).domRestrict Φ) :=
    (hc.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨φ, hφ, rfl⟩ := hp.isLocalHomeomorph (L w)
  obtain ⟨N, hN, hNw⟩ := hemb.isInducing.isOpen_iff.1
    (φ.open_source.preimage L.continuous)
  have hwN : Φ w ∈ N := by
    have : w ∈ L ⁻¹' φ.source := hφ
    rwa [← hNw] at this
  refine Filter.mem_of_superset ((φ.isOpen_inter_preimage (hU.inter hN)).mem_nhds
    ⟨hφ, ⟨w, hw, (hL w).symm⟩, (hL w).symm ▸ hwN⟩) ?_
  rintro z ⟨hz, ⟨v, hv, hvz⟩, hzN⟩
  refine ⟨⟨v, ball_subset_closedBall hv⟩, hv, ?_⟩
  have hLv : L ⟨v, ball_subset_closedBall hv⟩ ∈ φ.source := by
    rw [← mem_preimage, ← hNw]
    show Φ v ∈ N
    rw [hvz]
    exact hzN
  exact φ.injOn hLv hz ((hL _).trans hvz)

variable {κ : Type*} [Finite κ] {Φ : κ → ℂ → X}

/-- **Near a point.**  Finitely many lifted discs through a point cover a neighbourhood of it. -/
theorem exists_nhds_cover_lifts (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1))
    (hi : ∀ k, InjOn (Φ k) (closedBall 0 1)) (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1)
    (hp : IsCoveringMap p) (y : E) :
    ∃ V ∈ 𝓝 y, ∃ s : Finset (Σ k, {L : C(closedBall (0 : ℂ) 1, E) // ∀ w, p (L w) = Φ k w}),
      (∀ l ∈ s, y ∈ range l.2.1) ∧ ∀ z ∈ V, ∃ l ∈ s, z ∈ range l.2.1 := by
  classical
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : SimplyConnectedSpace (closedBall (0 : ℂ) 1) :=
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    inferInstance
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let f : ∀ k, C(closedBall (0 : ℂ) 1, X) := fun k =>
    ⟨(closedBall (0 : ℂ) 1).domRestrict (Φ k), (hc k).domRestrict⟩
  have hemb : ∀ k, IsClosedEmbedding (f k) := fun k =>
    (hc k).domRestrict.isClosedEmbedding (injOn_iff_injective.1 (hi k))
  let Lift := Σ k, {L : C(closedBall (0 : ℂ) 1, E) // ∀ w, p (L w) = Φ k w}
  obtain ⟨φ, hφ, hpφ⟩ := hp.isLocalHomeomorph y
  have hk : ∀ k, ∃ W ∈ 𝓝 (p y), ∃ s : Finset Lift, (∀ l ∈ s, y ∈ range l.2.1) ∧
      ∀ z ∈ φ.source, p z ∈ W → p z ∈ range (f k) → ∃ l ∈ s, z ∈ range l.2.1 := by
    intro k
    by_cases hy : p y ∈ range (f k)
    · obtain ⟨w, hw⟩ := hy
      obtain ⟨L, ⟨hLw, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts (f k) w y hw.symm
      have hLp : ∀ v, p (L v) = Φ k v := congrFun hL
      obtain ⟨W, hW, hWsub⟩ := (hemb k).isInducing.isOpen_iff.1
        (φ.open_source.preimage L.continuous)
      refine ⟨W, hW.mem_nhds ?_, {⟨k, L, hLp⟩}, fun l hl => ?_, fun z hz hzW hzf => ?_⟩
      · rw [← hw, ← mem_preimage, hWsub, mem_preimage, hLw]
        exact hφ
      · obtain rfl := Finset.mem_singleton.1 hl
        exact ⟨w, hLw⟩
      · obtain ⟨v, hv⟩ := hzf
        refine ⟨_, Finset.mem_singleton_self _, v, φ.injOn ?_ hz ?_⟩
        · show v ∈ L ⁻¹' φ.source
          rw [← hWsub, mem_preimage, hv]
          exact hzW
        · rw [← hpφ]
          exact (hLp v).trans hv
    · exact ⟨(range (f k))ᶜ, (hemb k).isClosed_range.isOpen_compl.mem_nhds hy, ∅,
        fun l hl => absurd hl (Finset.notMem_empty l), fun z _ hzW hzf => absurd hzf hzW⟩
  choose W hW s hsy hs using hk
  have := Fintype.ofFinite κ
  refine ⟨φ.source ∩ p ⁻¹' (⋂ k, W k), inter_mem (φ.open_source.mem_nhds hφ)
    (hp.continuous.continuousAt.preimage_mem_nhds (Filter.iInter_mem.2 hW)),
    Finset.univ.biUnion s, fun l hl => ?_, fun z ⟨hz, hzW⟩ => ?_⟩
  · obtain ⟨k, -, hlk⟩ := Finset.mem_biUnion.1 hl
    exact hsy k l hlk
  · obtain ⟨k, w, hw, hwz⟩ := hcov (p z)
    obtain ⟨l, hl, hlz⟩ := hs k z hz (mem_iInter.1 hzW k) ⟨⟨w, hw⟩, hwz⟩
    exact ⟨l, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, hl⟩, hlz⟩

/-- **Cells.**  A compact connected set of a covering of a space covered by closed discs lies in
one with frontier in finitely many injective pieces over boundary circles. -/
theorem exists_compact_frontier_cover
    (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1)) (hi : ∀ k, InjOn (Φ k) (closedBall 0 1))
    (hU : ∀ k, IsOpen (Φ k '' ball 0 1)) (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1)
    (hp : IsCoveringMap p) {C : Set E} (hC : IsCompact C) (hCp : IsPreconnected C) :
    ∃ K : Set E, IsCompact K ∧ IsPreconnected K ∧ C ⊆ K ∧
      ∃ (n : ℕ) (P : Fin n → Set E), frontier K ⊆ ⋃ j, P j ∧
        ∀ j, InjOn p (P j) ∧ ∃ k, p '' P j ⊆ Φ k '' sphere 0 1 := by
  classical
  have : T2Space E := Canon.t2Space_of_isCoveringMap hp
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  let Lift := Σ k, {L : C(closedBall (0 : ℂ) 1, E) // ∀ w, p (L w) = Φ k w}
  have hlocal := exists_nhds_cover_lifts hc hi hcov hp
  choose V hV s hsy hs using hlocal
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover V fun y _ => hV y
  set S := t.biUnion s with hS
  set K := C ∪ ⋃ l ∈ S, range l.2.1 with hK
  have hKeq : K = ⋃ l ∈ S, range l.2.1 := by
    refine union_eq_right.2 fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
    obtain ⟨l, hl, hlz⟩ := hs y z hzy
    exact mem_iUnion₂.2 ⟨l, Finset.mem_biUnion.2 ⟨y, hy, hl⟩, hlz⟩
  have hKc : IsCompact K := hC.union
    (S.isCompact_biUnion fun l _ => isCompact_range l.2.1.continuous)
  have hKconn : IsPreconnected K := by
    rcases C.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [hKeq, show S = ∅ from ?_]
      · simp [isPreconnected_empty]
      · rw [hS, show t = ∅ from Finset.eq_empty_of_forall_notMem fun y hy =>
          (h ▸ notMem_empty y : y ∉ C) (htC y hy), Finset.biUnion_empty]
    refine isPreconnected_of_forall u fun z hz => ?_
    rcases hz with hz | hz
    · exact ⟨C, subset_union_left, hu, hz, hCp⟩
    · obtain ⟨l, hl, hlz⟩ := mem_iUnion₂.1 hz
      obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.1 hl
      exact ⟨C ∪ range l.2.1, union_subset_union_right _ (subset_biUnion_of_mem
        (u := fun l : Lift => range l.2.1) hl), .inl hu, .inr hlz,
        hCp.union y (htC y hy) (hsy y l hly) (isPreconnected_range l.2.1.continuous)⟩
  let e := S.equivFin
  refine ⟨K, hKc, hKconn, subset_union_left, S.card,
    fun j => (e.symm j).1.2.1 '' {w | (w : ℂ) ∈ sphere 0 1}, fun z hz => ?_, fun j => ?_⟩
  · have hz' : z ∈ K := hKc.isClosed.frontier_subset hz
    rw [hKeq] at hz'
    obtain ⟨l, hl, w, rfl⟩ := mem_iUnion₂.1 hz'
    refine mem_iUnion.2 ⟨e ⟨l, hl⟩, ?_⟩
    rw [e.symm_apply_apply]
    refine ⟨w, (mem_closedBall.1 w.2).lt_or_eq.resolve_left fun hlt => hz.2 ?_, rfl⟩
    refine interior_maximal ?_ (isOpen_image_lift_ball (hc _) (hi _) (hU _) hp l.2.1 l.2.2)
      ⟨w, hlt, rfl⟩
    rw [hKeq]
    exact (image_subset_range _ _).trans (subset_biUnion_of_mem
      (u := fun l : Lift => range l.2.1) hl)
  · refine ⟨?_, (e.symm j).1.1, ?_⟩
    · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
      rw [(e.symm j).1.2.2, (e.symm j).1.2.2] at h
      exact congrArg (e.symm j).1.2.1 (Subtype.ext (hi _ a.2 b.2 h))
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, ((e.symm j).1.2.2 a).symm⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {Y : Type*} [TopologicalSpace Y]
  [T2Space Y]

/-- Unbounded walls which separate two points of a compact connected set reach its frontier. -/
theorem exists_mem_frontier {ι : Type*} {W : TwoSidedFamily ι Y E} {K : Set E}
    (hK : IsPreconnected K) {u v : E} (hu : u ∈ K) (hv : v ∈ K) {D : W.Wall}
    (hD : D ∈ sepWalls W u v) (hDK : ¬ D.1.2 ⊆ K) : ∃ z ∈ frontier K, z ∈ D.1.2 := by
  have hmeet : (D.1.2 ∩ K).Nonempty := by
    by_contra hne
    exact hD (decide_eq_decide.2 (TwoSidedLift.pos_iff_of_isPreconnected
      (map_continuous D.sideFun) hK
      (fun z hz e => hne ⟨z, (D.sideFun_eq_zero z).1 e, hz⟩) hu hv))
  by_contra! hno
  refine hDK fun z hz => ?_
  by_contra hzK
  have hzc : z ∉ closure K := fun h => hno z ⟨h, fun hi => hzK (interior_subset hi)⟩ hz
  obtain ⟨w, -, hw₁, hw₂⟩ := D.isPreconnected (interior K) (closure K)ᶜ isOpen_interior
    isClosed_closure.isOpen_compl
    (fun x hx => by
      by_cases h : x ∈ closure K
      · exact .inl (by_contra fun hi => hno x ⟨h, hi⟩ hx)
      · exact .inr h)
    (hmeet.imp fun x hx => ⟨hx.1, by_contra fun hi => hno x ⟨subset_closure hx.2, hi⟩ hx.1⟩)
    ⟨z, hz, hzc⟩
  exact hw₂ (subset_closure (interior_subset hw₁))

/-- **One bound for all translates.**  For a compact connected set there is a number such that,
for every map `π` of an intermediate space, the walls over any set of it which separate translates
of two points of the compact set by a deck transformation of the covering of the base are at most
that number times the points of the set over the boundary circles, if no wall lies in a compact
set. -/
theorem exists_ncard_sepWalls_le_encard
    (hc : ∀ k, ContinuousOn (Φ k) (closedBall 0 1)) (hi : ∀ k, InjOn (Φ k) (closedBall 0 1))
    (hU : ∀ k, IsOpen (Φ k '' ball 0 1)) (hcov : ∀ x, ∃ k, x ∈ Φ k '' closedBall 0 1)
    (hp : IsCoveringMap p) {C : Set E} (hC : IsCompact C) (hCp : IsPreconnected C) :
    ∃ T : ℕ, ∀ {ι : Type} [Finite ι] [Subsingleton ι] {Y : Type} [TopologicalSpace Y] [T2Space Y]
      (W : TwoSidedFamily ι Y E) (π : Y → X), (∀ z, π (W.proj z) = p z) →
      (∀ (D : W.Wall) (K : Set E), IsCompact K → ¬ D.1.2 ⊆ K) →
      ∀ (h : deckTransformations p) (i : ι), ∀ u ∈ C, ∀ v ∈ C,
        ((sepWalls W (h • u) (h • v)).ncard : ℕ∞) ≤
          T * (W.set i ∩ π ⁻¹' ⋃ k, Φ k '' sphere 0 1).encard := by
  obtain ⟨K, hKc, hKconn, hsub, n, P, hfr, hP⟩ :=
    exists_compact_frontier_cover hc hi hU hcov hp hC hCp
  refine ⟨n, fun {ι} _ _ {Y} _ _ W π hπ hunb h i u hu v hv => ?_⟩
  rw [(finite_sepWalls (F := W) _ _).cast_ncard_eq]
  rcases eq_empty_or_nonempty (sepWalls W (h • u) (h • v)) with h0 | ⟨D₀, hD₀⟩
  · simp [h0]
  have hfr' : ∀ z ∈ frontier (h.1 '' K), ∃ j, z ∈ h.1 '' P j := by
    rw [← h.1.image_frontier]
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_iUnion.1 (hfr hz)).imp fun j hj => ⟨z, hj, rfl⟩
  have hpoint : ∀ D ∈ sepWalls W (h • u) (h • v), ∃ j z, z ∈ P j ∧ h • z ∈ D.1.2 := fun D hD => by
    obtain ⟨z, hz, hzD⟩ := exists_mem_frontier (hKconn.image _ h.1.continuous.continuousOn)
      ⟨u, hsub hu, rfl⟩ ⟨v, hsub hv, rfl⟩ hD (hunb D _ (hKc.image h.1.continuous))
    obtain ⟨j, z', hz', rfl⟩ := hfr' z hz
    exact ⟨j, z', hz', hzD⟩
  have : Nonempty (Fin n) := ⟨(hpoint D₀ hD₀).choose⟩
  have : Nonempty E := ⟨u⟩
  choose! J z hz hzD using hpoint
  rw [show (n : ℕ∞) = (univ : Set (Fin n)).encard by simp [encard_univ], ← encard_prod]
  refine encard_le_encard_of_injOn (f := fun D => (J D, W.proj (h • z D)))
    (fun D hD => ⟨mem_univ _, ?_, ?_⟩) fun D hD D' hD' e => ?_
  · rw [Subsingleton.elim i D.1.1]
    exact D.proj_mem (hzD D hD)
  · rw [mem_preimage, hπ]
    obtain ⟨k, hk⟩ := (hP (J D)).2
    exact mem_iUnion.2 ⟨k, hk ⟨z D, hz D hD, (h.2 _).symm⟩⟩
  · obtain ⟨hj, hpr⟩ := Prod.ext_iff.1 e
    have hp' : p (z D) = p (z D') := by
      have := congrArg π hpr
      rwa [hπ, hπ, show p (h • z D) = p (z D) from h.2 _, show p (h • z D') = p (z D') from h.2 _]
        at this
    dsimp only at hj
    have hzz := (hP (J D)).1 (hz D hD) (show z D' ∈ P (J D) by rw [hj]; exact hz D' hD') hp'
    exact TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) (hzD D hD) (hzz ▸ hzD D' hD')

end NormalSurfaces.Conjugacy

end
