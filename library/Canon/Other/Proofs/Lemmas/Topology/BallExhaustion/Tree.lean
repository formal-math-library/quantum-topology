import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Glue
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.Sides
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected
import Mathlib.Analysis.Complex.Tietze
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Walls and pieces in a simply connected space

A locally finite family of collared walls, each exhausted by discs, cuts a simply connected space
into pieces. A map of a normal connected space whose boundary values lie in one piece is pushed
into that piece, so the pieces are simply connected. If the pieces are exhausted by 3-balls, so is
the whole space: a compact connected set meets finitely many collars, and these walls are glued
one at a time.

## Main results

* `Canon.CollaredWalls.simplyConnectedSpace_component`: the pieces are simply connected.
* `Canon.CollaredWalls.isBallExhausted_univ`: the space is exhausted by balls.
-/

noncomputable section

open Set Metric Topology Function TopologicalSpace
open scoped unitInterval

namespace Canon

/-- In a connected, locally connected, locally compact and path connected space a compact set lies
in a compact connected one. -/
theorem exists_isPreconnected_isCompact_superset {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [PathConnectedSpace X] {C : Set X}
    (hC : IsCompact C) (x₀ : X) :
    ∃ C', IsCompact C' ∧ IsPreconnected C' ∧ C ⊆ C' ∧ x₀ ∈ C' := by
  have : ∀ x : X, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ IsCompact (closure V) := fun x => by
    obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
    obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVK⟩ :=
      (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 hKx
    exact ⟨V, hVo, hxV, hVc.isPreconnected,
      hK.of_isClosed_subset isClosed_closure (closure_minimal hVK hK.isClosed)⟩
  choose V hVo hxV hVp hVK using this
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover V hVo fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  let γ : ∀ x, Path x₀ x := fun x => PathConnectedSpace.somePath x₀ x
  refine ⟨insert x₀ (⋃ x ∈ t, range (γ x) ∪ closure (V x)), ?_, ?_, ?_, mem_insert _ _⟩
  · exact (t.finite_toSet.isCompact_biUnion fun x _ =>
      (isCompact_range (γ x).continuous).union (hVK x)).insert _
  · refine isPreconnected_of_forall x₀ fun y hy => ?_
    rcases hy with h | hy
    · exact ⟨{x₀}, singleton_subset_iff.2 (mem_insert _ _), rfl, h, isPreconnected_singleton⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    refine ⟨_, (subset_insert _ _).trans' (subset_biUnion_of_mem (u := fun x =>
      range (γ x) ∪ closure (V x)) hx), .inl ⟨0, (γ x).source⟩, hyx, ?_⟩
    exact (isPreconnected_range (γ x).continuous).union x ⟨1, (γ x).target⟩
      (subset_closure (hxV x)) (hVp x).closure
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact .inr (mem_iUnion₂.2 ⟨x, hx, .inr (subset_closure hyx)⟩)

namespace CollaredWalls

variable {ι W : Type*} [TopologicalSpace W] {𝒲 : CollaredWalls ι W} {i : ι} {L : C(W, ℝ)}
  {F : Set ι}

theorem disjoint_core_slab (h : i ∉ F) : Disjoint (𝒲.core F) (𝒲.slab i) :=
  disjoint_left.2 fun _ hw => 𝒲.mem_core.1 hw i h

theorem mem_core_of_mem_insert {w : W} (hw : w ∈ 𝒲.core (insert i F)) (h : w ∉ 𝒲.slab i) :
    w ∈ 𝒲.core F :=
  𝒲.mem_core.2 fun j hj => by
    by_cases hji : j = i
    exacts [hji ▸ h, 𝒲.mem_core.1 hw j fun hc => hc.elim hji hj]

theorem isClosed_component (F : Set ι) (x : W) :
    IsClosed (connectedComponentIn (𝒲.core F) x) := by
  by_cases hx : x ∈ 𝒲.core F
  · exact closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) (𝒲.isClosed_core F)))
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

/-- A map whose values on a set lie in the upper side is pushed into it, off the slab of the
wall, with no change on values above it and off all other slabs. -/
theorem IsSide.exists_push [T2Space W] (hL : 𝒲.IsSide i L)
    (hex : IsBallExhausted 2 (𝒲.wall i)) {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    [CompactSpace Z] (hi : i ∉ F) {f : C(Z, W)} (hf : range f ⊆ 𝒲.core (insert i F)) :
    ∃ g : C(Z, W), range g ⊆ 𝒲.core F ∧ ∀ z, f z ∈ 𝒲.core F → 0 ≤ L (f z) → g z = f z := by
  obtain ⟨ρ, hρc, hρin, hρout⟩ := hL.exists_slide (a := fun t => max t 1) (by fun_prop)
    (max_eq_left one_le_two) fun t ht => ⟨ht.1.trans (le_max_left _ _), max_le ht.2 one_le_two⟩
  -- first into the upper side
  set Z₀ := {z | L (f z) ≤ 0}
  have hwall : IsClosed (𝒲.wall i) := by
    rw [show 𝒲.wall i = {w | L w = 0} from Set.ext fun w => (hL.eq_zero_iff w).symm]
    exact isClosed_eq L.continuous continuous_const
  obtain ⟨b, hb, hbw, hCb⟩ := hex (range f ∩ 𝒲.wall i) inter_subset_right
    ((isCompact_range f.continuous).inter_right hwall)
  set S := {z | L (f z) = 0}
  have hS : IsClosed S := isClosed_eq (L.continuous.comp f.continuous) continuous_const
  let u : C(S, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun z => hb.toHomeomorph.symm ⟨f z, hCb ⟨mem_range_self _, (hL.eq_zero_iff _).1 z.2⟩⟩,
      hb.toHomeomorph.symm.continuous.comp
        ((f.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨v, hv⟩ := u.exists_restrict_eq hS
  have hbv : ∀ z, L (f z) = 0 → b (v z) = f z := fun z hz => by
    have := congrArg (fun k : C(S, _) => k ⟨z, hz⟩) hv
    simp only [ContinuousMap.restrict_apply] at this
    rw [this]
    exact congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply ⟨f z, _⟩)
  let f₁ : Z → W := fun z => if 0 ≤ L (f z) then f z else b (v z)
  have hf₁c : Continuous f₁ := continuous_if_le continuous_const (L.continuous.comp f.continuous)
    f.continuous.continuousOn (hb.continuous.comp v.continuous).continuousOn
    fun z hz => (hbv z hz.symm).symm
  have hf₁ : ∀ z, 0 ≤ L (f₁ z) ∧ f₁ z ∈ 𝒲.core (insert i F) := fun z => by
    simp only [f₁]
    split_ifs with h
    · exact ⟨h, hf (mem_range_self z)⟩
    · refine ⟨((hL.eq_zero_iff _).2 (hbw (mem_range_self _))).ge, ?_⟩
      exact 𝒲.range_collar_subset_core (mem_insert i F)
        ⟨(⟨_, hbw (mem_range_self (v z))⟩, _), 𝒲.collar_zero i _⟩
  refine ⟨⟨ρ ∘ f₁, hρc.comp_continuous hf₁c fun z => (hf₁ z).1⟩, ?_, fun z hz h0 => ?_⟩
  · rintro _ ⟨z, rfl⟩
    show ρ (f₁ z) ∈ _
    by_cases hr : f₁ z ∈ range (𝒲.collar i)
    · obtain ⟨q, hq⟩ := hr
      rw [← hq, hρin q ((hL.zero_le_collar_iff q).1 (hq ▸ (hf₁ z).1))]
      exact 𝒲.mem_core.2 fun j hj => by
        by_cases hji : i = j
        · subst hji
          exact 𝒲.collar_notMem_slab_self ((le_abs_self _).trans' (le_max_right _ _))
        · exact 𝒲.collar_notMem_slab hji _
    · rw [hρout _ hr]
      exact mem_core_of_mem_insert (hf₁ z).2 fun h => hr (𝒲.slab_subset_range i h)
  · show ρ (f₁ z) = f z
    simp only [f₁, if_pos h0]
    by_cases hr : f z ∈ range (𝒲.collar i)
    · obtain ⟨q, hq⟩ := hr
      have hq0 := (hL.zero_le_collar_iff q).1 (hq ▸ h0)
      have hq1 : 1 ≤ (q.2 : ℝ) := not_lt.1 fun h => 𝒲.mem_core.1 hz i hi
        (hq ▸ ⟨q, show |(q.2 : ℝ)| < 1 by rwa [abs_of_nonneg hq0], rfl⟩)
      rw [← hq, hρin q hq0]
      exact congrArg _ (Prod.ext rfl (Subtype.ext (max_eq_left hq1)))
    · exact hρout _ hr

variable [T2Space W] [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]

/-- A map that sends a part of a compact normal space into one piece is changed into a map into
that piece with the same values there. -/
theorem exists_map_into_component (𝒲 : CollaredWalls ι W)
    (hex : ∀ i, IsBallExhausted 2 (𝒲.wall i)) {x : W} {Z : Type*} [TopologicalSpace Z]
    [NormalSpace Z] [CompactSpace Z] [PreconnectedSpace Z] (f : C(Z, W)) {s : Set Z}
    (hs : s.Nonempty) (hfs : f '' s ⊆ connectedComponentIn (𝒲.core ∅) x) :
    ∃ g : C(Z, W), range g ⊆ connectedComponentIn (𝒲.core ∅) x ∧ EqOn g f s := by
  set K := connectedComponentIn (𝒲.core ∅) x
  have hfin := 𝒲.locallyFinite.finite_nonempty_inter_compact (isCompact_range f.continuous)
  suffices H : ∀ F : Set ι, F.Finite → ∀ f : C(Z, W), range f ⊆ 𝒲.core F → f '' s ⊆ K →
      ∃ g : C(Z, W), range g ⊆ K ∧ EqOn g f s by
    refine H _ hfin f ?_ hfs
    rintro _ ⟨z, rfl⟩
    exact 𝒲.mem_core.2 fun i hi h => hi ⟨_, 𝒲.slab_subset_range i h, mem_range_self z⟩
  intro F hF
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro f hf hfs
    obtain ⟨z, hz⟩ := hs
    refine ⟨f, ?_, fun _ _ => rfl⟩
    rw [show K = connectedComponentIn (𝒲.core ∅) (f z) from
      connectedComponentIn_eq (hfs (mem_image_of_mem f hz))]
    exact (isPreconnected_range f.continuous).subset_connectedComponentIn (mem_range_self z) hf
  | @insert i F hi _ IH =>
    intro f hf hfs
    obtain ⟨L, hL⟩ := 𝒲.exists_isSide i
    have hKF : K ⊆ 𝒲.core F :=
      (connectedComponentIn_subset _ _).trans (𝒲.core_mono (empty_subset F))
    obtain ⟨z₀, hz₀⟩ := hs
    have hz₀K : f z₀ ∈ K := hfs (mem_image_of_mem f hz₀)
    have hd : Disjoint K (𝒲.slab i) := (disjoint_core_slab hi).mono_left hKF
    obtain ⟨g, hg, hgs⟩ : ∃ g : C(Z, W), range g ⊆ 𝒲.core F ∧ EqOn g f s := by
      rcases le_total 0 (L (f z₀)) with h | h
      · obtain ⟨g, hg, hgf⟩ := hL.exists_push (hex i) hi hf
        exact ⟨g, hg, fun z hz => hgf z (hKF (hfs (mem_image_of_mem f hz))) (zero_le_one.trans
          (hL.one_le_of_isPreconnected isPreconnected_connectedComponentIn hd hz₀K h
            (hfs (mem_image_of_mem f hz))))⟩
      · obtain ⟨g, hg, hgf⟩ := hL.flip.exists_push (hex i) (F := F) hi (f := f)
          (by rwa [flip_core])
        rw [flip_core] at hg hgf
        refine ⟨g, hg, fun z hz => hgf z (hKF (hfs (mem_image_of_mem f hz))) (zero_le_one.trans
          (hL.flip.one_le_of_isPreconnected isPreconnected_connectedComponentIn
            (by rwa [flip_slab]) hz₀K (by simpa using h) (hfs (mem_image_of_mem f hz))))⟩
    obtain ⟨g', hg', hg's⟩ := IH g hg (hgs.image_eq ▸ hfs)
    exact ⟨g', hg', hg's.trans hgs⟩

/-- The pieces that collared walls exhausted by discs cut out of a simply connected space are
simply connected. -/
theorem simplyConnectedSpace_component (𝒲 : CollaredWalls ι W)
    (hex : ∀ i, IsBallExhausted 2 (𝒲.wall i)) {x : W} (hx : x ∈ 𝒲.core ∅) :
    SimplyConnectedSpace (connectedComponentIn (𝒲.core ∅) x) := by
  set K := connectedComponentIn (𝒲.core ∅) x
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨⟨⟨⟨x, mem_connectedComponentIn hx⟩⟩, fun a b => ?_⟩, fun {a b} p q => ?_⟩
  · obtain ⟨γ⟩ := PathConnectedSpace.joined (a : W) b
    obtain ⟨g, hgK, hgs⟩ := exists_map_into_component 𝒲 hex (x := x) γ.toContinuousMap
      (s := {0, 1}) (insert_nonempty _ _) (by
        rintro _ ⟨t, rfl | rfl, rfl⟩
        exacts [γ.source.symm ▸ a.2, γ.target.symm ▸ b.2])
    refine ⟨⟨⟨fun t => ⟨g t, hgK (mem_range_self t)⟩, g.continuous.subtype_mk _⟩, ?_, ?_⟩⟩
    · exact Subtype.ext ((hgs (mem_insert _ _)).trans γ.source)
    · exact Subtype.ext ((hgs (mem_insert_of_mem _ rfl)).trans γ.target)
  · obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_subtype_val)
      (q.map continuous_subtype_val)
    obtain ⟨g, hgK, hgs⟩ := exists_map_into_component 𝒲 hex (x := x) H.toContinuousMap
      (s := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}) ⟨(0, 0), .inl rfl⟩ (by
        rintro _ ⟨⟨s, t⟩, (h | h | h | h), rfl⟩ <;> simp only at h <;> subst h
        · exact (H.apply_zero t).symm ▸ (p t).2
        · exact (H.apply_one t).symm ▸ (q t).2
        · exact (H.source s).symm ▸ a.2
        · exact (H.target s).symm ▸ b.2)
    exact ⟨{ toContinuousMap := ⟨fun z => ⟨g z, hgK (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
             map_zero_left := fun t => Subtype.ext ((hgs (.inl rfl)).trans (H.apply_zero t))
             map_one_left := fun t => Subtype.ext ((hgs (.inr (.inl rfl))).trans (H.apply_one t))
             prop' := fun s t ht => by
              rcases ht with rfl | rfl
              · exact Subtype.ext (((hgs (.inr (.inr (.inl rfl)))).trans (H.source s)).trans
                  (congrArg Subtype.val p.source.symm))
              · exact Subtype.ext (((hgs (.inr (.inr (.inr rfl)))).trans (H.target s)).trans
                  (congrArg Subtype.val p.target.symm)) }⟩

omit [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] in
/-- The upper half of a component that meets a wall is exhausted by balls if the components with
one wall fewer are. -/
theorem IsSide.isBallExhausted_upper (hL : 𝒲.IsSide i L) (hi : i ∉ F)
    (IH : ∀ y ∈ 𝒲.core F, IsBallExhausted 3 (connectedComponentIn (𝒲.core F) y)) {y : W}
    (hy : range (𝒲.collar i) ⊆ connectedComponentIn (𝒲.core (insert i F)) y) :
    IsBallExhausted 3 (connectedComponentIn (𝒲.core (insert i F)) y ∩ {w | 0 ≤ L w}) := by
  set K := connectedComponentIn (𝒲.core (insert i F)) y
  set A := K ∩ {w | 0 ≤ L w}
  obtain ⟨x₀, hx₀⟩ := (𝒲.isConnected i).nonempty
  let z : 𝒲.wall i × Icc (-2 : ℝ) 2 := (⟨x₀, hx₀⟩, ⟨0, by norm_num⟩)
  obtain ⟨up, hupc, hupin, hupout⟩ := hL.exists_slide (a := fun t => 1 + t / 2) (by fun_prop)
    (by norm_num) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨down, hdc, hdin, hdout⟩ := hL.exists_slide (a := fun t => max 0 (2 * t - 2))
    (by fun_prop) (by norm_num) fun t ht =>
      ⟨le_max_left _ _, max_le two_pos.le (by linarith [ht.2])⟩
  have hAK : A ⊆ 𝒲.core (insert i F) :=
    inter_subset_left.trans (connectedComponentIn_subset _ _)
  have hup : ∀ w ∈ A, up w ∈ 𝒲.core F ∧ 0 ≤ L (up w) ∧ down (up w) = w := fun w hw => by
    by_cases hr : w ∈ range (𝒲.collar i)
    · obtain ⟨q, rfl⟩ := hr
      have hq := (hL.zero_le_collar_iff q).1 hw.2
      rw [hupin q hq]
      refine ⟨𝒲.mem_core.2 fun j hj => ?_, (hL.zero_le_collar_iff _).2 (by positivity), ?_⟩
      · by_cases hji : i = j
        · subst hji
          refine 𝒲.collar_notMem_slab_self ((le_abs_self _).trans' ?_)
          show 1 ≤ 1 + (q.2 : ℝ) / 2
          linarith
        · exact 𝒲.collar_notMem_slab hji _
      · rw [hdin _ (by positivity)]
        refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
        show max 0 (2 * (1 + (q.2 : ℝ) / 2) - 2) = q.2
        rw [show 2 * (1 + (q.2 : ℝ) / 2) - 2 = q.2 by ring, max_eq_right hq]
    · rw [hupout w hr, hdout w hr]
      exact ⟨mem_core_of_mem_insert (hAK hw) fun h => hr (𝒲.slab_subset_range i h), hw.2, rfl⟩
  have hwallA : 𝒲.collar i z ∈ A :=
    ⟨hy (mem_range_self z), ((hL.zero_le_collar_iff z).2 le_rfl : (0 : ℝ) ≤ L (𝒲.collar i z))⟩
  have hzero : ∀ w ∈ K, L w = 0 → w ∈ 𝒲.wall i := fun w _ h => (hL.eq_zero_iff w).1 h
  have hAconn : IsPreconnected A := by
    have hKc : IsClosed K := isClosed_component _ y
    refine isPreconnected_of_union_of_inter (B := K ∩ {w | L w ≤ 0})
      (hKc.inter (isClosed_le continuous_const L.continuous))
      (hKc.inter (isClosed_le L.continuous continuous_const)) ?_ ?_
    · rw [← inter_union_distrib_left,
        eq_univ_of_forall fun w => show w ∈ {w | 0 ≤ L w} ∪ {w | L w ≤ 0} from le_total 0 (L w),
        inter_univ]
      exact isPreconnected_connectedComponentIn
    · convert (𝒲.isConnected i).isPreconnected using 1
      ext w
      refine ⟨fun h => hzero w h.1.1 (le_antisymm h.2.2 h.1.2), fun h => ?_⟩
      have h0 := (hL.eq_zero_iff w).2 h
      have hw : w ∈ K := hy ⟨(⟨w, h⟩, _), 𝒲.collar_zero i _⟩
      exact ⟨⟨hw, h0.ge⟩, hw, h0.le⟩
  set K' := connectedComponentIn (𝒲.core F) (up (𝒲.collar i z))
  have hupK' : MapsTo up A K' := fun w hw =>
    (hAconn.image up (hupc.mono inter_subset_right)).subset_connectedComponentIn
      (mem_image_of_mem up hwallA) (by rintro _ ⟨v, hv, rfl⟩; exact (hup v hv).1)
      (mem_image_of_mem up hw)
  have hK'd : Disjoint K' (𝒲.slab i) :=
    (disjoint_core_slab hi).mono_left (connectedComponentIn_subset _ _)
  have hK'L : ∀ v ∈ K', 1 ≤ L v := fun v hv =>
    hL.one_le_of_isPreconnected isPreconnected_connectedComponentIn hK'd
      (hupK' hwallA) (hup _ hwallA).2.1 hv
  have hdown : ∀ v ∈ K', down v ∈ 𝒲.core (insert i F) ∧ 0 ≤ L (down v) ∧ up (down v) = v :=
    fun v hv => by
    by_cases hr : v ∈ range (𝒲.collar i)
    · obtain ⟨q, rfl⟩ := hr
      have hq := (hL.zero_le_collar_iff q).1 (zero_le_one.trans (hK'L _ hv))
      have hq1 : 1 ≤ (q.2 : ℝ) := not_lt.1 fun h => disjoint_left.1 hK'd hv
        ⟨q, show |(q.2 : ℝ)| < 1 by rwa [abs_of_nonneg hq], rfl⟩
      rw [hdin q hq]
      refine ⟨𝒲.range_collar_subset_core (mem_insert i F) (mem_range_self _),
        (hL.zero_le_collar_iff _).2 (le_max_left _ _), ?_⟩
      rw [hupin _ (le_max_left _ _)]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show 1 + max 0 (2 * (q.2 : ℝ) - 2) / 2 = q.2
      rw [max_eq_right (by linarith)]
      ring
    · rw [hdout v hr, hupout v hr]
      exact ⟨𝒲.core_mono (subset_insert i F) (connectedComponentIn_subset _ _ hv),
        zero_le_one.trans (hK'L v hv), rfl⟩
  have hdA : ∀ v ∈ K', down v ∈ A := fun v hv => by
    refine ⟨?_, (hdown v hv).2.1⟩
    rw [show K = connectedComponentIn (𝒲.core (insert i F)) (𝒲.collar i z) from
      connectedComponentIn_eq (hy (mem_range_self z))]
    refine (isPreconnected_connectedComponentIn.image down (hdc.mono fun v hv =>
      show (0 : ℝ) ≤ L v from zero_le_one.trans (hK'L v hv))).subset_connectedComponentIn
      ⟨_, hupK' hwallA, (hup _ hwallA).2.2⟩ (by rintro _ ⟨v, hv, rfl⟩; exact (hdown v hv).1)
      (mem_image_of_mem down hv)
  intro C hCA hC
  obtain ⟨b, hb, hbK, hCb⟩ := IH _ (hup _ hwallA).1 (up '' C)
    (image_subset_iff.2 fun w hw => hupK' (hCA hw))
    (hC.image_of_continuousOn (hupc.mono fun w hw => (hCA hw).2))
  have hbK' : ∀ u, b u ∈ K' := fun u => hbK (mem_range_self u)
  refine ⟨down ∘ b, ((hdc.comp_continuous hb.continuous fun u =>
      zero_le_one.trans (hK'L _ (hbK' u))).isClosedEmbedding
        fun u v h => hb.injective ?_).isEmbedding,
    range_subset_iff.2 fun u => hdA _ (hbK' u), fun w hw => ?_⟩
  · have h' := congrArg up h
    simp only [comp_apply, (hdown _ (hbK' u)).2.2, (hdown _ (hbK' v)).2.2] at h'
    exact h'
  · obtain ⟨u, hu⟩ := hCb (mem_image_of_mem up hw)
    exact ⟨u, by rw [comp_apply, hu, (hup w (hCA hw)).2.2]⟩

omit [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] [T2Space W] in
/-- Half a collar, as a collar of the wall in a set that contains it. -/
theorem IsSide.exists_half_collar (hL : 𝒲.IsSide i L) {K P : Set W} (hP : P = 𝒲.wall i)
    (hK : range (𝒲.collar i) ⊆ K) :
    ∃ c : P × I → W, IsClosedEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      range c ⊆ K ∩ {w | 0 ≤ L w} ∧
      ∃ O, IsOpen O ∧ O ∩ (K ∩ {w | 0 ≤ L w}) = c '' {q | q.2 < 1} := by
  subst hP
  let κ : 𝒲.wall i × I → 𝒲.wall i × Icc (-2 : ℝ) 2 := fun q =>
    (q.1, ⟨q.2, by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩)
  have hj : IsClosedEmbedding fun t : I => (⟨t, by constructor <;> linarith [t.2.1, t.2.2]⟩ :
      Icc (-2 : ℝ) 2) :=
    (show Continuous _ by fun_prop).isClosedEmbedding fun s t h =>
      Subtype.ext (congrArg (fun u : Icc (-2 : ℝ) 2 => (u : ℝ)) h)
  have hκ : IsClosedEmbedding κ :=
    IsClosedEmbedding.prodMap IsClosedEmbedding.id hj
  have habs : ∀ q : 𝒲.wall i × I, |((κ q).2 : ℝ)| ≤ 1 := fun q => by
    rw [abs_of_nonneg q.2.2.1]; exact q.2.2.2
  refine ⟨𝒲.collar i ∘ κ, (𝒲.isClosedEmbedding i).comp hκ, fun x => 𝒲.collar_zero i x,
    range_subset_iff.2 fun q => ⟨hK (mem_range_self _), ?_⟩, 𝒲.slab i, 𝒲.isOpen_slab i, ?_⟩
  · show 0 ≤ L (𝒲.collar i (κ q))
    rw [hL.apply_collar _ (habs q)]
    exact q.2.2.1
  · ext w
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, -, h0⟩
      have h := (hL.zero_le_collar_iff q).1 h0
      have hq' : (q.2 : ℝ) < 1 := by
        have := abs_lt.1 (show |(q.2 : ℝ)| < 1 from hq); exact this.2
      exact ⟨(q.1, ⟨q.2, h, hq'.le⟩), hq', rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨κ q, ?_, rfl⟩, hK (mem_range_self _), ?_⟩
      · show |((κ q).2 : ℝ)| < 1
        rw [abs_of_nonneg q.2.2.1]
        exact hq
      · show 0 ≤ L (𝒲.collar i (κ q))
        rw [hL.apply_collar _ (habs q)]
        exact q.2.2.1

omit [T2Space W] in
/-- In a simply connected space that locally embeds in 3-space, walls exhausted by discs and
pieces exhausted by balls make the whole space exhausted by balls. -/
theorem isBallExhausted_univ [MetrizableSpace W] [LocallyCompactSpace W]
    (𝒲 : CollaredWalls ι W)
    (hW : ∀ x : W, ∃ (O : Set W) (ψ : W → EuclideanSpace ℝ (Fin 3)),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn ψ O ∧ InjOn ψ O)
    (hex : ∀ i, IsBallExhausted 2 (𝒲.wall i))
    (hpiece : ∀ x ∈ 𝒲.core ∅, IsBallExhausted 3 (connectedComponentIn (𝒲.core ∅) x)) :
    IsBallExhausted 3 (univ : Set W) := by
  have hall : ∀ F : Set ι, F.Finite → ∀ y ∈ 𝒲.core F,
      IsBallExhausted 3 (connectedComponentIn (𝒲.core F) y) := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty => exact hpiece
    | @insert i F hi _ IH =>
      intro y hy
      set K := connectedComponentIn (𝒲.core (insert i F)) y with hKdef
      by_cases hm : Disjoint K (𝒲.slab i)
      · have hyK : y ∈ K := mem_connectedComponentIn hy
        have hyF : y ∈ 𝒲.core F := mem_core_of_mem_insert hy (disjoint_left.1 hm hyK)
        have : K = connectedComponentIn (𝒲.core F) y :=
          (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyK fun w hw =>
            mem_core_of_mem_insert (connectedComponentIn_subset _ _ hw)
              (disjoint_left.1 hm hw)).antisymm
            (connectedComponentIn_mono y (𝒲.core_mono (subset_insert i F)))
        rw [this]
        exact IH y hyF
      obtain ⟨w₀, hw₀K, hw₀⟩ := not_disjoint_iff.1 hm
      have hsub : range (𝒲.collar i) ⊆ K := by
        rw [hKdef, connectedComponentIn_eq hw₀K]
        exact (𝒲.isPreconnected_range_collar i).subset_connectedComponentIn
          (𝒲.slab_subset_range i hw₀) (𝒲.range_collar_subset_core (mem_insert i F))
      obtain ⟨L, hL⟩ := 𝒲.exists_isSide i
      set A := K ∩ {w | 0 ≤ L w}
      set B := K ∩ {w | 0 ≤ (-L) w}
      have hAB : A ∩ B = 𝒲.wall i := by
        ext w
        refine ⟨fun h => (hL.eq_zero_iff w).1 (le_antisymm (by simpa using h.2.2) h.1.2),
          fun h => ?_⟩
        have h0 := (hL.eq_zero_iff w).2 h
        have hw : w ∈ K := hsub ⟨(⟨w, h⟩, _), 𝒲.collar_zero i _⟩
        exact ⟨⟨hw, h0.ge⟩, hw, by simp [h0]⟩
      have hsub' : range (𝒲.flip.collar i) ⊆ K :=
        range_subset_iff.2 fun q => hsub (mem_range_self (f := 𝒲.collar i) _)
      have hA : IsBallExhausted 3 A := hL.isBallExhausted_upper hi IH hsub
      have hB : IsBallExhausted 3 B := by
        have := hL.flip.isBallExhausted_upper (F := F) hi (by simpa using IH) (y := y)
          (by simpa using hsub')
        rwa [flip_core] at this
      obtain ⟨cA, hcA, hcA0, hcAA, hcAO⟩ := hL.exists_half_collar hAB hsub
      obtain ⟨cB, hcB, hcB0, hcBB, hcBO⟩ := hL.flip.exists_half_collar hAB hsub'
      have hKc : IsClosed K := isClosed_component _ y
      have hU : A ∪ B = K := by
        ext w
        refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
        rcases le_total 0 (L w) with h' | h'
        exacts [.inl ⟨h, h'⟩, .inr ⟨h, by simpa using h'⟩]
      rw [← hU]
      exact IsBallExhausted.union hW (hKc.inter (isClosed_le continuous_const L.continuous))
        (hKc.inter (isClosed_le continuous_const (-L).continuous)) hA hB (hAB ▸ hex i)
        hcA hcB hcA0 hcB0 hcAA hcBB hcAO hcBO
  intro C _ hC
  have hne : Nonempty W := PathConnectedSpace.nonempty
  obtain ⟨x₀⟩ := hne
  obtain ⟨C', hC', hC'p, hCC', hx₀⟩ := exists_isPreconnected_isCompact_superset hC x₀
  set F := {i | (range (𝒲.collar i) ∩ C').Nonempty}
  have hcore : C' ⊆ 𝒲.core F := fun w hw =>
    𝒲.mem_core.2 fun i hi h => hi ⟨w, 𝒲.slab_subset_range i h, hw⟩
  obtain ⟨b, hb, -, hCb⟩ := hall F (𝒲.locallyFinite.finite_nonempty_inter_compact hC') x₀
    (hcore hx₀) C
    (hCC'.trans (hC'p.subset_connectedComponentIn hx₀ hcore)) hC
  exact ⟨b, hb, subset_univ _, hCb⟩

end CollaredWalls

end Canon
