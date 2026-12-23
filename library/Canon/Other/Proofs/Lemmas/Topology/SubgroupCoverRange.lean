import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverMonodromy

/-!
# The covering that belongs to a subgroup

A loop lifts to a loop of a covering exactly when its class comes from the total space, and the
space between a universal cover and its base that belongs to a subgroup of the fundamental group
covers the base with that subgroup as the image of its group.

## Main results

* `IsCoveringMap.mem_range_mapOfEq_iff_o`
* `IsQuotientCoveringMap.isCoveringMap_of_subgroupCover`
* `Canon.IsUniversalCover.exists_isCoveringMap_range_eq`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

set_option backward.isDefEq.respectTransparency.types false in
/-- A class of loops comes from the total space at a point exactly when its lift from there is a
loop. -/
theorem mem_range_mapOfEq_iff_o (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})
    (γ : FundamentalGroup X x) :
    γ ∈ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ↔ hp.monodromy γ e = e := by
  constructor
  · rintro ⟨δ, rfl⟩
    refine hp.monodromy_eq_of_map_eq δ ?_
    rw [FundamentalGroup.mapOfEq_apply]
    aesop
  · intro h
    refine ⟨(hp.liftPathQuotient γ e).cast rfl congr($h.symm), ?_⟩
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.map_cast,
      IsCoveringMap.map_liftPathQuotient]
    aesop

end IsCoveringMap

namespace IsQuotientCoveringMap

variable {E X Y G : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
  [Group G] [MulAction G E] {p : E → X} {q : E → Y} {π : Y → X}

/-- A local homeomorphism between a quotient covering of a locally connected space and the
quotient by a subgroup of its group is a covering. -/
theorem isCoveringMap_of_subgroupCover [LocallyConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    {H : Subgroup G} (hq : IsQuotientCoveringMap q H) (hπ : IsLocalHomeomorph π)
    (hπq : ∀ a, π (q a) = p a) : IsCoveringMap π := by
  intro x
  obtain ⟨hdisc, U₀, hxU₀, hU₀, hpU₀, t, ht⟩ := (hp.isCoveringMap : IsCoveringMap p) x
  obtain ⟨U, hUU₀, hU, hxU, hUc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x U₀ (hU₀.mem_nhds hxU₀)
  let sheet : p ⁻¹' U → p ⁻¹' {x} := fun z => (t ⟨z.1, hUU₀ z.2⟩).2
  let sec : p ⁻¹' {x} → U → E := fun i u => (t.symm (⟨u, hUU₀ u.2⟩, i)).1
  have hsec : ∀ i u, p (sec i u) = (u : X) := fun i u => by
    have h := ht (t.symm (⟨u, hUU₀ u.2⟩, i))
    rw [t.apply_symm_apply] at h
    exact h.symm
  have hsheet : ∀ i u, sheet ⟨sec i u, show p _ ∈ U by rw [hsec]; exact u.2⟩ = i := fun i u =>
    congrArg Prod.snd (t.apply_symm_apply (⟨u, hUU₀ u.2⟩, i))
  have hsec' : ∀ z : p ⁻¹' U, sec (sheet z) ⟨p z, z.2⟩ = z := fun z => by
    show (t.symm (⟨p z, _⟩, (t ⟨z.1, hUU₀ z.2⟩).2)).1 = z.1
    rw [show ((⟨p z, hUU₀ z.2⟩ : U₀), (t ⟨z.1, hUU₀ z.2⟩).2) = t ⟨z.1, hUU₀ z.2⟩ from
      Prod.ext (Subtype.ext (ht ⟨z.1, hUU₀ z.2⟩).symm) rfl, t.symm_apply_apply]
  -- a homeomorphism over the base carries sheets to sheets
  have hmove : ∀ (g : G) i u u', sheet ⟨g • sec i u, show p _ ∈ U by
      rw [hp.map_smul, hsec]; exact u.2⟩ = sheet ⟨g • sec i u', show p _ ∈ U by
      rw [hp.map_smul, hsec]; exact u'.2⟩ := fun g i u u' => by
    have := Subtype.connectedSpace hUc
    have := hp.toContinuousConstSMul
    refine PreconnectedSpace.constant inferInstance
      (f := fun v : U => sheet ⟨g • sec i v, show p _ ∈ U by rw [hp.map_smul, hsec]; exact v.2⟩) ?_
    exact continuous_snd.comp (t.continuous.comp (((continuous_const_smul g).comp
      (continuous_subtype_val.comp (t.symm.continuous.comp
        ((continuous_subtype_val.subtype_mk _).prodMk continuous_const)))).subtype_mk _))
  let x₁ : U := ⟨x, hxU⟩
  have hfib : ∀ e : π ⁻¹' {x}, ∃ i : p ⁻¹' {x}, q (sec i x₁) = e := fun e => by
    obtain ⟨z, hz⟩ := hq.surjective e
    have hpz : p z = x := by rw [← hπq, hz]; exact e.2
    refine ⟨sheet ⟨z, show p z ∈ U from hpz.symm ▸ hxU⟩, ?_⟩
    rw [show x₁ = ⟨p z, hpz.symm ▸ hxU⟩ from Subtype.ext hpz.symm]
    exact (congrArg q (hsec' ⟨z, _⟩)).trans hz
  choose idx hidx using hfib
  have hopen : ∀ i, IsOpen (range (sec i)) := fun i => by
    have h : range (sec i) = Subtype.val '' {z : p ⁻¹' U | sheet z = i} := by
      ext z
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨⟨sec i u, show p _ ∈ U by rw [hsec]; exact u.2⟩, hsheet i u, rfl⟩
      · rintro ⟨z, rfl, rfl⟩
        exact ⟨_, hsec' z⟩
    rw [h]
    exact (hU.preimage hp.continuous).isOpenMap_subtype_val _ ((isOpen_discrete {i}).preimage
      (continuous_snd.comp (t.continuous.comp (continuous_subtype_val.subtype_mk _))))
  let V : π ⁻¹' {x} → Set Y := fun e => q '' range (sec (idx e))
  have hinj : ∀ e, (V e).InjOn π := by
    rintro e _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨_, ⟨u', rfl⟩, rfl⟩ h
    rw [hπq, hπq, hsec, hsec] at h
    rw [Subtype.ext h]
  have hdisj : Pairwise (Disjoint on V) := fun e e' hne => disjoint_left.2 fun y hy hy' => hne <| by
    obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hy
    obtain ⟨_, ⟨u', rfl⟩, he⟩ := hy'
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 he
    change (k : G) • sec (idx e) u = sec (idx e') u' at hk
    have h := hmove k (idx e) u x₁
    rw [show (⟨(k : G) • sec (idx e) u, _⟩ : p ⁻¹' U) = ⟨sec (idx e') u', show p _ ∈ U by
      rw [hsec]; exact u'.2⟩ from Subtype.ext hk, hsheet] at h
    have h' : sec (idx e') x₁ = (k : G) • sec (idx e) x₁ := by
      refine Eq.trans ?_ (hsec' ⟨(k : G) • sec (idx e) x₁, show p _ ∈ U by
        rw [hp.map_smul, hsec]; exact hxU⟩)
      rw [← h]
      exact congrArg (sec (idx e')) (Subtype.ext (by simp [hp.map_smul, hsec]))
    refine Subtype.ext ?_
    rw [← hidx e, ← hidx e', h']
    exact (hq.map_smul k).symm
  have hexh : π ⁻¹' U ⊆ ⋃ e, V e := fun y hy => by
    obtain ⟨z, rfl⟩ := hq.surjective y
    have hz : p z ∈ U := hπq z ▸ hy
    set i := sheet ⟨z, hz⟩
    have he : q (sec i x₁) ∈ π ⁻¹' {x} := by simp [hπq, hsec, x₁]
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 (hidx ⟨_, he⟩)
    change (k : G) • sec i x₁ = sec (idx ⟨_, he⟩) x₁ at hk
    refine mem_iUnion.2 ⟨⟨_, he⟩, _, ⟨⟨p z, hz⟩, rfl⟩, ?_⟩
    have h := hmove k i x₁ ⟨p z, hz⟩
    rw [show (⟨(k : G) • sec i x₁, _⟩ : p ⁻¹' U) = ⟨sec (idx ⟨_, he⟩) x₁, show p _ ∈ U by
      rw [hsec]; exact hxU⟩ from Subtype.ext hk, hsheet] at h
    have h' : sec (idx ⟨_, he⟩) ⟨p z, hz⟩ = (k : G) • z := by
      refine Eq.trans ?_ (hsec' ⟨(k : G) • z, show p _ ∈ U by rw [hp.map_smul]; exact hz⟩)
      have hi : sec i ⟨p z, hz⟩ = z := hsec' ⟨z, hz⟩
      rw [h]
      simp [hp.map_smul, hi]
    exact (congrArg q h').trans (hq.map_smul k)
  have hVopen : ∀ e, IsOpen (V e) := fun e => hq.isCoveringMap.isOpenMap _ (hopen _)
  have : DiscreteTopology (π ⁻¹' {x}) :=
    (IsDiscrete.of_openPartialHomeomorph π subset_rfl fun e _ => by
      obtain ⟨φ, he, hφ⟩ := hπ e; exact ⟨φ, he, hφ.symm⟩).1
  rcases isEmpty_or_nonempty (π ⁻¹' {x}) with hE | hE
  · refine .of_preimage_eq_empty _ (hU.mem_nhds hxU) (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨e, -⟩ := mem_iUnion.1 (hexh hy)
    exact hE.false e
  have : Nonempty (X → Y) := ⟨fun _ => hE.some.1⟩
  refine .of_trivialization (t := hU.trivializationDiscrete V U (fun e W hW => ⟨fun h => ?_,
    fun h => ?_⟩) hinj (fun e u hu => ?_) hdisj hexh) hxU
  · exact (h.preimage hπ.continuous).inter (hVopen e)
  · convert hπ.isOpenMap _ h using 1
    refine Subset.antisymm (fun u hu => ?_) (image_subset_iff.2 inter_subset_left)
    refine ⟨q (sec (idx e) ⟨u, hW hu⟩), ⟨?_, mem_image_of_mem q ⟨_, rfl⟩⟩, ?_⟩
    · simpa [hπq, hsec] using hu
    · rw [hπq, hsec]
  · exact ⟨q (sec (idx e) ⟨u, hu⟩), mem_image_of_mem q ⟨_, rfl⟩, by rw [hπq, hsec]⟩

end IsQuotientCoveringMap

namespace Canon

/-- A space with a universal cover has, for each subgroup of its fundamental group, a covering
whose group has that image. -/
theorem IsUniversalCover.exists_isCoveringMap_range_eq {W M : Type} [TopologicalSpace W]
    [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M] {p : W → M}
    (hp : IsUniversalCover p) (x : M) (H : Subgroup (FundamentalGroup M x)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : X → M) (hπ : IsCoveringMap π) (e : π ⁻¹' {x}),
      PathConnectedSpace X ∧ (FundamentalGroup.mapOfEq ⟨π, hπ.continuous⟩ e.2).range = H := by
  have := hp.simplyConnectedSpace
  have := locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have hp₀ := isQuotientCoveringMap_deckTransformations hp.isCoveringMap hp.surjective
  obtain ⟨w, hw⟩ := hp.surjective x
  set Φ := hp₀.fundamentalGroupToMulOpposite (x := x) ⟨w, hw⟩
  have hΦ : Injective Φ := hp₀.fundamentalGroupToMulOpposite_injective _
  set K := (H.map Φ).unop
  obtain ⟨π, hq, hπl, _, hπq⟩ := hp₀.exists_subgroupCover K
  set q : W → MulAction.orbitRel.Quotient K W := Quotient.mk (MulAction.orbitRel K W)
  have hπ : IsCoveringMap π := hp₀.isCoveringMap_of_subgroupCover hq hπl hπq
  refine ⟨_, inferInstance, π, hπ, ⟨q w, (hπq w).trans hw⟩,
    hq.surjective.pathConnectedSpace hq.isCoveringMap.continuous, Subgroup.ext fun γ => ?_⟩
  rw [hπ.mem_range_mapOfEq_iff_o, ← Subtype.val_inj]
  have key := coe_monodromy_map hp.isCoveringMap hπ (F := q) hq.isCoveringMap.continuous
    (ContinuousMap.id M) hπq γ ⟨w, hw⟩
  rw [show Path.Homotopic.Quotient.map γ (ContinuousMap.id M) = γ by
    induction γ using Path.Homotopic.Quotient.ind with | mk a => rfl] at key
  change (hπ.monodromy γ ⟨q w, _⟩ : MulAction.orbitRel.Quotient K W) = q w ↔ γ ∈ H
  refine (iff_of_eq (congrArg (· = q w) (key.trans (congrArg q
    hp₀.unop_fundamentalGroupToMulOpposite_smul.symm)))).trans ?_
  constructor
  · intro h
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 h
    have hk' : (k : deckTransformations p) = (Φ γ).unop :=
      hp₀.isCancelSMul.right_cancel _ _ w hk
    have hmem : Φ γ ∈ H.map Φ := by
      rw [← MulOpposite.op_unop (Φ γ), ← hk']
      exact Subgroup.mem_unop.1 k.2
    obtain ⟨γ', hγ', he⟩ := hmem
    exact hΦ he ▸ hγ'
  · intro h
    exact hq.apply_eq_iff_mem_orbit.2 ⟨⟨(Φ γ).unop, Subgroup.mem_unop.2 (by
      rw [MulOpposite.op_unop]; exact Subgroup.mem_map_of_mem _ h)⟩, rfl⟩

end Canon

end
