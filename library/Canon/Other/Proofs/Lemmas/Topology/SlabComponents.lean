import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The components of slabs without critical values

Let `f` be a continuous real function on a compact Hausdorff space which, near each point over an
interval, is open and has small neighbourhoods meeting every level in a preconnected set. Then each
component of the slab over the interval meets each level in exactly one component. So moving an
end of a slab over such an interval does not change its components.

## Main results

* `bijective_inclusion_components_of_union`: gluing a part whose components are those of the
  overlap does not change the components;
* `bijective_level_components`: the components of a regular slab are those of any of its levels.
-/

open Set Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The components of a subset map to those of a larger one. -/
abbrev componentsInclusion {s t : Set X} (h : s ⊆ t) :
    ConnectedComponents s → ConnectedComponents t :=
  (continuous_inclusion h).connectedComponentsMap

theorem componentsInclusion_comp {s t u : Set X} (h : s ⊆ t) (h' : t ⊆ u)
    (c : ConnectedComponents s) :
    componentsInclusion h' (componentsInclusion h c) = componentsInclusion (h.trans h') c := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rfl

theorem bijective_componentsInclusion_of_eq {s t : Set X} (h : s = t) :
    Bijective (componentsInclusion h.subset) := by
  subst h
  have : componentsInclusion (subset_refl s) = id := funext fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  exact this ▸ bijective_id

/-- Gluing to `A` a closed part `B` which meets it in `L`, where the components of `L` are those
of `B`, does not change the components. -/
theorem bijective_inclusion_components_of_union {A B T L : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAT : A ⊆ T) (hBT : B ⊆ T) (hT : T ⊆ A ∪ B) (hLA : L ⊆ A) (hLB : L ⊆ B)
    (hL : A ∩ B ⊆ L) [Finite (ConnectedComponents L)]
    (h : Bijective (componentsInclusion hLB)) : Bijective (componentsInclusion hAT) := by
  classical
  have : Finite (ConnectedComponents B) := Finite.of_equiv _ (Equiv.ofBijective _ h)
  have : T1Space (ConnectedComponents B) := ⟨fun c => by
    rw [← connectedComponent_eq_singleton c]
    exact isClosed_connectedComponent⟩
  have : DiscreteTopology (ConnectedComponents B) := discreteTopology_iff_forall_isClosed.2
    fun s => (Set.toFinite s).isClosed
  let e := Equiv.ofBijective _ h
  let rB : B → ConnectedComponents A := fun x =>
    componentsInclusion hLA (e.symm (ConnectedComponents.mk x))
  have hrB : Continuous rB :=
    (continuous_of_discreteTopology (f := fun c => componentsInclusion hLA (e.symm c))).comp
      ConnectedComponents.continuous_coe
  let r : T → ConnectedComponents A := fun x =>
    if hx : (x : X) ∈ A then ConnectedComponents.mk ⟨x, hx⟩
    else rB ⟨x, (hT x.2).resolve_left hx⟩
  have hrA : ∀ (x : T) (hx : (x : X) ∈ A), r x = ConnectedComponents.mk ⟨x, hx⟩ :=
    fun x hx => dif_pos hx
  have hrB' : ∀ (x : T) (hx : (x : X) ∈ B), r x = rB ⟨x, hx⟩ := fun x hx => by
    by_cases hx' : (x : X) ∈ A
    · rw [hrA x hx']
      have hxL : (⟨x, hx⟩ : B) = inclusion hLB ⟨x, hL ⟨hx', hx⟩⟩ := rfl
      show _ = componentsInclusion hLA (e.symm (ConnectedComponents.mk (⟨x, hx⟩ : B)))
      rw [hxL, show ConnectedComponents.mk (inclusion hLB ⟨x, hL ⟨hx', hx⟩⟩) =
        e (ConnectedComponents.mk ⟨x, hL ⟨hx', hx⟩⟩) from rfl, Equiv.symm_apply_apply]
      rfl
    · exact dif_neg hx'
  have hr : Continuous r := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set T) = Subtype.val ⁻¹' A ∪ Subtype.val ⁻¹' B :=
      (eq_univ_of_forall fun x : T => hT x.2).symm
    rw [huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (ConnectedComponents.continuous_coe.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr
          fun x => (hrA x.1 x.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hrB.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)).congr
          fun x => (hrB' x.1 x.2).symm
  refine bijective_iff_has_inverse.2 ⟨hr.connectedComponentsLift, fun c => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact hrA (inclusion hAT x) x.2
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    show componentsInclusion hAT (r x) = ConnectedComponents.mk x
    by_cases hx : (x : X) ∈ A
    · rw [hrA x hx]
      rfl
    · rw [hrB' x ((hT x.2).resolve_left hx)]
      obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe
        (e.symm (ConnectedComponents.mk (⟨x, (hT x.2).resolve_left hx⟩ : B)))
      have hy' := congrArg e hy
      rw [Equiv.apply_symm_apply] at hy'
      show componentsInclusion hAT (componentsInclusion hLA _) = _
      rw [← hy]
      exact congrArg (componentsInclusion hBT) hy'

section Regular

variable [CompactSpace X] [T2Space X] {f : X → ℝ} {a b : ℝ}

/-- A point near which `f` is open and has small neighbourhoods with preconnected levels. -/
def IsBoxPoint (f : X → ℝ) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, f '' V ∈ 𝓝 (f x) ∧
    ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ ∀ y, IsPreconnected (U ∩ f ⁻¹' {y})

/-- Near a level of box points, a slab falls into open parts, one for each component of the level,
and each part meets each level in a connected set. -/
theorem exists_parts_near_level (hf : Continuous f) {c : ℝ}
    (hc : ∀ x ∈ f ⁻¹' {c}, IsBoxPoint f x) :
    Finite (ConnectedComponents (f ⁻¹' {c})) ∧
      ∃ (G : ConnectedComponents (f ⁻¹' {c}) → Set X) (N : Set ℝ), N ∈ 𝓝 c ∧
        (∀ κ, IsOpen (G κ)) ∧ Pairwise (fun κ μ => Disjoint (G κ) (G μ)) ∧
        (∀ x : f ⁻¹' {c}, x.1 ∈ G (ConnectedComponents.mk x)) ∧
        ∀ y ∈ N, f ⁻¹' {y} ⊆ ⋃ κ, G κ ∧ ∀ κ, IsConnected (G κ ∩ f ⁻¹' {y}) := by
  classical
  let F := f ⁻¹' {c}
  have hF : IsCompact F := (isClosed_singleton.preimage hf).isCompact
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  have : DiscreteTopology (ConnectedComponents F) := by
    refine ConnectedComponents.discreteTopology_iff.2 fun x => isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨U, -, hU, hyU, hpre⟩ := (hc y y.2 univ univ_mem).2
    have hpre' : IsPreconnected (Subtype.val ⁻¹' U : Set F) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1
        (by rw [Subtype.image_preimage_val, inter_comm]; exact hpre c)
    refine mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hyU) ?_
    rw [connectedComponent_eq hy]
    exact hpre'.subset_connectedComponent hyU
  have hfin : Finite (ConnectedComponents F) := finite_of_compact_of_discrete
  let K : ConnectedComponents F → Set X := fun κ => Subtype.val '' (ConnectedComponents.mk ⁻¹' {κ})
  have hK : ∀ κ, IsClosed (K κ) := fun κ =>
    ((isClosed_discrete {κ}).preimage ConnectedComponents.continuous_coe).isCompact.image
      continuous_subtype_val |>.isClosed
  have hKd : Pairwise fun κ μ => Disjoint (K κ) (K μ) := fun κ μ h => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    cases Subtype.ext e
    exact h (hx.symm.trans hx')
  have hsep : ∀ p : ConnectedComponents F × ConnectedComponents F, ∃ u v : Set X,
      IsOpen u ∧ IsOpen v ∧ K p.1 ⊆ u ∧ K p.2 ⊆ v ∧ (p.1 ≠ p.2 → Disjoint u v) := fun p => by
    by_cases h : p.1 = p.2
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h' => absurd h h'⟩
    · obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := normal_separation (hK _) (hK _) (hKd h)
      exact ⟨u, v, hu, hv, hKu, hKv, fun _ => huv⟩
  choose u v hu hv hKu hKv huv using hsep
  let G : ConnectedComponents F → Set X := fun κ => ⋂ μ, u (κ, μ) ∩ v (μ, κ)
  have hG : ∀ κ, IsOpen (G κ) := fun κ =>
    isOpen_iInter_of_finite fun μ => (hu _).inter (hv _)
  have hKG : ∀ κ, K κ ⊆ G κ := fun κ => subset_iInter fun μ =>
    subset_inter (hKu (κ, μ)) (hKv (μ, κ))
  have hGd : Pairwise fun κ μ => Disjoint (G κ) (G μ) := fun κ μ h =>
    (huv (κ, μ) h).mono ((iInter_subset _ μ).trans inter_subset_left)
      ((iInter_subset _ κ).trans inter_subset_right)
  have hbox : ∀ x : F, ∃ U ⊆ G (ConnectedComponents.mk x),
      IsOpen U ∧ x.1 ∈ U ∧ ∀ y, IsPreconnected (U ∩ f ⁻¹' {y}) := fun x =>
    (hc x x.2 _ ((hG _).mem_nhds (hKG _ ⟨x, rfl, rfl⟩))).2
  choose U hUG hUo hxU hUpre using hbox
  obtain ⟨s, hs⟩ := hF.elim_finite_subcover (fun x : F => U x) hUo
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩
  let T : F → F → Set ℝ := fun i j =>
    if ((U i ∩ U j) ∩ F).Nonempty then f '' (U i ∩ U j) else univ
  have hT : ∀ i j, T i j ∈ 𝓝 c := fun i j => by
    unfold T
    split_ifs with h
    · obtain ⟨p, hp, hpF⟩ := h
      have := (hc p hpF _ (((hUo i).inter (hUo j)).mem_nhds hp)).1
      rwa [show f p = c from hpF] at this
    · exact univ_mem
  let N : Set ℝ := (f '' (⋃ i ∈ s, U i)ᶜ)ᶜ ∩ ⋂ i ∈ s, ⋂ j ∈ s, T i j
  have hN : N ∈ 𝓝 c := by
    refine inter_mem (IsOpen.mem_nhds ?_ ?_) ((biInter_finset_mem s).2 fun i _ =>
      (biInter_finset_mem s).2 fun j _ => hT i j)
    · exact ((isOpen_biUnion fun i _ => hUo i).isClosed_compl.isCompact.image hf).isClosed
        |>.isOpen_compl
    · rintro ⟨x, hx, hxc⟩
      exact hx (hs hxc)
  refine ⟨hfin, G, N, hN, hG, hGd, fun x => hKG _ ⟨x, rfl, rfl⟩, fun y hy => ?_⟩
  have hyc : f ⁻¹' {y} ⊆ ⋃ i ∈ s, U i := fun x hx =>
    by_contra fun hxn => hy.1 ⟨x, hxn, hx⟩
  have hmeet : ∀ i ∈ s, ∀ j ∈ s, ((U i ∩ U j) ∩ F).Nonempty →
      ((U i ∩ U j) ∩ f ⁻¹' {y}).Nonempty := fun i hi j hj h => by
    have := mem_iInter₂.1 (mem_iInter₂.1 hy.2 i hi) j hj
    unfold T at this
    rw [if_pos h] at this
    obtain ⟨p, hp, e⟩ := this
    exact ⟨p, hp, e⟩
  refine ⟨fun x hx => ?_, fun κ => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (hyc hx)
    exact mem_iUnion.2 ⟨_, hUG i hi⟩
  · let I : Set F := {i | i ∈ s ∧ ConnectedComponents.mk i = κ}
    have hpart : ∀ z, G κ ∩ f ⁻¹' {z} ∩ (⋃ i ∈ s, U i) = ⋃ i ∈ I, U i ∩ f ⁻¹' {z} := fun z => by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨⟨hxG, hxz⟩, i, hi, hxi⟩
        refine ⟨i, ⟨hi, by_contra fun hne => ?_⟩, hxi, hxz⟩
        exact disjoint_left.1 (hGd hne) (hUG i hxi) hxG
      · rintro ⟨i, ⟨hi, rfl⟩, hxi, hxz⟩
        exact ⟨⟨hUG i hxi, hxz⟩, i, hi, hxi⟩
    have hIne : I.Nonempty := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe κ
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs x.2)
      exact ⟨i, hi, by_contra fun hne =>
        disjoint_left.1 (hGd hne) (hUG i hxi) (hKG _ ⟨x, rfl, rfl⟩)⟩
    have hKI : K κ ⊆ ⋃ i ∈ I, U i := by
      rintro x hx
      obtain ⟨x, hxκ, rfl⟩ := hx
      have := (hpart c).subset ⟨⟨hKG κ ⟨x, hxκ, rfl⟩, x.2⟩, hs x.2⟩
      exact iUnion₂_mono (fun i _ => inter_subset_left) this
    have hsubK : ∀ i ∈ I, U i ∩ F ⊆ K κ := fun i hi x hx => by
      refine ⟨⟨x, hx.2⟩, by_contra fun hne => ?_, rfl⟩
      exact disjoint_left.1 (hGd hne) (hKG _ ⟨⟨x, hx.2⟩, rfl, rfl⟩)
        (hi.2 ▸ hUG i hx.1)
    have hKpre : IsPreconnected (K κ) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe κ
      refine (IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn)
      rw [connectedComponents_preimage_singleton]
      exact isPreconnected_connectedComponent
    let R : F → F → Prop := fun i j => ((U i ∩ f ⁻¹' {y}) ∩ (U j ∩ f ⁻¹' {y})).Nonempty
    have hchain : ∀ i ∈ I, ∀ j ∈ I, Relation.ReflTransGen (fun i j => R i j ∧ i ∈ I) i j := by
      intro i₀ hi₀
      let P : F → Prop := Relation.ReflTransGen (fun i j => R i j ∧ i ∈ I) i₀
      by_contra hne
      push Not at hne
      obtain ⟨j₀, hj₀, hPj⟩ := hne
      obtain ⟨x, hxK, hxA, hxB⟩ := hKpre (⋃ i ∈ {i ∈ I | P i}, U i) (⋃ i ∈ {i ∈ I | ¬P i}, U i)
        (isOpen_biUnion fun i _ => hUo i) (isOpen_biUnion fun i _ => hUo i)
        (fun x hx => by
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKI hx)
          by_cases hP : P i
          · exact Or.inl (mem_iUnion₂.2 ⟨i, ⟨hi, hP⟩, hxi⟩)
          · exact Or.inr (mem_iUnion₂.2 ⟨i, ⟨hi, hP⟩, hxi⟩))
        ⟨i₀, hsubK i₀ hi₀ ⟨hxU i₀, i₀.2⟩,
          mem_iUnion₂.2 ⟨i₀, ⟨hi₀, Relation.ReflTransGen.refl⟩, hxU i₀⟩⟩
        ⟨j₀, hsubK j₀ hj₀ ⟨hxU j₀, j₀.2⟩, mem_iUnion₂.2 ⟨j₀, ⟨hj₀, hPj⟩, hxU j₀⟩⟩
      obtain ⟨i, ⟨hi, hPi⟩, hxi⟩ := mem_iUnion₂.1 hxA
      obtain ⟨j, ⟨hj, hPj⟩, hxj⟩ := mem_iUnion₂.1 hxB
      have hxF : x ∈ F := by obtain ⟨x, -, rfl⟩ := hxK; exact x.2
      obtain ⟨p, hp, hpy⟩ := hmeet i hi.1 j hj.1 ⟨x, ⟨hxi, hxj⟩, hxF⟩
      exact hPj (hPi.tail ⟨⟨p, ⟨hp.1, hpy⟩, hp.2, hpy⟩, hi⟩)
    have hGy : G κ ∩ f ⁻¹' {y} = ⋃ i ∈ I, U i ∩ f ⁻¹' {y} := by
      rw [← hpart y, inter_eq_left.2 (inter_subset_right.trans hyc)]
    rw [hGy]
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨p, ⟨hp, -⟩, hpy⟩ := hmeet i hi.1 i hi.1 ⟨i, ⟨hxU i, hxU i⟩, i.2⟩
    exact ⟨⟨p, mem_iUnion₂.2 ⟨i, hi, hp, hpy⟩⟩,
      IsPreconnected.biUnion_of_reflTransGen (fun i _ => hUpre i y) hchain⟩

omit [T2Space X] in
/-- A compact set with connected levels over an interval is connected. -/
theorem isPreconnected_of_isConnected_levels (hf : Continuous f) {Z : Set X} (hZ : IsClosed Z)
    {J : Set ℝ} (hJ : IsPreconnected J) (hsub : MapsTo f Z J)
    (hlev : ∀ y ∈ J, IsConnected (Z ∩ f ⁻¹' {y})) : IsPreconnected Z := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hZuv hd
  have key : ∀ y ∈ J, Z ∩ f ⁻¹' {y} ⊆ u ∨ Z ∩ f ⁻¹' {y} ⊆ v := fun y hy =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hlev y hy).2 u v hu hv
      (inter_subset_left.trans hZuv) (subset_empty_iff.1 fun x hx =>
        hd.subset ⟨hx.1.1, hx.2⟩)
  by_contra hne
  push Not at hne
  obtain ⟨⟨x, hxZ, hxu⟩, x', hx'Z, hx'v⟩ := not_subset.1 hne.1, not_subset.1 hne.2
  obtain ⟨y, -, hyu, hyv⟩ := isPreconnected_closed_iff.1 hJ (f '' (Z ∩ u)) (f '' (Z ∩ v))
    ((hZ.inter hu).isCompact.image hf).isClosed ((hZ.inter hv).isCompact.image hf).isClosed
    (fun y hy => by
      obtain ⟨p, hp⟩ := (hlev y hy).1
      exact (hZuv hp.1).imp (fun h => ⟨p, ⟨hp.1, h⟩, hp.2⟩) fun h => ⟨p, ⟨hp.1, h⟩, hp.2⟩)
    ⟨f x', hsub hx'Z, x', ⟨hx'Z, (hZuv hx'Z).resolve_right hx'v⟩, rfl⟩
    ⟨f x, hsub hxZ, x, ⟨hxZ, (hZuv hxZ).resolve_left hxu⟩, rfl⟩
  obtain ⟨p, hp, rfl⟩ := hyu
  obtain ⟨q, hq, hqp⟩ := hyv
  rcases key (f p) (hsub hp.1) with h | h
  · exact hd.subset ⟨hq.1, h ⟨hq.1, hqp⟩, hq.2⟩
  · exact hd.subset ⟨hp.1, hp.2, h ⟨hp.1, rfl⟩⟩

/-- Near a level of box points, the components of a slab are those of each of its levels. -/
theorem exists_nhds_bijective_level (hf : Continuous f) {c : ℝ}
    (hc : ∀ x ∈ f ⁻¹' {c}, IsBoxPoint f x) :
    ∃ N ∈ 𝓝 c, ∀ u v, Icc u v ⊆ N → ∀ y (hy : y ∈ Icc u v),
      Finite (ConnectedComponents (f ⁻¹' {y})) ∧
      Bijective (componentsInclusion
        (preimage_mono (f := f) (singleton_subset_iff.2 hy))) := by
  classical
  obtain ⟨hfin, G, N, hN, hG, hGd, -, hy⟩ := exists_parts_near_level hf hc
  have := hfin
  refine ⟨N, hN, fun u v huv y hyuv => ?_⟩
  set S := f ⁻¹' Icc u v
  have hcov : ∀ x : S, ∃ κ, x.1 ∈ G κ := fun x =>
    mem_iUnion.1 ((hy _ (huv x.2)).1 (show x.1 ∈ f ⁻¹' {f x.1} from rfl))
  choose part hpart using hcov
  have hpart' : ∀ (x : S) κ, x.1 ∈ G κ → part x = κ := fun x κ h =>
    by_contra fun hne => disjoint_left.1 (hGd hne) (hpart x) h
  have hlc : IsLocallyConstant part :=
    (IsLocallyConstant.iff_eventually_eq part).2 fun x =>
      mem_of_superset (((hG (part x)).preimage continuous_subtype_val).mem_nhds (hpart x))
        fun z hz => hpart' z _ hz
  have hconn : ∀ κ, IsPreconnected (S ∩ G κ) := fun κ => by
    refine isPreconnected_of_isConnected_levels hf ?_ isPreconnected_Icc (fun x hx => hx.1)
      fun z hz => ?_
    · have : S ∩ G κ = Subtype.val '' (part ⁻¹' {κ}) := by
        ext x
        exact ⟨fun hx => ⟨⟨x, hx.1⟩, hpart' _ κ hx.2, rfl⟩, fun ⟨x', hx', e⟩ =>
          e ▸ ⟨x'.2, hx' ▸ hpart x'⟩⟩
      rw [this]
      exact (isClosed_Icc.preimage hf).isClosedEmbedding_subtypeVal.isClosedMap _
        (hlc.isClopen_fiber κ).1
    · have : S ∩ G κ ∩ f ⁻¹' {z} = G κ ∩ f ⁻¹' {z} := by
        ext x
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨show f x ∈ Icc u v from h.2.symm ▸ hz, h.1⟩,
          h.2⟩⟩
      rw [this]
      exact (hy z (huv hz)).2 κ
  have key : ∀ p q : f ⁻¹' {y},
      part ⟨p, show f p ∈ Icc u v from p.2.symm ▸ hyuv⟩ =
        part ⟨q, show f q ∈ Icc u v from q.2.symm ▸ hyuv⟩ →
        ConnectedComponents.mk p = ConnectedComponents.mk q := fun p q h => by
    have hpre : IsPreconnected (Subtype.val ⁻¹' G
        (part ⟨p, show f p ∈ Icc u v from p.2.symm ▸ hyuv⟩) : Set (f ⁻¹' {y})) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [Subtype.image_preimage_val, inter_comm]
        exact ((hy y (huv hyuv)).2 _).2)
    exact ConnectedComponents.coe_eq_coe'.2 (hpre.subset_connectedComponent
      (h ▸ hpart ⟨q, show f q ∈ Icc u v from q.2.symm ▸ hyuv⟩) (hpart ⟨p, _⟩))
  have hsub := preimage_mono (f := f) (singleton_subset_iff.2 hyuv)
  have hinj : Injective (componentsInclusion hsub) := fun d d' h => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d'
    have hpq : part (inclusion hsub p) = part (inclusion hsub q) :=
      congrArg hlc.continuous.connectedComponentsLift h
    exact key p q hpq
  refine ⟨?_, hinj, fun d => ?_⟩
  · refine Finite.of_injective (fun d => hlc.continuous.connectedComponentsLift
      (componentsInclusion hsub d)) fun d d' h => ?_
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe d'
    exact key p q h
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
    obtain ⟨p, hpG, hpy⟩ := ((hy y (huv hyuv)).2 (part x)).1
    refine ⟨ConnectedComponents.mk ⟨p, hpy⟩, ?_⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' G (part x) : Set S) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1
        (by rw [Subtype.image_preimage_val]; exact hconn _)
    exact ConnectedComponents.coe_eq_coe'.2
      (hpre.subset_connectedComponent (hpart x) (show p ∈ G (part x) from hpG))

/-- Over an interval of box points, the components of the slab are those of each of its two end
levels. -/
theorem bijective_level_components (hf : Continuous f)
    (hbox : a < b → ∀ x ∈ f ⁻¹' Icc a b, IsBoxPoint f x) (hab : a ≤ b) :
    Bijective (componentsInclusion
        (preimage_mono (f := f) (singleton_subset_iff.2 (left_mem_Icc.2 hab)))) ∧
      Bijective (componentsInclusion
        (preimage_mono (f := f) (singleton_subset_iff.2 (right_mem_Icc.2 hab)))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨bijective_componentsInclusion_of_eq (by rw [Icc_self]),
      bijective_componentsInclusion_of_eq (by rw [Icc_self])⟩
  have hb := hbox hlt
  have hloc : ∀ c : Icc a b, ∃ N ∈ 𝓝 (c : ℝ), ∀ u v, Icc u v ⊆ N → ∀ y (hy : y ∈ Icc u v),
      Finite (ConnectedComponents (f ⁻¹' {y})) ∧
      Bijective (componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2 hy))) :=
    fun c => exists_nhds_bijective_level hf fun x hx => hb x (by
      show f x ∈ Icc a b
      rw [show f x = c from hx]
      exact c.2)
  choose N hN hNb using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun c : Icc a b => isOpen_interior (s := N c))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hN ⟨x, hx⟩)⟩
  have hshort : ∀ u v, a ≤ u → v ≤ b → v - u ≤ δ / 2 → ∀ y (hy : y ∈ Icc u v),
      Finite (ConnectedComponents (f ⁻¹' {y})) ∧
      Bijective (componentsInclusion (preimage_mono (f := f) (singleton_subset_iff.2 hy))) := by
    intro u v hu hv huv y hy
    obtain ⟨c, hc⟩ := hleb u ⟨hu, (hy.1.trans hy.2).trans hv⟩
    refine hNb c u v (fun z hz => interior_subset (hc ?_)) y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have key : ∀ (n : ℕ) (u v : ℝ), a ≤ u → v ≤ b → v - u ≤ n * (δ / 2) → ∀ huv : u ≤ v,
      Bijective (componentsInclusion
          (preimage_mono (f := f) (singleton_subset_iff.2 (left_mem_Icc.2 huv)))) ∧
        Bijective (componentsInclusion
          (preimage_mono (f := f) (singleton_subset_iff.2 (right_mem_Icc.2 huv)))) := by
    intro n
    induction n with
    | zero =>
      intro u v _ _ h huv
      obtain rfl : u = v := by simp at h; linarith
      exact ⟨bijective_componentsInclusion_of_eq (by rw [Icc_self]),
        bijective_componentsInclusion_of_eq (by rw [Icc_self])⟩
    | succ n ih =>
      intro u v hu hv h huv
      push_cast at h
      let m := max u (v - δ / 2)
      have hum : u ≤ m := le_max_left _ _
      have hmv : m ≤ v := max_le huv (by linarith)
      have hn : (0 : ℝ) ≤ n * (δ / 2) := by positivity
      obtain ⟨h₁, h₁'⟩ := ih u m hu (hmv.trans hv)
        (by rcases max_cases u (v - δ / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> (simp only [m, e]; linarith))
        hum
      have hs := hshort m v (hu.trans hum) hv
        (by simp only [m]; linarith [le_max_right u (v - δ / 2)])
      obtain ⟨hfm, h₂⟩ := hs m (left_mem_Icc.2 hmv)
      obtain ⟨hfv, h₂'⟩ := hs v (right_mem_Icc.2 hmv)
      have hT : f ⁻¹' Icc u v ⊆ f ⁻¹' Icc u m ∪ f ⁻¹' Icc m v := fun x hx =>
        (le_total (f x) m).imp (fun h => ⟨hx.1, h⟩) fun h => ⟨h, hx.2⟩
      have hL : f ⁻¹' Icc u m ∩ f ⁻¹' Icc m v ⊆ f ⁻¹' {m} := fun x hx =>
        le_antisymm hx.1.2 hx.2.1
      have g₁ := bijective_inclusion_components_of_union (isClosed_Icc.preimage hf)
        (isClosed_Icc.preimage hf) (preimage_mono (f := f) (Icc_subset_Icc_right hmv))
        (preimage_mono (f := f) (Icc_subset_Icc_left hum)) hT
        (preimage_mono (singleton_subset_iff.2 (right_mem_Icc.2 hum))) _ hL h₂
      have g₂ := bijective_inclusion_components_of_union (isClosed_Icc.preimage hf)
        (isClosed_Icc.preimage hf) (preimage_mono (f := f) (Icc_subset_Icc_left hum))
        (preimage_mono (f := f) (Icc_subset_Icc_right hmv)) (hT.trans (union_comm _ _).subset)
        (preimage_mono (singleton_subset_iff.2 (left_mem_Icc.2 hmv))) _
        ((inter_comm _ _).subset.trans hL) h₁'
      constructor
      · convert g₁.comp h₁ using 1
        exact funext fun c => (componentsInclusion_comp _ _ c).symm
      · convert g₂.comp h₂' using 1
        exact funext fun c => (componentsInclusion_comp _ _ c).symm
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (δ / 2))
  exact key n a b le_rfl le_rfl ((div_le_iff₀ (by positivity)).1 hn) hab

end Regular

end Canon
