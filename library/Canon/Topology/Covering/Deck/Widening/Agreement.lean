import Canon.Topology.Covering.Deck


universe u

namespace TopCat.Covering

open CategoryTheory Topology

section Printed

variable (E : Type*) [TopologicalSpace E]

def StandingAssumption : Prop :=
  ConnectedSpace E ∧ LocallyPathConnectedSpace E

variable {E} {B : Type*} [TopologicalSpace B]

def SurjectiveClause (p : E → B) : Prop :=
  Function.Surjective p

def PrintedCovering (p : E → B) : Prop :=
  Continuous p ∧ Function.Surjective p ∧ ∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
    ∀ e ∈ p ⁻¹' V, IsOpen (connectedComponentIn (p ⁻¹' V) e) ∧
      ∃ h : connectedComponentIn (p ⁻¹' V) e ≃ₜ V, ∀ x, (h x : B) = p x

end Printed

section Unbundled

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

theorem locallyPathConnectedSpace_of_isCoveringMap [LocallyPathConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) : LocallyPathConnectedSpace E := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hxu
  obtain ⟨hI, U, hxU, hU, hpU, H, -⟩ := hp (p x)
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (p ⁻¹' U) := H.isOpenEmbedding.locallyPathConnectedSpace
  let y : p ⁻¹' U := ⟨x, hxU⟩
  have hyu : y ∈ ((↑) ⁻¹' u : Set (p ⁻¹' U)) := hxu
  have h1 : pathComponentIn ((↑) ⁻¹' u : Set (p ⁻¹' U)) y ∈ 𝓝 y :=
    locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mp inferInstance y _
      (hu.preimage continuous_subtype_val) hyu
  have h2 : ((↑) : p ⁻¹' U → E) '' pathComponentIn ((↑) ⁻¹' u) y ∈ 𝓝 x :=
    hpU.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr h1
  refine Filter.mem_of_superset h2 ?_
  apply IsPathConnected.subset_pathComponentIn
  · exact (isPathConnected_pathComponentIn hyu).image continuous_subtype_val
  · exact ⟨y, mem_pathComponentIn_self hyu, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_preimage.mp (pathComponentIn_subset hz)

theorem surjective_of_isCoveringMap [Nonempty E] [ConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) : Function.Surjective p := by
  have hopen : IsOpen (Set.range p) := hp.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range p) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    obtain ⟨-, U, hbU, hU, -, H, -⟩ := hp b
    refine ⟨U, ?_, hU, hbU⟩
    rintro c hcU ⟨e, rfl⟩
    obtain ⟨e', he'⟩ := (H ⟨e, hcU⟩).2
    exact hb ⟨e', he'⟩
  have hne : (Set.range p).Nonempty := Set.range_nonempty p
  exact Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne)

theorem printedCovering_of_isCoveringMap [LocallyPathConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) : PrintedCovering p := by
  have : LocallyPathConnectedSpace E := locallyPathConnectedSpace_of_isCoveringMap hp
  refine ⟨hp.continuous, hs, fun b ↦ ?_⟩
  obtain ⟨hI, U, hbU, hU, hpU, H, hH⟩ := hp b
  have hVU : connectedComponentIn U b ⊆ U := connectedComponentIn_subset U b
  refine ⟨connectedComponentIn U b, hU.connectedComponentIn, mem_connectedComponentIn hbU,
    fun e he ↦ ?_⟩
  set V := connectedComponentIn U b with hV
  have hpVo : IsOpen (p ⁻¹' V) := hU.connectedComponentIn.preimage hp.continuous
  refine ⟨hpVo.connectedComponentIn, ?_⟩
  set C := connectedComponentIn (p ⁻¹' V) e with hCdef
  have heU : p e ∈ U := hVU he
  set i := (H ⟨e, heU⟩).2 with hi
  let σ : V → E := fun v ↦ (H.symm (⟨v, hVU v.2⟩, i) : E)
  have hσc : Continuous σ :=
    continuous_subtype_val.comp (H.symm.continuous.comp (by fun_prop))
  have hpσ (v : V) : p (σ v) = v := by
    have h := hH (H.symm (⟨v, hVU v.2⟩, i))
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have hσp (e' : E) (h' : p e' ∈ U) (hi' : (H ⟨e', h'⟩).2 = i) (hv : p e' ∈ V) :
      σ ⟨p e', hv⟩ = e' := by
    have h : H ⟨e', h'⟩ = (⟨p e', hVU hv⟩, i) := Prod.ext (Subtype.ext (hH _)) hi'
    change ((H.symm (⟨p e', hVU hv⟩, i) : p ⁻¹' U) : E) = e'
    rw [← h, Homeomorph.symm_apply_apply]
  have hCV : C ⊆ p ⁻¹' V := connectedComponentIn_subset _ _
  have hrange : Set.range σ ⊆ C := by
    have : PreconnectedSpace V := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    refine (isPreconnected_range hσc).subset_connectedComponentIn
      ⟨⟨p e, he⟩, hσp e heU rfl he⟩ ?_
    rintro _ ⟨v, rfl⟩
    change p (σ v) ∈ V
    rw [hpσ]
    exact v.2
  have hsheet (c : E) (hc : c ∈ C) : σ ⟨p c, hCV hc⟩ = c := by
    have hcU : p c ∈ U := hVU (hCV hc)
    let C' : Set (p ⁻¹' U) := (↑) ⁻¹' C
    have hC' : IsPreconnected C' := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (hCV.trans (Set.preimage_mono hVU))]
      exact isPreconnected_connectedComponentIn
    have hconst := hC'.constant (f := fun x ↦ (H x).2) (by fun_prop)
      (x := ⟨c, hcU⟩) (y := ⟨e, heU⟩) hc (mem_connectedComponentIn he)
    exact hσp c hcU hconst (hCV hc)
  refine ⟨{ toFun := fun c ↦ ⟨p c, hCV c.2⟩
            invFun := fun v ↦ ⟨σ v, hrange ⟨v, rfl⟩⟩
            left_inv := fun c ↦ Subtype.ext (hsheet c.1 c.2)
            right_inv := fun v ↦ Subtype.ext (hpσ v)
            continuous_toFun := by
              have := hp.continuous
              fun_prop
            continuous_invFun := by fun_prop }, fun _ ↦ rfl⟩

theorem isCoveringMap_of_printedCovering {p : E → B} (hp : PrintedCovering p) :
    IsCoveringMap p := by
  obtain ⟨-, hs, hV⟩ := hp
  intro b
  obtain ⟨V, hVo, hbV, hC⟩ := hV b
  choose hCo h hh using hC
  have hinj (e : E) (he : p e ∈ V) : (connectedComponentIn (p ⁻¹' V) e).InjOn p := by
    intro x hx y hy hxy
    have : h e he ⟨x, hx⟩ = h e he ⟨y, hy⟩ := Subtype.ext (by rw [hh, hh]; exact hxy)
    exact congrArg Subtype.val ((h e he).injective this)
  have hsurj (e : E) (he : p e ∈ V) : Set.SurjOn p (connectedComponentIn (p ⁻¹' V) e) V := by
    intro v hv
    refine ⟨(h e he).symm ⟨v, hv⟩, ((h e he).symm ⟨v, hv⟩).2, ?_⟩
    rw [← hh e he, Homeomorph.apply_symm_apply]
  have hfib (i : p ⁻¹' {b}) : p i ∈ V := by
    rw [show p i = b from i.2]
    exact hbV
  have hdisj : Pairwise (Function.onFun Disjoint
      fun i : p ⁻¹' {b} ↦ connectedComponentIn (p ⁻¹' V) i) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    have hij' : connectedComponentIn (p ⁻¹' V) i = connectedComponentIn (p ⁻¹' V) j :=
      (connectedComponentIn_eq hxi).trans (connectedComponentIn_eq hxj).symm
    have hj : (j : E) ∈ connectedComponentIn (p ⁻¹' V) i := by
      rw [hij']
      exact mem_connectedComponentIn (hfib j)
    refine Subtype.ext (hinj i (hfib i) (mem_connectedComponentIn (hfib i)) hj ?_)
    rw [show p i = b from i.2, show p j = b from j.2]
  have hexh : p ⁻¹' V ⊆ ⋃ i : p ⁻¹' {b}, connectedComponentIn (p ⁻¹' V) i := by
    intro e he
    let f := (h e he).symm ⟨b, hbV⟩
    have hf : p f = b := by rw [← hh e he, Homeomorph.apply_symm_apply]
    refine Set.mem_iUnion.mpr ⟨⟨f, hf⟩, ?_⟩
    change e ∈ connectedComponentIn (p ⁻¹' V) f
    rw [← connectedComponentIn_eq f.2]
    exact mem_connectedComponentIn he
  have hopen (i : p ⁻¹' {b}) {W : Set B} (hW : W ⊆ V) :
      IsOpen W ↔ IsOpen (p ⁻¹' W ∩ connectedComponentIn (p ⁻¹' V) i) := by
    have e1 := hVo.isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen (s := W)
      (by rwa [Subtype.range_coe])
    have e2 := (hCo i (hfib i)).isOpenEmbedding_subtypeVal.isOpen_iff_preimage_isOpen
      (s := p ⁻¹' W ∩ connectedComponentIn (p ⁻¹' V) i)
      (by rw [Subtype.range_coe]; exact Set.inter_subset_right)
    have e3 : ((↑) : connectedComponentIn (p ⁻¹' V) i → E) ⁻¹'
          (p ⁻¹' W ∩ connectedComponentIn (p ⁻¹' V) i) =
        h i (hfib i) ⁻¹' (((↑) : V → B) ⁻¹' W) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, hh]
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.2⟩⟩
    rw [e1, e2, e3, Homeomorph.isOpen_preimage]
  have hdisc : DiscreteTopology (p ⁻¹' {b}) := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun a ↦ ?_
    have hset : ({a} : Set (p ⁻¹' {b})) = (↑) ⁻¹' connectedComponentIn (p ⁻¹' V) a := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      refine ⟨fun hx ↦ by rw [hx]; exact mem_connectedComponentIn (hfib a), fun hx ↦ ?_⟩
      refine Subtype.ext (hinj a (hfib a) hx (mem_connectedComponentIn (hfib a)) ?_)
      rw [show p x = b from x.2, show p a = b from a.2]
    rw [hset]
    exact (hCo a (hfib a)).preimage continuous_subtype_val
  obtain ⟨e₀, he₀⟩ := hs b
  have : Nonempty (p ⁻¹' {b}) := ⟨⟨e₀, he₀⟩⟩
  have : Nonempty (B → E) := ⟨fun _ ↦ e₀⟩
  exact IsEvenlyCovered.of_trivialization (t := hVo.trivializationDiscrete (f := p)
    (fun i : p ⁻¹' {b} ↦ connectedComponentIn (p ⁻¹' V) i) V hopen (fun i ↦ hinj i (hfib i))
    (fun i ↦ hsurj i (hfib i)) hdisj hexh) hbV

theorem isCoveringMap_and_surjective_iff_printedCovering [LocallyPathConnectedSpace B]
    {p : E → B} : IsCoveringMap p ∧ Function.Surjective p ↔ PrintedCovering p :=
  ⟨fun h ↦ printedCovering_of_isCoveringMap h.1 h.2,
    fun h ↦ ⟨isCoveringMap_of_printedCovering h, h.2.1⟩⟩

end Unbundled

variable {B : TopCat.{u}} [ConnectedSpace B] [LocallyPathConnectedSpace B]

theorem locallyPathConnectedSpace_left (X : Covering B) :
    LocallyPathConnectedSpace X.obj.left :=
  locallyPathConnectedSpace_of_isCoveringMap X.property.1

theorem surjective_hom (X : Covering B) : Function.Surjective X.obj.hom := by
  have : ConnectedSpace X.obj.left := X.property.2
  exact surjective_of_isCoveringMap X.property.1

theorem standingAssumption_left (X : Covering B) : StandingAssumption X.obj.left :=
  ⟨X.property.2, locallyPathConnectedSpace_left X⟩

theorem surjectiveClause_hom (X : Covering B) : SurjectiveClause X.obj.hom :=
  surjective_hom X

theorem printedCovering_hom (X : Covering B) : PrintedCovering X.obj.hom :=
  printedCovering_of_isCoveringMap X.property.1 (surjective_hom X)

end TopCat.Covering
