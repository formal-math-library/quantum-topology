import Canon.Topology.FiberBundle.Classical

open Set

universe u

namespace Bundle

variable {B : Type u} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {Z : Type*}
  [TopologicalSpace Z] {p : Z → B}

/-- The projection of a fibre bundle is continuous: each point of the total space lies in the
source of a trivialization, on which the projection is continuous.
Module: `Canon.Topology.FiberBundle.Classical`.
Catalogue: ht-def-fiber-bundle-2. -/
theorem IsFiberBundle.continuous (hp : IsFiberBundle F p) : Continuous p :=
  continuous_iff_continuousAt.2 fun z ↦
    (Classical.choose (hp (p z))).continuousAt_proj
      ((Classical.choose (hp (p z))).mem_source.2 (Classical.choose_spec (hp (p z))))

/-- A continuous map `p` with open sets `U i` covering `B`, each with a homeomorphism
`h i : p⁻¹(U i) ≅ U i × F` over `U i`, is a fibre bundle with fibre `F`: each `h i` extends to a
trivialization with base set `U i`.
Module: `Canon.Topology.FiberBundle.Classical`.
Catalogue: ht-def-fiber-bundle-2. -/
theorem isFiberBundle_of_homeomorph {ι : Type*} (hp : Continuous p) (U : ι → Set B)
    (hU : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = univ) (h : ∀ i, p ⁻¹' U i ≃ₜ U i × F)
    (hh : ∀ i x, ((h i x).1 : B) = p x) :
    IsFiberBundle F p := by
  classical
  have hb : ∀ b, ∃ i, b ∈ U i := fun b ↦ mem_iUnion.1 (hcov ▸ mem_univ b)
  choose idx hidx using hb
  intro b
  set i := idx b
  let toFun : Z → B × F := fun z ↦
    if hz : p z ∈ U i then (p z, (h i ⟨z, hz⟩).2) else (p z, (h (idx (p z)) ⟨z, hidx (p z)⟩).2)
  let invFun : B × F → Z := fun x ↦
    if hx : x.1 ∈ U i then ((h i).symm (⟨x.1, hx⟩, x.2)).1
    else ((h (idx x.1)).symm (⟨x.1, hidx x.1⟩, x.2)).1
  have hto : ∀ w : p ⁻¹' U i, toFun w.1 = (p w.1, (h i w).2) := fun w ↦
    dif_pos (show p w.1 ∈ U i from w.2)
  have hinv : ∀ x : B × F, ∀ hx : x.1 ∈ U i, invFun x = ((h i).symm (⟨x.1, hx⟩, x.2)).1 :=
    fun x hx ↦ dif_pos hx
  have hpair : ∀ w : p ⁻¹' U i, ((⟨p w.1, w.2⟩ : U i), (h i w).2) = h i w := fun w ↦
    Prod.ext (Subtype.ext (hh i w).symm) rfl
  refine ⟨{
    toFun := toFun
    invFun := invFun
    source := p ⁻¹' U i
    target := U i ×ˢ univ
    map_source' := fun z hz ↦ by
      rw [hto ⟨z, hz⟩]
      exact ⟨hz, mem_univ _⟩
    map_target' := fun x hx ↦ by
      rw [hinv x hx.1]
      exact ((h i).symm (⟨x.1, hx.1⟩, x.2)).2
    left_inv' := fun z hz ↦ by
      rw [hto ⟨z, hz⟩]
      change invFun (p z, (h i ⟨z, hz⟩).2) = z
      rw [hinv (p z, (h i ⟨z, hz⟩).2) hz]
      change (((h i).symm (((⟨p z, hz⟩ : U i), (h i ⟨z, hz⟩).2))) : Z) = z
      rw [hpair ⟨z, hz⟩, Homeomorph.symm_apply_apply]
    right_inv' := fun x hx ↦ by
      rw [hinv x hx.1, hto, ← hh i, Homeomorph.apply_symm_apply]
    open_source := (hU i).preimage hp
    open_target := (hU i).prod isOpen_univ
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun w : p ⁻¹' U i ↦ (p w.1, (h i w).2) :=
        (hp.comp continuous_subtype_val).prodMk (continuous_snd.comp (h i).continuous)
      convert hc using 1
      funext w
      exact hto w
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun x : U i ×ˢ (univ : Set F) ↦
          (((h i).symm (⟨x.1.1, x.2.1⟩, x.1.2)).1 : Z) :=
        continuous_subtype_val.comp ((h i).symm.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      convert hc using 1
      funext x
      exact hinv x.1 x.2.1
    baseSet := U i
    open_baseSet := hU i
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun z hz ↦ congrArg Prod.fst (hto ⟨z, hz⟩) }, hidx b⟩

/-- The printed definition: `p` is a fibre bundle with fibre `F` exactly when `p` is continuous and
there are open sets `U i` covering `B`, each with a homeomorphism `h i : p⁻¹(U i) ≅ U i × F` over
`U i` (`(h i x).1 = p x`). Forward, the base sets of the trivializations at the points of `B` serve,
with their restricted homeomorphisms; backward, each `h i` extends to a trivialization.
Module: `Canon.Topology.FiberBundle.Classical`.
Catalogue: ht-def-fiber-bundle-2. -/
theorem isFiberBundle_iff_exists_homeomorph :
    IsFiberBundle F p ↔ Continuous p ∧ ∃ (ι : Type u) (U : ι → Set B)
      (h : ∀ i, p ⁻¹' U i ≃ₜ U i × F),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧ ∀ i x, ((h i x).1 : B) = p x := by
  constructor
  · intro hp
    have hc := hp.continuous
    choose e he using hp
    refine ⟨hc, B, fun b ↦ (e b).baseSet,
      fun b ↦ (e b).preimageHomeomorph subset_rfl, fun b ↦ (e b).open_baseSet,
      eq_univ_of_forall fun b ↦ mem_iUnion.2 ⟨b, he b⟩, fun b x ↦ ?_⟩
    rw [Trivialization.preimageHomeomorph_apply]
  · rintro ⟨hp, ι, U, h, hU, hcov, hh⟩
    exact isFiberBundle_of_homeomorph hp U hU hcov h hh

end Bundle
