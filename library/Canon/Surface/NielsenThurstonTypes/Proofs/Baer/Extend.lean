/-
Homeomorphisms of cofinite open parts of a closed surface extend over the missing points.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Punctures
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Extension over punctures

A homeomorphism of a closed surface less finitely many points leaves every compact set near each
missing point, and the small punctured neighbourhoods being connected it converges there to one
of the missing points.  So it is the restriction of a homeomorphism of the closed surface.

## Main results

* `Surface.dense_of_cofinite`: a cofinite set is dense.
* `Surface.exists_homeomorph_extension`: the extension.
-/

open Set Filter Topology TopologicalSpace

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

omit [T2Space M] in
/-- A point of a surface is not isolated. -/
theorem nhdsWithin_compl_singleton_neBot (p : M) : (𝓝[≠] p).NeBot := by
  refine neBot_iff.2 fun h => ?_
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (empty_mem_iff_bot.2 h)
  obtain ⟨B, hBW, -, -, -, hB⟩ := Canon.exists_punctured_nhds
    (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ p :
      p ∈ Canon.manifoldInterior 2 M) isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨y, hy, hyp⟩ := hB.nonempty
  exact hWsub ⟨interior_subset (hBW hy), hyp⟩

/-- A subset of a surface with finite complement is dense. -/
theorem dense_of_cofinite {U : Set M} (hU : Uᶜ.Finite) : Dense U := by
  intro x
  rw [mem_closure_iff_nhds]
  intro W hW
  have := nhdsWithin_compl_singleton_neBot x
  have h : W ∩ (Uᶜ \ {x})ᶜ ∩ {x}ᶜ ∈ 𝓝[≠] x := inter_mem (nhdsWithin_le_nhds
    (inter_mem hW (hU.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
    self_mem_nhdsWithin
  obtain ⟨y, ⟨hyW, hy⟩, hyx⟩ := Filter.nonempty_of_mem h
  exact ⟨y, hyW, not_not.1 fun hyU => hy ⟨hyU, hyx⟩⟩

variable [CompactSpace M]

/-- A homeomorphism of a cofinite open part of a closed surface is the restriction of a continuous
map of the surface. -/
theorem exists_continuous_extension {U : Opens M} (hU : ((U : Set M)ᶜ).Finite) (fU : U ≃ₜ U) :
    ∃ F : M → M, Continuous F ∧ ∀ x : U, F x = (fU x : M) := by
  classical
  let φ : M → M := fun x => if h : x ∈ U then (fU ⟨x, h⟩ : M) else x
  have hφU : ∀ x : U, φ x = fU x := fun x => dif_pos x.2
  have hφc : ∀ x ∈ U, ContinuousAt φ x := fun x hx => by
    rw [← U.2.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨x, hx⟩ : U))]
    exact ((continuous_subtype_val.comp fU.continuous).congr fun z => (hφU z).symm).continuousAt
  have key : ∀ p ∉ U, ∃ q, Tendsto φ (𝓝[≠] p) (𝓝 q) := by
    intro p hp
    have := nhdsWithin_compl_singleton_neBot p
    have hS : (U : Set M) ∈ 𝓝[≠] p := by
      refine mem_of_superset (inter_mem (nhdsWithin_le_nhds
        ((hU.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
        (self_mem_nhdsWithin (a := p) (s := {p}ᶜ))) ?_
      exact fun x hx => not_not.1 fun hxU => hx.1 ⟨hxU, hx.2⟩
    obtain ⟨q, -, hq⟩ := KneserMilnor.exists_tendsto_of_eventually_notMem hU hS
      (fun x hx => (hφc x hx).continuousWithinAt) (fun s hs => by
        obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
        obtain ⟨B, hBW, hBo, hpB, -, hB⟩ := Canon.exists_punctured_nhds
          (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ p :
            p ∈ Canon.manifoldInterior 2 M) isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
        exact ⟨B \ {p}, inter_mem (nhdsWithin_le_nhds (hBo.mem_nhds hpB)) self_mem_nhdsWithin,
          fun x hx => hWs ⟨interior_subset (hBW hx.1), hx.2⟩,
          hB.isConnected.isPreconnected⟩)
      fun K hK hKd => by
        have hKU : K ⊆ U := fun x hx => not_not.1 fun h => disjoint_left.1 hKd hx h
        have hC : IsCompact ((Subtype.val ∘ fU.symm) '' ((↑) ⁻¹' K : Set U)) :=
          (Subtype.isCompact_iff.2 (by
            convert hK using 1
            exact image_preimage_eq_of_subset fun x hx => ⟨⟨x, hKU hx⟩, rfl⟩)).image
            (continuous_subtype_val.comp fU.symm.continuous)
        filter_upwards [hS, nhdsWithin_le_nhds (hC.isClosed.isOpen_compl.mem_nhds
          fun ⟨z, _, hz⟩ => hp (hz ▸ (fU.symm z).2))] with x hx hxK hmem
        exact hxK ⟨fU ⟨x, hx⟩, show (fU ⟨x, hx⟩ : M) ∈ K from hφU ⟨x, hx⟩ ▸ hmem,
          congrArg Subtype.val (fU.symm_apply_apply ⟨x, hx⟩)⟩
    exact ⟨q, hq⟩
  choose q hq using key
  let F : M → M := fun x => if h : x ∈ U then φ x else q x h
  have hFφ : ∀ y ∈ U, F y = φ y := fun y hy => dif_pos hy
  refine ⟨F, continuous_iff_continuousAt.2 fun x => ?_,
    fun z => (hFφ z z.2).trans (hφU z)⟩
  by_cases hx : x ∈ U
  · exact (hφc x hx).congr (eventually_of_mem (U.2.mem_nhds hx) fun y hy => (hFφ y hy).symm)
  · rw [continuousAt_iff_punctured_nhds, show F x = q x hx from dif_neg hx]
    refine (hq x hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hU.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hy'
    exact (hFφ y (not_not.1 fun hyU => hy' ⟨hyU, hy⟩)).symm

/-- **Extension over punctures.** A homeomorphism of a cofinite open part of a closed surface is
the restriction of a homeomorphism of the surface. -/
theorem exists_homeomorph_extension {U : Opens M} (hU : ((U : Set M)ᶜ).Finite) (fU : U ≃ₜ U) :
    ∃ f : M ≃ₜ M, ∀ x : U, f x = (fU x : M) := by
  obtain ⟨F, hF, hFU⟩ := exists_continuous_extension hU fU
  obtain ⟨G, hG, hGU⟩ := exists_continuous_extension hU fU.symm
  have hd : Dense (range ((↑) : U → M)) := by
    rw [Subtype.range_coe_subtype]
    exact dense_of_cofinite hU
  have h1 : G ∘ F = id := Continuous.ext_on hd (hG.comp hF) continuous_id <| by
    rintro _ ⟨z, rfl⟩
    simp [hFU, hGU]
  have h2 : F ∘ G = id := Continuous.ext_on hd (hF.comp hG) continuous_id <| by
    rintro _ ⟨z, rfl⟩
    simp [hFU, hGU]
  exact ⟨⟨⟨F, G, congrFun h1, congrFun h2⟩, hF, hG⟩, hFU⟩

end Surface
