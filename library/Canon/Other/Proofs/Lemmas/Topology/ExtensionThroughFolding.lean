import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Connected.Basic

/-!
# Extending changes of parametrisation through a folded boundary

Let `f` and `g` parametrise one set in a Hausdorff space injectively on dense open cells, while on
the rest of the compact parameter spaces they may fold with finite fibres. If small neighbourhoods
meet the cells in connected sets, the change of parameters between the cells extends continuously
to the whole parameter spaces, as a homeomorphism compatible with `f` and `g`.
-/

open Set Filter Topology

namespace Canon

variable {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Y]
  [CompactSpace A] [T2Space A] [T2Space Y]

/-- A map into the image of the cell lifts continuously through a map with finite fibres whose
fibres over the cell are single points, when small sets meet the dense part of the source in
connected sets. -/
theorem exists_continuous_lift_of_finite_fibres {f : A → Y} {g : B → Y} (hf : Continuous f)
    (hg : Continuous g) {D : Set A} {E : Set B} (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (hD : ∀ a ∈ D, ∀ a', f a' = f a → a' = a) (hE : Dense E) (hgE : MapsTo g E (f '' D))
    (hconn : ∀ b, ∀ N ∈ 𝓝 b, ∃ M ⊆ N, M ∈ 𝓝 b ∧ IsPreconnected (M ∩ E)) :
    ∃ ψ : B → A, Continuous ψ ∧ ∀ b, f (ψ b) = g b := by
  classical
  choose φ hφD hφ using fun b : E => hgE b.2
  -- a neighbourhood of a fibre contains all nearby fibres
  have htube : ∀ y (W : Set A), IsOpen W → f ⁻¹' {y} ⊆ W → ∃ V ∈ 𝓝 y, f ⁻¹' V ⊆ W := by
    intro y W hW hyW
    refine ⟨(f '' Wᶜ)ᶜ, (hf.isClosedMap _ hW.isClosed_compl).isOpen_compl.mem_nhds ?_,
      fun a ha => not_not.1 fun hn => ha ⟨a, hn, rfl⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact ha (hyW rfl)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun b => by
    rw [ContinuousAt, tendsto_nhds]
    intro W hW hbW
    obtain ⟨V, hV, hVW⟩ := htube (g b) W hW fun a ha => by
      rw [hD _ (hφD b) a (ha.trans (hφ b).symm)]
      exact hbW
    filter_upwards [(hg.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hV] with e he
    exact hVW (show f (φ e) ∈ V from (hφ e).symm ▸ he)
  have hlim : ∀ b, ∃ a, Tendsto φ (comap Subtype.val (𝓝 b)) (𝓝 a) ∧ f a = g b := by
    intro b
    have := hE.isDenseInducing_val.comap_nhds_neBot b
    obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map φ (comap Subtype.val (𝓝 b)))
    have hgt : Tendsto (fun e : E => g e) (comap Subtype.val (𝓝 b)) (𝓝 (g b)) :=
      hg.continuousAt.tendsto.comp tendsto_comap
    have hfa : f a = g b := eq_of_nhds_neBot <| by
      have : MapClusterPt (f a) (comap Subtype.val (𝓝 b)) (f ∘ φ) :=
        (show MapClusterPt a _ φ from ha).continuousAt_comp hf.continuousAt
      rw [show f ∘ φ = fun e : E => g e from funext hφ] at this
      exact ClusterPt.mono this hgt
    refine ⟨a, tendsto_nhds.2 fun W hW haW => ?_, hfa⟩
    obtain ⟨U, hU, hdis⟩ := (hfin (g b)).t2_separation
    set R := ⋃ a' ∈ f ⁻¹' {g b} \ {a}, U a'
    have hR : IsOpen R := isOpen_biUnion fun a' _ => (hU a').2
    obtain ⟨V, hV, hVW⟩ :=
      htube (g b) ((U a ∩ W) ∪ R) (((hU a).2.inter hW).union hR) fun a' ha' => by
      rcases eq_or_ne a' a with rfl | hne
      · exact .inl ⟨(hU a').1, haW⟩
      · exact .inr (mem_biUnion (show a' ∈ f ⁻¹' {g b} \ {a} from ⟨ha', hne⟩) (hU a').1)
    obtain ⟨M, hMV, hM, hMc⟩ := hconn b _ (hg.continuousAt.preimage_mem_nhds hV)
    have hsub : φ '' (Subtype.val ⁻¹' M) ⊆ (U a ∩ W) ∪ R := by
      rintro _ ⟨e, he, rfl⟩
      exact hVW (show f (φ e) ∈ V from (hφ e).symm ▸ hMV he)
    have hpre : IsPreconnected (φ '' (Subtype.val ⁻¹' M)) := by
      refine IsPreconnected.image ?_ φ hφc.continuousOn
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rwa [Subtype.image_preimage_coe, inter_comm]
    have hdisj : Disjoint (U a ∩ W) R := disjoint_iUnion₂_right.2 fun a' ha' =>
      (hdis hfa ha'.1 (Ne.symm ha'.2)).mono_left inter_subset_left
    obtain ⟨_, hx, e, he, rfl⟩ : ((U a ∩ W) ∩ φ '' (Subtype.val ⁻¹' M)).Nonempty :=
      clusterPt_iff_nonempty.1 ha (((hU a).2.inter hW).mem_nhds ⟨(hU a).1, haW⟩)
        (image_mem_map (preimage_mem_comap hM))
    exact mem_of_superset (preimage_mem_comap hM) fun e' he' =>
      ((hpre.subset_left_of_subset_union ((hU a).2.inter hW) hR hdisj hsub
        ⟨_, ⟨e, he, rfl⟩, hx⟩) ⟨e', he', rfl⟩).2
  choose a ha hfa using hlim
  refine ⟨hE.isDenseInducing_val.extend φ,
    hE.isDenseInducing_val.continuous_extend fun b => ⟨a b, ha b⟩, fun b => ?_⟩
  rw [hE.isDenseInducing_val.extend_eq_of_tendsto (ha b), hfa b]

/-- Two parametrisations of one cell, folded with finite fibres off the cells, differ by a
homeomorphism of the parameter spaces. -/
theorem exists_homeomorph_of_finite_fibres [CompactSpace B] [T2Space B] {f : A → Y} {g : B → Y}
    (hf : Continuous f) (hg : Continuous g) {D : Set A} {E : Set B}
    (hffin : ∀ y, (f ⁻¹' {y}).Finite) (hgfin : ∀ y, (g ⁻¹' {y}).Finite)
    (hD : ∀ a ∈ D, ∀ a', f a' = f a → a' = a) (hE : ∀ b ∈ E, ∀ b', g b' = g b → b' = b)
    (hDd : Dense D) (hEd : Dense E) (himg : f '' D = g '' E)
    (hDc : ∀ a, ∀ N ∈ 𝓝 a, ∃ M ⊆ N, M ∈ 𝓝 a ∧ IsPreconnected (M ∩ D))
    (hEc : ∀ b, ∀ N ∈ 𝓝 b, ∃ M ⊆ N, M ∈ 𝓝 b ∧ IsPreconnected (M ∩ E)) :
    ∃ ψ : B ≃ₜ A, (∀ b, f (ψ b) = g b) ∧ ψ '' E = D := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_continuous_lift_of_finite_fibres hf hg hffin hD hEd
    (fun b hb => himg ▸ mem_image_of_mem g hb) hEc
  obtain ⟨ψ', hψ', hψe'⟩ := exists_continuous_lift_of_finite_fibres hg hf hgfin hE hDd
    (fun a ha => himg ▸ mem_image_of_mem f ha) hDc
  have h₁ : ∀ b, ψ' (ψ b) = b := fun b => congrFun
    ((hψ'.comp hψ).ext_on hEd continuous_id fun e he =>
      hE e he _ ((hψe' _).trans (hψe e))) b
  have h₂ : ∀ a, ψ (ψ' a) = a := fun a => congrFun
    ((hψ.comp hψ').ext_on hDd continuous_id fun e he =>
      hD e he _ ((hψe _).trans (hψe' e))) a
  refine ⟨⟨⟨ψ, ψ', h₁, h₂⟩, hψ, hψ'⟩, hψe, Subset.antisymm ?_ fun a ha => ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ : g b ∈ f '' D := himg ▸ mem_image_of_mem g hb
    show ψ b ∈ D
    rwa [hD a ha (ψ b) ((hψe b).trans hab.symm)]
  · obtain ⟨b, hb, hab⟩ : f a ∈ g '' E := himg ▸ mem_image_of_mem f ha
    exact ⟨b, hb, hD a ha (ψ b) ((hψe b).trans hab)⟩

end Canon
