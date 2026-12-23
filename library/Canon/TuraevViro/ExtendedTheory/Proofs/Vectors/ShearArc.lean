/-
Narrow families of reparametrisations that make arcs regular.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Circles
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.CircleLoops
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.NarrowShear

/-!
# Regular arcs over the circle

An arc in the circle becomes regular of class `C¹` by a reparametrisation of the interval, which is
the member at height `0` of a narrow family.  In a union of circles the family of an arc is chosen
through a map to one circle, so it does not see the order and the brackets of the circles.

## Main definitions

* `ShortProofs.TuraevViroExtended.Vectors.arcFamily`: the family of an arc in the circle.
* `ShortProofs.TuraevViroExtended.Vectors.HasPlacedArcs`: these families make the arcs of a curve
  over the circle regular.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.hasPlacedArcs_circle`, `HasPlacedArcs.sum`: the circle and
  disjoint unions.
-/

open Function Set TuraevViro.Surfaces
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

/-- The inverse of an increasing reparametrisation of the interval. -/
theorem exists_inverse {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMonoOn h I) (h0 : h 0 = 0)
    (h1 : h 1 = 1) : ∃ k : ℝ → ℝ, Continuous k ∧ StrictMonoOn k I ∧ k 0 = 0 ∧ k 1 = 1 ∧
      ∀ s ∈ I, k s ∈ I ∧ h (k s) = s := by
  have hmaps : MapsTo h I I := fun x hx =>
    ⟨h0 ▸ hm.monotoneOn (by simp) hx hx.1, h1 ▸ hm.monotoneOn hx (by simp) hx.2⟩
  have hsurj : ∀ s ∈ I, ∃ t ∈ I, h t = s := fun s hs =>
    intermediate_value_Icc zero_le_one hc.continuousOn (by rwa [h0, h1])
  let e : I ≃ I := Equiv.ofBijective (hmaps.restrict h I I)
    ⟨fun a b hab => Subtype.ext (hm.injOn a.2 b.2 (congrArg Subtype.val hab)), fun s =>
      (hsurj s s.2).elim fun t ht => ⟨⟨t, ht.1⟩, Subtype.ext ht.2⟩⟩
  let E : I ≃ₜ I := Continuous.homeoOfEquivCompactToT2 (f := e)
    (hc.continuousOn.mapsToRestrict hmaps)
  have hE : ∀ s ∈ I, h (E.symm (projIcc 0 1 zero_le_one s)) = s := fun s hs => by
    have := congrArg Subtype.val (E.apply_symm_apply ⟨s, hs⟩)
    rw [projIcc_of_mem _ hs]
    exact this
  have hk : ∀ s, (E.symm (projIcc 0 1 zero_le_one s) : ℝ) ∈ I := fun s => Subtype.prop _
  refine ⟨fun s => E.symm (projIcc 0 1 zero_le_one s),
    continuous_subtype_val.comp (E.symm.continuous.comp continuous_projIcc),
    fun s hs t ht hst => ?_, ?_, ?_, fun s hs => ⟨hk s, hE s hs⟩⟩
  · refine (hm.lt_iff_lt (hk s) (hk t)).1 ?_
    rwa [hE s hs, hE t ht]
  · exact hm.injOn (hk 0) (by simp) ((hE 0 (by simp)).trans h0.symm)
  · exact hm.injOn (hk 1) (by simp) ((hE 1 (by simp)).trans h1.symm)

/-- The graph of an arc. -/
def arcGraph {X : Type*} (γ : I → X) : Set (ℝ × X) :=
  range fun s : I => ((s : ℝ), γ s)

theorem arcGraph_injective {X : Type*} : Injective (arcGraph : (I → X) → Set (ℝ × X)) :=
  fun γ γ' h => funext fun s => by
    obtain ⟨t, ht⟩ := h.le (mem_range_self s)
    obtain rfl : t = s := Subtype.ext (Prod.ext_iff.1 ht).1
    exact (Prod.ext_iff.1 ht).2.symm

/-- Every arc in the circle has a narrow family whose member at height `0` makes it regular. -/
theorem exists_arcFamily (A : Set (ℝ × Circle)) : ∃ F : {F // IsNarrow F}, ∀ γ : I → Circle,
    Continuous γ → Injective γ → A = arcGraph γ → ∃ g : ℝ → Circle,
      ContMDiff 𝓘(ℝ) (𝓡 1) 1 g ∧ (∀ s, Injective (mfderiv 𝓘(ℝ) (𝓡 1) g s)) ∧
        ∀ s t : I, (t : ℝ) = F.1 0 s → g s = γ t := by
  by_cases h : ∃ γ : I → Circle, Continuous γ ∧ Injective γ ∧ A = arcGraph γ
  · obtain ⟨γ, hγ, hi, rfl⟩ := h
    obtain ⟨g, h₀, hg, hgd, hc, hm, h0, h1, hgh⟩ := hasRegularArcs_circle ⟨γ, hγ⟩ hi
    obtain ⟨k, kc, km, k0, k1, hk⟩ := exists_inverse hc hm h0 h1
    obtain ⟨F, hF, hFk⟩ := exists_narrow kc km k0 k1
    refine ⟨⟨F, hF⟩, fun γ' _ _ h => ⟨g, hg, hgd, fun s t ht => ?_⟩⟩
    have ht' : (t : ℝ) = k s := ht.trans (hFk s.2)
    rw [← (hk s s.2).2, ← ht', ← arcGraph_injective h]
    exact hgh t
  · obtain ⟨F, hF, -⟩ :=
      exists_narrow (h := id) continuous_id (strictMono_id.strictMonoOn _) rfl rfl
    exact ⟨⟨F, hF⟩, fun γ h₁ h₂ h₃ => absurd ⟨γ, h₁, h₂, h₃⟩ h⟩

/-- A narrow family whose member at height `0` makes an arc regular of class `C¹`. -/
def arcFamily (A : Set (ℝ × Circle)) : {F // IsNarrow F} :=
  (exists_arcFamily A).choose

/-- The families of the arcs of a curve over the circle make these regular. -/
def HasPlacedArcs {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X]
    (q : X → Circle) : Prop :=
  ∀ γ : I → X, Continuous γ → Injective γ → ∃ g : ℝ → X, ContMDiff 𝓘(ℝ) (𝓡 1) 1 g ∧
    (∀ s, Injective (mfderiv 𝓘(ℝ) (𝓡 1) g s)) ∧
    ∀ s t : I, (t : ℝ) = (arcFamily (arcGraph (q ∘ γ))).1 0 s → g s = γ t

theorem hasPlacedArcs_circle : HasPlacedArcs (id : Circle → Circle) := fun γ h h' =>
  (exists_arcFamily _).choose_spec γ h h' rfl

/-- The families of a disjoint union. -/
theorem HasPlacedArcs.sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) X] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
    [IsManifold (𝓡 1) 1 X] [IsManifold (𝓡 1) 1 Y] {q : X → Circle} {q' : Y → Circle}
    (hX : HasPlacedArcs q) (hY : HasPlacedArcs q') : HasPlacedArcs (Sum.elim q q') := by
  intro γ hγ hi
  rcases (isPreconnected_range hγ).subset_or_subset isOpen_range_inl isOpen_range_inr
      isCompl_range_inl_range_inr.disjoint
    (range_inl_union_range_inr.symm ▸ subset_univ _) with hl | hr
  · choose γ' hγ' using fun s => hl (mem_range_self s)
    obtain rfl : Sum.inl ∘ γ' = γ := funext hγ'
    obtain ⟨g, hg, hgd, hh⟩ := hX γ' (Topology.IsEmbedding.inl.continuous_iff.2 hγ) hi.of_comp
    exact ⟨Sum.inl ∘ g, ContMDiff.inl.comp hg,
      fun t => injective_mfderiv_comp (isLocalDiffeomorphAt_inl _)
        (hg.mdifferentiableAt one_ne_zero) (hgd t),
      fun s t ht => congrArg Sum.inl (hh s t ht)⟩
  · choose γ' hγ' using fun s => hr (mem_range_self s)
    obtain rfl : Sum.inr ∘ γ' = γ := funext hγ'
    obtain ⟨g, hg, hgd, hh⟩ := hY γ' (Topology.IsEmbedding.inr.continuous_iff.2 hγ) hi.of_comp
    exact ⟨Sum.inr ∘ g, ContMDiff.inr.comp hg,
      fun t => injective_mfderiv_comp (isLocalDiffeomorphAt_inr _)
        (hg.mdifferentiableAt one_ne_zero) (hgd t),
      fun s t ht => congrArg Sum.inr (hh s t ht)⟩

end ShortProofs.TuraevViroExtended.Vectors
