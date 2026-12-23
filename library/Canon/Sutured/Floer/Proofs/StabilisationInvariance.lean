/-
Stabilisations in outer regions give linked partners, from the cappings of split stabilisations.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitPartners
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedDiffeomorphism
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedStabilisation
import Canon.Lemmas.FloerApplications.Sutured.IsolatedGenerator
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FloerApplications.Sutured.Split.Proofs.SplitExists

/-!
# Linked partners of split stabilisations

A diagram diffeomorphic to a split stabilisation of another has linked partners with it in both
directions, as soon as cappings of the split pair have the same hat groups.  When there are no
circles to begin with, the stabilised diagram has one generator and all its regions are outer,
so no class is counted and both homologies are the integers (Juhász, *Holomorphic discs and
sutured manifolds*, the proof of Theorem 7.2).

## Main results

* `FarFloer.Sutured.IsSplitStabilisation.mem_outerRegions_new`: the new piece is outer.
* `FarFloer.Sutured.nonempty_homology_equiv_int_of_forall_outer`: stabilising no circles.
* `FarFloer.Sutured.hasLinkedPartners_of_isSplitStabilisation`: linked partners.
* `FarFloer.Sutured.hasLinkedPartners_of_isOuterStabilisation`: the same for outer stabilisations.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}
  {e : OpenPartialHomeomorph D.Surface D'.Surface} {W : Set D'.Surface}
  {σ τ : Option (Fin D.size) ≃ Fin D'.size} {c : D'.Surface}

namespace IsSplitStabilisation

/-- **The new piece without its circles is outer.** -/
theorem mem_outerRegions_new (h : IsSplitStabilisation D D' e W σ τ c)
    (hW : IsCompact (closure W)) :
    W \ (range (D'.lower (σ none)) ∪ range (D'.upper (τ none))) ⊆ D'.outerRegions := by
  set N := W \ (range (D'.lower (σ none)) ∪ range (D'.upper (τ none))) with hN
  set Ω := circleSet D'.lower ∪ circleSet D'.upper
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  have hsub : N ⊆ Ωᶜ := by
    rintro p ⟨hpW, hp⟩ (hl | hu)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hl
      obtain ⟨k, rfl⟩ := σ.surjective k
      cases k with
      | none => exact hp (Or.inl hk)
      | some i =>
        obtain ⟨r, hr, rfl⟩ := (h.lower_old i).2.symm.subset hk
        exact disjoint_left.1 h.disjoint (e.map_source ((h.lower_old i).1 hr)) hpW
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hu
      obtain ⟨k, rfl⟩ := τ.surjective k
      cases k with
      | none => exact hp (Or.inr hk)
      | some i =>
        obtain ⟨r, hr, rfl⟩ := (h.upper_old i).2.symm.subset hk
        exact disjoint_left.1 h.disjoint (e.map_source ((h.upper_old i).1 hr)) hpW
  obtain ⟨q, hq, hqW⟩ : ∃ q ∈ closure N, q ∉ W := by
    by_contra hall
    push Not at hall
    exact h.not_subset_compact (closure N) hall
      (hW.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) subset_closure
  have hqt : q ∉ e.target := fun ht => by
    obtain ⟨r, hrt, hrN⟩ := mem_closure_iff.1 hq _ e.open_target ht
    exact disjoint_left.1 h.disjoint hrt hrN.1
  obtain ⟨hqΩ, hqb⟩ := h.outer_of_notMem q fun hh => hh.elim hqt hqW
  have hopen : IsOpen Ωᶜ := ((D'.isCompact_iUnion_range D'.isCurveFamily_lower).union
    (D'.isCompact_iUnion_range D'.isCurveFamily_upper)).isClosed.isOpen_compl
  obtain ⟨r, hr, hrN⟩ := mem_closure_iff.1 hq _ hopen.connectedComponentIn
    (mem_connectedComponentIn hqΩ)
  intro p hp
  refine ⟨hsub hp, ?_⟩
  rwa [← connectedComponentIn_eq (h.isPreconnected.subset_connectedComponentIn hrN hsub hp),
    ← connectedComponentIn_eq hr]

/-- Without circles on the first diagram all regions of the stabilised one are outer. -/
theorem mem_outerRegions_of_size_eq_zero (h : IsSplitStabilisation D D' e W σ τ c)
    (hW : IsCompact (closure W)) (hD : D.size = 0) {q : D'.Surface}
    (hq : q ∉ circleSet D'.lower ∪ circleSet D'.upper) : q ∈ D'.outerRegions := by
  have : IsEmpty (Fin D.size) := by rw [hD]; infer_instance
  by_cases ht : q ∈ e.target
  · rw [← e.right_inv ht, h.mem_outer_iff _ (e.map_target ht)]
    have hl : circleSet D.lower = ∅ := iUnion_of_empty _
    have hu : circleSet D.upper = ∅ := iUnion_of_empty _
    refine ⟨by simp [hl, hu], ?_⟩
    rw [hu, union_empty]
    exact D.lower_reaches _ (by simp [hl])
  by_cases hqW : q ∈ W
  · exact h.mem_outerRegions_new hW ⟨hqW, fun hh => hq (hh.imp (fun hl => mem_iUnion.2 ⟨_, hl⟩)
      fun hu => mem_iUnion.2 ⟨_, hu⟩)⟩
  exact h.outer_of_notMem q fun hh => hh.elim ht hqW

end IsSplitStabilisation

/-- **One circle of each kind meeting once, all regions outer, give homology the integers.** -/
theorem nonempty_homology_equiv_int_of_forall_outer {E : BalancedDiagram γ} [Nonempty E.Surface]
    [Subsingleton (Fin E.size)] {a : E.Surface}
    (hmeet : ∀ k, range (E.lower k) ∩ range (E.upper k) = {a})
    (hout : ∀ p ∉ circleSet E.lower ∪ circleSet E.upper, p ∈ E.outerRegions)
    {T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)} (J : T.Path) (or : T.Orientations) :
    Nonempty (T.homology J or univ ≃+ ℤ) := by
  have hgen : ∀ k, a ∈ range (E.lower k) ∧ a ∈ range (E.upper k) := fun k =>
    (hmeet k).symm.subset (mem_singleton a)
  let _ : Unique E.Generator :=
    { default := ⟨SymmetricProductSpace.mk fun _ => a,
        ⟨fun _ => a, fun k => (hgen k).1, rfl⟩, ⟨fun _ => a, fun k => (hgen k).2, rfl⟩⟩
      uniq := fun ⟨x, ⟨p, hp, hpx⟩, q, hq, hqx⟩ => Subtype.ext <| by
        refine hpx.symm.trans (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
        have hmem : p k ∈ points (SymmetricProductSpace.mk q) := by
          rw [hqx, ← hpx]
          exact mem_points_mk.2 ⟨k, rfl⟩
        obtain ⟨i, hi⟩ := mem_points_mk.1 hmem
        obtain rfl := Subsingleton.elim i k
        exact (hmeet i).subset ⟨hp i, hi ▸ hq i⟩ }
  refine nonempty_homology_equiv_int_of_unique (fun x y φ hφ => ?_) J or
  obtain ⟨f, -, hcl⟩ := hφ.exists_isClassDomain
  refine one_ne_zero (index_eq_zero_of_domain_eq_zero hcl fun p hp => ?_)
  obtain ⟨ψ, -, -, h0⟩ := hcl
  exact h0 p (hout p hp)

open Based in
/-- **Linked partners of split stabilisations**, up to a diffeomorphism of the stabilised
diagram, from the same hat groups of their cappings. -/
theorem hasLinkedPartners_of_isSplitStabilisation (htrans : HasSystemTransfer γ)
    (hdiff : ∀ (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
      P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → HasSameHatGroups P Q)
    {D₁ : BalancedDiagram γ} {e : OpenPartialHomeomorph D.Surface D₁.Surface} {W : Set D₁.Surface}
    {σ τ : Option (Fin D.size) ≃ Fin D₁.size} {c : D₁.Surface}
    (h : IsSplitStabilisation D D₁ e W σ τ c) (hW : IsCompact (closure W)) [Nonempty D.Surface]
    (hD : D.IsAdmissible) (hD₁ : D₁.IsAdmissible) (hD' : D'.IsAdmissible)
    (hdiffeo : D'.AreDiffeomorphic D₁)
    (hcap : ∀ (hs : 0 < D.size) (hs₁ : 0 < D₁.size) {K : Set D.Surface} (_ : IsCompact K)
      {K₁ : Set D₁.Surface} (_ : IsCompact K₁), ∃ (C : D.Capping K) (C₁ : D₁.Capping K₁),
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C₁ hs₁)) :
    HasLinkedPartners D D' ∧ HasLinkedPartners D' D := by
  obtain ⟨-, g, σ', τ', -, hiso⟩ := hdiffeo.exists_surfaceIso
  have hne₁ : Nonempty D₁.Surface := ⟨c⟩
  have hne' : Nonempty D'.Surface := ⟨g.symm c⟩
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have hint : ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
        (or : T.Orientations), Nonempty (T.homology J or univ ≃+ ℤ) :=
      fun _ J or => nonempty_homology_equiv_int_of_size_eq_zero hs J or
    have : IsEmpty (Fin D.size) := by rw [hs]; infer_instance
    have hsub : Subsingleton (Fin D₁.size) :=
      ⟨fun a b => σ.symm.injective (Subsingleton.elim _ _)⟩
    have : Subsingleton (Fin D'.size) := ⟨fun a b => σ'.injective (Subsingleton.elim _ _)⟩
    have hgi : Function.Injective (g : D'.Surface → D₁.Surface) := g.injective
    have hmeet : ∀ k, range (D'.lower k) ∩ range (D'.upper k) = {g.symm c} := fun k => by
      refine hgi.image_injective ?_
      rw [image_inter hgi, hiso.image_lower, hiso.image_upper, image_singleton,
        g.apply_symm_apply, Subsingleton.elim (σ' k) (σ none), Subsingleton.elim (τ' k) (τ none),
        h.inter_eq]
    have hout : ∀ p ∉ circleSet D'.lower ∪ circleSet D'.upper, p ∈ D'.outerRegions := fun p hp => by
      have hp₁ : g p ∉ circleSet D₁.lower ∪ circleSet D₁.upper := by
        rw [← hiso.image_circleSet_lower, ← hiso.image_circleSet_upper, ← image_union]
        exact fun h => hp (hgi.mem_set_image.1 h)
      have := h.mem_outerRegions_of_size_eq_zero hW hs hp₁
      rwa [← hiso.image_outer, hgi.mem_set_image] at this
    have hint' : ∀ [Nonempty D'.Surface]
        (T : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (J : T.Path)
        (or : T.Orientations), Nonempty (T.homology J or univ ≃+ ℤ) :=
      fun _ J or => nonempty_homology_equiv_int_of_forall_outer hmeet hout J or
    exact ⟨hasLinkedPartners_of_homology_int hint hint',
      hasLinkedPartners_of_homology_int (fun T J or => hint' T J or)
        (fun T J or => hint T J or)⟩
  have hs₁ : 0 < D₁.size := (σ none).pos
  have hs' : 0 < D'.size := (σ'.symm (σ none)).pos
  have key : ∀ {K : Set D.Surface} (_ : IsCompact K) {K' : Set D'.Surface} (_ : IsCompact K'),
      ∃ (C : D.Capping K) (C' : D'.Capping K'),
        HasSameHatGroups (cappedDiagram C hs) (cappedDiagram C' hs') := by
    intro K hK K' hK'
    have hK₁ : IsCompact (g.symm.symm '' K') := hK'.image g.symm.symm.continuous
    obtain ⟨C, C₁, hsame⟩ := hcap hs hs₁ hK hK₁
    obtain ⟨C', f, hf⟩ := exists_capped_transported hiso.symm hK₁ C₁ Subset.rfl hs₁ hs'
    exact ⟨C, C', (isMoveRelation_hasSameHatGroups hdiff).trans hsame (hdiff _ _ f
      (isAdmissible_cappedDiagram C₁ hs₁ hD₁) (isAdmissible_cappedDiagram C' hs' hD') hf)⟩
  refine ⟨hasLinkedPartners_of_capped_of_pos htrans hD hD' hs hs' fun hK _ hK' => ?_,
    hasLinkedPartners_of_capped_of_pos htrans hD' hD hs' hs fun hK' _ hK => ?_⟩
  · obtain ⟨C, C', hsame⟩ := key hK hK'
    exact ⟨C, C', hsame.1⟩
  · obtain ⟨C, C', hsame⟩ := key hK hK'
    exact ⟨C', C, hsame.2⟩

open Based in
/-- **Outer stabilisations give linked partners** in both directions. -/
theorem hasLinkedPartners_of_isOuterStabilisation (htrans : HasSystemTransfer γ)
    (hdiff : ∀ (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
      P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → HasSameHatGroups P Q)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (h : IsOuterStabilisation D D') :
    HasLinkedPartners D D' ∧ HasLinkedPartners D' D := by
  obtain ⟨x, -, -⟩ := h.exists_outer
  have : Nonempty D.Surface := ⟨x⟩
  obtain ⟨D₁, e, W, σ, τ, c, hdiffeo, hD₁, hsplit, hW⟩ := h.exists_isSplitStabilisation hD
  have : Nonempty D₁.Surface := ⟨c⟩
  refine hasLinkedPartners_of_isSplitStabilisation htrans hdiff hsplit hW hD hD₁ hD' hdiffeo
    fun hs hs₁ K hK K₁ hK₁ => ?_
  obtain ⟨C, C₁, f, W', c', K', hcap⟩ :=
    exists_capped_splitStabilisation hsplit hW hK hK₁ hs hs₁
  exact ⟨C, C₁, hcap.hasSameHatGroups (isAdmissible_cappedDiagram C hs hD)
    (isAdmissible_cappedDiagram C₁ hs₁ hD₁)⟩

end FarFloer.Sutured

end
