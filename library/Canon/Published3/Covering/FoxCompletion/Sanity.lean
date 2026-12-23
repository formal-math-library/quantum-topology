/-
Tests for the completion of a covering to a branched covering.
-/
import Canon.Published3.Covering.FoxCompletion
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Links3.Covering.FoxCompletion
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `Published3.FoxCompletion`

* Every branched covering of the 3-sphere over a link is the completion of its part over the
  complement of the link.
* The completion of the covering `z ↦ z ^ n` of the punctured plane is the plane with the map
  `z ↦ z ^ n`.
* Over a point of the branch set there may be several points: two for two copies of the 3-sphere.
* A proper map with finite fibres is its own completion.
* The map that a covering transformation induces is a homeomorphism, extends it and lies over the
  identity; composites of covering transformations induce composites.
-/

namespace Published3.FoxCompletion

open Set Topology TopologicalSpace Metric

/-- **Branched coverings of the 3-sphere** over a link are completions of coverings of the
complement of the link. -/
theorem exists_homeomorph_of_isBranchedCoveringOverLink {M : Type*} [TopologicalSpace M]
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsBranchedCoveringOverLink L p) :
    ∃ e : M ≃ₜ FoxCompletion (fun x : ↥(p ⁻¹' Lᶜ) => p x),
      (∀ y, proj _ (e y) = p y) ∧ ∀ x : ↥(p ⁻¹' Lᶜ), e x = of _ x := by
  have := h.compactSpace
  have := h.t2Space
  have hL : IsClosed L := by
    obtain ⟨n, K, rfl⟩ := h.isClassicalLink
    exact isClosed_iUnion_of_finite fun i => (K.isCompact_range i).isClosed
  have h1 : ∀ V : Set M, IsConnected ((↑) ⁻¹' V : Set ↥(p ⁻¹' Lᶜ)) ↔ IsConnected (V ∩ p ⁻¹' Lᶜ) :=
    fun V => by
      rw [inter_comm, ← Subtype.image_preimage_coe]
      exact and_congr image_nonempty.symm IsInducing.subtypeVal.isPreconnected_image.symm
  refine exists_homeomorph (i := ((↑) : ↥(p ⁻¹' Lᶜ) → M)) h.continuous.isProperMap h.spread
    continuous_subtype_val (by rw [DenseRange, Subtype.range_coe]; exact h.dense_preimage_compl)
    fun y => ?_
  simp only [h1]
  by_cases hy : p y ∈ L
  · exact h.hasBasis_nhds y hy
  · refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hyV, _⟩, hVN⟩ =>
      Filter.mem_of_superset (hV.mem_nhds hyV) hVN⟩⟩
    obtain ⟨U, ⟨hU, hyU⟩, hUN⟩ := (h.spread y).mem_iff.1
      (Filter.inter_mem hN ((hL.isOpen_compl.preimage h.continuous).mem_nhds hy))
    refine ⟨_, ⟨isOpen_connectedComponentIn h.spread y hU, mem_connectedComponentIn hyU, ?_⟩,
      hUN.trans inter_subset_left⟩
    rw [inter_eq_left.2 (hUN.trans inter_subset_right)]
    exact ⟨⟨y, mem_connectedComponentIn hyU⟩, isPreconnected_connectedComponentIn⟩

/-- **Two copies of the 3-sphere**, unbranched over the great circle, have two points over each of
its points: the completion may add more than one point over a point. -/
theorem ncard_preimage_proj_fst_bool (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (proj (fun y : ↥((Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool → _) ⁻¹'
      Sphere3.greatCircleᶜ) => (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool).1) ⁻¹'
        {x}).ncard = 2 := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_of_isBranchedCoveringOverLink
    Sphere3.isBranchedCoveringOverLink_fst_bool
  have h1 : proj (fun y : ↥((Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool → _) ⁻¹'
      Sphere3.greatCircleᶜ) => (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool).1) ⁻¹' {x} =
      e '' {(x, true), (x, false)} := by
    ext y
    obtain ⟨⟨z, b⟩, rfl⟩ := e.surjective y
    rw [mem_preimage, he, e.injective.mem_set_image]
    cases b <;> simp
  rw [h1, ncard_image_of_injective _ e.injective, ncard_pair (by simp)]

section

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {h : X → Z}

/-- **A proper map with finite fibres** from a locally connected Hausdorff space is its own
completion. -/
theorem isHomeomorph_of [T2Space X] [LocallyConnectedSpace X] (hh : IsProperMap h)
    (hf : ∀ z, (h ⁻¹' {z}).Finite) : IsHomeomorph (of h) := by
  obtain ⟨e, -, he⟩ := exists_homeomorph (i := id) hh (fun y =>
    BranchedCover.hasBasis_connectedComponentIn_preimage hh.continuous hh.isClosedMap y (hf _))
    continuous_id denseRange_id
    (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 inferInstance)
  rw [← show ⇑e = of h from funext he]
  exact e.isHomeomorph

/-- The map from the completion extends the covering. -/
theorem proj_of (x : X) : proj h (of h x) = h x :=
  rfl

/-- The map from the completion is continuous. -/
theorem continuous_proj : Continuous (proj h) :=
  continuous_def.2 fun U hU => isOpen_iff_forall_mem_open.2 fun y hy =>
    ⟨{y' | ∃ h' : proj h y' ∈ (⟨U, hU⟩ : Opens Z),
      component y' ⟨U, hU⟩ h' = component y ⟨U, hU⟩ hy},
      fun _ hy' => hy'.1, isOpen_generateFrom_of_mem ⟨⟨U, hU⟩, _, rfl⟩, hy, rfl⟩

variable {e e' : X ≃ₜ X} (he : ∀ x, h (e x) = h x) (he' : ∀ x, h (e' x) = h x)

/-- The map that a covering transformation induces lies over the identity. -/
theorem proj_deck (y : FoxCompletion h) : proj h (deck e he y) = proj h y :=
  rfl

/-- The map that a covering transformation induces extends it. -/
theorem deck_of (x : X) : deck e he (of h x) = of h (e x) :=
  ext (he x).symm fun U hU _ => by
    refine (e.image_connectedComponentIn (show x ∈ h ⁻¹' U from hU)).trans ?_
    rw [show e '' (h ⁻¹' U) = h ⁻¹' U from ?_]
    · rfl
    · rw [e.image_eq_preimage_symm]
      ext z
      rw [mem_preimage, mem_preimage, mem_preimage, ← he, e.apply_symm_apply]

/-- Composites of covering transformations induce composites. -/
theorem deck_deck (y : FoxCompletion h) :
    deck e he (deck e' he' y) = deck (e'.trans e) (fun x => (he _).trans (he' x)) y :=
  ext rfl fun _ _ _ => image_image _ _ _

/-- The map that a covering transformation induces is continuous. -/
theorem continuous_deck : Continuous (deck e he) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, K, rfl⟩
  refine isOpen_generateFrom_of_mem ⟨U, e ⁻¹' K, ?_⟩
  ext y
  exact exists_congr fun _ => (e.toEquiv.eq_preimage_iff_image_eq _ _).symm

/-- The map that a covering transformation induces is a homeomorphism. -/
theorem isHomeomorph_deck : IsHomeomorph (deck e he) :=
  have hs : ∀ x, h (e.symm x) = h x := fun x => by rw [← he, e.apply_symm_apply]
  (Homeomorph.mk ⟨deck e he, deck e.symm hs, fun _ => ext rfl fun _ _ _ => e.symm_image_image _,
    fun _ => ext rfl fun _ _ _ => e.image_symm_image _⟩ (continuous_deck he)
    (continuous_deck hs)).isHomeomorph

/-- The map that an involution induces is an involution. -/
theorem deck_involutive (hi : ∀ x, e (e x) = x) : Function.Involutive (deck e he) := fun y =>
  ext rfl fun U hU _ => by
    show e '' (e '' component y U hU) = _
    simp [image_image, hi]

end

/-- **The branched covering of the plane**: the completion of the covering `z ↦ z ^ n` of the
punctured plane is the plane with the map `z ↦ z ^ n`. -/
theorem exists_homeomorph_power {n : ℕ} (hn : n ≠ 0) :
    ∃ e : ℂ ≃ₜ FoxCompletion (fun z : ↥({0}ᶜ : Set ℂ) => (z : ℂ) ^ n),
      (∀ z, proj _ (e z) = z ^ n) ∧ ∀ z : ↥({0}ᶜ : Set ℂ), e z = of _ z := by
  have hf : ∀ a : ℂ, ((fun z : ℂ => z ^ n) ⁻¹' {a}).Finite := fun a =>
    (Polynomial.nthRoots n a).toFinset.finite_toSet.subset fun z hz => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
      exact hz
  refine exists_homeomorph (g := fun z : ℂ => z ^ n) (i := ((↑) : ↥({0}ᶜ : Set ℂ) → ℂ))
    (isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨continuous_pow n, isClosedMap_pow ℂ n, fun a => (hf a).isCompact⟩)
    (fun y => BranchedCover.hasBasis_connectedComponentIn_preimage (continuous_pow n)
      (isClosedMap_pow ℂ n) y (hf _)) continuous_subtype_val ?_ fun y => ?_
  · exact (dense_compl_singleton (0 : ℂ)).denseRange_val
  · refine ⟨fun N => ⟨fun hN => ?_, fun ⟨V, ⟨hV, hyV, _⟩, hVN⟩ =>
      Filter.mem_of_superset (hV.mem_nhds hyV) hVN⟩⟩
    -- a disc around `y` that is centred at the origin or avoids it
    obtain ⟨r, hr, hrN, hry⟩ : ∃ r > 0, ball y r ⊆ N ∧ (y = 0 ∨ r ≤ ‖y‖) := by
      obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
      obtain h0 | h0 := eq_or_ne y 0
      · exact ⟨r, hr, hrN, Or.inl h0⟩
      · exact ⟨min r ‖y‖, lt_min hr (norm_pos_iff.2 h0),
          (ball_subset_ball (min_le_left _ _)).trans hrN, Or.inr (min_le_right _ _)⟩
    have h1 : IsConnected (((↑) : ↥({0}ᶜ : Set ℂ) → ℂ) '' ((↑) ⁻¹' ball y r)) := by
      rw [Subtype.image_preimage_coe]
      obtain rfl | h0 := hry
      · have h2 := (isConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by simp) 0).image _
          (OpenPartialHomeomorph.continuous_univBall (0 : ℂ) r).continuousOn
        convert h2 using 1
        rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) hr]
        ext z
        constructor
        · rintro ⟨h0, hz⟩
          refine ⟨_, fun h => h0 ?_, OpenPartialHomeomorph.right_inv _ hz⟩
          rw [← OpenPartialHomeomorph.right_inv _ hz, show _ = (0 : ℂ) from h]
          exact OpenPartialHomeomorph.univBall_apply_zero 0 r
        · rintro ⟨v, hv, rfl⟩
          refine ⟨fun h => hv ?_, OpenPartialHomeomorph.map_source _ (by simp)⟩
          refine (OpenPartialHomeomorph.univBall (0 : ℂ) r).injOn (by simp) (by simp) ?_
          exact Eq.trans h (OpenPartialHomeomorph.univBall_apply_zero 0 r).symm
      · have h2 : ball y r ⊆ ({0}ᶜ : Set ℂ) := fun z hz h => by
          rw [mem_ball, dist_eq_norm, show z = 0 from h, zero_sub, norm_neg] at hz
          linarith
        rw [inter_eq_right.2 h2]
        exact isConnected_ball hr
    exact ⟨_, ⟨isOpen_ball, mem_ball_self hr, image_nonempty.1 h1.nonempty,
      IsInducing.subtypeVal.isPreconnected_image.1 h1.isPreconnected⟩, hrN⟩

end Published3.FoxCompletion
