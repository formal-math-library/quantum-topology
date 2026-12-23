/-
Tests for the elevations of subsets to a covering space.
-/
import Canon.Lemmas.Links2.DualTree.Examples
import Canon.Lemmas.Links2.DualTree.Lift
import Canon.Lemmas.Links2.DualTree.Separation
import Canon.Published2.DualTree.Elevation

/-!
# Tests for elevations
-/

namespace Published2.DualTree.ElevationSanity

open Set Topology

variable {X E ι : Type*} [TopologicalSpace E] {p : E → X} {S : ι → Set X}

/-- Value: the elevation through a point `y` over `S i` is the component of `y` in the preimage of
`S i`. -/
theorem carrier_eq (i : ι) (y : p ⁻¹' S i) :
    Elevation.carrier (S := S) ⟨i, .mk y⟩ = connectedComponentIn (p ⁻¹' S i) y := by
  rw [connectedComponentIn_eq_image y.2]
  exact congrArg (Subtype.val '' ·) connectedComponents_preimage_singleton

/-- The elevations cover the preimages of the sets `S i`, and nothing else. -/
theorem iUnion_carrier : ⋃ w : Elevation p S, w.carrier = p ⁻¹' ⋃ i, S i := by
  ext y
  simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨w, z, -, rfl⟩
    exact ⟨w.1, z.2⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, .mk ⟨y, hi⟩⟩, ⟨y, hi⟩, rfl, rfl⟩

/-- An elevation is connected. -/
theorem isConnected_carrier (w : Elevation p S) : IsConnected w.carrier := by
  obtain ⟨i, e⟩ := w
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
  rw [carrier_eq]
  exact isConnected_connectedComponentIn_iff.2 y.2

/-- Two elevations of one set `S i` are equal or disjoint. -/
theorem disjoint_carrier {i : ι} {a b : ConnectedComponents (p ⁻¹' S i)} (h : a ≠ b) :
    Disjoint (Elevation.carrier (S := S) ⟨i, a⟩) (Elevation.carrier (S := S) ⟨i, b⟩) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
  exact h (Eq.trans (Eq.symm hy) ((congrArg _ (Subtype.ext hyz.symm)).trans hz))

variable [TopologicalSpace X]

/-- Every elevation of a path-connected set `S i` to a covering space maps onto `S i`. -/
theorem image_carrier (hp : IsCoveringMap p) (w : Elevation p S) (hS : IsPathConnected (S w.1)) :
    p '' w.carrier = S w.1 := by
  obtain ⟨i, e⟩ := w
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
  rw [carrier_eq]
  refine Subset.antisymm (image_subset_iff.2 (connectedComponentIn_subset _ _)) fun x hx => ?_
  obtain ⟨γ, hγ⟩ := hS.joinedIn (p y) y.2 x hx
  let Γ := hp.liftPath γ y γ.source
  have hΓ : ∀ t, p (Γ t) = γ t := fun t => congrFun (hp.liftPath_lifts γ y γ.source) t
  refine ⟨Γ 1, (isPreconnected_range Γ.continuous).subset_connectedComponentIn ⟨0, ?_⟩ ?_
    (mem_range_self _), (hΓ 1).trans γ.target⟩
  · exact hp.liftPath_zero γ y γ.source
  · rintro _ ⟨t, rfl⟩
    rw [mem_preimage, hΓ]
    exact hγ t

/-- An elevation of a compact two-sided subset of a Hausdorff space to a simply connected covering
space separates it into two half-spaces. -/
theorem exists_halfspaces_carrier [T2Space X] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p) (w : Elevation p S)
    (hS : IsCompact (S w.1))
    (c : ContinuousMap.Bicollar (⟨Subtype.val, continuous_subtype_val⟩ : C(S w.1, X))) :
    ∃ A B : Set E, IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = w.carrierᶜ := by
  let c' : ContinuousMap.Bicollar
      (⟨Subtype.val, continuous_subtype_val⟩ : C((p ⁻¹' S w.1 : Set E), E)) :=
    ⟨liftMap hp c, isOpenEmbedding_liftMap hp c, liftMap_zero hp c⟩
  have := locallyPathConnectedSpace_of_bicollar c'
  have hc : IsClosed (c'.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
    change IsClosed (liftMap hp c '' _)
    rw [image_liftMap]
    have := isCompact_iff_compactSpace.1 hS
    exact ((isCompact_univ.prod isCompact_Icc).image c.toFun.continuous).isClosed.preimage
      hp.continuous
  have he : ConnectedComponents.mk ⁻¹' {w.2} =
      connectedComponent (ConnectedComponents.surjective_coe w.2).choose := by
    rw [← connectedComponents_preimage_singleton,
      (ConnectedComponents.surjective_coe w.2).choose_spec]
  rw [Elevation.carrier, he]
  exact exists_halfspaces c' isOpen_connectedComponent isConnected_connectedComponent
    (isClosed_image_of_isClopen c' hc isClopen_connectedComponent)

/-- Example: the elevations of a point of the circle to the line are the integers. -/
theorem exists_carrier_eq_singleton
    (w : Elevation ((↑) : ℝ → AddCircle (1 : ℝ)) fun _ : Unit => {0}) :
    ∃ n : ℤ, w.carrier = {(n : ℝ)} := by
  obtain ⟨i, e⟩ := w
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe e
  rw [carrier_eq]
  let P : Set ℝ := ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {0}
  -- the preimage of the point consists of the integers
  have hP : ∀ z ∈ P, ∃ n : ℤ, (n : ℝ) = z := fun z hz => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hz
    exact ⟨n, by rw [← hn, zsmul_one]⟩
  obtain ⟨n, rfl⟩ := hP y hy
  have hn : (n : ℝ) ∈ connectedComponentIn P n := mem_connectedComponentIn hy
  -- an interval between two integers does not lie in it
  have key : ∀ a b : ℤ, a < b → (a : ℝ) ∈ connectedComponentIn P n →
      (b : ℝ) ∉ connectedComponentIn P n := by
    intro a b hab ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mem_compl_of_mem_Ioo a (x := a + 1 / 2) ⟨by linarith, by linarith⟩
      (connectedComponentIn_subset _ _ (isPreconnected_connectedComponentIn.Icc_subset ha hb
        ⟨by linarith, by linarith⟩))
  refine ⟨n, eq_singleton_iff_unique_mem.2 ⟨hn, fun z hz => ?_⟩⟩
  obtain ⟨m, rfl⟩ := hP z (connectedComponentIn_subset _ _ hz)
  rcases lt_trichotomy m n with h | rfl | h
  exacts [(key m n h hz hn).elim, rfl, (key n m h hn hz).elim]

end Published2.DualTree.ElevationSanity
