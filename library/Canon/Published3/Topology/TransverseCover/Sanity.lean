/-
Tests for flat charts and for the double cover of a hypersurface by its sides.
-/
import Canon.Lemmas.Links3.Topology.TransverseCover
import Canon.Published3.Topology.TransverseCover

/-!
# Tests for flat charts and for the sides of a hypersurface

Which points a flat chart carries to the model plane, and the identity chart of `ℝⁿ` as an example
and a non-example; a hypersurface has two sides at each of its points, and they lie off it; the
double cover is a covering, and its continuous sections are the transverse orientations of the
hypersurface, of which a hyperplane has one.
-/

namespace Published3

namespace TransverseCoverSanity

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-! ### Flat charts -/

/-- A flat chart carries exactly the points of the subset to the model plane. -/
theorem mem_iff_of_isFlatChart {n k : ℕ} {S : Set M}
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (h : IsFlatChart n k S Φ) {x : M}
    (hx : x ∈ Φ.source) : x ∈ S ↔ ∀ i : Fin n, k ≤ i → Φ x i = 0 :=
  h.mem_iff_mem_coordPlane hx

/-- The identity of `ℝⁿ` is a flat chart for the coordinate `k`-plane and for nothing else. -/
theorem isFlatChart_refl_iff {n k : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsFlatChart n k S (.refl _) ↔ S = {y | ∀ i : Fin n, k ≤ i → y i = 0} := by
  change id '' (univ ∩ S) = univ ∩ _ ↔ _
  rw [image_id, univ_inter, univ_inter]
  rfl

/-- The submanifolds of the library have a flat chart at each interior point. -/
theorem hasFlatChartAt_iff {n k : ℕ} {S : Set M} {x : M} :
    TopManifold.HasFlatChartAt n k S x ↔
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
        x ∈ Φ.source ∧ IsFlatChart n k S Φ :=
  Iff.rfl

/-! ### Sides -/

/-- At each point a locally flat hypersurface has exactly two sides. -/
theorem ncard_isSideAt {k : ℕ} {S : Set M} {x : M} (hxS : x ∈ S)
    (h : TopManifold.HasFlatChartAt (k + 1) k S x) : {F | IsSideAt k S x F}.ncard = 2 := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  have h1 : {F | IsSideAt k S x F} = {upperSide Φ x, upperSide (flipChart Φ) x} :=
    ext fun F => isSideAt_iff hΦ hxS hx
  rw [h1, ncard_pair (upperSide_ne_upperSide_flipChart hx ((IsFlatChart.mem_iff hΦ hx).1 hxS))]

/-- The upper side of a chart lies above the hyperplane. -/
theorem setOf_pos_mem_upperSide {k : ℕ}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1)))) (x : M) :
    {p | 0 < Φ p (Fin.last k)} ∈ upperSide Φ x :=
  Filter.mem_of_superset self_mem_nhdsWithin fun _ hp => hp.2

/-- The sides lie off the hypersurface. -/
theorem compl_mem_of_isSideAt {k : ℕ} {S : Set M} {x : M} {F : Filter M} (h : IsSideAt k S x F) :
    Sᶜ ∈ F := by
  obtain ⟨Φ, hΦ, -, rfl⟩ := h
  exact Filter.mem_of_superset self_mem_nhdsWithin fun p hp hpS =>
    hp.2.ne' ((hΦ.mem_iff hp.1).1 hpS)

/-! ### The double cover -/

/-- The double cover of a locally flat hypersurface is a covering space of it. -/
theorem isCoveringMap_proj {k : ℕ} {S : Set M}
    (hS : ∀ x ∈ S, TopManifold.HasFlatChartAt (k + 1) k S x) :
    IsCoveringMap (TransverseCover.proj : TransverseCover k S → S) :=
  TransverseCover.isCoveringMap_proj fun x hx => (hS x hx).imp fun _ h => ⟨h.2, h.1⟩

/-- A choice of sides is a continuous section of the double cover exactly when near each point it is
given by the upper sides of one flat chart: it is then a transverse orientation. -/
theorem continuous_iff_exists_chart {k : ℕ} {S : Set M} (s : S → TransverseCover k S)
    (hs : ∀ x, TransverseCover.proj (s x) = x) :
    Continuous s ↔ ∀ x : S, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (k + 1))),
      IsFlatChart (k + 1) k S Φ ∧ (x : M) ∈ Φ.source ∧
        ∀ᶠ y : S in 𝓝 x, (s y).1.2 = upperSide Φ y := by
  constructor
  · intro h x
    obtain ⟨Φ, hΦ, hx, hF⟩ := (s x).2
    have hx' : (x : M) ∈ Φ.source := by
      rw [← hs x]
      exact hx
    refine ⟨Φ, hΦ, hx', ?_⟩
    filter_upwards [h.continuousAt.preimage_mem_nhds
      ((TransverseCover.isOpen_range_sheet ⟨Φ, hΦ⟩).mem_nhds
        ((TransverseCover.mem_range_sheet_iff hΦ hx).2 hF))] with y hy
    obtain ⟨z, hz⟩ := hy
    have h1 : (s y).1.2 = upperSide Φ (s y).1.1 := by
      rw [← hz]
      rfl
    exact h1.trans (congrArg (fun w : S => upperSide Φ (w : M)) (hs y))
  · intro h
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨Φ, hΦ, hx, hF⟩ := h x
    have hU : IsOpen {y : S | (y : M) ∈ Φ.source} := Φ.open_source.preimage continuous_subtype_val
    refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hx⟩)).1
      ((TransverseCover.continuous_sheet ⟨Φ, hΦ⟩).continuousAt.congr ?_)
    filter_upwards [continuous_subtype_val.continuousAt.eventually hF] with y hy
    exact Subtype.ext (Prod.ext (hs y).symm hy.symm)

/-- The hyperplane `ℝᵏ × 0` is two-sided: its double cover has a continuous section, which chooses
the upper side everywhere. -/
theorem exists_section_hyperplane (k : ℕ) :
    ∃ s : TopManifold.coordPlane (k + 1) k → TransverseCover k (TopManifold.coordPlane (k + 1) k),
      Continuous s ∧ ∀ x, TransverseCover.proj (s x) = x := by
  have h : IsFlatChart (k + 1) k (TopManifold.coordPlane (k + 1) k) (.refl _) :=
    isFlatChart_refl_iff.2 rfl
  exact ⟨fun x => TransverseCover.sheet ⟨_, h⟩ ⟨x, mem_univ _⟩,
    (TransverseCover.continuous_sheet ⟨_, h⟩).comp (continuous_id.subtype_mk _), fun _ => rfl⟩

end TransverseCoverSanity

end Published3
