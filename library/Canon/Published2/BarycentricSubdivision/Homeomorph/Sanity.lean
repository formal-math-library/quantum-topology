/-
Tests for the homeomorphism of the barycentric subdivision.
-/
import Canon.Lemmas.Triangulation.Superlevel
import Canon.Published2.BarycentricSubdivision.Homeomorph
import Canon.Published2.BarycentricSubdivision.Realization.Sanity
import Canon.Published2.TriangulationCells.Basic

/-!
# Tests for the homeomorphism of the barycentric subdivision

* It is the linear map between the polyhedra in the spaces of finitely supported functions, and its
  inverse gives the barycentric coordinates with respect to the subdivision.
* A simplex, as a vertex, goes to its barycentre; every simplex of the subdivision goes into the
  largest simplex of its chain.
* On an edge.
-/

namespace Published2.BarycentricSubdivision.HomeomorphSanity

open AbstractSimplicialComplex DefectTQFT Set

variable {V : Type*}

/-- The centroid of basis vectors has equal coordinates. -/
theorem centroid_single_eq [DecidableEq V] {s : Finset V} (hs : s.Nonempty) :
    (s.centroid ℝ fun v => (Pi.single v 1 : V → ℝ)) = TriangulationB.faceBarycentre s := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  ext j
  simp [TriangulationB.faceBarycentre_apply, Pi.single_apply, Finset.sum_apply]

/-- The simplices of the subdivision are the chains of faces. -/
theorem faces_barycentricSubdivision (K : AbstractSimplicialComplex V) :
    (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces =
      (TriangulationB.derivedNeighbourhood K univ).faces :=
  Set.ext fun _ => and_congr_right fun _ => and_congr
    (forall₂_congr fun _ _ => ⟨fun h => ⟨h, (K.isRelLowerSet_faces h).1.imp fun _ hv =>
      ⟨hv, trivial⟩⟩, And.left⟩)
    ⟨fun h _ hσ _ hτ => h.total hσ hτ, fun h σ hσ τ hτ _ => h σ hσ τ hτ⟩

variable [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V)

/-- On the polyhedron of the subdivision the combination of the barycentres is that of the
library. -/
theorem sum_centroid_eq {y : Finset V → ℝ}
    (hy : y ∈ ⋃ c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces, closedFace c) :
    ∑ s, y s • s.centroid ℝ (fun v => (Pi.single v 1 : V → ℝ)) =
      Fintype.linearCombination ℝ TriangulationB.faceBarycentre y := by
  obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 hy
  rw [Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ c
  · rw [centroid_single_eq (K.isRelLowerSet_faces (hc.2.1 s hs)).1]
  · rw [hy.2 s hs, zero_smul, zero_smul]

/-- The linear map that sends every simplex to its barycentre is a bijection of the polyhedra. -/
theorem bijOn_sum_centroid :
    BijOn (fun y : Finset V → ℝ => ∑ s, y s • s.centroid ℝ fun v => (Pi.single v 1 : V → ℝ))
      (⋃ c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces, closedFace c)
      K.stdRealization := by
  have hreal := TriangulationB.iUnion_convexHull_faceBarycentre K univ
  have h0 : ∀ z : V → ℝ, ‖univᶜ.indicator z‖ ≤ ‖univ.indicator z‖ := fun z => by
    rw [compl_univ, indicator_empty]
    exact norm_zero.trans_le (norm_nonneg _)
  refine .congr ⟨fun y hy => ?_, ?_, fun z hz => ?_⟩ fun y hy => (sum_centroid_eq K hy).symm
  · rw [faces_barycentricSubdivision] at hy
    obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 hy
    refine (hreal.le (mem_iUnion₂.2 ⟨c, hc, ?_⟩)).1
    rw [← TriangulationB.linearCombination_image_closedFace]
    exact mem_image_of_mem _ hy
  · rw [faces_barycentricSubdivision]
    exact TriangulationB.injOn_linearCombination_faceBarycentre K univ
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hreal.ge ⟨hz, h0 z⟩)
    rw [← TriangulationB.linearCombination_image_closedFace] at hzc
    rw [faces_barycentricSubdivision]
    exact hzc.imp fun y hy => ⟨mem_iUnion₂.2 ⟨c, hc, hy.1⟩, hy.2⟩

/-- **Every finite complex has exactly one canonical homeomorphism.** -/
theorem existsUnique_isCanonicalHomeomorph :
    ∃! h : (⋃ c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces, closedFace c :
      Set (Finset V → ℝ)) ≃ₜ K.stdRealization, IsCanonicalHomeomorph h := by
  have := isCompact_iff_compactSpace.1 <|
    (toFinite (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces).isCompact_biUnion
      fun c _ => isCompact_closedFace c
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := BijOn.equiv _ (bijOn_sum_centroid K))
    (.subtype_mk (continuous_finsetSum _ fun s _ =>
      ((continuous_apply s).comp continuous_subtype_val).smul continuous_const) _), fun y => rfl,
    fun h hh => Homeomorph.ext fun y => Subtype.ext (hh y)⟩

variable {K} {h : (⋃ c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces,
  closedFace c : Set (Finset V → ℝ)) ≃ₜ K.stdRealization}

/-- The coordinates of the image of a point. -/
theorem apply_eq (hh : IsCanonicalHomeomorph h) (y) (v : V) :
    (h y).1 v = ∑ s, if v ∈ s then y.1 s * (s.card : ℝ)⁻¹ else 0 := by
  rw [hh, sum_centroid_eq K y.2, Fintype.linearCombination_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.smul_apply, TriangulationB.faceBarycentre_apply, smul_eq_mul, mul_ite, mul_zero]

/-- It is the linear map between the polyhedra in the spaces of finitely supported functions. -/
theorem apply_eq_ofSubdivision (hh : IsCanonicalHomeomorph h) (y) (v : V) :
    (h y).1 v = ofSubdivision (Finsupp.equivFunOnFinite.symm y.1) v := by
  rw [apply_eq hh, ofSubdivision, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_apply, Finsupp.indicator_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The inverse map gives the barycentric coordinates with respect to the subdivision. -/
theorem symm_apply_eq_coordinate (hh : IsCanonicalHomeomorph h) (x) (s : Finset V) :
    (h.symm x).1 s = coordinate K.toPreAbstractSimplicialComplex
      (Finsupp.equivFunOnFinite.symm x.1) s := by
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [Homeomorph.symm_apply_apply]
  have hy : Finsupp.equivFunOnFinite.symm (h y).1 =
      ofSubdivision (Finsupp.equivFunOnFinite.symm y.1) :=
    Finsupp.ext fun v => apply_eq_ofSubdivision hh y v
  rw [hy]
  change Finsupp.equivFunOnFinite.symm y.1 s = _
  refine (CoordinateSanity.coordinate_eq (RealizationSanity.isCoordinates_ofSubdivision ?_) s).symm
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 y.2
  refine (Geometry.SimplicialComplex.mem_space_onFinsupp ..).2 ⟨c, hc, hyc.1.1, ?_, hyc.2⟩
  rw [← hyc.1.2]
  exact Finset.sum_subset (Finset.subset_univ c) fun t _ ht => hyc.2 t ht

/-- A simplex, as a vertex of the subdivision, goes to its barycentre. -/
theorem apply_single (hh : IsCanonicalHomeomorph h) {s : Finset V} (hs) :
    (h ⟨Pi.single s 1, hs⟩).1 = s.centroid ℝ fun v => (Pi.single v 1 : V → ℝ) := by
  rw [hh, Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht])
    fun h => (h (Finset.mem_univ s)).elim]
  simp

/-- A simplex of the subdivision goes into each simplex that contains the simplices of its chain. -/
theorem apply_mem_closedFace (hh : IsCanonicalHomeomorph h) {c : Finset (Finset V)} {t : Finset V}
    (hc : ∀ s ∈ c, s ⊆ t) {y} (hy : y.1 ∈ closedFace c) : (h y).1 ∈ closedFace t := by
  refine ⟨K.realization_subset_stdSimplex (h y).2, fun v hv => ?_⟩
  rw [apply_eq hh]
  refine Finset.sum_eq_zero fun s _ => ite_eq_right_iff.2 fun hvs => ?_
  rw [hy.2 s fun hs => hv (hc s hs hvs), zero_mul]

/-- The point halfway between an end of an edge and the midpoint of the edge. -/
theorem apply_edge {h : (⋃ c ∈ (barycentricSubdivision
      (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex).faces, closedFace c :
      Set (Finset (Fin 2) → ℝ)) ≃ₜ (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization}
    (hh : IsCanonicalHomeomorph h) (y) (h0 : y.1 {0} = 1 / 2) (h1 : y.1 {0, 1} = 1 / 2) :
    (h y).1 = ![3 / 4, 1 / 4] := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hy : y.1 ∈ stdSimplex ℝ (Finset (Fin 2)) := by
    obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 y.2
    exact hy.1
  have hsum : ∀ f : Finset (Fin 2) → ℝ, ∑ s, f s = f ∅ + f {0} + f {1} + f {0, 1} := fun f => by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have h2 := hy.2
  rw [hsum, h0, h1] at h2
  have h3 : y.1 {1} = 0 := by linarith [hy.1 {1}, hy.1 ∅]
  ext v
  rw [apply_eq hh, hsum, h0, h1, h3]
  fin_cases v <;> norm_num

/-- The barycentric subdivision of a triangulation in the sense of `TriangulationCells` is given by
the canonical homeomorphism. -/
theorem isBarycentricSubdivision_apply {X : Type*} [TopologicalSpace X] {S T : TriangulationB X}
    (hS : TriangulationCells.IsBarycentricSubdivision S T)
    {h : (⋃ c ∈ (barycentricSubdivision T.complex.toPreAbstractSimplicialComplex).faces,
      closedFace c : Set (Finset (Fin T.numVertices) → ℝ)) ≃ₜ T.complex.stdRealization}
    (hh : IsCanonicalHomeomorph h) : ∃ b : Fin S.numVertices → Finset (Fin T.numVertices),
      ∀ x, (h.symm (T.toHomeomorph.symm x)).1 = ∑ i, (S.toHomeomorph.symm x).1 i •
        (Pi.single (b i) 1 : Finset (Fin T.numVertices) → ℝ) := by
  obtain ⟨b, hb, hx⟩ := hS
  refine ⟨fun i => (b i).1, fun x => ?_⟩
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 (S.toHomeomorph.symm x).2
  have hw : ∑ i, (S.toHomeomorph.symm x).1 i •
      (Pi.single (b i).1 1 : Finset (Fin T.numVertices) → ℝ) ∈
        closedFace (s.image fun i => (b i).1) := by
    refine ⟨⟨fun t => ?_, ?_⟩, fun t ht => ?_⟩
    · rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun i _ => mul_nonneg (hy.1.1 i) ?_
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · refine Eq.trans ?_ hy.1.2
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      simp [Pi.single_apply]
    · rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
        rintro rfl
        exact ht (Finset.mem_image_of_mem _ hi)
      · rw [hy.2 i hi, zero_smul, Pi.zero_apply]
  have h1 : h ⟨_, mem_iUnion₂.2 ⟨_, (hb s).1 hs, hw⟩⟩ = T.toHomeomorph.symm x := by
    refine Subtype.ext ((hh _).trans (Eq.trans ?_ (hx x).symm))
    simp only [Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (b i).1 (fun t _ ht => by simp [Pi.single_eq_of_ne ht])
      fun h => (h (Finset.mem_univ _)).elim]
    simp
  rw [← h1, Homeomorph.symm_apply_apply]

end Published2.BarycentricSubdivision.HomeomorphSanity
