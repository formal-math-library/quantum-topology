/-
Tests for characteristic maps of simplices and inclusions of subcomplexes.
-/
import Canon.Lemmas.Links3.SimplicialComplex.Barycentric
import Canon.Published3.SimplicialComplex.CharacteristicMap

/-!
# Tests for characteristic maps

The closed simplices are closed subspaces of the realisation, they cover it, they meet in common
faces, and a map out of the realisation is continuous exactly when it is so on every simplex.
The realisation of a subcomplex consists of its simplices, and is a closed subspace if it is finite.
-/

namespace Published3.CharacteristicMapSanity

open Barycentric Set Topology

variable {V : Type*} {K L : AbstractSimplicialComplex V}

/-- Value. A point of the simplex keeps its coordinates. -/
theorem coordinate_simplexMap (σ : K.faces) (x : stdSimplex ℝ σ.1) (v : σ.1) :
    coordinate (v : V) (simplexMap K σ x) = x.1 v :=
  coordinate_mk_of_mem _ v.2

/-- Value. The coordinates at the other vertices are zero. -/
theorem coordinate_simplexMap_of_notMem (σ : K.faces) (x : stdSimplex ℝ σ.1) {v : V}
    (hv : v ∉ σ.1) : coordinate v (simplexMap K σ x) = 0 :=
  coordinate_mk_of_notMem _ hv

/-- Property. Every closed simplex is a closed subspace of the realisation. -/
theorem isClosedEmbedding_simplexMap (σ : K.faces) :
    IsClosedEmbedding (simplexMap K σ) :=
  (simplexMap K σ).continuous.isClosedEmbedding fun x y h => Subtype.ext <| funext fun v =>
    by rw [← coordinate_simplexMap, h, coordinate_simplexMap]

/-- Property. The closed simplices cover the realisation. -/
theorem iUnion_range_simplexMap : ⋃ σ : K.faces, range (simplexMap K σ) = univ :=
  eq_univ_of_forall fun x => by
    induction x using Quot.ind with | _ a
    exact mem_iUnion.2 ⟨a.1, a.2, rfl⟩

/-- Property. Two simplices are glued along their common face and nowhere else. -/
theorem simplexMap_eq_iff (σ τ : K.faces) (x : stdSimplex ℝ σ.1) (y : stdSimplex ℝ τ.1) :
    simplexMap K σ x = simplexMap K τ y ↔
      (∀ v (hσ : v ∈ σ.1) (hτ : v ∈ τ.1), x.1 ⟨v, hσ⟩ = y.1 ⟨v, hτ⟩) ∧
      (∀ v : σ.1, (v : V) ∉ τ.1 → x.1 v = 0) ∧ ∀ v : τ.1, (v : V) ∉ σ.1 → y.1 v = 0 := by
  refine ⟨fun h => ⟨fun v hσ hτ => ?_, fun v hv => ?_, fun v hv => ?_⟩, fun h => ext fun v => ?_⟩
  · rw [← coordinate_simplexMap σ x ⟨v, hσ⟩, h, coordinate_simplexMap τ y ⟨v, hτ⟩]
  · rw [← coordinate_simplexMap, h, coordinate_simplexMap_of_notMem _ _ hv]
  · rw [← coordinate_simplexMap, ← h, coordinate_simplexMap_of_notMem _ _ hv]
  · by_cases hσ : v ∈ σ.1
    · rw [coordinate_simplexMap σ x ⟨v, hσ⟩]
      by_cases hτ : v ∈ τ.1
      · rw [h.1 v hσ hτ, coordinate_simplexMap τ y ⟨v, hτ⟩]
      · rw [h.2.1 ⟨v, hσ⟩ hτ, coordinate_simplexMap_of_notMem _ _ hτ]
    · rw [coordinate_simplexMap_of_notMem _ _ hσ]
      by_cases hτ : v ∈ τ.1
      · rw [coordinate_simplexMap τ y ⟨v, hτ⟩, h.2.2 ⟨v, hτ⟩ hσ]
      · rw [coordinate_simplexMap_of_notMem _ _ hτ]

/-- Property. The topology of the realisation is the finest one for which the characteristic maps
are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : K.realization → X} :
    Continuous f ↔ ∀ σ : K.faces, Continuous (f ∘ simplexMap K σ) :=
  ⟨fun h σ => h.comp (simplexMap K σ).continuous, fun h =>
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_sigma h)⟩

/-- Value. On a simplex of the subcomplex the inclusion is the characteristic map. -/
theorem realizationInclusion_simplexMap (h : L ≤ K) (σ : L.faces) (x : stdSimplex ℝ σ.1) :
    realizationInclusion h (simplexMap L σ x) = simplexMap K ⟨σ.1, h σ.2⟩ x :=
  rfl

/-- Value. The inclusion keeps the coordinates. -/
theorem coordinate_realizationInclusion (h : L ≤ K) (x : L.realization) (v : V) :
    coordinate v (realizationInclusion h x) = coordinate v x := by
  induction x using Quot.ind with | _ a
  rfl

/-- Property. Different points of the subcomplex stay different. -/
theorem injective_realizationInclusion (h : L ≤ K) : Function.Injective (realizationInclusion h) :=
  fun x y hxy => ext fun v => by
    rw [← coordinate_realizationInclusion h, hxy, coordinate_realizationInclusion h]

/-- Property. The image of the inclusion is the union of the simplices of the subcomplex. -/
theorem range_realizationInclusion (h : L ≤ K) :
    range (realizationInclusion h) = ⋃ σ : L.faces, range (simplexMap K ⟨σ.1, h σ.2⟩) := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    induction y using Quot.ind with | _ a
    exact mem_iUnion.2 ⟨a.1, a.2, rfl⟩
  · obtain ⟨σ, y, rfl⟩ := mem_iUnion.1 hx
    exact ⟨simplexMap L σ y, rfl⟩

/-- Property. The realisation of a finite subcomplex is a closed subspace. -/
theorem isClosedEmbedding_realizationInclusion (h : L ≤ K) (hL : L.faces.Finite) :
    IsClosedEmbedding (realizationInclusion h) := by
  have := hL.to_subtype
  have : CompactSpace L.realization := inferInstanceAs (CompactSpace (Quot L.FaceRel))
  exact (realizationInclusion h).continuous.isClosedEmbedding (injective_realizationInclusion h)

/-- Property. Inclusions compose. -/
theorem realizationInclusion_comp {M : AbstractSimplicialComplex V} (h : M ≤ L) (h' : L ≤ K) :
    (realizationInclusion h').comp (realizationInclusion h) = realizationInclusion (h.trans h') :=
  ContinuousMap.ext fun x => by
    induction x using Quot.ind with | _ a
    rfl

/-- Example. The point of an edge with the coordinates `1 / 3` and `2 / 3`. -/
theorem coordinate_thirds : coordinate 0 (simplexMap ⊤ edge thirds) = 1 / 3 :=
  coordinate_mk_of_mem _ (Finset.mem_univ 0)

/-- Example. The same point in the inclusion of the edge with its ends. -/
theorem coordinate_inclusion_thirds :
    coordinate 0 (realizationInclusion le_rfl (simplexMap ⊤ edge thirds)) = 1 / 3 :=
  coordinate_thirds

end Published3.CharacteristicMapSanity
