import Canon.Lemmas.Links2.LocalCoefficients.Subspace
import Canon.Published2.LocalCoefficients.Map
import Canon.Published2.LocalCoefficients.Subspace

/-!
# Tests for the chains of a subspace and the small chains

* a single simplex with a non-zero coefficient is a chain of the subspace exactly when its image
  lies in the subspace, and it is small exactly when its image lies in a member of the family;
* the chains of the whole space and of the empty subspace;
* the chains of a subspace `A` form a subcomplex, the image of the chains of the space `A` with
  coefficients in the restricted system;
* the small chains form a subcomplex, the sum of the chains of the members of the family.
-/

namespace Published2.LocalCoefficients.Tests

universe u v w

open CategoryTheory

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

section Subspace

open scoped Classical in
/-- A single simplex with a non-zero coefficient is a chain of the subspace exactly when its image
lies in the subspace. -/
theorem single_mem_chainsIn (A : Set X) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    {a : L.obj ⟨σ (stdSimplex.vertex 0)⟩} (ha : a ≠ 0) :
    (DFinsupp.single σ a : Chain L n) ∈ chainsIn L A n ↔ Set.range σ ⊆ A := by
  refine ⟨fun h => h σ (by rwa [DFinsupp.single_eq_same]), fun h τ hτ => ?_⟩
  obtain rfl : τ = σ := by
    by_contra h'
    exact hτ (DFinsupp.single_eq_of_ne h')
  exact h

/-- All chains of `X` are chains of the subspace `X`. -/
theorem chainsIn_univ (n : ℕ) : chainsIn L Set.univ n = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => Set.subset_univ _

/-- The empty subspace has no chains but zero. -/
theorem chainsIn_empty (n : ℕ) : chainsIn L ∅ n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun c hc => DFinsupp.ext fun σ => by
    by_contra h
    exact hc σ h ⟨stdSimplex.vertex 0, rfl⟩

/-- The boundary of a chain of a subspace is a chain of the subspace. -/
theorem boundary_chainsIn (A : Set X) (n : ℕ) :
    (chainsIn L A (n + 1)).map (boundary L n) ≤ chainsIn L A n :=
  Submodule.map_le_iff_le_comap.2 fun _ hc => boundary_mem_chainsIn hc

/-- The chains of the subspace `A` are the images of the chains of the space `A` with coefficients
in the restriction of the system. -/
theorem range_map_subtype (A : Set X) (n : ℕ) :
    LinearMap.range (map (M := L) ⟨((↑) : A → X), continuous_subtype_val⟩ (𝟙 _) n) =
      chainsIn L A n := by
  classical
  refine le_antisymm ?_ fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    rw [← DFinsupp.sum_single (f := c), DFinsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_single]
    intro τ hτ
    obtain rfl : τ = _ := by
      by_contra h'
      exact hτ (DFinsupp.single_eq_of_ne h')
    rintro _ ⟨x, rfl⟩
    exact (σ x).2
  · rw [← DFinsupp.sum_single (f := c)]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    have h := hc σ (DFinsupp.mem_support_iff.1 hσ)
    exact ⟨DFinsupp.single ⟨fun x => ⟨σ x, h ⟨x, rfl⟩⟩, by fun_prop⟩ (c σ), map_single ..⟩

end Subspace

section Small

variable {ι : Type*} (U : ι → Set X)

/-- The small chains are the sums of chains of the members of the family. -/
theorem smallChains_eq_iSup (n : ℕ) : smallChains L U n = ⨆ i, chainsIn L (U i) n := by
  classical
  refine le_antisymm (fun c hc => ?_) (iSup_le fun i c hc σ h => ⟨i, hc σ h⟩)
  rw [← DFinsupp.sum_single (f := c)]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  have hσ' := DFinsupp.mem_support_iff.1 hσ
  obtain ⟨i, hi⟩ := hc σ hσ'
  exact Submodule.mem_iSup_of_mem i ((single_mem_chainsIn L (U i) σ hσ').2 hi)

/-- The boundary of a small chain is small. -/
theorem boundary_smallChains (n : ℕ) :
    (smallChains L U (n + 1)).map (boundary L n) ≤ smallChains L U n :=
  Submodule.map_le_iff_le_comap.2 fun _ hc => boundary_mem_smallChains hc

end Small

end Published2.LocalCoefficients.Tests
