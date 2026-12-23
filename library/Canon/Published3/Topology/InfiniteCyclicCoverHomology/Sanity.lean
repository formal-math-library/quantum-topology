/-
Tests for the first homology of an infinite cyclic covering as an Alexander module.
-/
import Canon.Lemmas.Links3.Covering.TorusCover
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Published3.Topology.InfiniteCyclicCoverHomology
import Canon.Topology.InfiniteCyclicCovering.Sanity

/-!
# Tests for `Published3.infiniteCyclicCoverHomologyEquiv`

* The isomorphism on the class of the image of a loop; it is the only one with these values.
* The conjugation by an element with the value `1` goes to the map induced by `t`.
* An order of the homology of the infinite cyclic covering of a knot complement is an Alexander
  polynomial of the knot.
-/

namespace Published3.InfiniteCyclicCoverHomologySanity

open AlgebraicTopology LaurentPolynomial CategoryTheory
open scoped unitInterval Manifold

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

section

variable (h : IsInfiniteCyclicCovering p t) {e : E}
  {φ : FundamentalGroup X (p e) →* Multiplicative ℤ} (hφ : Function.Surjective φ)
  (hm : ∀ γ, (h.1.monodromy γ ⟨e, rfl⟩ : E) = (t ^ (-Multiplicative.toAdd (φ γ))) e)

/-- The class of the image of a loop goes to the homology class of the loop. -/
theorem infiniteCyclicCoverHomologyEquiv_mk (γ : Path e e) (k : φ.ker)
    (hk : (k : FundamentalGroup X (p e)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map h.1.continuous))) :
    infiniteCyclicCoverHomologyEquiv h hφ hm (Alexander.Module.mk φ hφ k) =
      cycleClass ℤ (singularChainComplexB ℤ E) 1 (singularChainComplexB.ofSimplex ℤ 1
        ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval)) :=
  Classical.choose_spec (existsUnique_linearEquiv_deckHomology h hφ hm).exists γ k hk

/-- The values on the images of loops determine the isomorphism. -/
theorem eq_infiniteCyclicCoverHomologyEquiv
    (Φ : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Homeomorph.DeckHomology t h)
    (hΦ : ∀ (γ : Path e e) (k : φ.ker), (k : FundamentalGroup X (p e)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map h.1.continuous)) →
      Φ (Alexander.Module.mk φ hφ k) = cycleClass ℤ (singularChainComplexB ℤ E) 1
        (singularChainComplexB.ofSimplex ℤ 1
          ((γ : C(I, E)).comp stdSimplexHomeomorphUnitInterval))) :
    Φ = infiniteCyclicCoverHomologyEquiv h hφ hm :=
  (existsUnique_linearEquiv_deckHomology h hφ hm).unique hΦ
    (infiniteCyclicCoverHomologyEquiv_mk h hφ hm)

/-- The conjugation by an element with the value `1` corresponds to the map induced by the covering
transformation. -/
theorem infiniteCyclicCoverHomologyEquiv_conj (g : FundamentalGroup X (p e))
    (hg : φ g = Multiplicative.ofAdd 1) (k : φ.ker) :
    infiniteCyclicCoverHomologyEquiv h hφ hm
        (Alexander.Module.mk φ hφ (MulAut.conjNormal g k)) =
      (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (t : C(E, E)))).hom
          (infiniteCyclicCoverHomologyEquiv h hφ hm (Alexander.Module.mk φ hφ k)) := by
  have h1 := Alexander.T_one_smul_mk φ hφ g hg k
  have h2 := Homeomorph.T_smul t 1
    (infiniteCyclicCoverHomologyEquiv h hφ hm (Alexander.Module.mk φ hφ k))
  rw [← map_smul, h1, zpow_one] at h2
  exact h2

end

/-- **The Alexander polynomial of a knot**: every order of the first homology of the infinite cyclic
covering of the complement, as a module over the Laurent polynomials, is an Alexander polynomial of
the knot. -/
theorem isAlexanderPolynomial_of_isOrder
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {p : E → ↥K.complement} (h : IsInfiniteCyclicCovering p t) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (Homeomorph.DeckHomology t h) Δ) :
    Alexander.IsAlexanderPolynomial ↥K.complement Δ := by
  have := h.2.2.1
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨φ, hφ, hker, hm⟩ := exists_deckCharacter h e
  exact ⟨h.pathConnectedSpace_base, p e, φ, hφ,
    hker.trans (IsInfiniteCyclicCovering.range_map_eq_commutator_of_knot K h e),
    hΔ.map_linearEquiv (infiniteCyclicCoverHomologyEquiv h hφ hm).symm⟩

end Published3.InfiniteCyclicCoverHomologySanity
