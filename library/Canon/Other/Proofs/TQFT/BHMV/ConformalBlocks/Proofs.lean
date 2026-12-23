import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColouringBasis
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineColourCount
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Thickening
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks
import Canon.Other.Proofs.TQFT.BHMV.StateSpace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Proofs: bases of conformal blocks
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The space of the boundary of a handlebody has a basis indexed by the even admissible colourings
of a spine dual to a pants decomposition, in which the operators of the curves are diagonal.

Route: the source takes the basis from the modular category of the Temperley–Lieb algebras and
general properties of TQFTs, citing the literature without argument. Departures: no modular
category or functor is used. The basis is built from flat diagrams ordered by their crossing
numbers with the curves (`exists_colouring_basis`): the operator of a curve is triangular with the
stated eigenvalues, diagrams with too many crossings or with a forbidden triple at a pair of pants
reduce (`collarVector_mem_crossingSpan_of_le_crossingNumbers`,
`SimpleDiagram.IsPantsDecomposition.mem_crossingSpan_of_not_isAdmissibleTriple`) and one diagram
spans for each remaining crossing vector
(`SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_isPrimitiveRoot` at genus one,
`SimpleDiagram.IsPantsDecomposition.exists_vector_span_of_one_lt` above); the eigenvalues are
separated by `loopEigen_injOn`. For the independence the number of colourings,
`EmbeddedTrivalentGraph.card_evenColourings_of_retract`, is bounded by the dimension by pairing
nets of petals in the standard handlebody with nets outside it
(`BHMVPlanar.sum_petalMultiplicity_le_finrank`). -/
theorem exists_conformalBlocks_basis_proved (N : ℕ) (hN : Odd N) (hN3 : 3 ≤ N) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) N) (g : ℕ) (hg : 1 ≤ g)
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (c : F × openUnitInterval → standardHandlebodyUnion [g])
    (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation [g]) c)
    (P : SimpleDiagram (𝓡 2) F) (hP : P.IsPantsDecomposition)
    (d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion [g])
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i))
    (Γ : EmbeddedTrivalentGraph (standardHandlebodyUnion [g]))
    (hΓ : IsDeformationRetract Γ.carrier) (φ : Fin P.numComponents ≃ Fin Γ.numEdges)
    (hdual : Γ.IsDualTo d φ) :
    ∃ u : {σ : Fin Γ.numEdges → ℕ // Γ.IsEvenAdmissibleColouring N σ} → bhmvStateSpace ℂ A [g],
      (∀ σ, σ.1 = 0 → ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]), L.numComponents = 0 →
        u σ = bhmvStateSpace.vector ℂ A L) ∧
      LinearIndependent ℂ u ∧ Submodule.span ℂ (Set.range u) = ⊤ ∧
      ∀ i, ∃ T : Module.End ℂ (bhmvStateSpace ℂ A [g]),
        IsTQFTOperator hc (P.component i).flatLift T ∧
          ∀ σ, T (u σ) = (-(A : ℂ) ^ (2 * σ.1 (φ i) + 2) -
            ((A : ℂ) ^ (2 * σ.1 (φ i) + 2))⁻¹) • u σ := by
  obtain ⟨b, hb, hbd⟩ := P.exists_bands o
  obtain ⟨m, hm, rfl⟩ : ∃ m, 1 ≤ m ∧ N = 2 * m + 1 := by
    obtain ⟨m, rfl⟩ := hN
    exact ⟨m, by omega, rfl⟩
  obtain ⟨u, hu0, hu⟩ := exists_colouring_basis hN hN3 hA hg o hc hP hd Γ hΓ φ hdual hb hbd
    (by
      rw [Γ.card_evenColourings_of_retract hg hm hΓ]
      exact BHMVPlanar.sum_petalMultiplicity_le_finrank (r := 2 * m + 1) (by omega) (by omega)
        (Nat.lt_succ_self _)
        (hA.pow_of_coprime 4 (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)))
        (hA.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)))
  refine ⟨u, fun σ hσ L hL => FramedLink.eq_emptyLink hL ▸ hu0 σ hσ, u.linearIndependent, u.span_eq, fun i => ?_⟩
  obtain ⟨T, hT, hTu⟩ := hu i
  exact ⟨T, hT, fun σ => by simpa [Skein.Encircling.loopEigen, inv_pow] using hTu σ⟩

end Canon
