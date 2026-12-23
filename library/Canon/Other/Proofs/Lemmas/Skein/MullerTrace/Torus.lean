import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Transport

/-!
# What a trace of the Muller algebra gives

An injective homomorphism of the Muller algebra into the opposite balanced algebra at `v⁻¹` that
sends each edge to a unit multiple of its shifted edge monomial gives the skew field of fractions
with the seed of the triangulation, a seed in every such skew field, and the embedding of the
localised skein algebra in the torus of each seed.

## Main results

* `Canon.IdealTriangulation.exists_seed_and_localized_of_balancedTrace`.
-/

noncomputable section

open MulOpposite

namespace Canon.IdealTriangulation

open MarkedSurface BasedQuantumTorus

variable {S : MarkedSurface} (T : IdealTriangulation S) {k : Type*} [CommRing k] [IsDomain k]
  {v : kˣ}

/-- The skew field, its seed, seeds in every skew field of fractions and the embeddings of the
localised skein algebra, from a trace of the Muller algebra. -/
theorem exists_seed_and_localized_of_balancedTrace (hb : S.BoundaryMarked)
    (hlink : ∀ i, ∃ L, T.IsEdgeLink i L)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hμ : Function.Injective μ) (hbal : ∀ x, unop (μ x) ∈ T.gluing.balancedAlgebra v⁻¹)
    (hval : ∀ i, ∃ c : kˣ, ∀ L, T.IsEdgeLink i L → μ (MullerAlgebra.mk k v L) =
      op ((c : k) • monomial v⁻¹ T.gluing.skewAdjacency (T.gluing.edgeVector i))) :
    (∃ (ι : MullerAlgebra S k v →ₐ[k] FractionRing v T.gluing.orientationMatrix)
      (Q : QuantumSeed v (FractionRing v T.gluing.orientationMatrix) T.gluing.interiorEdges),
      IsFractionDivisionRing ι ∧ T.IsTriangulationSeed ι Q) ∧
    ∀ {D : Type*} [DivisionRing D] [Algebra k D] (ι : MullerAlgebra S k v →ₐ[k] D),
      (IsFractionDivisionRing ι →
        ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q) ∧
      ∀ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q →
        ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
          e.comp (MullerAlgebra.toLocalized k v) = ι ∧ e.range ≤ Q.laurentTorus := by
  obtain ⟨φ, hφ, hφv, -⟩ := T.exists_torusEmbedding hb μ hμ hbal hval
  obtain ⟨Q, hι, hQ⟩ := T.exists_isTriangulationSeed hb hφ hlink hφv
  exact ⟨⟨_, Q, hι, hQ⟩, fun ι =>
    ⟨fun h => T.exists_isTriangulationSeed_of_isFractionDivisionRing hb hφ hlink hφv h,
      fun Q' hQ' => hQ'.exists_injective_localized_of_boundaryMarked hφ hφv⟩⟩

end Canon.IdealTriangulation
