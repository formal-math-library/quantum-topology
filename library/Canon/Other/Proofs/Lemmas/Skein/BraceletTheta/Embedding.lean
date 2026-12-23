import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Balanced

/-!
# The localised skein algebra in the tori of all triangulations

For a surface with all marked points on the boundary the skein algebra has a skew field of
fractions with a seed for every triangulation. The localised skein algebra embeds there in the
quantum upper cluster algebra and in the torus of every seed that models a triangulation.

## Main results

* `Canon.MarkedSurface.exists_fractionDivisionRing_seed`;
* `Canon.MarkedSurface.exists_localized_embedding`;
-/

noncomputable section

namespace Canon.MarkedSurface

open IdealTriangulation

variable {S : MarkedSurface} {k : Type} [CommRing k] [IsDomain k] {v : kˣ}

/-- The skein algebra has a skew field of fractions containing the seed of a triangulation. -/
theorem exists_fractionDivisionRing_seed (hb : S.BoundaryMarked) (T : IdealTriangulation S)
    (v : kˣ) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra k D) (ι : MullerAlgebra S k v →ₐ[k] D)
      (Q : QuantumSeed v D T.gluing.interiorEdges),
      IsFractionDivisionRing ι ∧ T.IsTriangulationSeed ι Q :=
  (exists_seed_and_bounds_of_traces hb (hb.hasBalancedTraces _) v (hb.hasBalancedTraces _) T).1

variable {D : Type} [DivisionRing D] [Algebra k D] {ι : MullerAlgebra S k v →ₐ[k] D}

/-- The localised skein algebra embeds in the quantum upper cluster algebra of the seed. -/
theorem exists_localized_embedding (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    {T : IdealTriangulation S} {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) :
    ∃ e : LocalizedSkeinAlgebra S k v →ₐ[k] D, Function.Injective e ∧
      e.comp (MullerAlgebra.toLocalized k v) = ι ∧
      e.range ≤ Q.quantumUpperClusterAlgebra := by
  obtain ⟨e, he, hcomp, ⟨-, hle⟩, -⟩ := (exists_seed_and_bounds_of_traces hb
    (hb.hasBalancedTraces _) v (hb.hasBalancedTraces _) T).2 ι hι Q hQ
  exact ⟨e, he, hcomp, hle⟩

/-- In a skew field of fractions every triangulation has a seed. -/
theorem exists_isTriangulationSeed (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    (T : IdealTriangulation S) :
    ∃ Q : QuantumSeed v D T.gluing.interiorEdges, T.IsTriangulationSeed ι Q := by
  obtain ⟨μ, hμ, hbal, hval⟩ := hb.hasBalancedTraces v T
  exact ((T.exists_seed_and_localized_of_balancedTrace hb (fun i => T.exists_isEdgeLink hb i) μ hμ
    hbal hval).2 ι).1 hι

end Canon.MarkedSurface

end
