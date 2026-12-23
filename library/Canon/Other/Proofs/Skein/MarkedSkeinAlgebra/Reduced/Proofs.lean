import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ReducedTheorem
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.SurfaceTrace
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.TraceTops
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors

/-!
# Proof that reduced skein algebras are finitely generated Ore domains
-/

noncomputable section

open Canon.Skein
open scoped nonZeroDivisors

namespace Canon.MarkedSurface

universe u

/-- Over an integral domain the reduced skein algebra of a connected compact surface with marked
points on its boundary is finitely generated and is an Ore domain.
Route: unmarked circles become punctures, as in Bonahon and Wong, by a retraction onto a surface with every circle marked (`exists_punctured_bordered_retraction`), which is a disc (`bijective_algebraMap_reducedSkeinAlgebra_of_disc`) or has a triangulation without ears (`IsPuncturedBordered.exists_hasNoEar_or_disc`). The basis of reduced multicurves is not used: the normal links of colourings span (`exists_mem_span_normal`, `mk_eq_of_isNormalWithColour`, `IdealTriangulation.exists_isLink_isNormalWithColour`) and those with a chain vanish (`toReduced_mk_eq_zero_of_hasBoundaryChain`). Departure, for the domain property: in place of the gradings by pants decompositions, the quantum trace over an algebraically closed field (`QuantumTrace.exists_isQuantumTrace`, `IdealTriangulation.IsQuantumTrace.exists_hasTraceTops`), cut down to exponents vanishing at first corners, has distinct tops at the colourings without chain (`isDomain_and_ore_of_hasTop`). Departure, for finite generation: the cited finite generation of cones is Dickson's lemma for colourings (`TriangleGluing.exists_finset_colouring_generators`), fed to `finiteType_of_hasTop_add` in place of the graded algebra. Departure, for Ore: the cited results on Noetherian graded algebras and domains are replaced by polynomial growth (`isDomain_and_ore_of_hasTop`). A closed surface is handled by chord calculus on band graphs (`finiteType_and_ore_of_boundary_eq_empty`). -/
theorem reducedSkeinAlgebra_finiteType_and_ore_proved (S : MarkedSurface)
    [ConnectedSpace S.carrier] (hS : S.BoundaryMarked) (R : Type u) [CommRing R] [IsDomain R]
    (A : Rˣ) :
    Algebra.FiniteType R (S.ReducedSkeinAlgebra R A) ∧ IsDomain (S.ReducedSkeinAlgebra R A) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)⁰) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)ᵐᵒᵖ⁰) := by
  refine S.finiteType_and_ore_reduced_of_inputs hS R A fun _ T _ _ hear K _ φ ω _ hω => ?_
  obtain ⟨g, hg⟩ := QuantumTrace.exists_isQuantumTrace (R := K) (ω := ω) T
  exact hg.exists_hasTraceTops
    (fun _ hP U h hh γ => IdealTriangulation.exists_value_eq_smul_monomial_endEdge hP U h hh γ)
    hear φ hω

end Canon.MarkedSurface

end
