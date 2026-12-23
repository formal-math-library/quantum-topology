import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Presents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Invariant

/-!
# The state sum as the product of the values at the two orientations

For every oriented triangulation of a connected closed oriented three-manifold, with a
homeomorphism that need not be smooth, the state sum of a modular category is the product of the
Reshetikhin–Turaev values of the manifold and of its reverse.

## Main results

* `Canon.stateSum_eq_mul_of_isOrientedTriangulation`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

/-- The state sum of a triangulation of a connected manifold is the product of the values at the
two orientations. -/
theorem stateSum_eq_mul_of_isOrientedTriangulation {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
    [IsModularCategory k C] [Fintype (SimpleClass C)] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
    {D : k} (hD : D ^ 2 = sphericalDim k C) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {x x' : k}
    (hx : IsReshetikhinTuraevValue k C D o x) (hx' : IsReshetikhinTuraevValue k C D (-o) x')
    {n : ℕ} (T : OrientedSingularManifold (Fin n))
    (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
    (hT : T.IsOrientedTriangulation h o) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    StateSum.stateSum k T (fun s : SimpleClass C => s.rep) (isCompleteSimpleFamily_rep k) =
      x * x' := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  exact ChainMail.stateSum_eq_mul M o hD T h
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
    (fun A B hA hB => ChainMail.exists_chainMail_presentation hT hA hB) hx hx'

end Canon
