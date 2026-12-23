/-
Proofs: invariance of the Seiberg-Witten count of a three-manifold with `b₁ ≥ 2`.
-/
import Canon.SeibergWitten.Count.Statements
import Canon.Lemmas.SeibergWitten.Invariance.Count

/-!
# The count does not depend on the metric and the perturbation

The counts are compared along a path of data off the wall.  The equations, read in one frame and
projected to the co-closed slice, are a family of gradient equations with a residual lattice
action; a generic invariant perturbation makes its zeros modulo the action finitely many arcs,
along which the parity sign of the bordered operators changes exactly as the direction does.
-/

open scoped Manifold ContDiff
open Set Module

namespace SeibergWitten

/-- **Bohn, Theorem (III, 3.2): invariance of the count for `b₁ ≥ 2`.**

Route: the published proof, a parametrised moduli space along a path of metrics and
perturbations, with these lemmas for what it cites.  The path off the wall is `exists_pathData`.
For Proposition (III, 3.1), compactness, `PathData.exists_compactPiece`.  For Proposition
(III, 1.4), transversality, `SymmetricFamilyCount.IsPhaseFamily.exists_regular_perturbation`; the
arcs and their ends are `SymmetricFamilyCount.IsPhaseFamily.sum_sign_eq_of_detect`.  For Lemma
(II, 4.4), the block form of the linearisation, `PathData.paritySign_eq_monopoleSign`; for Lemma
(II, 5.2), the even reference path, `PathData.even_segmentFlow_reference`; for Lemma (C, 2.3),
the change of the orientation along an arc, `SymmetricFamilyCount.paritySign_eq_neg`.  For the
homotopy invariance of the orientation transport, the flows along segments form a cocycle,
`SpectralFlow.CompactResolvent.segmentFlow_add`.
Departures: metrics enter as frames, compared after a rotation and a change to a homologous field,
`exists_count_eq_of_posDef_of_direction`; the equations are projected to one co-closed slice,
with the residual gauge group `exists_residualAction` in place of the bundle over the quotient;
the perturbation of the path is by invariant gradient fields on the slice instead of generic
paths of two-forms; orientation transport is the parity of a spectral flow. -/
theorem isMonopoleCount_iff_of_homologous_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    (e e' : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (u u' : (x : M) → TangentSpace (𝓡∂ 3) x)
    (hu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))
    (hu' : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u' x⟩ : TangentBundle (𝓡∂ 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hu0' : ∀ x, u' x ≠ 0)
    (huu' : SmoothEulerStructure.Homologous (𝓡∂ 3) u u')
    (k : ℕ) (_hk : 2 ≤ k)
    (η η' : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsSuitable he u k η) (hη' : IsSuitable he' u' k η') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n :=
  exists_count_eq_of_two_le_bettiNumber finrank_euclideanSpace_fin hb he'
    (fun x => det_frameMatrix_pos_of_orientation_eq he he' _ x ((ho x).trans (ho' x).symm))
    hu hu0 hu' hu0' huu' hη hη'

end SeibergWitten
