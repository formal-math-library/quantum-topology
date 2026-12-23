import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleSubdivisionGluing
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Signs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.BarycentricInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Transport

/-!
# Triangulations by ordered complexes with ideal vertices

Subdivided twice, a triangulation of an oriented manifold is the gluing of an ordered complex in
which no two ideal vertices are adjacent, with the same `SO(3)` state sum when the weights
satisfy the identities of the elementary moves.

## Main results

* `Canon.GluedTriangulation.exists_orderedComplex`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.GluedTriangulation

/-- Every triangulation of an oriented manifold has, in its second subdivision, a triangulation by
an ordered complex with connected links of the vertices and no two ideal vertices adjacent, with
the same `SO(3)` state sum when the weights satisfy the identities of the elementary moves. -/
theorem exists_orderedComplex {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : ManifoldOrientation (𝓡∂ 3) M) (T : GluedTriangulation M) :
    ∃ (n : ℕ) (S : OrientedSingularManifold (Fin n)) (I : Set (Fin n)),
      (∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) ∧
      (∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ S.faces) ∧
      ∃ T' : GluedTriangulation M,
        T'.toTetrahedralGluing = TruncatedGluing.gluingOfComplex S I ∧
        ∀ (r : ℕ) (q : ℂˣ),
          RobertsDouble.HasMoveIdentities r q (so3TuraevViroEta r q ^ 2)⁻¹ →
          so3TuraevViroEta r q ≠ 0 → T'.so3TuraevViroSum r q = T.so3TuraevViroSum r q := by
  obtain ⟨σ, hσ⟩ := T.exists_isSigned o
  obtain ⟨n, S, I, f, hlink, hI, -⟩ := T.toTetrahedralGluing.exists_iso_gluingOfComplex hσ
  refine ⟨n, S, I, hlink, hI, T.barycentric.barycentric.congr f, rfl, fun r q H hη => ?_⟩
  exact (so3TuraevViroSum_eq_of_iso (T := T.barycentric.barycentric)
    (T' := T.barycentric.barycentric.congr f) f r q).trans
    ((so3TuraevViroSum_barycentric T.barycentric (TetrahedralGluing.isSigned_flagSign hσ) H
        hη).trans
      (so3TuraevViroSum_barycentric T hσ H hη))

end Canon.GluedTriangulation

end
