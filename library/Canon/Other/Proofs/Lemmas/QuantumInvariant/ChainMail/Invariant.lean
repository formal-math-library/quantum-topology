import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Assembly
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SurgeryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnitaryReversal
import Canon.Other.Proofs.Manifold.Triangulation.Oriented

/-!
# The state sum and the invariants of the two orientations

What the calculus of framed links and the chain mail of a triangulation give for the
Reshetikhin–Turaev values of a closed connected oriented manifold: the values at the two
orientations multiply to the state sum, and in a unitary category they are conjugate.

## Main results

* `Canon.Modular.eq_conj_of_isUnitary`
* `Canon.ChainMail.stateSum_eq_mul`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  {D : k} (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : ManifoldOrientation (𝓡 3) M)

namespace Modular

omit [ConnectedSpace M] in
/-- In a unitary category with positive dimensions the value at the opposite orientation is the
conjugate of the value. -/
theorem eq_conj_of_isUnitary {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [IsModularCategory ℂ C]
    [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep] [Fintype (SimpleClass C)]
    (hU : IsUnitary C) (hpos : HasPositiveDimensions C)
    {D x x' : ℂ} (hx : IsReshetikhinTuraevValue ℂ C D o x)
    (hx' : IsReshetikhinTuraevValue ℂ C D (-o) x') : x' = starRingEnd ℂ x :=
  isReshetikhinTuraevValue_unique M (-o) hx' (hx.conj_neg hpos hU)

end Modular

namespace ChainMail

open SlicedTangle StateSum

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- If the chain mail of a triangulation presents the manifold of the split union of presentations
of `M` and `-M` and of `v + t - 2` unknots framed zero, the state sum is the product of the values
at the two orientations. -/
theorem stateSum_eq_mul (hD : D ^ 2 = sphericalDim k C)
    {n : ℕ} (T : OrientedSingularManifold (Fin n))
    (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hb : manifoldBoundary 3 M = ∅)
    (hchain : ∀ A B : SpatialFramedLink, A.IsSurgeryPresentation o →
      B.IsSurgeryPresentation (-o) →
      ∃ (m : ℕ) (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) (L : SpatialFramedLink)
        (Q : ℕ → SpatialFramedLink) (j : ℕ),
        j + 2 = Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3) ∧
        (word T (e ∘ Sum.inl) (e ∘ Sum.inr) :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
        A.IsSplitUnion B (Q 0) ∧
        (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
        ∀ P P' : ClosedOrientedManifold 3, L.IsSurgeryPresentation P.orientation →
          (Q j).IsSurgeryPresentation P'.orientation →
            AreOrientedHomeomorphic P.orientation P'.orientation)
    {x x' : k} (hx : IsReshetikhinTuraevValue k C D o x)
    (hx' : IsReshetikhinTuraevValue k C D (-o) x') :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    stateSum k T (fun s : SimpleClass C => s.rep) (isCompleteSimpleFamily_rep k) = x * x' := by
  classical
  obtain ⟨-, A, mA, dA, hdA, hA, hrA, rfl⟩ := hx
  obtain ⟨-, B, mB, dB, hdB, hB, hrB, rfl⟩ := hx'
  obtain ⟨m, e, L, Q, j, hj, hL, h0, hQ, hhom⟩ := hchain A B hA hB
  obtain ⟨P, hP⟩ := L.exists_isSurgeryPresentation
  obtain ⟨P', hP'⟩ := (Q j).exists_isSurgeryPresentation
  rw [← Modular.linkValue_eq D hdA hrA, ← Modular.linkValue_eq D hdB hrB]
  exact stateSum_eq_linkValue_mul_linkValue T
    (OrientedSingularManifold.card_simplex_one_eq T h hM hb)
    (OrientedSingularManifold.card_simplex_two_eq T h hM hb) hD e hL Q hj h0 hQ
    ((hP.areOrientedHomeomorphic_iff_isKirbyEquivalent hP').1 (hhom P P' hP hP'))

end ChainMail

end Canon
