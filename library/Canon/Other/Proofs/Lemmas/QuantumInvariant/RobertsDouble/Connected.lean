import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Presentation
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The state sum of an ordered complex with ideal vertices from a presentation

For the gluing of an ordered complex with ideal vertices, a presentation of a manifold by the chain
mail turns the formula for the spin network sum into a formula for the `SO(3)` state sum, with
exponent counted from interior vertices, tetrahedra and edges.

## Main results

* `Canon.TetrahedralGluing.card_face`
* `Canon.RobertsDouble.so3TuraevViroSum_gluingOfComplex`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open LinkDiagram (so3Eta)

/-- A gluing has twice as many faces as tetrahedra. -/
theorem TetrahedralGluing.card_face (T : TetrahedralGluing) :
    Nat.card T.Face = 2 * Nat.card T.Tetrahedron := by
  have h := T.prod_face_sq (M := Multiplicative ℕ) fun _ => Multiplicative.ofAdd 1
  have h' : Fintype.card T.Face + Fintype.card T.Face = Fintype.card T.Tetrahedron * 4 := by
    simpa [← ofAdd_nsmul, ← ofAdd_add] using congrArg Multiplicative.toAdd h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

namespace RobertsDouble

open SlicedTangle ChainMail TruncatedGluing

variable {V : Type} [DecidableEq V] [Fintype V] {S : OrientedSingularManifold V} {I : Set V}
  {M : Type} [TopologicalSpace M] {T : GluedTriangulation M}
  {m : ℕ} {lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m}

/-- When the chain mail of `S` and `Q j`, which is `Q 0` with `j` split unknots framed zero,
present oriented homeomorphic manifolds, `j + c` is the number of interior vertices and tetrahedra
and `Q 0` has the value `x`, the state sum is `η'_r ^ (v + t - e + c - 1) x`. -/
theorem so3TuraevViroSum_gluingOfComplex {r : ℕ} {q a : ℂˣ} (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) (hq : q = a ^ 2)
    (hT : T.toTetrahedralGluing = gluingOfComplex S I)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    {L : SpatialFramedLink}
    (hL : (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
      SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L)
    (hsum : bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
      (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) =
        ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c)
    (hsplit : ∀ {A B : SpatialFramedLink} {x : ℂ}, A.IsSplitUnion CircleFraming.flatUnknot B →
      A.IsSO3RTValue r a x → B.IsSO3RTValue r a (x / so3Eta r a))
    (huniq : ∀ (N : ClosedOrientedManifold 3) {x y : ℂ},
      N.IsSO3RTInvariant r a x → N.IsSO3RTInvariant r a y → x = y)
    (Q : ℕ → SpatialFramedLink) {j c : ℕ}
    (hj : j + c = Nat.card {v : V // v ∉ I} + Fintype.card (S.Simplex 3))
    (hQ : ∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1)))
    (hhom : ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
      (Q j).IsSurgeryPresentation N'.orientation →
        AreOrientedHomeomorphic N.orientation N'.orientation)
    {x : ℂ} (h0 : (Q 0).IsSO3RTValue r a x) :
    T.so3TuraevViroSum r q = so3Eta r a ^ (T.defectExponent + c - 1) * x := by
  obtain ⟨N, hN⟩ := L.exists_isSurgeryPresentation
  obtain ⟨N', hN'⟩ := (Q j).exists_isSurgeryPresentation
  obtain ⟨G, e⟩ := T
  obtain rfl : G = gluingOfComplex S I := hT
  set T' : GluedTriangulation M := ⟨gluingOfComplex S I, e⟩
  have he : Fintype.card (S.Simplex 1) = Nat.card T'.Edge := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (edgeEquiv S I)).symm
  have ht : Nat.card T'.Tetrahedron = Fintype.card (S.Simplex 3) := Nat.card_eq_fintype_card
  have hv : T'.numInteriorVertices = Nat.card {v : V // v ∉ I} :=
    Nat.card_congr (interiorVertexEquiv hlink)
  have hf : Fintype.card (S.Simplex 2) = 2 * Nat.card T'.Tetrahedron := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (faceEquiv S I)]
    exact TetrahedralGluing.card_face _
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  obtain ⟨D', hD'⟩ := (Q j).exists_representsFramed
  have hself := AreOrientedHomeomorphic.refl N'.orientation
  have hval : D.so3RTValue r a = D'.so3RTValue r a :=
    huniq N' ⟨⟨hr, hodd, ha⟩, L, ⟨N, hN, hhom N N' hN hN'⟩, D, hD, rfl⟩
      ⟨⟨hr, hodd, ha⟩, Q j, ⟨N', hN', hself⟩, D', hD', rfl⟩
  rw [so3TuraevViroSum_eq_of_presentation S lab hr ha hq T' he hf hL hsum hsplit Q hQ h0
    fun y => by rw [hD.isSO3RTValue_iff, hD'.isSO3RTValue_iff, hval]]
  congr 2
  rw [GluedTriangulation.defectExponent, hv, ht]
  have hj' := congrArg (Nat.cast : ℕ → ℤ) hj
  push_cast at hj'
  omega

end RobertsDouble

end Canon

end
