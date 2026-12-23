import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Connected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.SplitUnion

/-!
# The state sum and the double of a connected manifold with boundary

When the chain mail of a complex presents a connected double with split unknots framed zero, the
`SO(3)` state sum of the gluing is the power of `η'_r` with exponent `v + t - e` times the value
`⟨·⟩'_r` of the double.

## Main result

* `Canon.RobertsDouble.so3TuraevViroSum_eq_mul_of_presentation`
* `Canon.RobertsDouble.eq_empty_of_boundary_eq_empty`: without boundary there is no ideal vertex.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.RobertsDouble

open SlicedTangle ChainMail TruncatedGluing

open LinkDiagram (so3Eta)

variable {V : Type} [DecidableEq V] [Fintype V] {S : OrientedSingularManifold V} {I : Set V}
  {M : Type} [TopologicalSpace M] {T : GluedTriangulation M}

/-- If, for every presentation `A` of the connected manifold `D`, the chain mail presents `A`
with `v + t - 1` split unknots framed zero, the state sum is `η'_r ^ (v + t - e)` times the value
of `D`. -/
theorem so3TuraevViroSum_eq_mul_of_presentation {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (hodd : Odd r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (hT : T.toTetrahedralGluing = gluingOfComplex S I)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (hsum : ∀ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m),
      bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
        (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) =
          ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm (a ^ 2) c)
    (D : ClosedOrientedManifold 3)
    (hpres : ∀ (A : SpatialFramedLink) (D' : ClosedOrientedManifold 3),
      A.IsSurgeryPresentation D'.orientation →
      AreOrientedHomeomorphic D'.orientation D.orientation →
      ∃ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m) (L : SpatialFramedLink)
        (Q : ℕ → SpatialFramedLink) (j : ℕ),
        j + 1 = Nat.card {v : V // v ∉ I} + Fintype.card (S.Simplex 3) ∧
        (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
        Q 0 = A ∧ (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
        ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
          (Q j).IsSurgeryPresentation N'.orientation →
            AreOrientedHomeomorphic N.orientation N'.orientation)
    {x : ℂ} (hx : D.IsSO3RTInvariant r a x) :
    T.so3TuraevViroSum r (a ^ 2) = so3Eta r a ^ T.defectExponent * x := by
  obtain ⟨-, A, ⟨D', hD', hDD⟩, hA⟩ := hx
  obtain ⟨m, lab, L, Q, j, hj, hL, h0, hQ, hhom⟩ := hpres A D' hD' hDD
  have h := so3TuraevViroSum_gluingOfComplex hr hodd ha rfl hT hlink hL (hsum m lab)
    (fun h hA => h.isSO3RTValue_flatUnknot hr hodd ha hA) (fun _ _ _ h h' => h.eq h') Q hj hQ hhom
    (h0 ▸ hA)
  simpa using h

/-- A complex whose gluing triangulates a manifold without boundary has no ideal vertex. -/
theorem eq_empty_of_boundary_eq_empty [ChartedSpace (EuclideanHalfSpace 3) M]
    (hT : T.toTetrahedralGluing = gluingOfComplex S I)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    (hb : (𝓡∂ 3).boundary M = ∅) : I = ∅ := by
  have h := T.image_truncationTriangles
  rw [manifoldBoundary_eq_boundary, hb, Set.image_eq_empty] at h
  obtain ⟨G, e⟩ := T
  obtain rfl : G = gluingOfComplex S I := hT
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  obtain ⟨⟨t, c⟩, hc⟩ := Quot.exists_rep ((vertexEquiv (I := I) hlink).symm v)
  have htc : t.1 c = v := by
    rw [← vertexEquiv_vertex (I := I) hlink t c,
      show (gluingOfComplex S I).vertex t c = (vertexEquiv (I := I) hlink).symm v from hc,
      Equiv.apply_symm_apply]
  obtain ⟨w, hw⟩ : ∃ w : Fin 4, w ≠ c := exists_ne c
  let x : Fin 4 → ℝ := fun u => if u = c then 2 / 3 else if u = w then 1 / 3 else 0
  have hx : x ∈ stdSimplex ℝ (Fin 4) := ⟨fun u => by simp only [x]; split_ifs <;> norm_num, by
    rw [Fintype.sum_eq_add c w hw.symm fun u hu => by simp [x, hu.1, hu.2]]
    norm_num [x, hw]⟩
  have hu : ∀ u, x u ≤ 2 / 3 := fun u => by simp only [x]; split_ifs <;> norm_num
  refine (Set.eq_empty_iff_forall_notMem.1 h) _
    ⟨⟨⟨t, ⟨x, hx⟩⟩, fun u _ => hu u⟩, rfl, c, ?_, if_pos rfl⟩
  show t.1 c ∈ I
  rwa [htc]

end Canon.RobertsDouble

end
