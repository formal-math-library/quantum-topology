import Canon.Other.Proofs.Lemmas.Manifold.SumOrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.ClosedPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Connected
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.ManifoldInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SO3.SplitUnion

/-!
# The state sum of a closed connected manifold and the invariant of its double

The double of a connected manifold without boundary is the manifold and its reverse, and the chain
mail of an ordered complex triangulating it presents the two of them and split unknots framed
zero. So the state sum of this triangulation is `η'_r ^ (v + t - e)` times the value of the double.

## Main results

* `Canon.RobertsDouble.so3TuraevViroSum_eq_of_boundary_empty`
-/

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

open LinkDiagram (so3Eta so3Eta_ne_zero_of_odd)

/-- A connected closed manifold has a surgery presentation. -/
theorem ClosedOrientedManifold.exists_isSurgeryPresentation_of_connected
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ L : SpatialFramedLink, L.IsSurgeryPresentation M.orientation := by
  obtain ⟨L, N, hL, hN⟩ := M.exists_isPresentedBy
  obtain ⟨f, hf⟩ := hN.exists_diffeomorph
  exact ⟨L, hL.map_diffeomorph f hf⟩

namespace RobertsDouble

open SlicedTangle ChainMail TruncatedGluing

/-- **The closed connected case.** Let `M` be connected with empty boundary and let `D` be a
double of it. If the bracket of the chain mail of an ordered complex without ideal vertices is
the spin network sum of a triangulation of `M` by it, the state sum of this triangulation is
`η'_r ^ (v + t - e)` times the value of `D`. -/
theorem so3TuraevViroSum_eq_of_boundary_empty {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : ManifoldOrientation (𝓡∂ 3) M} {D : ClosedOrientedManifold 3}
    (hD : IsDouble o D.orientation) (hb : (𝓡∂ 3).boundary M = ∅)
    {n : ℕ} {S : OrientedSingularManifold (Fin n)}
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    {T : GluedTriangulation M} (hT : T.toTetrahedralGluing = gluingOfComplex S ∅)
    {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r) (hodd : Odd r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (hsum : ∀ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m) (L : SpatialFramedLink),
      (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L →
      bracketEval a ((word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
          SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.evenKirbyBracket r) *
        (so3Eta r a ^ 2) ^ Fintype.card (S.Simplex 2) =
          ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm (a ^ 2) c)
    {x : ℂ} (hx : D.IsMultiplicativeSO3RTInvariant r a x) :
    T.so3TuraevViroSum r (a ^ 2) = so3Eta r a ^ T.defectExponent * x := by
  obtain ⟨i, j, hD⟩ := hD
  have e : Space S ≃ₜ M :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (Set.eq_univ_of_forall
      fun _ _ h => absurd h (Set.notMem_empty _)).symm)).trans
      ((gluedHomeomorph (I := ∅) hlink).symm.trans (hT ▸ T.homeomorph))
  obtain ⟨U, V, hU, hV, hUV, hUc, hVc, hneg, hpres⟩ :=
    hD.exists_chainMail_presentation_of_boundary_empty hb S e
  obtain ⟨A, hA⟩ := (D.part U hU).exists_isSurgeryPresentation_of_connected
  have : ConnectedSpace (D.part U hU).reverse.carrier := hUc
  obtain ⟨B, hB⟩ := (D.part U hU).reverse.exists_isSurgeryPresentation_of_connected
  obtain ⟨dA, hdA⟩ := A.exists_representsFramed
  obtain ⟨dB, hdB⟩ := B.exists_representsFramed
  set x₁ := dA.so3RTValue r a
  set x₂ := dB.so3RTValue r a
  have h₁ : A.IsSO3RTValue r a x₁ := ⟨dA, hdA, rfl⟩
  have h₂ : B.IsSO3RTValue r a x₂ := ⟨dB, hdB, rfl⟩
  obtain ⟨m, lab, L, Q, k, hk, hL, hQ0, hQ, hhom⟩ := hpres hA hB
  obtain ⟨f, -, hf⟩ := D.exists_diffeomorph_parts hU hV hUV
  have hx' : x = x₁ * x₂ := by
    refine (D.existsUnique_isMultiplicativeSO3RTInvariant hr hodd ha).unique hx
      ⟨⟨hr, hodd, ha⟩, 2, ![D.part U hU, D.part V hV], ![x₁, x₂], ?_, ?_, by simp⟩
    · refine AreOrientedHomeomorphic.trans ?_ ⟨f.toHomeomorph,
        isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp)) hf⟩
      have key : ∀ P : ClosedOrientedManifold 3,
          P = (D.part U hU).disjointUnion ((D.part V hV).disjointUnion (.empty 3)) →
            AreOrientedHomeomorphic P.orientation
              ((D.part U hU).disjointUnion (D.part V hV)).orientation := by
        rintro _ rfl
        exact (AreOrientedHomeomorphic.refl (D.part U hU).orientation).disjointUnion
          (AreOrientedHomeomorphic.disjointUnion_empty (D.part V hV))
      exact key _ (by simp)
    · refine Fin.forall_fin_two.2 ⟨⟨⟨hr, hodd, ha⟩, A, ⟨_, hA, .refl _⟩, h₁⟩, ?_⟩
      exact ⟨⟨hr, hodd, ha⟩, B, ⟨_, hB, hneg⟩, h₂⟩
  rw [so3TuraevViroSum_gluingOfComplex hr hodd ha rfl hT hlink hL (hsum m lab L hL)
    (fun h => h.isSO3RTValue_flatUnknot hr hodd ha) (fun _ _ _ h h' => h.eq h') Q (c := 2) ?_ hQ
    hhom (hQ0.isSO3RTValue hr hodd ha h₁ h₂), hx', ← mul_div_assoc,
    show T.defectExponent + (2 : ℕ) - 1 = T.defectExponent + 1 by push_cast; ring,
    zpow_add₀ (so3Eta_ne_zero_of_odd hr hodd ha), zpow_one]
  · field_simp [so3Eta_ne_zero_of_odd hr hodd ha]
  · rw [hk, Kuperberg.card_simplex_zero]
    simp

end RobertsDouble

end Canon

end
