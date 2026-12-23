import Canon.Other.Proofs.Lemmas.HopfAlgebra.HenningsIntegral
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationKirby
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.SlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsAlgorithm
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The Hennings invariant of a closed manifold

Band slides keep the evaluation and, by Kirby's theorem, the presentations of one manifold are
Kirby equivalent. So the normalised evaluation, and with it that of the Hennings algorithm, is
one number for each manifold.

## Main results

* `Canon.IsHenningsValue.unique`: a manifold has at most one Hennings value.
* `Canon.IsHenningsValue.exists_of_connectedSpace`
* `Canon.ClosedOrientedManifold.henningsEvaluation_eq`
* `Canon.ClosedOrientedManifold.henningsAlgorithm_eq`
* `Canon.IsRightIntegral.henningsAlgorithm_invariant`
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff

namespace Canon

open SlicedTangle HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H}

omit [FiniteDimensional k H] in
/-- A framed link has a value of the Hennings algorithm with a right integral. -/
theorem IsRightIntegral.exists_isHenningsAlgorithmValue {lam : H →ₗ[k] k}
    (hlam : IsRightIntegral lam) (hv : IsRibbonElement R v) (L : SpatialFramedLink) :
    ∃ t, IsHenningsAlgorithmValue hv lam L t :=
  let ⟨_, T, hT⟩ := L.exists_bottomTangle
  ⟨_, hlam, T.framedClosure 0, fun _ => 0, hT, rfl⟩

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L L' : SpatialFramedLink}

/-- Diagrams of two presentations of one manifold have one normalised evaluation. -/
theorem henningsEvaluation_eq {hv : IsRibbonElement R v} {χ : H →ₗ[k] k}
    (hχ : IsHenningsIntegral hv χ)
    (h : M.IsPresentedBy L) (h' : M.IsPresentedBy L')
    {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.linkDiagram.toUnorientedDiagram.RepresentsFramed L)
    (hd' : d'.linkDiagram.toUnorientedDiagram.RepresentsFramed L') :
    adInvariantEvaluation hv χ hχ.1 d * henningsNormalisation hv χ L' =
      adInvariantEvaluation hv χ hχ.1 d' * henningsNormalisation hv χ L :=
  (h.isKirbyEquivalent h').henningsEvaluation_eq_of_slide hχ
    (fun _ _ hAB _ _ => hAB.adInvariantEvaluation_eq hχ.2.1 hχ.1) hd hd'

/-- The normalised number of the Hennings algorithm is one for all presentations of a
manifold. -/
theorem henningsAlgorithm_eq (hv : IsRibbonElement R v) {lam : H →ₗ[k] k}
    (hlam : IsRightIntegral lam) (hv₀ : lam v * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0)
    (h : M.IsPresentedBy L) (h' : M.IsPresentedBy L') {t t' : k}
    (ht : IsHenningsAlgorithmValue hv lam L t) (ht' : IsHenningsAlgorithmValue hv lam L' t') :
    lam v ^ (-(L.sigmaPos : ℤ)) * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ (-(L.sigmaNeg : ℤ)) * t =
      lam v ^ (-(L'.sigmaPos : ℤ)) * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ (-(L'.sigmaNeg : ℤ)) *
        t' := by
  have hχ := hlam.isHenningsIntegral_reverse hv hv₀
  obtain ⟨d, hd, rfl⟩ := ((isHenningsAlgorithmValue_iff hv hχ.1 L t).1 ht).2
  obtain ⟨d', hd', rfl⟩ := ((isHenningsAlgorithmValue_iff hv hχ.1 L' t').1 ht').2
  have e := henningsEvaluation_eq hχ h h' hd hd'
  rw [henningsNormalisation_reverse hv, henningsNormalisation_reverse hv] at e
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hv₀
  simp only [zpow_neg, zpow_natCast]
  field_simp
  linear_combination e

end ClosedOrientedManifold

section HenningsValue

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {hv : IsRibbonElement R v} {χ : H →ₗ[k] k} {z z' : k}

/-- Orientation-preservingly homeomorphic manifolds have equal Hennings values. -/
theorem IsHenningsValue.eq_of_areOrientedHomeomorphic (h : IsHenningsValue hv χ o z)
    (h' : IsHenningsValue hv χ o' z') (e : AreOrientedHomeomorphic o o') : z = z' := by
  obtain ⟨hχ, L, d, hL, hd, ez⟩ := h
  obtain ⟨_, L', d', hL', hd', ez'⟩ := h'
  obtain ⟨P, hP⟩ := L.exists_isSurgeryPresentation
  obtain ⟨Q, hQ⟩ := L'.exists_isSurgeryPresentation
  have he : AreOrientedHomeomorphic P.orientation Q.orientation :=
    (hP.areOrientedHomeomorphic hL).trans (e.trans (hL'.areOrientedHomeomorphic hQ))
  have hk := ((hP.areOrientedHomeomorphic_iff_isKirbyEquivalent hQ).1
    he).henningsEvaluation_eq_of_slide hχ
      (fun _ _ hAB _ _ => hAB.adInvariantEvaluation_eq hχ.2.1 hχ.1) hd hd'
  rw [ez, ez'] at hk
  have hne : ∀ K : SpatialFramedLink, henningsNormalisation hv χ K ≠ 0 := fun K =>
    mul_ne_zero (pow_ne_zero _ hχ.2.2.2.ne_zero) (pow_ne_zero _ hχ.2.2.1.ne_zero)
  exact mul_left_cancel₀ (mul_ne_zero (hne L) (hne L')) (by linear_combination hk)

/-- A manifold has at most one Hennings value. -/
theorem IsHenningsValue.unique (h : IsHenningsValue hv χ o z) (h' : IsHenningsValue hv χ o z') :
    z = z' :=
  h.eq_of_areOrientedHomeomorphic h' (AreOrientedHomeomorphic.refl o)

omit [FiniteDimensional k H] in
/-- A connected closed oriented manifold has a Hennings value. -/
theorem IsHenningsValue.exists_of_connectedSpace (hχ : IsHenningsIntegral hv χ)
    (P : ClosedOrientedManifold 3) [ConnectedSpace P.carrier] :
    ∃ z, IsHenningsValue hv χ P.orientation z := by
  obtain ⟨L, Q, hQ, e⟩ := P.exists_isPresentedBy
  obtain ⟨f, hf⟩ := e.exists_diffeomorph
  obtain ⟨n, T, hT⟩ := L.exists_bottomTangle
  exact ⟨_, hχ, L, T.framedClosure 0, hQ.map_diffeomorph f hf, hT,
    (mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hχ.2.2.2.ne_zero)
      (pow_ne_zero _ hχ.2.2.1.ne_zero))).symm⟩

end HenningsValue

/-- `Z_λ` is an invariant of closed connected oriented manifolds. -/
theorem IsRightIntegral.henningsAlgorithm_invariant {lam : H →ₗ[k] k} (hlam : IsRightIntegral lam)
    (hv : IsRibbonElement R v)
    (hv₀ : lam v * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ≠ 0) :
    let Z : SpatialFramedLink → k → k := fun L t =>
      lam v ^ (-(L.sigmaPos : ℤ)) * lam ((hv.isUnit.unit⁻¹ : Hˣ) : H) ^ (-(L.sigmaNeg : ℤ)) * t
    ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      (∃ L : SpatialFramedLink, M.IsPresentedBy L) ∧
      (∀ L : SpatialFramedLink, M.IsPresentedBy L →
        ∃ t, IsHenningsAlgorithmValue hv lam L t) ∧
      ∀ (L L' : SpatialFramedLink) (t t' : k), M.IsPresentedBy L → M.IsPresentedBy L' →
        IsHenningsAlgorithmValue hv lam L t → IsHenningsAlgorithmValue hv lam L' t' →
          Z L t = Z L' t' := by
  intro Z M hM
  exact ⟨M.exists_isPresentedBy, fun L _ => hlam.exists_isHenningsAlgorithmValue hv L,
    fun L L' t t' h h' ht ht' =>
      ClosedOrientedManifold.henningsAlgorithm_eq hv hlam hv₀ h h' ht ht'⟩

end Canon

end
