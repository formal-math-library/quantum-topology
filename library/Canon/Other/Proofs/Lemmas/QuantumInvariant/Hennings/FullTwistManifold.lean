import Canon.Other.Proofs.Lemmas.HopfAlgebra.ClaspMap
import Canon.Other.Proofs.Lemmas.HopfAlgebra.IntegralExistence
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FullTwistValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.ManifoldInvariance
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.SphereOrientation
import Canon.Other.Proofs.QuantumInvariant.Hennings.FullTwist

/-!
# The Hennings invariant by full twist forms

An ad-invariant functional gives the closure of a bottom tangle with framings what it gives the
bottom tangle with the powers of the ribbon element, so the number of a presentation by a bottom
tangle is the normalised evaluation of its closure. By Kirby's theorem that number is one
for each manifold, and on algebraically split presentations with framings `±1` it is the number
of the full twist forms.

## Main results

* `Canon.henningsPresentationValue_mul_henningsNormalisation`
* `Canon.IsFactorizable.fullTwist_hennings`
* `Canon.IsFullTwistInvariant.unique`: with a factorizable structure a homology sphere has at
  most one number of full twist forms.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace Canon

open SlicedTangle

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- The number of a presentation by a bottom tangle is the evaluation of its closure over the
normalising factor. -/
theorem henningsPresentationValue_mul_henningsNormalisation {hv : IsRibbonElement R v}
    {χ : H →ₗ[k] k} (hχ : IsHenningsIntegral hv χ) {n : ℕ} (T : BottomTangleDiagram n)
    (f : Fin n → ℤ) (L : SpatialFramedLink) :
    henningsPresentationValue hv χ T f L * henningsNormalisation hv χ L =
      adInvariantEvaluation hv χ hχ.1 (T.framedClosure f) := by
  have e : tensorFunctional (fun _ : Fin n => χ) (PiTensorProduct.map
      (fun i => LinearMap.mulLeft k (ribbonPower hv (-f i))) (universalInvariant hv T)) =
      adInvariantEvaluation hv χ hχ.1 (T.framedClosure f) := by
    rw [T.adInvariantEvaluation_framedClosure hv hχ.1 f]
    refine (LinearMap.comp_apply _ _ _).symm.trans
      (LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)) _)
    simp [tensorFunctional, ribbonPower]
  have hp : ribbonPower hv (-1) = ((hv.isUnit.unit⁻¹ : Hˣ) : H) := by simp [ribbonPower]
  have hm : ribbonPower hv 1 = v := by simp [ribbonPower]
  rw [henningsPresentationValue, henningsTangleValue, e, henningsNormalisation, hp, hm]
  have h1 := pow_ne_zero L.sigmaPos hχ.2.2.2.ne_zero
  have h2 := pow_ne_zero L.sigmaNeg hχ.2.2.1.ne_zero
  simp only [zpow_neg, zpow_natCast]
  field_simp

variable [FiniteDimensional k H]

/-- The numbers of two presentations of one manifold by bottom tangles are equal. -/
theorem IsHenningsTangleInvariant.unique {hv : IsRibbonElement R v}
    {χ : H →ₗ[k] k} (hχ : IsHenningsIntegral hv χ)
    {M : ClosedOrientedManifold 3} {z z' : k} (h : IsHenningsTangleInvariant hv χ M z)
    (h' : IsHenningsTangleInvariant hv χ M z') : z = z' := by
  obtain ⟨-, n, T, f, L, -, hd, hM, rfl⟩ := h
  obtain ⟨-, n', T', f', L', -, hd', hM', rfl⟩ := h'
  have e := ClosedOrientedManifold.henningsEvaluation_eq hχ hM hM' hd hd'
  rw [← henningsPresentationValue_mul_henningsNormalisation hχ T f L,
    ← henningsPresentationValue_mul_henningsNormalisation hχ T' f' L'] at e
  have hne : ∀ K : SpatialFramedLink, henningsNormalisation hv χ K ≠ 0 := fun K =>
    mul_ne_zero (pow_ne_zero _ hχ.2.2.2.ne_zero) (pow_ne_zero _ hχ.2.2.1.ne_zero)
  refine mul_right_cancel₀ (mul_ne_zero (hne L) (hne L')) ?_
  linear_combination e

omit [FiniteDimensional k H] in
/-- A manifold homeomorphic to the three-sphere, orientations kept, has the Hennings number `1`. -/
theorem isHenningsTangleInvariant_one {hv : IsRibbonElement R v} {χ : H →ₗ[k] k}
    (hχ : IsHenningsIntegral hv χ) {M : ClosedOrientedManifold 3}
    (hM : AreOrientedHomeomorphic (M := SphereThree) (ManifoldOrientation.sphere 3)
      M.orientation) :
    IsHenningsTangleInvariant hv χ M 1 := by
  let L : SpatialFramedLink := ⟨Link.unlink 0, fun i => i.elim0, fun i => i.elim0⟩
  let T : BottomTangleDiagram 0 := ⟨⟨[], rfl⟩, by decide, by decide⟩
  have h0 : (T.framedClosure 0).linkDiagram.toUnorientedDiagram.RepresentsFramed L :=
    ⟨LinkDiagram.circles 0, ⟨rfl, Equiv.refl _, fun _ => false, fun x => x.1.elim0⟩,
      fun _ => false, _, KnotExample.circles_isProjectionOf_unlink 0,
      ⟨Equiv.refl _, .refl, fun _ => .id, fun i => i.elim0, fun i => i.elim0⟩⟩
  have hσ : L.sigmaPos = 0 ∧ L.sigmaNeg = 0 := by
    have hr := QuadraticForm.sigPos_add_sigNeg_add_radical
      (Q := IntegralForm.realForm L.linkingMatrix)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    have : L.numComponents = 0 := rfl
    unfold SpatialFramedLink.sigmaPos SpatialFramedLink.sigmaNeg
    omega
  refine ⟨hχ, 0, T, 0, L, ⟨L, fun i => i.elim0, h0⟩, h0, ?_, ?_⟩
  · exact ⟨orientedSphereThree,
      SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero rfl, hM⟩
  · rw [henningsPresentationValue, henningsTangleValue, hσ.1, hσ.2,
      universalInvariant_of_slices_nil hv T rfl, PiTensorProduct.map_tprod]
    simp [tensorFunctional]

/-- **The Hennings invariant by full twist forms.** The numbers of the full twist forms and of
the integral are invariants, equal on homology spheres. -/
theorem IsFactorizable.fullTwist_hennings (hR : IsFactorizable R) {r : H}
    (hr : IsRibbonElement R r) {lam : H →ₗ[k] k} (hlam : IsLeftIntegral lam) (hne : lam ≠ 0) :
    let r' : H := ((hr.isUnit.unit⁻¹ : Hˣ) : H)
    (lam r ≠ 0 ∧ lam r' ≠ 0) ∧
    Function.Bijective (claspMap R) ∧
    (∀ Tp Tm : H →ₗ[k] k, claspMap R Tp = r → claspMap R Tm = r' →
      IsFullTwistForms hr Tp Tm ∧
        ∀ M : ClosedOrientedManifold 3, IsIntegralHomologySphere M.carrier →
          (∃! x : k, IsFullTwistInvariant hr Tp Tm M x) ∧
            ∀ x : k, IsFullTwistInvariant hr Tp Tm M x ↔
              IsHenningsTangleInvariant hr lam M x) ∧
    (∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
      ∃! z : k, IsHenningsTangleInvariant hr lam M z) ∧
    ∀ M : ClosedOrientedManifold 3,
      AreOrientedHomeomorphic (M := SphereThree) (ManifoldOrientation.sphere 3) M.orientation →
        IsHenningsTangleInvariant hr lam M 1 := by
  intro r'
  have hp := hr.apply_ne_zero hlam hR hne
  have hm := hr.apply_inv_ne_zero hlam hR hne
  have hχ : IsHenningsIntegral hr lam := ⟨hR.isAdInvariant hlam, hlam, hp.isUnit, hm.isUnit⟩
  have huniq : ∀ (M : ClosedOrientedManifold 3) (z z' : k), IsHenningsTangleInvariant hr lam M z →
      IsHenningsTangleInvariant hr lam M z' → z = z' := fun M z z' h h' =>
    h.unique hχ h'
  have hclasp : ⇑(claspMap R) = fun f => drinfeldMap R (f ∘ₗ antipode k) :=
    funext (claspMap_eq_drinfeldMap R)
  refine ⟨⟨hp, hm⟩, by rw [hclasp]; exact bijective_drinfeldMap_comp_antipode hR,
    fun Tp Tm hTp hTm => ?_, fun M hM => ?_, fun M hM => isHenningsTangleInvariant_one hχ hM⟩
  · rw [claspMap_eq_drinfeldMap] at hTp hTm
    obtain ⟨ep, em, hforms⟩ := eq_and_isFullTwistForms_of_clasp hr hR hlam hne hTp hTm
    refine ⟨hforms, fun M hM => ?_⟩
    have hto : ∀ x, IsFullTwistInvariant hr Tp Tm M x → IsHenningsTangleInvariant hr lam M x := by
      rintro x ⟨-, n, T, ε, L, hT, -, hL, rfl⟩
      obtain ⟨hε, ⟨L₀, hL₀, h₀⟩, hεL⟩ := hT
      obtain ⟨hs, hn⟩ : L.sigmaPos = (Finset.univ.filter fun i => ε i = 1).card ∧
          L.sigmaNeg = (Finset.univ.filter fun i => ε i = -1).card := by
        obtain ⟨hs, hn⟩ := BottomTangleDiagram.sigmaPos_sigmaNeg_eq h₀ hL₀ hεL
        constructor
        · rw [hs]; congr 1; ext i; rcases hε i with h | h <;> simp [h]
        · rw [hn]; congr 1; ext i; rcases hε i with h | h <;> simp [h]
      refine ⟨hχ, n, T, ε, L, ⟨L₀, fun i => ?_, h₀⟩, hεL, hL, ?_⟩
      · simpa [SpatialFramedLink.linkingMatrix] using congrFun₂ hL₀ i i
      · rw [henningsPresentationValue, hs, hn, ep, em,
          fullTwistValue_eq_henningsTangleValue hr lam T hε]
    obtain ⟨L, w, hw, hdiag, hL⟩ := ClosedOrientedManifold.exists_isPresentedBy_diagonal_units hM
    obtain ⟨n, T, ε, hT⟩ := L.exists_isFramedPresentation hw hdiag
    have hsplit : ∀ i j, i ≠ j → L.linkingMatrix i j = 0 := fun i j hij =>
      (congrFun₂ hdiag i j).trans (Matrix.diagonal_apply_ne w hij)
    have hx : IsFullTwistInvariant hr Tp Tm M (fullTwistValue hr Tp Tm T ε) :=
      ⟨hforms, n, T, ε, L, hT, hsplit, hL, rfl⟩
    refine ⟨⟨_, hx, fun y hy => huniq M _ _ (hto y hy) (hto _ hx)⟩, fun x => ⟨hto x, fun h => ?_⟩⟩
    rwa [huniq M x _ h (hto _ hx)]
  · obtain ⟨L, hL⟩ := M.exists_isPresentedBy
    obtain ⟨n, T, e, L₀, -, hzero, h₀, hf⟩ := L.exists_bottomTangle_framings
    exact ⟨_, ⟨hχ, n, T, _, L, ⟨L₀, hzero, h₀⟩, hf, hL, rfl⟩, fun y hy =>
      huniq M _ _ hy ⟨hχ, n, T, _, L, ⟨L₀, hzero, h₀⟩, hf, hL, rfl⟩⟩

/-- With a factorizable structure an integral homology sphere has at most one number of full
twist forms. -/
theorem IsFullTwistInvariant.unique {hv : IsRibbonElement R v} (hR : IsFactorizable R)
    {Tp Tm : H →ₗ[k] k} {M : ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere M.carrier) {x y : k}
    (hx : IsFullTwistInvariant hv Tp Tm M x) (hy : IsFullTwistInvariant hv Tp Tm M y) : x = y := by
  obtain ⟨P⟩ := IntegralPair.nonempty (k := k) (H := H)
  have hne : P.integral ∘ₗ antipode k ≠ 0 := fun h => by
    obtain ⟨e, he⟩ := (antipode_bijective (k := k) (H := H)).2 P.cointegral
    have := LinearMap.congr_fun h e
    simp [he, P.integral_cointegral] at this
  obtain ⟨-, -, hp, hm⟩ := (isFullTwistForms_iff hv).1 hx.1
  rw [← claspMap_eq_drinfeldMap] at hp hm
  obtain ⟨-, -, hforms, -⟩ := hR.fullTwist_hennings hv P.isRightIntegral_integral.comp_antipode hne
  exact ((hforms Tp Tm hp hm).2 M hM).1.unique hx hy

end Canon

end
