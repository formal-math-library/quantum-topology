import Canon.Other.Proofs.Lemmas.HopfAlgebra.HenningsIntegral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.KirbyColour
import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelledNumbering
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouringSumEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.ManifoldInvariance

/-!
# Hennings and Reshetikhin–Turaev values of a semisimple factorizable Hopf algebra

A non-zero left integral `χ` of such an algebra is `c` times the Kirby colour. So one labelled
diagram of a presentation has Hennings value `D (c D) ^ b₁` times the Reshetikhin–Turaev value.

## Main results

* `Canon.SlicedTangle.IsComponentLabelled.hennings_eq_reshetikhinTuraev`
* `Canon.IsFactorizable.hennings_comparison`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

open SlicedTangle FinDimModule BeadCalculus

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- A diagram of a framed link draws it also without its directions and labels. -/
theorem SlicedTangle.representsFramed_forget {κ : Type}
    {d : SlicedTangle κ (NoCoupon κ) [] []} {L : SpatialFramedLink}
    (h : d.linkDiagram.RepresentsFramed L) :
    ((d.colourStrands fun _ => () :
      SlicedTangle Unit (NoCoupon Unit) []
          [])).linkDiagram.toUnorientedDiagram.RepresentsFramed L :=
  ⟨_, UnorientedDiagram.isIso_refl _, fun _ => false,
    h.of_isIso (linkDiagram_colourStrands_isIso (fun _ => ()) d)⟩

/-- A labelled diagram of a framed link has a label for each component. -/
theorem SlicedTangle.IsComponentLabelled.numComponents_eq {m : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hL : d.linkDiagram.RepresentsFramed L) : L.numComponents = m := by
  obtain ⟨M, hM, e, -⟩ := hL
  exact ((hd.1.symm.trans hM.numComponents_eq).trans (Fin.equiv_iff_eq.1 ⟨e⟩)).symm

variable [IsAlgClosed k] [FiniteDimensional k H] [IsSemisimpleRing H]
  (hv : IsRibbonElement R v) (hR : IsFactorizable R) {χ : H →ₗ[k] k}

omit [IsAlgClosed k] [IsSemisimpleRing H] in
include hR in
/-- A non-zero left integral of a factorizable ribbon Hopf algebra is a Hennings integral. -/
theorem IsFactorizable.isHenningsIntegral (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    IsHenningsIntegral hv χ :=
  ⟨hR.isAdInvariant hχ, hχ, isUnit_iff_ne_zero.2 (hv.apply_ne_zero hχ hR hne),
    isUnit_iff_ne_zero.2 (hv.apply_inv_ne_zero hχ hR hne)⟩

omit [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k] in
/-- The twist of a module is the scalar by which the inverse of the ribbon element acts. -/
theorem FinDimModule.action_ribbonInv (X : FinDimModule k H) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    ∀ [HasScalarEnd_o k X],
      X.action ((hv.isUnit.unit⁻¹ : Hˣ) : H) = twistScalar k X • LinearMap.id := by
  intro _
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  exact (congrArg (fun m : X ⟶ X => m.hom.hom.hom)
    (endScalar_smul_id (k := k) (RibbonCategory.twist X).hom)).symm

include hR in
/-- One presentation: the Hennings value of a labelled diagram is `D (c D) ^ β` times the
Reshetikhin–Turaev formula, `c` being the coefficient of the Kirby colour in the integral and `β`
the nullity. -/
theorem SlicedTangle.IsComponentLabelled.hennings_eq_reshetikhinTuraev {m β : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hH : IsHenningsIntegral hv χ) (hne : χ ≠ 0) (L : SpatialFramedLink)
    (hβ : β + (L.sigmaPos + L.sigmaNeg) = m) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    haveI : IsFusionCategory k (FinDimModule k H) := FinDimModule.isFusionCategory
    haveI : Finite (SimpleClass (FinDimModule k H)) := FinDimModule.finite_simpleClass
    ∀ D : k, D ^ 2 = sphericalDim k (FinDimModule k H) →
      adInvariantEvaluation hv χ hH.1
          (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
        henningsNormalisation hv χ L *
          (D * (χ 1 / sphericalDim k (FinDimModule k H) * D) ^ β *
            reshetikhinTuraevFormula k (FinDimModule k H) D L d hd) := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  have := FinDimModule.isFusionCategory (k := k) (H := H)
  have := FinDimModule.finite_simpleClass (k := k) (H := H)
  intro D hD
  obtain ⟨hdim, hχ⟩ := hR.leftIntegral_eq_smul_sum_balancedCharacter hv hH.2.1 hne
  have := hR.isModularCategory hv
  have hgauss := gaussSum_mul_gaussSumInv (k := k) (C := FinDimModule k H)
    (IsModularCategory.isUnit_sMatrix (k := k) (C := FinDimModule k H))
  have hD0 : D ≠ 0 := fun h => hdim (by rw [← hD, h]; simp)
  set c := χ 1 / sphericalDim k (FinDimModule k H) with hc
  set w : H := ((hv.isUnit.unit⁻¹ : Hˣ) : H)
  have hG := (isPivotalElement_balancedElement hv).isGroupLikeElem
  have hμ : ∀ z, χ (HopfAlgebra.antipode k (balancedElement hv) * z) =
      c * ∑ t : SimpleClass (FinDimModule k H), qdim k t.rep * moduleTrace t.rep z := fun z => by
    conv_lhs => rw [hχ]
    simp [balancedCharacter, moduleTrace, ← mul_assoc, hG.mul_antipode_cancel]
  -- the twists
  have hbc : ∀ (z : H) (s : k) (X : FinDimModule k H), X.action z = s • LinearMap.id →
      balancedCharacter hv X z = s * qdim k X := fun z s X h => by
    rw [qdim_eq hv]
    show LinearMap.trace k X (X.action (balancedElement hv * z)) =
      s * LinearMap.trace k X (X.action (balancedElement hv * 1))
    rw [map_mul, mul_one, h]
    show LinearMap.trace k X (X.action (balancedElement hv) ∘ₗ _) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  have hw : χ w = c * gaussSum k (FinDimModule k H) := by
    conv_lhs => rw [hχ]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, gaussSum]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [hbc _ _ _ (action_ribbonInv hv t.rep)]
    ring
  have hθ : ∀ t : SimpleClass (FinDimModule k H),
      t.rep.action v = (twistScalar k t.rep)⁻¹ • LinearMap.id := fun t => by
    have h : t.rep.action v * t.rep.action w = 1 := by
      rw [← map_mul, hv.isUnit.mul_val_inv, map_one]
    rw [action_ribbonInv hv t.rep, mul_smul_comm,
      show t.rep.action v * LinearMap.id = t.rep.action v from mul_one _] at h
    rw [eq_inv_smul_iff₀ (twistScalar_ne_zero (k := k) t.rep), h]
    rfl
  have hv' : χ v = c * gaussSumInv k (FinDimModule k H) := by
    conv_lhs => rw [hχ]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, gaussSumInv]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    rw [hbc _ _ _ (hθ t)]
    ring
  -- the colouring sum
  have hsum : c ^ m * colouringSum k (FinDimModule k H) d hd =
      adInvariantEvaluation hv χ hH.1 d := by
    rw [← hd.pow_mul_sum_eval hv hH.1 (fun t : SimpleClass (FinDimModule k H) => t.rep)
      (fun t => qdim k t.rep) c hμ]
    refine congrArg _ (Finset.sum_congr rfl fun f _ => congrArg _ ?_)
    exact endScalar_unit _
  clear_value c
  set p := gaussSum k (FinDimModule k H)
  set q := gaussSumInv k (FinDimModule k H)
  have hq : q ≠ 0 := fun h => hdim (by rw [← hgauss, h, mul_zero])
  rw [adInvariantEvaluation_colourStrands hv, ← hsum, henningsNormalisation, hw, hv',
    reshetikhinTuraevFormula, zpow_sub₀ (div_ne_zero hq hD0), zpow_natCast, zpow_natCast,
    div_pow, div_pow]
  generalize colouringSum k (FinDimModule k H) d hd = S
  rw [← hβ]
  have hpq : p * q = D * D := by rw [hgauss, ← hD, sq]
  calc _ = c ^ (β + (L.sigmaPos + L.sigmaNeg)) * S *
        ((p * q) ^ L.sigmaPos / (D * D) ^ L.sigmaPos) := by
        rw [hpq, div_self (pow_ne_zero _ (mul_ne_zero hD0 hD0)), mul_one]
    _ = _ := by
        field_simp
        ring

include hR in
/-- The Hennings invariant of a manifold is `a * b ^ β₁` times its Reshetikhin–Turaev
invariant. -/
theorem IsFactorizable.hennings_comparison (hH : IsHenningsIntegral hv χ) (hne : χ ≠ 0) :
    letI := FinDimModule.braidedCategory hv.isUniversalRMatrix
    letI := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
    letI := FinDimModule.ribbonCategory hv
    haveI : IsFusionCategory k (FinDimModule k H) := FinDimModule.isFusionCategory
    haveI : Finite (SimpleClass (FinDimModule k H)) := FinDimModule.finite_simpleClass
    ∃ _ : IsModularCategory k (FinDimModule k H),
      ∀ D : k, D ^ 2 = sphericalDim k (FinDimModule k H) →
        ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ ∀ M : ClosedOrientedManifold 3, ConnectedSpace M.carrier →
          (∃ (N : ClosedOrientedManifold 3) (z x : k),
            AreOrientedHomeomorphic N.orientation M.orientation ∧
            IsHenningsValue hv χ N.orientation z ∧
            IsReshetikhinTuraevValue k (FinDimModule k H) D N.orientation x) ∧
          ∀ z x : k, IsHenningsValue hv χ M.orientation z →
            IsReshetikhinTuraevValue k (FinDimModule k H) D M.orientation x →
              z = a * b ^ (bettiNumber ℚ 1 M.carrier).toNat * x := by
  let := FinDimModule.braidedCategory hv.isUniversalRMatrix
  let := FinDimModule.rigidCategory hv.isUniversalRMatrix.antipode_bijective
  let := FinDimModule.ribbonCategory hv
  have := FinDimModule.isFusionCategory (k := k) (H := H)
  have := FinDimModule.finite_simpleClass (k := k) (H := H)
  refine ⟨hR.isModularCategory hv, fun D hD => ?_⟩
  obtain ⟨hdim, hχeq⟩ := hR.leftIntegral_eq_smul_sum_balancedCharacter hv hH.2.1 hne
  have hD0 : D ≠ 0 := fun h => hdim (by rw [← hD, h]; simp)
  have hc : χ 1 / sphericalDim k (FinDimModule k H) ≠ 0 := fun h => hne (by
    rw [hχeq, h, zero_smul])
  refine ⟨D, χ 1 / sphericalDim k (FinDimModule k H) * D, hD0, mul_ne_zero hc hD0,
    fun M hM => ⟨?_, fun z x hz hx => ?_⟩⟩
  · obtain ⟨L, N, hL, hNM⟩ := M.exists_isPresentedBy
    obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
    have e := hd.isComponentLabelled.hennings_eq_reshetikhinTuraev hv hR hH hne L
      hL.toNat_bettiNumber_add_sigma D hD
    exact ⟨N, _, _, hNM, ⟨hH, L, _, hL, representsFramed_forget hd.representsFramed, e⟩,
      ⟨hD, L, _, d, hd.isComponentLabelled, hL, hd.representsFramed, rfl⟩⟩
  · obtain ⟨_, L, d, hL, hdL, ez⟩ := hz
    obtain ⟨-, L', m, d', hd', hL', hdL', rfl⟩ := hx
    have hM' : ∀ {K : SpatialFramedLink}, K.IsSurgeryPresentation M.orientation →
        M.IsPresentedBy K := fun h => ⟨M, h, AreOrientedHomeomorphic.refl _⟩
    have hk := ClosedOrientedManifold.henningsEvaluation_eq hH (hM' hL)
      (hM' hL') hdL (representsFramed_forget hdL')
    have hm : (bettiNumber ℚ 1 M.carrier).toNat + (L'.sigmaPos + L'.sigmaNeg) = m :=
      hL'.toNat_bettiNumber_add_sigma.trans (hd'.numComponents_eq hdL')
    rw [hd'.hennings_eq_reshetikhinTuraev hv hR hH hne L' hm D hD, ez] at hk
    have hn : ∀ K : SpatialFramedLink, henningsNormalisation hv χ K ≠ 0 := fun K =>
      mul_ne_zero (pow_ne_zero _ hH.2.2.2.ne_zero) (pow_ne_zero _ hH.2.2.1.ne_zero)
    exact mul_left_cancel₀ (mul_ne_zero (hn L) (hn L')) (by linear_combination hk)

end Canon

end
