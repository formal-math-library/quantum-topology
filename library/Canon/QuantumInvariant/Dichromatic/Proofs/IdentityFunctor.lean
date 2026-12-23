/-
The dichromatic invariant of an identity functor sees the signature and the Euler characteristic
and nothing else.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Boundary
import Canon.Bridge.Proofs.Kirby.Dotted.Signature
import Canon.QuantumInvariant.Broda.Proofs.Assembly
import Canon.QuantumInvariant.Dichromatic.Proofs.Identity
import Canon.QuantumInvariant.Dichromatic.Proofs.IdentityFunctor.KirbyNumber
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Premodular

/-!
# The identity functor of an arbitrary ribbon fusion category

Every component of a dotted link carries the Kirby colour when the functor is the identity, so
the invariant is read off the boundary of the two-handlebody, which is surgery on a zero-framed
unlink.  With `d` the dimension, `p⁺`, `p⁻` the Gauss sums and `D² = p⁺ p⁻` it is
`(d / D) ^ (2 - χ) * (D / p⁻) ^ σ`, the category being modular or not.  Hence no category separates two manifolds of equal signature and Euler characteristic by
this invariant; the separation needs a full inclusion into a modular category instead.

## Main results

* `Dichromatic.isInvariant_id_eq_zpow`: the value.
* `Dichromatic.isInvariant_id_eq_of_signature_eq_of_eulerCharacteristic_eq`: the value is the
  same on two manifolds with one signature and one Euler characteristic.
* `Dichromatic.not_exists_isInvariant_id_ne`: no category separates by it.
-/

universe w v u

noncomputable section

namespace Dichromatic

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev
open scoped Manifold ContDiff

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The product of the Gauss sums is the dimension times that of the transparent part of the
Kirby colour, and neither is zero, when the transparent twists are trivial. -/
theorem gaussSum_mul_eq_premodularDim_mul_transparentDim_id [CharZero k] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsPremodular k θ) (hθ : ∀ Y : C, mugerCenter C Y → θ.hom.app Y = 𝟙 Y) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ * transparentDim k θ (𝟭 C) ∧
      gaussSum k θ 1 ≠ 0 ∧ gaussSum k θ (-1) ≠ 0 := by
  classical
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := hC.1
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let R : RightRigidCategory C := inferInstance
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := toOtherRibbonCategory θ hC.2
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have hS : ∀ X : C, Simple X → IsSimpleObject k X := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (hS s.rep inferInstance)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass C) := Fintype.ofEquiv _ otherSimpleClassEquiv
  have hdim : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X := fun X =>
    hC.2.scalarDim_twistPivotal k X
  have hsplit : ∀ (X : C), Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    ((hS X hX).exists_smul_id_eq f).imp fun _ h => h.symm
  have hT : transparentDim k θ (𝟭 C) =
      ∑ s : Canon.SimpleClass C with Canon.muegerCentre C s.rep, Canon.qdim k s.rep ^ 2 := by
    rw [transparentDim, finsum_eq_sum_of_fintype, Finset.sum_filter]
    refine (Fintype.sum_equiv otherSimpleClassEquiv _ _ fun s => ?_).symm
    rw [transparentPart, qdim_eq_ribbonScalarDim k hC.2, out_otherSimpleClassEquiv, imageKirbyColour,
      finsum_eq_single _ (otherSimpleClassEquiv s) fun b hb => by
        rw [Functor.id_obj, SimpleClass.finrank_hom_out k hsplit, if_neg (Ne.symm hb),
          Nat.cast_zero, mul_zero],
      Functor.id_obj, SimpleClass.finrank_hom_out k hsplit, if_pos rfl, Nat.cast_one, mul_one, hdim,
      out_otherSimpleClassEquiv, ite_mul, zero_mul, sq]
    exact if_congr Iff.rfl rfl rfl
  obtain ⟨hp, hq⟩ := HandleCalculus.gaussSum_ne_zero_of_transparent hC fun Y _ hY => hθ Y hY
  rw [otherGaussSum_eq k hC.2 hC] at hp
  rw [otherGaussSumInv_eq k hC.2 hC] at hq
  refine ⟨?_, hp, hq⟩
  rw [← otherGaussSum_eq k hC.2 hC, ← otherGaussSumInv_eq k hC.2 hC,
    ← otherSphericalDim_eq k hC.2 hC, hT]
  refine HandleCalculus.gaussSum_mul_gaussSumInv_of_transparent k fun s hs => ?_
  rw [Canon.twistScalar, show (Canon.RibbonCategory.twist s.rep).hom = θ.hom.app s.rep from rfl,
    hθ s.rep hs, Canon.endScalar_id]

/-- **The value of the dichromatic invariant of an identity functor**: for `D² = p⁺ p⁻` it is
`(dim / D) ^ (2 - χ) * (D / p⁻) ^ σ`.

Route: every component carries the Kirby colour (`Dichromatic.kirbyEvaluation_id`), surgery on
the whole link is surgery on a zero-framed unlink
(`Kirby.IsDottedPresentation.exists_unlink_surgery`), and the weighted sum follows Kirby moves
(`Dichromatic.IdentityFunctor.colouringSum_eq_of_unlink_surgery`). -/
theorem isInvariant_id_eq_zpow [CharZero k] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ) {D : k}
    (hD : D ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1))
    {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] {o : Manifold.Orientation (𝓡 4) W} {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) {z : k}
    (hz : letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      IsInvariant k θ (𝟭 C) W o z) :
    z = (premodularDim k θ / D) ^ (2 - AlgebraicTopology.eulerCharacteristic W) *
      (D / gaussSum k θ (-1)) ^ s := by
  classical
  let : PivotalCategoryB C := twistPivotal θ hC.2.1
  obtain ⟨-, -, -, -, hθ, -, -, -, hd0, hT0, -, n, w, m, L, e, d, he, hP, i₁, i₂, hb, rfl⟩ := hz
  obtain rfl := Subsingleton.elim i₁ i₂
  obtain ⟨hprod, hp, hq⟩ := gaussSum_mul_eq_premodularDim_mul_transparentDim_id θ hC hθ
  have hD0 : D ≠ 0 := fun h0 => mul_ne_zero hp hq (by rw [← hD, h0, zero_pow two_ne_zero])
  have := hC.1
  have hdim : ∀ X : C, PivotalCategoryB.scalarDim k X = ribbonScalarDim k θ X := fun X =>
    hC.2.scalarDim_twistPivotal k X
  have hkd : kirbyDim k C = premodularDim k θ := by
    rw [kirbyDim, premodularDim, if_pos hC, premodularDimAux]
    exact finsum_congr fun a => by rw [hdim]
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  let R : RightRigidCategory C := inferInstance
  let _ : RigidCategory C :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := toOtherRibbonCategory θ hC.2
  have : Canon.IsFusionCategory k C := IsFusion.toOtherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (IsLocallyFinite.bijective_algebraMap_end k s.rep)
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨U, N, hU, hU0, hUN, hLN, hχ⟩ := hP.exists_unlink_surgery
  obtain ⟨F, hF, hFN⟩ := Broda.exists_isFramedClosure_isSurgeryPresentation he hLN
  obtain ⟨dF, hdF⟩ := F.exists_isNumberedDiagram
  have hσ : s = (F.sigmaPos : ℤ) - F.sigmaNeg := by
    have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    rw [(Manifold.existsUnique_isSignature (k := 1) hdim4 o).unique hs hP.isSignature,
      ← Braid.signature_eq_sigmaPos_sub_sigmaNeg hF, braidClosureValue.signature, Matrix.signature,
      he.posInertia_linkingMatrix, he.negInertia_linkingMatrix]
  have hcount : F.numComponents = d.ncard + dᶜ.ncard := by
    rw [← card_component_eq_numComponents w hF,
      ← Fintype.card_congr (Equiv.ofBijective e he.bijective), Fintype.card_fin,
      Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := IdentityFunctor.colouringSum_eq_of_unlink_surgery (k := k) (C := C) (D := D)
    (by rw [otherGaussSum_eq k hC.2 hC, otherGaussSumInv_eq k hC.2 hC]; exact hD)
    (by rw [otherGaussSum_eq k hC.2 hC]; exact hp)
    (by rw [otherGaussSumInv_eq k hC.2 hC]; exact hq)
    hU hU0 hFN hUN hdF.isComponentLabelled hdF.representsFramed
  rw [← kirbySum_eq_colouringSum k θ (fun _ => rfl) (fun a : SimpleClass C => a.out)
      otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) w hF dF hdF.isComponentLabelled
      hdF.representsFramed,
    otherGaussSumInv_eq k hC.2 hC, otherSphericalDim_eq k hC.2 hC, ← hσ, hcount] at hsum
  rw [linkInvariant, kirbyEvaluation_id θ hdim w (e '' d), hkd, ← hprod, ← hD, hsum,
    Set.ncard_image_of_injective d he.bijective.injective,
    ← Set.image_compl_eq he.bijective,
    Set.ncard_image_of_injective dᶜ he.bijective.injective, hχ]
  generalize D / gaussSum k θ (-1) = r
  generalize premodularDim k θ = t at hd0 ⊢
  rw [← pow_mul, ← zpow_natCast D (2 * d.ncard), ← zpow_natCast t U.numComponents, div_zpow]
  have e₁ : D ^ ((↑(d.ncard + dᶜ.ncard) : ℤ) - (U.numComponents : ℤ)) =
      D ^ (((2 * d.ncard : ℕ) : ℤ)) *
        (D ^ (2 - (2 - (d.ncard : ℤ) + dᶜ.ncard - U.numComponents)))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hD0]
    congr 1
    push_cast
    ring
  have e₂ : t ^ (U.numComponents : ℤ) = t ^ ((dᶜ.ncard : ℤ) - d.ncard) *
      t ^ (2 - (2 - (d.ncard : ℤ) + dᶜ.ncard - U.numComponents)) := by
    rw [← zpow_add₀ hd0]
    congr 1
    ring
  rw [e₁, e₂]
  have h₁ := zpow_ne_zero ((dᶜ.ncard : ℤ) - d.ncard) hd0
  have h₂ := zpow_ne_zero ((2 * d.ncard : ℕ) : ℤ) hD0
  field_simp

/-- **The identity functor sees only the signature and the Euler characteristic.**  Two closed
connected oriented smooth 4-manifolds with the same signature and Euler characteristic have the
same dichromatic invariant of the identity functor of every ribbon fusion category, modular or
not.

Route: `Dichromatic.isInvariant_id_eq_zpow`. -/
theorem isInvariant_id_eq_of_signature_eq_of_eulerCharacteristic_eq [CharZero k]
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    {W₁ : Type} [TopologicalSpace W₁] [T2Space W₁] [SecondCountableTopology W₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W₁] [IsManifold (𝓡 4) ∞ W₁] [CompactSpace W₁]
    [ConnectedSpace W₁] {o₁ : Manifold.Orientation (𝓡 4) W₁}
    {W₂ : Type} [TopologicalSpace W₂] [T2Space W₂] [SecondCountableTopology W₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W₂] [IsManifold (𝓡 4) ∞ W₂] [CompactSpace W₂]
    [ConnectedSpace W₂] {o₂ : Manifold.Orientation (𝓡 4) W₂} {s : ℤ}
    (hs₁ : Manifold.IsSignature 1 o₁ s) (hs₂ : Manifold.IsSignature 1 o₂ s)
    (hχ : AlgebraicTopology.eulerCharacteristic W₁ = AlgebraicTopology.eulerCharacteristic W₂)
    {z₁ z₂ : k}
    (hz₁ : letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      IsInvariant k θ (𝟭 C) W₁ o₁ z₁)
    (hz₂ : letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      IsInvariant k θ (𝟭 C) W₂ o₂ z₂) :
    z₁ = z₂ := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (gaussSum k θ 1 * gaussSum k θ (-1)) two_pos
  rw [isInvariant_id_eq_zpow θ hC hD hs₁ hz₁, isInvariant_id_eq_zpow θ hC hD hs₂ hz₂, hχ]

/-- **The claim fails, as we read it, for the invariant of the identity functor.**  No ribbon fusion category
over the complex numbers, with or without a transparent simple object other than the unit, gives
two closed connected oriented smooth 4-manifolds of equal signature and Euler characteristic
different dichromatic invariants of its identity functor.

Route: `Dichromatic.isInvariant_id_eq_of_signature_eq_of_eulerCharacteristic_eq`. -/
theorem not_exists_isInvariant_id_ne :
    ¬ ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
      (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ),
      letI : PivotalCategoryB C := twistPivotal θ hC.2.1
      ∃ (W₁ : Type) (_ : TopologicalSpace W₁) (_ : T2Space W₁) (_ : SecondCountableTopology W₁)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W₁) (_ : IsManifold (𝓡 4) ∞ W₁)
        (_ : CompactSpace W₁) (_ : ConnectedSpace W₁) (o₁ : Manifold.Orientation (𝓡 4) W₁)
        (W₂ : Type) (_ : TopologicalSpace W₂) (_ : T2Space W₂) (_ : SecondCountableTopology W₂)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W₂) (_ : IsManifold (𝓡 4) ∞ W₂)
        (_ : CompactSpace W₂) (_ : ConnectedSpace W₂) (o₂ : Manifold.Orientation (𝓡 4) W₂)
        (z₁ z₂ : ℂ),
        (∃ s : ℤ, Manifold.IsSignature 1 o₁ s ∧ Manifold.IsSignature 1 o₂ s) ∧
        AlgebraicTopology.eulerCharacteristic W₁ = AlgebraicTopology.eulerCharacteristic W₂ ∧
        IsInvariant ℂ θ (𝟭 C) W₁ o₁ z₁ ∧ IsInvariant ℂ θ (𝟭 C) W₂ o₂ z₂ ∧ z₁ ≠ z₂ := by
  rintro ⟨C, _, _, _, _, _, _, θ, hC, W₁, _, _, _, _, _, _, _, o₁, W₂, _, _, _, _, _, _, _, o₂,
    z₁, z₂, ⟨s, hs₁, hs₂⟩, hχ, hz₁, hz₂, hne⟩
  exact hne (isInvariant_id_eq_of_signature_eq_of_eulerCharacteristic_eq θ hC hs₁ hs₂ hχ hz₁ hz₂)

end Dichromatic

end
