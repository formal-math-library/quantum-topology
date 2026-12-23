import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Canon.Other.Proofs.QuantumGroup.AffineWeylGroup
import Mathlib.GroupTheory.OrderOfElement

/-!
# The Weyl denominator as a product, and its values at roots of unity

In finite type the alternating sum of `e^ρ` is the product over the positive roots, so that the
alternating sum of `ζ ^ (x | 2ρ)` over the orbit of a weight `x` is the product of the differences
`ζ ^ (x | β) - ζ ^ (-(x | β))`. At a root of unity the product changes sign under the generators of
the affine Weyl group and vanishes exactly when some `(x | β)` is a multiple of the order of `ζ²`.

## Main definitions

* `Canon.CartanDatum.weylProduct`: the product of the differences.

## Main results

* `Canon.CartanDatum.IsFiniteType.alternatingSum_weylVector_eq_prod`
* `Canon.CartanDatum.IsFiniteType.sum_det_mul_zpow_eq_weylProduct`
* `Canon.CartanDatum.IsFiniteType.weylProduct_affineWeylGroup`
* `Canon.CartanDatum.IsFiniteType.weylProduct_eq_zero_iff`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- A simple root, as a weight, pairs with the root lattice through the form. -/
lemma weightPairing_root_left (i : I) (y : I →₀ ℤ) :
    D.weightPairing (D.weightLattice.root i) y = D.d i * D.rootLattice.coroot i y := by
  rw [show D.weightLattice.root i = D.weightLattice.rootHom (single i 1) by simp,
    weightPairing_rootHom, D.form_comm, form_single_one_left]

/-- Every element of the Weyl group of the weights has a companion on the root lattice that keeps
the pairing and is compatible with the inclusion of the root lattice. -/
lemma exists_pairing_companion {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) :
    ∃ h ∈ D.weylGroup, (∀ y, g (D.weightLattice.rootHom y) = D.weightLattice.rootHom (h y)) ∧
      ∀ μ y, D.weightPairing (g μ) (h y) = D.weightPairing μ y := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨_, D.simpleReflection_mem_weylGroup i, D.weightLattice.reflection_rootHom i,
      fun μ y => weightPairing_reflection_simpleReflection μ y i⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl, fun _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha', ea, pa⟩ := ha
    obtain ⟨b', hb', eb, pb⟩ := hb
    exact ⟨a' * b', mul_mem ha' hb', fun y => by simp [LinearEquiv.mul_apply, eb, ea],
      fun μ y => by simp [LinearEquiv.mul_apply, pa, pb]⟩
  | inv a _ ha =>
    obtain ⟨a', ha', ea, pa⟩ := ha
    refine ⟨a'⁻¹, inv_mem ha', fun y => a.injective ?_, fun μ y => ?_⟩
    · rw [ea, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, mul_inv_cancel]
      rfl
    · rw [← pa (a⁻¹ μ) (a'⁻¹ y), ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel,
        mul_inv_cancel]
      rfl

/-- Every element of the Weyl group of the roots has a companion on the weights that keeps the
pairing and is compatible with the inclusion of the root lattice. -/
lemma exists_weight_companion {γ : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hγ : γ ∈ D.weylGroup) :
    ∃ w ∈ D.weightLattice.weylGroup,
      (∀ y, w (D.weightLattice.rootHom y) = D.weightLattice.rootHom (γ y)) ∧
      ∀ μ y, D.weightPairing (w μ) (γ y) = D.weightPairing μ y := by
  induction hγ using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨_, Subgroup.subset_closure ⟨i, rfl⟩, D.weightLattice.reflection_rootHom i,
      fun μ y => weightPairing_reflection_simpleReflection μ y i⟩
  | one => exact ⟨1, one_mem _, fun _ => rfl, fun _ _ => rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', ha', ea, pa⟩ := ha
    obtain ⟨b', hb', eb, pb⟩ := hb
    exact ⟨a' * b', mul_mem ha' hb', fun y => by simp [LinearEquiv.mul_apply, eb, ea],
      fun μ y => by simp [LinearEquiv.mul_apply, pa, pb]⟩
  | inv a _ ha =>
    obtain ⟨a', ha', ea, pa⟩ := ha
    refine ⟨a'⁻¹, inv_mem ha', fun y => a'.injective ?_, fun μ y => ?_⟩
    · rw [ea, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel, mul_inv_cancel]
      rfl
    · rw [← pa (a'⁻¹ μ) (a⁻¹ y), ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel,
        mul_inv_cancel]
      rfl

/-- In finite type the Weyl vector doubled is the image of the sum of the positive roots. -/
lemma IsFiniteType.rootHom_twoRho_eq (h : D.IsFiniteType) :
    D.weightLattice.rootHom D.twoRho = (2 : ℤ) • D.weylVector := by
  funext i
  simp [weightLattice_rootHom_apply, h.coroot_twoRho, weylVector]

/-- A product of factors `1 - e^(-β)` over non-zero elements `β ≥ 0` is supported on the negatives
of elements `≥ 0` and has constant term one. -/
private lemma prod_one_sub_single (h : D.IsFiniteType) (S : Finset (I →₀ ℤ))
    (hS : ∀ β ∈ S, 0 ≤ β ∧ β ≠ 0) :
    (∀ μ, (∏ β ∈ S, (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
        AddMonoidAlgebra ℤ (I → ℤ)).coeff μ ≠ 0 →
      ∃ η, 0 ≤ η ∧ μ = -D.weightLattice.rootHom η) ∧
    (∏ β ∈ S, (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
        AddMonoidAlgebra ℤ (I → ℤ)).coeff 0 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def]
    refine ⟨fun μ hμ => ⟨0, le_rfl, ?_⟩, by simp⟩
    by_contra hne
    simp at hne
    simp [Ne.symm hne] at hμ
  | insert b S hb ih =>
    obtain ⟨hsupp, hone⟩ := ih fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
    obtain ⟨hb0, hbne⟩ := hS b (Finset.mem_insert_self b S)
    rw [Finset.prod_insert hb, mul_comm, mul_sub, mul_one]
    set P := (∏ β ∈ S, (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
      AddMonoidAlgebra ℤ (I → ℤ))
    have hc : ∀ μ, (P * AddMonoidAlgebra.single (-D.weightLattice.rootHom b) 1).coeff μ =
        P.coeff (μ + D.weightLattice.rootHom b) := fun μ => by
      rw [AddMonoidAlgebra.coeff_mul_single_apply]; simp
    refine ⟨fun μ hμ => ?_, ?_⟩
    · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hc] at hμ
      by_cases h1 : P.coeff μ = 0
      · obtain ⟨η, hη, e⟩ := hsupp (μ + D.weightLattice.rootHom b)
          (fun h2 => hμ (by rw [h1, h2, sub_zero]))
        exact ⟨η + b, add_nonneg hη hb0, by rw [map_add, neg_add, ← e]; abel⟩
      · exact hsupp μ h1
    · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hc, hone, zero_add]
      by_contra hne
      obtain ⟨η, hη, e⟩ := hsupp _ (fun h2 => hne (by rw [h2, sub_zero]))
      have e' : η + b = 0 := h.rootHom_injective (by rw [map_add, map_zero, e, add_neg_cancel])
      exact hbne (le_antisymm ((le_add_of_nonneg_left hη).trans e'.le) hb0)

/-- The Weyl denominator formula: the alternating sum of `e^ρ` is `e^ρ` times the product over the
positive roots of `1 - e^(-β)`. -/
theorem IsFiniteType.alternatingSum_weylVector_eq_prod (h : D.IsFiniteType) :
    D.alternatingSum D.weylVector = AddMonoidAlgebra.single D.weylVector 1 *
      ∏ β ∈ h.finite_positiveRoots.toFinset,
        (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) := by
  classical
  have := h.1
  set S := h.finite_positiveRoots.toFinset with hS
  have hmem : ∀ {β}, β ∈ S ↔ β ∈ D.positiveRoots := h.finite_positiveRoots.mem_toFinset
  obtain ⟨hsupp, hone⟩ := prod_one_sub_single h S fun β hβ => ⟨(hmem.1 hβ).2, fun e => by
    obtain ⟨⟨g, -, i, hg⟩, -⟩ := hmem.1 hβ
    rw [e, LinearEquiv.map_eq_zero_iff, single_eq_zero] at hg
    exact one_ne_zero hg⟩
  have hc : ∀ μ, (AddMonoidAlgebra.single D.weylVector 1 *
      ∏ β ∈ S, (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
        AddMonoidAlgebra ℤ (I → ℤ)).coeff μ =
      (∏ β ∈ S, (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) :
        AddMonoidAlgebra ℤ (I → ℤ)).coeff (μ - D.weylVector) := fun μ => by
    rw [mul_comm, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]
  refine (h.eq_alternatingSum (fun i => by simp [weylVector]) (fun i μ => ?_) ?_ ?_ ?_).symm
  · refine coeff_reflection_of_weightTransport (fun j => ?_) i μ
    have hj : single j 1 ∈ S := hmem.2 (single_one_mem_positiveRoots j)
    have hT : ∀ {β}, β ∈ S.erase (single j 1) ↔ β ≠ single j 1 ∧ β ∈ D.positiveRoots := by
      simp [hmem]
    have hperm : weightTransport (D.weightLattice.reflection j)
        (∏ β ∈ S.erase (single j 1),
          (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1)) =
        ∏ β ∈ S.erase (single j 1),
          (1 - AddMonoidAlgebra.single (-D.weightLattice.rootHom β) 1) := by
      rw [map_prod]
      refine Finset.prod_nbij' (D.simpleReflection j) (D.simpleReflection j) ?_ ?_ ?_ ?_ ?_
      · exact fun β hβ => hT.2 (h.reflection_mem_positiveRoots j (hT.1 hβ).2 (hT.1 hβ).1).symm
      · exact fun β hβ => hT.2 (h.reflection_mem_positiveRoots j (hT.1 hβ).2 (hT.1 hβ).1).symm
      · exact fun β _ => by rw [← LinearEquiv.mul_apply, simpleReflection_mul_self]; rfl
      · exact fun β _ => by rw [← LinearEquiv.mul_apply, simpleReflection_mul_self]; rfl
      · intro β _
        rw [map_sub, map_one]
        congr 1
        show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ (1 : ℤ)) = _
        rw [AddMonoidAlgebra.mapDomain_single]
        congr 1
        show D.weightLattice.reflection j (-_) = _
        rw [map_neg, RootDatum.reflection_rootHom]
    rw [← Finset.mul_prod_erase S _ hj, ← mul_assoc, map_mul, hperm, ← neg_mul]
    congr 1
    have hw : D.weightLattice.reflection j D.weylVector =
        D.weylVector - D.weightLattice.root j := by
      rw [RootDatum.reflection_apply]; simp [weightLattice, weylVector]
    have hr : D.weightLattice.reflection j (-D.weightLattice.root j) = D.weightLattice.root j := by
      rw [RootDatum.reflection_apply, map_neg, RootDatum.coroot_root, D.a_self]; module
    simp only [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, map_sub]
    have ht : ∀ μ, weightTransport (D.weightLattice.reflection j)
        (AddMonoidAlgebra.single μ (1 : ℤ)) =
        AddMonoidAlgebra.single (D.weightLattice.reflection j μ) 1 := fun μ => by
      show AddMonoidAlgebra.mapDomain _ _ = _
      rw [AddMonoidAlgebra.mapDomain_single]
      rfl
    rw [ht, ht, map_add, hw, RootDatum.rootHom_single, one_zsmul, hr, sub_add_cancel,
      ← sub_eq_add_neg, neg_sub]
  · rw [hc, sub_self, hone]
  · intro μ hμ
    rw [hc] at hμ
    obtain ⟨η, hη, e⟩ := hsupp _ hμ
    exact ⟨η, hη, by rw [sub_eq_add_neg D.weylVector, ← e]; abel⟩
  · intro μ hμ hpos
    rw [hc] at hμ
    obtain ⟨η, hη, e⟩ := hsupp _ hμ
    have hnn : 0 ≤ D.weightPairing (μ - D.weylVector) η := by
      rw [weightPairing, linearCombination_apply]
      refine Finset.sum_nonneg fun i _ => ?_
      simpa using mul_nonneg (hη i) (mul_nonneg (Int.natCast_nonneg (D.d i))
        (show (0 : ℤ) ≤ μ i - D.weylVector i by have := hpos i; simp [weylVector]; omega))
    rw [e, ← map_neg, weightPairing_rootHom, map_neg] at hnn
    have hη0 : η = 0 := by
      by_contra hne
      have := h.2 η hne
      omega
    rw [hη0, map_zero, neg_zero, sub_eq_zero] at e
    exact e

/-- The product over the positive roots of `ζ ^ (x | β) - ζ ^ (-(x | β))`: the numerator of the
quantum dimension at `x = λ + ρ`. It is one when there are infinitely many positive roots. -/
def weylProduct (D : CartanDatum I) {k : Type*} [CommRing k] (ζ : kˣ) (x : I → ℤ) : k :=
  ∏ᶠ β ∈ D.positiveRoots,
    (((ζ ^ D.weightPairing x β : kˣ) : k) - ((ζ ^ (-D.weightPairing x β) : kˣ) : k))

variable {k : Type*} [CommRing k] {ζ : kˣ}

/-- In finite type the product is a finite one. -/
lemma IsFiniteType.weylProduct_eq_prod (h : D.IsFiniteType) (x : I → ℤ) :
    D.weylProduct ζ x = ∏ β ∈ h.finite_positiveRoots.toFinset,
      (((ζ ^ D.weightPairing x β : kˣ) : k) - ((ζ ^ (-D.weightPairing x β) : kˣ) : k)) :=
  finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots

/-- Weyl's identity read at a parameter: the alternating sum of `ζ ^ (x | 2ρ)` over the Weyl group
is the product over the positive roots. -/
theorem IsFiniteType.sum_det_mul_zpow_eq_weylProduct (h : D.IsFiniteType)
    [Fintype D.weightLattice.weylGroup] (x : I → ℤ) :
    ∑ g : D.weightLattice.weylGroup, ((LinearEquiv.det g.1 : ℤ) : k) *
      ((ζ ^ D.weightPairing (g.1 x) D.twoRho : kˣ) : k) = D.weylProduct ζ x := by
  classical
  choose c hc hroot hpair using fun g : D.weightLattice.weylGroup =>
    D.exists_pairing_companion g.2
  -- the formula with doubled exponents, in the group ring of the root lattice
  have key : (∑ g : D.weightLattice.weylGroup,
      AddMonoidAlgebra.single (c g D.twoRho) (LinearEquiv.det g.1 : ℤ) :
        AddMonoidAlgebra ℤ (I →₀ ℤ)) =
      ∏ β ∈ h.finite_positiveRoots.toFinset,
        (AddMonoidAlgebra.single β 1 - AddMonoidAlgebra.single (-β) 1) := by
    let R := AddMonoidAlgebra.mapDomainRingHom ℤ D.weightLattice.rootHom.toAddMonoidHom
    let T := AddMonoidAlgebra.mapDomainRingHom ℤ
      (((2 : ℤ) • LinearMap.id : (I → ℤ) →ₗ[ℤ] (I → ℤ))).toAddMonoidHom
    have hR : Function.Injective R :=
      AddMonoidAlgebra.mapDomain_injective h.rootHom_injective
    refine hR ?_
    have e : R (∑ g : D.weightLattice.weylGroup,
        AddMonoidAlgebra.single (c g D.twoRho) (LinearEquiv.det g.1 : ℤ)) =
        T (D.alternatingSum D.weylVector) := by
      rw [map_sum, alternatingSum, finsum_eq_sum_of_fintype, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [R, T, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
        LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, LinearMap.id_apply, ← hroot,
        h.rootHom_twoRho_eq, map_zsmul]
    have htwo : (2 : ℤ) • D.weylVector =
        ∑ β ∈ h.finite_positiveRoots.toFinset, D.weightLattice.rootHom β := by
      rw [← h.rootHom_twoRho_eq, twoRho,
        finsum_mem_eq_finite_toFinset_sum _ h.finite_positiveRoots, map_sum]
    rw [e, h.alternatingSum_weylVector_eq_prod, map_mul, map_prod, map_prod]
    simp only [R, T, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply,
      LinearMap.id_apply, map_neg]
    rw [htwo, show (AddMonoidAlgebra.single (∑ β ∈ h.finite_positiveRoots.toFinset,
        D.weightLattice.rootHom β) (1 : ℤ)) = ∏ β ∈ h.finite_positiveRoots.toFinset,
        AddMonoidAlgebra.single (D.weightLattice.rootHom β) (1 : ℤ) by
      rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ => ?_
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 2
    module
  -- read it through the pairing with `x`
  let φ : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* k :=
    (AddMonoidAlgebra.lift ℤ k (I →₀ ℤ) ((Units.coeHom k).comp
      ((zpowersHom kˣ ζ).comp (D.weightPairing x).toAddMonoidHom.toMultiplicative))).toRingHom
  have hφ : ∀ (β : I →₀ ℤ) (n : ℤ), φ (AddMonoidAlgebra.single β n) =
      (n : k) * ((ζ ^ D.weightPairing x β : kˣ) : k) := fun β n => by
    simp [φ, AddMonoidAlgebra.lift_single, zpowersHom_apply]
  have key' := congrArg φ key
  rw [map_sum, map_prod] at key'
  simp only [hφ, map_sub, Int.cast_one, one_mul, map_neg] at key'
  rw [h.weylProduct_eq_prod, ← key']
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun g => ?_
  have hdet : LinearEquiv.det (g⁻¹).1 = LinearEquiv.det g.1 := by
    rw [Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]
  simp only [Equiv.inv_apply, hdet]
  congr 3
  have hp := hpair g⁻¹ (g.1 x) D.twoRho
  rw [Subgroup.coe_inv, ← LinearEquiv.mul_apply, inv_mul_cancel] at hp
  exact hp.symm

/-- The product changes under the Weyl group by the determinant. -/
theorem IsFiniteType.weylProduct_weylGroup (h : D.IsFiniteType) {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) (x : I → ℤ) :
    D.weylProduct ζ (g x) = ((LinearEquiv.det g : ℤ) : k) * D.weylProduct ζ x := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  rw [← h.sum_det_mul_zpow_eq_weylProduct, ← h.sum_det_mul_zpow_eq_weylProduct, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun w => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply]
  rw [← mul_assoc, ← Int.cast_mul, mul_comm (LinearEquiv.det g : ℤ), Units.val_mul,
    mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

/-- A translation by `c` times a simple root keeps the product when the order of `ζ²` divides
`c dᵢ`. -/
theorem IsFiniteType.weylProduct_add_root (h : D.IsFiniteType) (i : I) {c : ℤ}
    (hc : ((ζ ^ 2) ^ (c * D.d i) : kˣ) = 1) (x : I → ℤ) :
    D.weylProduct ζ (x + c • D.weightLattice.root i) = D.weylProduct ζ x := by
  classical
  set ε : (I →₀ ℤ) → kˣ := fun β => ζ ^ (c * ((D.d i : ℤ) * D.rootLattice.coroot i β))
  have hε : ∀ β, ε β * ε β = 1 := fun β => by
    rw [show ε β * ε β = ((ζ ^ 2) ^ (c * D.d i)) ^ D.rootLattice.coroot i β by
      rw [← zpow_natCast ζ 2, ← zpow_mul, ← zpow_mul, ← zpow_add]; push_cast; ring_nf,
      hc, one_zpow]
  have hshift : ∀ β, D.weightPairing (x + c • D.weightLattice.root i) β =
      D.weightPairing x β + c * ((D.d i : ℤ) * D.rootLattice.coroot i β) := fun β => by
    rw [weightPairing_add_left, weightPairing_smul, weightPairing_root_left]
  have hprod : ∏ β ∈ h.finite_positiveRoots.toFinset, ε β = 1 := by
    have hsum : ∑ β ∈ h.finite_positiveRoots.toFinset, D.rootLattice.coroot i β = 2 := by
      rw [← map_sum, ← finsum_mem_eq_finite_toFinset_sum _ h.finite_positiveRoots]
      exact h.coroot_twoRho i
    rw [show (1 : kˣ) = ((ζ ^ 2) ^ (c * D.d i) : kˣ) from hc.symm,
      show ∏ β ∈ h.finite_positiveRoots.toFinset, ε β =
        ζ ^ ∑ β ∈ h.finite_positiveRoots.toFinset,
          c * ((D.d i : ℤ) * D.rootLattice.coroot i β) from
        (map_prod (zpowersHom kˣ ζ) (fun β => Multiplicative.ofAdd
          (c * ((D.d i : ℤ) * D.rootLattice.coroot i β))) _).symm.trans
          (by rw [← ofAdd_sum]; rfl),
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← zpow_natCast ζ 2, ← zpow_mul]
    push_cast; ring_nf
  rw [h.weylProduct_eq_prod, h.weylProduct_eq_prod]
  calc ∏ β ∈ h.finite_positiveRoots.toFinset, (((ζ ^ D.weightPairing _ β : kˣ) : k) -
        ((ζ ^ (-D.weightPairing _ β) : kˣ) : k))
      = ∏ β ∈ h.finite_positiveRoots.toFinset, ((ε β : k) *
          (((ζ ^ D.weightPairing x β : kˣ) : k) - ((ζ ^ (-D.weightPairing x β) : kˣ) : k))) := by
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [hshift, neg_add, zpow_add, zpow_add, zpow_neg ζ (c * _)]
        change ((_ * ε β : kˣ) : k) - ((_ * (ε β)⁻¹ : kˣ) : k) = _
        rw [inv_eq_of_mul_eq_one_right (hε β), Units.val_mul, Units.val_mul]
        ring
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Units.coe_prod, hprod, Units.val_one, one_mul]

section Affine

variable [Fintype I]

omit [CommRing k] in
/-- The translation multiples at the order of an element make the translations trivial on its
square. -/
lemma zpow_translationMultiple_mul {G : Type*} [CommGroup G] (z : G) (i : I) (n : ℤ) :
    (z ^ 2) ^ (n * (D.translationMultiple (orderOf z) i : ℤ) * D.d i) = 1 := by
  rcases Nat.eq_zero_or_pos (orderOf z) with h0 | h0
  · simp [translationMultiple, reducedOrder, h0]
  have hr : orderOf (z ^ 2) = reducedOrder (orderOf z) := orderOf_pow' z two_ne_zero
  refine orderOf_dvd_iff_zpow_eq_one.1 ?_
  rw [hr, mul_assoc]
  refine dvd_mul_of_dvd_right ?_ n
  rw [← Int.natCast_mul, Int.natCast_dvd_natCast, translationMultiple]
  set r := reducedOrder (orderOf z)
  obtain ⟨e, he⟩ := symmetriserGcd_dvd D i
  have : 0 < D.symmetriserGcd := Nat.pos_of_dvd_of_pos ⟨e, he⟩ (D.d_pos i)
  rw [he, Nat.mul_div_cancel_left _ this]
  refine dvd_trans ?_ (mul_dvd_mul_left _ (dvd_mul_left e _))
  obtain ⟨f, hf⟩ := Nat.gcd_dvd_right r e
  refine ⟨f, ?_⟩
  conv_lhs => enter [2]; rw [hf]
  rw [← mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left r e)]

/-- The product changes under the affine Weyl group at the order of `ζ` by the determinant of the
linear part. -/
theorem IsFiniteType.weylProduct_affineWeylGroup (h : D.IsFiniteType)
    {w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hw : w ∈ D.affineWeylGroup (orderOf ζ)) (x : I → ℤ) :
    D.weylProduct ζ (w x) = ((LinearEquiv.det w.linear : ℤ) : k) * D.weylProduct ζ x := by
  induction hw using Subgroup.closure_induction generalizing x with
  | mem w hw =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hw
    show D.weylProduct ζ ((n * (D.translationMultiple (orderOf ζ) i : ℤ)) •
      D.weightLattice.root i + D.weightLattice.reflection i x) = _
    rw [add_comm, h.weylProduct_add_root i (zpow_translationMultiple_mul ζ i n),
      h.weylProduct_weylGroup (Subgroup.subset_closure ⟨i, rfl⟩)]
    rfl
  | one => simp [AffineEquiv.one_def]
  | mul a b _ _ ha hb =>
    show D.weylProduct ζ (a (b x)) = ((LinearEquiv.det (a.linear * b.linear) : ℤ) : k) * _
    rw [ha, hb, map_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  | inv a _ ha =>
    show D.weylProduct ζ (a⁻¹ x) = ((LinearEquiv.det (a.linear⁻¹) : ℤ) : k) * _
    have hax : a (a⁻¹ x) = x := a.apply_symm_apply x
    rw [ha (a⁻¹ x) |>.symm.trans (congrArg _ hax) |>.symm, map_inv, Int.units_inv_eq_self,
      ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]

end Affine

/-- At a parameter of a field the product vanishes exactly when some `(x | β)` is a multiple of
the order of `ζ²`. -/
theorem IsFiniteType.weylProduct_eq_zero_iff {k : Type*} [Field k] {ζ : kˣ} (h : D.IsFiniteType)
    (x : I → ℤ) :
    D.weylProduct ζ x = 0 ↔
      ∃ β ∈ D.positiveRoots, (orderOf (ζ ^ 2) : ℤ) ∣ D.weightPairing x β := by
  rw [h.weylProduct_eq_prod, Finset.prod_eq_zero_iff]
  refine exists_congr fun β => ?_
  rw [Set.Finite.mem_toFinset, sub_eq_zero, Units.val_inj, orderOf_dvd_iff_zpow_eq_one,
    zpow_neg, eq_inv_iff_mul_eq_one, ← zpow_natCast ζ 2, ← zpow_mul, ← zpow_add]
  simp [two_mul]

end Canon.CartanDatum

end
