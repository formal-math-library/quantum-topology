import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistFunctional
import Canon.Other.Proofs.QuantumGroup.TensorMultiplicity

/-!
# The twist value of a character

For a dominant weight `l` in the root lattice the Weyl character is an element `χ` of the group
ring of the root lattice, and
`G_ε(Δ χ) = |W| δ_ε q ^ (-ε (l | l + 2ρ) / 2) χ(ρ)`, with `G_ε` the Gauss functional, `Δ` the
square of the Weyl denominator and `χ(ρ)` the quantum dimension.

## Main definitions

* `Canon.CartanDatum.rootCharacter`: the character in the group ring of the root lattice.

## Main statements

* `Canon.CartanDatum.IsFiniteType.gaussValue_denominatorSquare_mul_rootCharacter`
* `Canon.CartanDatum.IsFiniteType.weightValue_rootCharacter_mul_weylProduct`
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {R : Type*} [CommRing R]

/-- The character of the highest weight `l` of the root lattice, read on the root lattice. -/
def rootCharacter (R : Type*) [CommRing R] (l : I →₀ ℤ) : AddMonoidAlgebra R (I →₀ ℤ) :=
  ∑ᶠ y : I →₀ ℤ, single y
    ((((D.weylCharacter (D.weightLattice.rootHom l)).coeff (D.weightLattice.rootHom y) : ℤ) : R))

/-- The twist exponent `(l | l + 2ρ) / 2`. -/
def twistExponentOfRoot (l : I →₀ ℤ) : ℤ := D.halfNorm l + D.weightPairing D.weylVector l

variable {D}

/-- An element of the Weyl group moves a weight by an element of the root lattice. -/
lemma exists_rootHom_eq_sub {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup)
    (μ : I → ℤ) : ∃ η, D.weightLattice.rootHom η = μ - g μ := by
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨Finsupp.single i (D.weightLattice.coroot i μ),
      by rw [RootDatum.rootHom_single, RootDatum.reflection_apply, sub_sub_cancel]⟩
  | one => exact ⟨0, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := hb μ
    obtain ⟨y, hy⟩ := ha (b μ)
    exact ⟨x + y, by rw [map_add, hx, hy, LinearEquiv.mul_apply]; abel⟩
  | inv a _ ha =>
    obtain ⟨x, hx⟩ := ha (a⁻¹ μ)
    exact ⟨-x, by rw [map_neg, hx, ← LinearEquiv.mul_apply, mul_inv_cancel,
      LinearEquiv.coe_one, id_eq, neg_sub]⟩

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

/-- Half the squared length of the moves of `ρ` is their pairing with `ρ`. -/
lemma halfNorm_eq_weightPairing {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) {η : I →₀ ℤ}
    (hη : D.weightLattice.rootHom η = D.weylVector - g D.weylVector) :
    D.halfNorm η = D.weightPairing D.weylVector η := by
  obtain ⟨c, hc, hroot, -⟩ := D.exists_pairing_companion hg
  have e : (2 : ℤ) • η = D.twoRho - c D.twoRho := h.rootHom_injective <| by
    rw [map_zsmul, hη, map_sub, ← hroot, h.rootHom_twoRho_eq, map_zsmul, smul_sub]
  have e' : c D.twoRho = D.twoRho - (2 : ℤ) • η := by rw [e, sub_sub_cancel]
  have hinv := D.form_of_mem_weylGroup hc D.twoRho D.twoRho
  rw [e'] at hinv
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    D.form_comm η D.twoRho] at hinv
  have h1 : D.form D.twoRho η = 2 * D.weightPairing D.weylVector η := by
    rw [← weightPairing_smul, ← h.rootHom_twoRho_eq, weightPairing_rootHom, D.form_comm]
  have h2 := D.two_mul_halfNorm η
  omega

omit h in
/-- Half the squared length is invariant. -/
lemma _root_.Canon.CartanDatum.halfNorm_of_mem_weylGroup {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)}
    (hg : g ∈ D.weylGroup) (y : I →₀ ℤ) : D.halfNorm (g y) = D.halfNorm y := by
  rw [halfNorm, halfNorm, D.form_of_mem_weylGroup hg]

/-- Twice the Weyl vector pairs as the sum of the positive roots. -/
lemma weightPairing_twoRho_rootHom (y : I →₀ ℤ) :
    D.weightPairing (D.weightLattice.rootHom y) D.twoRho = 2 * D.weightPairing D.weylVector y := by
  rw [weightPairing_rootHom, ← weightPairing_smul, ← h.rootHom_twoRho_eq, weightPairing_rootHom,
    D.form_comm]

/-- The expansion of `∏ (1 - e^(-β))` by the moves of `ρ`. -/
lemma prod_one_sub_single_eq_sum [Fintype D.weightLattice.weylGroup]
    {η : D.weightLattice.weylGroup → I →₀ ℤ}
    (hη : ∀ g, D.weightLattice.rootHom (η g) = D.weylVector - g.1 D.weylVector) :
    ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : ℤ)) =
      ∑ g : D.weightLattice.weylGroup, single (-η g) (LinearEquiv.det g.1 : ℤ) := by
  refine (AddMonoidAlgebra.mapDomain_injective (R := ℤ) h.rootHom_injective) ?_
  change mapDomainRingHom ℤ D.weightLattice.rootHom.toAddMonoidHom _ =
    mapDomainRingHom ℤ D.weightLattice.rootHom.toAddMonoidHom _
  have e := congrArg (single (-D.weylVector) (1 : ℤ) * ·) h.alternatingSum_weylVector_eq_prod
  simp only [← mul_assoc, single_mul_single, neg_add_cancel, mul_one, ← one_def, one_mul] at e
  rw [map_prod, map_sum]
  simp only [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single,
    LinearMap.toAddMonoidHom_coe, map_neg, hη, neg_sub]
  rw [← e, alternatingSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [single_mul_single, one_mul, ← sub_eq_neg_add]

/-- Weyl's formula with the denominator read on the root lattice. -/
lemma weylCharacter_mul_prod [Fintype D.weightLattice.weylGroup] {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l))
    {b : D.weightLattice.weylGroup → I →₀ ℤ}
    (hb : ∀ g, D.weightLattice.rootHom (b g) =
      g.1 (D.weightLattice.rootHom l + D.weylVector) - D.weylVector) :
    D.weylCharacter (D.weightLattice.rootHom l) * mapDomain D.weightLattice.rootHom
        (∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : ℤ))) =
      mapDomain D.weightLattice.rootHom
        (∑ g : D.weightLattice.weylGroup, single (b g) (LinearEquiv.det g.1 : ℤ)) := by
  set f := D.weightLattice.rootHom.toAddMonoidHom
  set χ := D.weylCharacter (D.weightLattice.rootHom l) with hχ
  change χ * mapDomainRingHom ℤ f _ = mapDomainRingHom ℤ f _
  have e := (h.weylCharacter_spec hl).2.2
  rw [h.alternatingSum_weylVector_eq_prod] at e
  have e' : χ * (∏ β ∈ h.finite_positiveRoots.toFinset,
      (1 - single (-D.weightLattice.rootHom β) (1 : ℤ))) = single (-D.weylVector) 1 *
        D.alternatingSum (D.weightLattice.rootHom l + D.weylVector) := by
    rw [← e, mul_left_comm (single (-D.weylVector) (1 : ℤ)),
      ← mul_assoc (single (-D.weylVector) (1 : ℤ)), single_mul_single, neg_add_cancel, mul_one,
      ← one_def, one_mul]
  rw [map_prod]
  simp only [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, f,
    LinearMap.toAddMonoidHom_coe, map_neg]
  rw [e', alternatingSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  change _ = mapDomainRingHom ℤ f _
  rw [map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [single_mul_single, one_mul, mapDomainRingHom_apply, mapDomain_single]
  congr 1
  rw [LinearMap.toAddMonoidHom_coe, hb]
  abel

/-- The root character exists: the Weyl character lives on the root lattice. -/
lemma exists_mapDomain_eq_weylCharacter {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) :
    ∃ χ : AddMonoidAlgebra ℤ (I →₀ ℤ),
      mapDomain D.weightLattice.rootHom χ = D.weylCharacter (D.weightLattice.rootHom l) := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  choose b hb using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 (D.weightLattice.rootHom l + D.weylVector)
  set f := D.weightLattice.rootHom.toAddMonoidHom
  set χ := D.weylCharacter (D.weightLattice.rootHom l) with hχ
  set P : AddMonoidAlgebra ℤ (I →₀ ℤ) :=
    ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : ℤ)) with hP
  set S : AddMonoidAlgebra ℤ (I →₀ ℤ) :=
    ∑ g : D.weightLattice.weylGroup, single (l - b g) (LinearEquiv.det g.1 : ℤ) with hS
  have key : χ * mapDomain D.weightLattice.rootHom P = mapDomain D.weightLattice.rootHom S :=
    h.weylCharacter_mul_prod hl fun g ↦ by rw [map_sub, hb]; abel
  set F := D.weightLattice.rootHom
  let π : AddMonoidAlgebra ℤ (I → ℤ) → AddMonoidAlgebra ℤ (I →₀ ℤ) := fun u ↦
    .ofCoeff (u.coeff.comapDomain F h.rootHom_injective.injOn)
  have hπ : ∀ (u : AddMonoidAlgebra ℤ (I → ℤ)) (y : I →₀ ℤ), (π u).coeff y = u.coeff (F y) :=
    fun u y ↦ rfl
  have hmul : ∀ (v : AddMonoidAlgebra ℤ (I →₀ ℤ)) (u : AddMonoidAlgebra ℤ (I → ℤ)),
      π (u * mapDomain F v) = π u * v := by
    intro v
    induction v using AddMonoidAlgebra.induction_linear with
    | zero =>
      intro u
      ext y
      simp [hπ]
    | add v w hv hw =>
      intro u
      rw [mapDomain_add, mul_add, mul_add, ← hv, ← hw]
      ext y
      simp [hπ]
    | single z c =>
      intro u
      ext y
      rw [mapDomain_single, hπ, coeff_mul_single_apply, coeff_mul_single_apply, hπ, map_add F,
        map_neg F]
  have hF : ∀ v, π (mapDomain F v) = v := fun v ↦ by
    ext y
    rw [hπ, AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply h.rootHom_injective]
  refine ⟨π χ, mul_right_cancel₀ (b := mapDomain F P) (fun h0 ↦ ?_) ?_⟩
  · have h1 := h.alternatingSum_weylVector_ne_zero
    rw [h.alternatingSum_weylVector_eq_prod] at h1
    refine h1 (mul_eq_zero_of_right _ ?_)
    rw [← h0, hP]
    change _ = mapDomainRingHom ℤ f _
    rw [map_prod]
    simp only [map_sub, map_one, mapDomainRingHom_apply, mapDomain_single, f,
      LinearMap.toAddMonoidHom_coe, map_neg]
  · rw [key, ← hF S, ← key, hmul]
    exact (map_mul (mapDomainRingHom ℤ f) (π χ) P).symm

/-- The root character over any ring is the image of the integral one. -/
lemma rootCharacter_eq {l : I →₀ ℤ} {χ : AddMonoidAlgebra ℤ (I →₀ ℤ)}
    (hχ : mapDomain D.weightLattice.rootHom χ = D.weylCharacter (D.weightLattice.rootHom l)) :
    D.rootCharacter R l = mapRingHom (I →₀ ℤ) (Int.castRingHom R) χ := by
  classical
  rw [rootCharacter, ← hχ, finsum_eq_sum_of_support_subset _ (s := χ.coeff.support) ?_]
  · conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single χ, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mapRingHom_single, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply h.rootHom_injective]
    rfl
  · intro y hy
    simp only [Function.mem_support, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply h.rootHom_injective] at hy
    exact Finsupp.mem_support_iff.2 fun h0 ↦ hy (by simp [h0])

/-- Weyl's formula for the root character. -/
lemma rootCharacter_mul_prod [Fintype D.weightLattice.weylGroup] {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l))
    {b : D.weightLattice.weylGroup → I →₀ ℤ}
    (hb : ∀ g, D.weightLattice.rootHom (b g) =
      g.1 (D.weightLattice.rootHom l + D.weylVector) - D.weylVector) :
    D.rootCharacter R l * ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : R)) =
      ∑ g : D.weightLattice.weylGroup, single (b g) ((LinearEquiv.det g.1 : ℤ) : R) := by
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter hl
  have e : χ * ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : ℤ)) =
      ∑ g : D.weightLattice.weylGroup, single (b g) (LinearEquiv.det g.1 : ℤ) := by
    refine AddMonoidAlgebra.mapDomain_injective (R := ℤ) h.rootHom_injective ?_
    change mapDomainRingHom ℤ D.weightLattice.rootHom.toAddMonoidHom _ = _
    rw [map_mul]
    change mapDomain D.weightLattice.rootHom χ * mapDomain D.weightLattice.rootHom _ = _
    rw [hχ, h.weylCharacter_mul_prod hl hb]
  have e' := congrArg (mapRingHom (I →₀ ℤ) (Int.castRingHom R)) e
  simpa [map_prod, map_sum, h.rootCharacter_eq hχ] using e'

omit h in
/-- The value of the reduced denominator at a weight. -/
lemma _root_.Canon.CartanDatum.weightValue_prod_one_sub_single (q : Rˣ) (x : I → ℤ)
    (S : Finset (I →₀ ℤ)) :
    D.weightValue q x (∏ β ∈ S, (1 - single (-β) (1 : R))) =
      ∏ β ∈ S, (1 - ((q ^ (-D.weightPairing x β) : Rˣ) : R)) := by
  simp

omit h in
/-- A product of values is the value of the sum. -/
lemma _root_.Canon.CartanDatum.prod_zpow_weightPairing (v : Rˣ) (x : I → ℤ)
    (S : Finset (I →₀ ℤ)) :
    ∏ β ∈ S, ((v ^ D.weightPairing x β : Rˣ) : R) =
      ((v ^ D.weightPairing x (∑ β ∈ S, β) : Rˣ) : R) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    rw [Finset.prod_insert hb, ih, Finset.sum_insert hb, map_add, zpow_add, Units.val_mul]

/-- The sum of the positive roots, as a finite sum. -/
lemma twoRho_eq_sum : D.twoRho = ∑ β ∈ h.finite_positiveRoots.toFinset, β :=
  finsum_mem_eq_finite_toFinset_sum _ h.finite_positiveRoots

/-- The product of `(v²) ^ (x | β) - 1` is the Weyl product shifted by `(x | 2ρ)`. -/
lemma prod_sq_zpow_sub_one (v : Rˣ) (x : I → ℤ) :
    ∏ β ∈ h.finite_positiveRoots.toFinset, ((((v ^ 2) ^ D.weightPairing x β : Rˣ) : R) - 1) =
      ((v ^ D.weightPairing x D.twoRho : Rˣ) : R) * D.weylProduct v x := by
  rw [h.weylProduct_eq_prod, h.twoRho_eq_sum, ← prod_zpow_weightPairing, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, ← zpow_natCast v 2, ← zpow_mul]
  congr 3
  push_cast
  ring

/-- The product of `1 - (v²) ^ (-(x | β))` is the Weyl product shifted by `-(x | 2ρ)`. -/
lemma prod_one_sub_sq_zpow (v : Rˣ) (x : I → ℤ) :
    ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - (((v ^ 2) ^ (-D.weightPairing x β) : Rˣ) : R)) =
      ((v ^ (-D.weightPairing x D.twoRho) : Rˣ) : R) * D.weylProduct v x := by
  rw [h.weylProduct_eq_prod, h.twoRho_eq_sum, zpow_neg, ← inv_zpow, ← prod_zpow_weightPairing,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [mul_sub, ← Units.val_mul, ← Units.val_mul, inv_zpow', ← zpow_add, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, ← zpow_natCast v 2, ← zpow_mul]
  congr 3
  push_cast
  ring

/-- The Weyl product of the inverse parameter differs by one sign for all weights. -/
lemma weylProduct_inv (v : Rˣ) (x : I → ℤ) :
    D.weylProduct v⁻¹ x = (-1) ^ h.finite_positiveRoots.toFinset.card * D.weylProduct v x := by
  rw [h.weylProduct_eq_prod, h.weylProduct_eq_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [inv_zpow', inv_zpow', neg_neg]
  ring

/-- Weyl's formula for the value at `ρ` of a root character: it is the quantum dimension. -/
theorem weightValue_rootCharacter_mul_weylProduct {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) (v : Rˣ) :
    D.weightValue (v ^ 2) D.weylVector (D.rootCharacter R l) * D.weylProduct v D.weylVector =
      D.weylProduct v (D.weightLattice.rootHom l + D.weylVector) := by
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  choose a ha using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 (D.weightLattice.rootHom l + D.weylVector)
  set x := D.weightLattice.rootHom l + D.weylVector
  have hb : ∀ g : D.weightLattice.weylGroup,
      D.weightLattice.rootHom (l - a g) = g.1 x - D.weylVector := fun g ↦ by
    rw [map_sub, ha]; simp only [x]; abel
  have e := congrArg (D.weightValue (v ^ 2) D.weylVector) (h.rootCharacter_mul_prod (R := R) hl hb)
  rw [map_mul, weightValue_prod_one_sub_single, h.prod_one_sub_sq_zpow, map_sum] at e
  simp only [weightValue_single] at e
  have hexp : ∀ g : D.weightLattice.weylGroup,
      (((v ^ 2) ^ D.weightPairing D.weylVector (l - a g) : Rˣ) : R) =
        ((v ^ D.weightPairing (g.1 x) D.twoRho : Rˣ) : R) *
          ((v ^ (-D.weightPairing D.weylVector D.twoRho) : Rˣ) : R) := fun g ↦ by
    rw [← Units.val_mul, ← zpow_add, ← zpow_natCast v 2, ← zpow_mul]
    congr 2
    push_cast
    rw [← h.weightPairing_twoRho_rootHom, hb, show g.1 x - D.weylVector =
      g.1 x + (-1 : ℤ) • D.weylVector by module, weightPairing_add_left, weightPairing_smul]
    ring
  simp only [hexp, ← mul_assoc] at e
  rw [← Finset.sum_mul, h.sum_det_mul_zpow_eq_weylProduct] at e
  exact (Units.mul_left_inj (v ^ (-D.weightPairing D.weylVector D.twoRho))).1
    (by rw [← e]; ring)

/-- The twist value of a character. -/
theorem gaussValue_denominatorSquare_mul_rootCharacter {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) (v : Rˣ) (ε : ℤˣ) :
    D.gaussValue (v ^ 2) ε (D.denominatorSquare * D.rootCharacter R l) =
      (Nat.card D.weightLattice.weylGroup : R) * (D.twistDenominator (v ^ 2) ε *
        (((v ^ 2) ^ (-(ε : ℤ) * D.twistExponentOfRoot l) : Rˣ) : R) *
          D.weightValue (v ^ 2) D.weylVector (D.rootCharacter R l)) := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  choose η hη using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 D.weylVector
  choose c hc hroot _ using fun g : D.weightLattice.weylGroup ↦ D.exists_pairing_companion g.2
  choose a ha using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 (D.weightLattice.rootHom l + D.weylVector)
  set x := D.weightLattice.rootHom l + D.weylVector
  set σ := D.twoRho
  set S := h.finite_positiveRoots.toFinset
  set v' : Rˣ := v ^ (-(ε : ℤ))
  have hv' : ∀ n : ℤ, (v ^ 2) ^ (-(ε : ℤ) * n) = (v' ^ 2) ^ n := fun n ↦ by
    simp only [v', ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  have hΔ : D.denominatorSquare (R := R) * D.rootCharacter R l =
      single σ 1 * ((∏ β ∈ S, (1 - single (-β) (1 : R))) *
        (D.rootCharacter R l * ∏ β ∈ S, (1 - single (-β) (1 : R)))) := by
    have e : D.denominatorSquare (R := R) =
        single σ 1 * ((∏ β ∈ S, (1 - single (-β) (1 : R))) *
          ∏ β ∈ S, (1 - single (-β) (1 : R))) := by
      rw [denominatorSquare, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots,
        show (single σ (1 : R)) = ∏ β ∈ S, single β (1 : R) by
          rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, ← h.twoRho_eq_sum],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      have hs : single β (1 : R) * single (-β) (1 : R) = 1 := by
        rw [single_mul_single, add_neg_cancel, mul_one, one_def]
      linear_combination (2 - single (-β) (1 : R)) * hs
    rw [e]
    ring
  have hPη : ∏ β ∈ S, (1 - single (-β) (1 : R)) =
      ∑ g : D.weightLattice.weylGroup, single (-η g) ((LinearEquiv.det g.1 : ℤ) : R) := by
    have e := congrArg (mapRingHom (I →₀ ℤ) (Int.castRingHom R)) (h.prod_one_sub_single_eq_sum hη)
    simpa [map_prod, map_sum, S] using e
  have hchar : D.rootCharacter R l * ∏ β ∈ S, (1 - single (-β) (1 : R)) =
      ∑ g : D.weightLattice.weylGroup, single (l - a g) ((LinearEquiv.det g.1 : ℤ) : R) :=
    h.rootCharacter_mul_prod hl fun g ↦ by rw [map_sub, ha]; simp only [x]; abel
  -- the exponents are the same along the diagonal translates
  have hz : ∀ u w : D.weightLattice.weylGroup,
      σ + (-η (u * w) + (l - a u)) = c u (σ + (l - η w)) := fun u w ↦ h.rootHom_injective <| by
    have hs : D.weightLattice.rootHom σ = D.weylVector + D.weylVector :=
      h.rootHom_twoRho_eq.trans (two_zsmul _)
    rw [← hroot]
    simp only [map_add, map_sub, map_neg, hη, ha, hs, x, Subgroup.coe_mul, LinearEquiv.mul_apply]
    abel
  have hhn : ∀ w : D.weightLattice.weylGroup, D.halfNorm (σ + (l - η w)) =
      D.twistExponentOfRoot l + D.weightPairing D.weylVector l +
        D.weightPairing D.weylVector σ - D.weightPairing x (η w) := fun w ↦ by
    have e1 := h.halfNorm_eq_weightPairing w.2 (hη w)
    have e2 : D.form σ σ = 2 * D.weightPairing D.weylVector σ := by
      rw [← weightPairing_smul, ← h.rootHom_twoRho_eq, weightPairing_rootHom]
    have e3 : D.form σ l = 2 * D.weightPairing D.weylVector l := by
      rw [← weightPairing_smul, ← h.rootHom_twoRho_eq, weightPairing_rootHom, D.form_comm]
    have e4 : D.form σ (η w) = 2 * D.weightPairing D.weylVector (η w) := by
      rw [← weightPairing_smul, ← h.rootHom_twoRho_eq, weightPairing_rootHom, D.form_comm]
    have e5 : D.weightPairing x (η w) = D.form l (η w) + D.weightPairing D.weylVector (η w) := by
      rw [weightPairing_add_left, weightPairing_rootHom, D.form_comm]
    have n1 := D.two_mul_halfNorm (σ + (l - η w))
    have n2 := D.two_mul_halfNorm l
    have n3 := D.two_mul_halfNorm (η w)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, D.form_comm l σ,
      D.form_comm (η w) σ, D.form_comm (η w) l] at n1
    rw [twistExponentOfRoot]
    omega
  have hdet : ∀ u w : D.weightLattice.weylGroup,
      ((LinearEquiv.det (u * w).1 : ℤ) : R) * ((LinearEquiv.det u.1 : ℤ) : R) =
        ((LinearEquiv.det w.1 : ℤ) : R) := fun u w ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, Subgroup.coe_mul, map_mul,
      mul_comm (LinearEquiv.det u.1), mul_assoc, Int.units_mul_self, mul_one]
  have hsum : D.gaussValue (v ^ 2) ε (D.denominatorSquare * D.rootCharacter R l) =
      (Fintype.card D.weightLattice.weylGroup : R) * ∑ w : D.weightLattice.weylGroup,
        ((LinearEquiv.det w.1 : ℤ) : R) *
          (((v' ^ 2) ^ D.halfNorm (σ + (l - η w)) : Rˣ) : R) := by
    rw [hΔ, hchar, hPη, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum, map_sum,
      show (Fintype.card D.weightLattice.weylGroup : R) =
        ∑ _u : D.weightLattice.weylGroup, (1 : R) by simp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [one_mul, Finset.mul_sum, map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w ↦ ?_).symm
    rw [Equiv.coe_mulLeft, single_mul_single, single_mul_single, gaussValue_single, one_mul, hz,
      halfNorm_of_mem_weylGroup (hc u), hdet, hv']
  -- the alternating sum is a product
  have hprod : ∑ w : D.weightLattice.weylGroup, ((LinearEquiv.det w.1 : ℤ) : R) *
      (((v' ^ 2) ^ (-D.weightPairing x (η w)) : Rˣ) : R) =
        ((v' ^ (-D.weightPairing x σ) : Rˣ) : R) * D.weylProduct v' x := by
    have e := congrArg (D.weightValue (v' ^ 2) x) hPη
    rw [weightValue_prod_one_sub_single, h.prod_one_sub_sq_zpow, map_sum] at e
    simpa using e.symm
  have hW : D.weightValue (v ^ 2) D.weylVector (D.rootCharacter R l) *
      D.weylProduct v' D.weylVector = D.weylProduct v' x := by
    have e := h.weightValue_rootCharacter_mul_weylProduct (R := R) hl v
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [v', Units.val_one, zpow_neg, zpow_one, h.weylProduct_inv]
      rw [mul_left_comm, e]
    · simpa [v'] using e
  have hδ : D.twistDenominator (v ^ 2) ε =
      ((v' ^ D.weightPairing D.weylVector σ : Rˣ) : R) * D.weylProduct v' D.weylVector := by
    rw [twistDenominator, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots,
      ← h.prod_sq_zpow_sub_one]
    simp only [hv']
  simp only [hhn, sub_eq_add_neg _ (D.weightPairing x _), zpow_add ((v' ^ 2 : Rˣ)), Units.val_mul,
    mul_left_comm _ ((((v' ^ 2) ^ D.twistExponentOfRoot l : Rˣ) : R) * _ * _)] at hsum
  rw [← Finset.mul_sum, hprod, ← Nat.card_eq_fintype_card] at hsum
  rw [hsum, hδ, hv', ← hW]
  have hk : (((v' ^ 2) ^ D.weightPairing D.weylVector l : Rˣ) : R) *
      (((v' ^ 2) ^ D.weightPairing D.weylVector σ : Rˣ) : R) *
      ((v' ^ (-D.weightPairing x σ) : Rˣ) : R) =
      ((v' ^ D.weightPairing D.weylVector σ : Rˣ) : R) := by
    have e : D.weightPairing x σ =
        2 * D.weightPairing D.weylVector l + D.weightPairing D.weylVector σ := by
      rw [weightPairing_add_left, h.weightPairing_twoRho_rootHom]
    simp only [← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, e]
    congr 2
    push_cast
    ring
  rw [← hk]
  ring

end IsFiniteType

end Canon.CartanDatum

end
