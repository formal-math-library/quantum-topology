import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistCharacter

/-!
# The symmetry of the values of two characters

For a dominant weight `m` and a dominant `y` in the root lattice, with `χ_m` and `χ_y` their Weyl
characters, `χ_m(y + ρ) χ_y(ρ) = χ_m(ρ) χ_y(m + ρ)` at a parameter `v` with nonzero Weyl product at
`ρ`, where `e^μ` has the value `v ^ (μ | 2 y + 2ρ)` at `y + ρ`. The Gauss functional takes a weight
function and its mirror, `e^y` replaced by `e^(-y)`, to the same value after the square of the Weyl
denominator.

## Main definitions

* `Canon.CartanDatum.pairingValue`: the value of a function on weights at an element of the root
  lattice.
* `Canon.CartanDatum.mirror`: a weight function with `e^y` replaced by `e^(-y)`.

## Main statements

* `Canon.CartanDatum.IsFiniteType.pairingValue_weylCharacter_mul`: the symmetry.
* `Canon.CartanDatum.IsFiniteType.gaussValue_denominatorSquare_mul_mirror`.
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {R : Type*} [CommRing R]

/-- The value `e^μ ↦ v ^ (μ | γ)` of a function on the weight lattice. -/
def pairingValue (v : Rˣ) (γ : I →₀ ℤ) : AddMonoidAlgebra ℤ (I → ℤ) →+* R :=
  (AddMonoidAlgebra.lift ℤ R (I → ℤ) ((Units.coeHom R).comp ((zpowersHom Rˣ v).comp
    (AddMonoidHom.toMultiplicative
      { toFun := fun μ ↦ D.weightPairing μ γ
        map_zero' := by simp [weightPairing, Finsupp.linearCombination_apply]
        map_add' := fun μ ν ↦ D.weightPairing_add_left μ ν γ })))).toRingHom

/-- The value at a basis function. -/
@[simp] lemma pairingValue_single (v : Rˣ) (γ : I →₀ ℤ) (μ : I → ℤ) (c : ℤ) :
    D.pairingValue v γ (single μ c) = (c : R) * ((v ^ D.weightPairing μ γ : Rˣ) : R) := by
  simp [pairingValue, zpowersHom_apply]

/-- A weight function with `e^y` replaced by `e^(-y)`. -/
def mirror : AddMonoidAlgebra R (I →₀ ℤ) →ₐ[R] AddMonoidAlgebra R (I →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (negAddMonoidHom : (I →₀ ℤ) →+ (I →₀ ℤ))

variable {D}

/-- The mirror of a basis function. -/
@[simp] lemma mirror_single (y : I →₀ ℤ) (c : R) : mirror (single y c) = single (-y) c := by
  simp [mirror]

/-- The value of the mirror is the value at the inverse parameter. -/
lemma weightValue_mirror (q : Rˣ) (x : I → ℤ) (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.weightValue q x (mirror f) = D.weightValue q⁻¹ x f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single y c => simp [inv_zpow']

/-- The square of the denominator is its own mirror. -/
lemma IsFiniteType.mirror_denominatorSquare (h : D.IsFiniteType) :
    mirror (D.denominatorSquare : AddMonoidAlgebra R (I →₀ ℤ)) = D.denominatorSquare := by
  rw [denominatorSquare, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots, map_prod]
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  simp only [map_add, map_sub, map_ofNat, mirror_single, neg_neg]
  abel

/-- The Gauss functional does not see the mirror. -/
lemma gaussValue_mirror (q : Rˣ) (ε : ℤˣ) (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.gaussValue q ε (mirror f) = D.gaussValue q ε f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single y c => simp [halfNorm]

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

/-- The Gauss functional of the mirror after the square of the denominator. -/
theorem gaussValue_denominatorSquare_mul_mirror (q : Rˣ) (ε : ℤˣ)
    (f : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.gaussValue q ε (D.denominatorSquare * mirror f) =
      D.gaussValue q ε (D.denominatorSquare * f) := by
  conv_lhs => rw [← h.mirror_denominatorSquare, ← map_mul, gaussValue_mirror]

/-- Weyl's formula: the value of a character times that of the alternating sum at `2 y + 2ρ` is
the value of the alternating sum of `m + ρ`. -/
lemma pairingValue_alternatingSum {y : I →₀ ℤ}
    (hy : D.weightLattice.IsDominant (D.weightLattice.rootHom y)) (v : Rˣ) (x : I → ℤ) :
    D.pairingValue v (2 • y + D.twoRho) (D.alternatingSum x) =
      D.weightValue (v ^ 2) x (D.rootCharacter R y) * D.weylProduct v x := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  choose a ha using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 (D.weightLattice.rootHom y + D.weylVector)
  choose c hc hroot hpair using fun g : D.weightLattice.weylGroup ↦ D.exists_pairing_companion g.2
  have hb : ∀ g : D.weightLattice.weylGroup, D.weightLattice.rootHom (y - a g) =
      g.1 (D.weightLattice.rootHom y + D.weylVector) - D.weylVector := fun g ↦ by
    rw [map_sub, ha]; abel
  have e := congrArg (D.weightValue (v ^ 2) x) (h.rootCharacter_mul_prod (R := R) hy hb)
  rw [map_mul, weightValue_prod_one_sub_single, h.prod_one_sub_sq_zpow, map_sum] at e
  simp only [weightValue_single] at e
  have e' : D.weightValue (v ^ 2) x (D.rootCharacter R y) * D.weylProduct v x =
      ∑ g : D.weightLattice.weylGroup, ((LinearEquiv.det g.1 : ℤ) : R) *
        (((v ^ 2) ^ D.weightPairing x (y - a g) : Rˣ) : R) *
          ((v ^ D.weightPairing x D.twoRho : Rˣ) : R) := by
    rw [← Finset.sum_mul, ← e]
    have h1 : ((v ^ (-D.weightPairing x D.twoRho) : Rˣ) : R) *
        ((v ^ D.weightPairing x D.twoRho : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    linear_combination (-(D.weightValue (v ^ 2) x (D.rootCharacter R y) * D.weylProduct v x)) * h1
  rw [e', alternatingSum, finsum_eq_sum_of_fintype, map_sum]
  simp only [pairingValue_single]
  refine Fintype.sum_equiv (Equiv.inv D.weightLattice.weylGroup) _ _ fun g ↦ ?_
  have hg : ((LinearEquiv.det (g⁻¹ : D.weightLattice.weylGroup).1 : ℤˣ) : ℤ) =
      (LinearEquiv.det g.1 : ℤ) := by
    rw [Subgroup.coe_inv, map_inv, Int.units_inv_eq_self]
  simp only [Equiv.inv_apply, hg, mul_assoc]
  congr 1
  rw [← Units.val_mul, ← zpow_natCast v 2, ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  -- move the element of the Weyl group to the other side
  have hroot' : c g⁻¹ (2 • y + D.twoRho) = 2 • (y - a g⁻¹) + D.twoRho := h.rootHom_injective <| by
    rw [← hroot, map_add, map_nsmul, h.rootHom_twoRho_eq, map_add D.weightLattice.rootHom,
      map_nsmul, hb, h.rootHom_twoRho_eq, map_add, map_nsmul, map_zsmul]
    rw [map_add, smul_sub, smul_add]; abel
  have := hpair g⁻¹ (g.1 x) (2 • y + D.twoRho)
  rw [hroot', Subgroup.coe_inv, ← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one,
    id_eq] at this
  rw [← this]
  simp only [map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- The character of the trivial colour is one. -/
theorem rootCharacter_zero : D.rootCharacter R (0 : I →₀ ℤ) = 1 := by
  have h0 : D.weightLattice.IsDominant (D.weightLattice.rootHom (0 : I →₀ ℤ)) := by
    simp [RootDatum.IsDominant]
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter h0
  have e1 : D.IsWeylCharacter (D.weightLattice.rootHom (0 : I →₀ ℤ)) 1 :=
    ⟨h, h0, by rw [one_mul, map_zero, zero_add]⟩
  have : χ = 1 := AddMonoidAlgebra.mapDomain_injective h.rootHom_injective (by
    rw [hχ, e1.weylCharacter_eq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
      mapDomain_single, map_zero])
  rw [h.rootCharacter_eq hχ, this, map_one]

/-- **Symmetry**: `χ_m(y + ρ) χ_y(ρ) = χ_m(ρ) χ_y(m + ρ)`. -/
theorem pairingValue_weylCharacter_mul [IsDomain R] {m : I → ℤ}
    (hm : D.weightLattice.IsDominant m) {y : I →₀ ℤ}
    (hy : D.weightLattice.IsDominant (D.weightLattice.rootHom y)) (v : Rˣ)
    (hv : D.weylProduct v D.weylVector ≠ 0) :
    D.pairingValue v (2 • y + D.twoRho) (D.weylCharacter m) *
        D.weightValue (v ^ 2) D.weylVector (D.rootCharacter R y) =
      D.pairingValue v D.twoRho (D.weylCharacter m) *
        D.weightValue (v ^ 2) (m + D.weylVector) (D.rootCharacter R y) := by
  have h0 : D.weightLattice.IsDominant (D.weightLattice.rootHom (0 : I →₀ ℤ)) := by
    simp [RootDatum.IsDominant]
  have hsum := (h.weylCharacter_spec hm).2.2
  have e1 := congrArg (D.pairingValue v (2 • y + D.twoRho)) hsum
  have e2 := congrArg (D.pairingValue v (2 • (0 : I →₀ ℤ) + D.twoRho)) hsum
  rw [map_mul, h.pairingValue_alternatingSum hy, h.pairingValue_alternatingSum hy] at e1
  rw [map_mul, h.pairingValue_alternatingSum h0, h.pairingValue_alternatingSum h0,
    h.rootCharacter_zero, map_one,
    map_one, one_mul, one_mul, smul_zero, zero_add] at e2
  refine mul_right_cancel₀ hv ?_
  linear_combination e1 - D.weightValue (v ^ 2) (m + D.weylVector) (D.rootCharacter R y) * e2

end IsFiniteType

end Canon.CartanDatum

end
