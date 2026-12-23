import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylInvariantFunctional
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistCharacter

/-!
# The twist functional on the group ring of the weights

The Gauss functional after the square of the Weyl denominator, on elements of the group ring of the
weights with exponents in the root lattice: it does not change under the Weyl group, and on the
characters it is `|W| δ_ε` times the twist times the quantum dimension.

## Main definitions

* `Canon.CartanDatum.rootRestrict`: reading an element on the root lattice.
* `Canon.CartanDatum.twistFunctional`: the functional.

## Main statements

* `Canon.CartanDatum.IsFiniteType.twistFunctional_weylCharacter`
* `Canon.CartanDatum.IsFiniteType.twistFunctional_scalarTransport`
-/

noncomputable section

open AddMonoidAlgebra

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I) {R : Type*} [CommRing R]

/-- An element of the group ring of the weights read on the root lattice; it is meant for elements
with exponents there. -/
def rootRestrict : AddMonoidAlgebra R (I → ℤ) →ₗ[R] AddMonoidAlgebra R (I →₀ ℤ) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.lmapDomain R R (Function.invFun D.weightLattice.rootHom) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The twist functional `f ↦ G_ε (Δ f)`. -/
def twistFunctional (q : Rˣ) (ε : ℤˣ) : AddMonoidAlgebra R (I → ℤ) →ₗ[R] R :=
  D.gaussValue q ε ∘ₗ LinearMap.mulLeft R D.denominatorSquare ∘ₗ D.rootRestrict

variable {D}

lemma rootRestrict_single (μ : I → ℤ) (c : R) :
    D.rootRestrict (single μ c) = single (Function.invFun D.weightLattice.rootHom μ) c := by
  simp [rootRestrict, AddMonoidAlgebra.coeffLinearEquiv, Finsupp.mapDomain_single]

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

/-- Reading on the root lattice undoes the inclusion. -/
lemma rootRestrict_mapDomain (g : AddMonoidAlgebra R (I →₀ ℤ)) :
    D.rootRestrict (mapDomain D.weightLattice.rootHom g) = g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, ha, hb]
  | single y c =>
    rw [mapDomain_single, rootRestrict_single,
      Function.leftInverse_invFun h.rootHom_injective y]

/-- A Weyl character of the root lattice reads as the root character. -/
lemma rootRestrict_weylCharacter {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) :
    D.rootRestrict (mapRingHom (I → ℤ) (Int.castRingHom R)
      (D.weylCharacter (D.weightLattice.rootHom l))) = D.rootCharacter R l := by
  obtain ⟨χ, hχ⟩ := h.exists_mapDomain_eq_weylCharacter hl
  rw [h.rootCharacter_eq hχ, ← hχ, ← h.rootRestrict_mapDomain (mapRingHom _ _ χ)]
  congr 1
  clear hχ
  induction χ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb, mapDomain_add]
  | single y c => simp

/-- The twist functional on a character of the root lattice. -/
theorem twistFunctional_weylCharacter {l : I →₀ ℤ}
    (hl : D.weightLattice.IsDominant (D.weightLattice.rootHom l)) (v : Rˣ) (ε : ℤˣ) :
    D.twistFunctional (v ^ 2) ε (mapRingHom (I → ℤ) (Int.castRingHom R)
        (D.weylCharacter (D.weightLattice.rootHom l))) =
      (Nat.card D.weightLattice.weylGroup : R) * D.twistDenominator (v ^ 2) ε *
        ((((v ^ 2) ^ (-(ε : ℤ) * D.twistExponentOfRoot l) : Rˣ) : R) *
          D.weightValue (v ^ 2) D.weylVector (D.rootCharacter R l)) := by
  simp only [twistFunctional, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    h.rootRestrict_weylCharacter hl, h.gaussValue_denominatorSquare_mul_rootCharacter hl]
  ring

/-- The square of the denominator is a double alternating sum. -/
lemma denominatorSquare_eq_sum [Fintype D.weightLattice.weylGroup]
    {η : D.weightLattice.weylGroup → I →₀ ℤ}
    (hη : ∀ g, D.weightLattice.rootHom (η g) = D.weylVector - g.1 D.weylVector) :
    D.denominatorSquare (R := R) = ∑ p : D.weightLattice.weylGroup × D.weightLattice.weylGroup,
      single (D.twoRho - η p.1 - η p.2)
        (((LinearEquiv.det p.1.1 : ℤ) : R) * ((LinearEquiv.det p.2.1 : ℤ) : R)) := by
  classical
  have hP : ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : R)) =
      ∑ g : D.weightLattice.weylGroup, single (-η g) ((LinearEquiv.det g.1 : ℤ) : R) := by
    have e := congrArg (mapRingHom (I →₀ ℤ) (Int.castRingHom R)) (h.prod_one_sub_single_eq_sum hη)
    simpa [map_prod, map_sum] using e
  have e : D.denominatorSquare (R := R) = single D.twoRho 1 *
      ((∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : R))) *
        ∏ β ∈ h.finite_positiveRoots.toFinset, (1 - single (-β) (1 : R))) := by
    rw [denominatorSquare, finprod_mem_eq_finite_toFinset_prod _ h.finite_positiveRoots,
      h.twoRho_eq_sum,
      show single (∑ β ∈ h.finite_positiveRoots.toFinset, β) (1 : R) =
        ∏ β ∈ h.finite_positiveRoots.toFinset, single β (1 : R) by
        rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    have hs : single β (1 : R) * single (-β) (1 : R) = 1 := by
      rw [single_mul_single, add_neg_cancel, mul_one, one_def]
    linear_combination (2 - single (-β) (1 : R)) * hs
  rw [e, hP, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [single_mul_single, single_mul_single, one_mul]
  congr 1
  abel

/-- The twist functional does not change under the Weyl group, on exponents in the root
lattice. -/
theorem twistFunctional_scalarTransport {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) (q : Rˣ) (ε : ℤˣ) {f : AddMonoidAlgebra R (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) :
    D.twistFunctional q ε (scalarTransport R w f) = D.twistFunctional q ε f := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  choose η hη using fun g : D.weightLattice.weylGroup ↦
    exists_rootHom_eq_sub g.2 D.weylVector
  obtain ⟨c, hc, hroot, -⟩ := D.exists_pairing_companion hw
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum, scalarTransport_single]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  obtain ⟨y, rfl⟩ := hf μ hμ
  have hinv : ∀ z, Function.invFun D.weightLattice.rootHom (D.weightLattice.rootHom z) = z :=
    Function.leftInverse_invFun h.rootHom_injective
  simp only [twistFunctional, LinearMap.comp_apply, LinearMap.mulLeft_apply, hroot,
    rootRestrict_single, hinv, h.denominatorSquare_eq_sum hη, Finset.sum_mul, map_sum,
    single_mul_single, gaussValue_single]
  refine (Fintype.sum_equiv ((Equiv.mulLeft (⟨w, hw⟩ : D.weightLattice.weylGroup)).prodCongr
    (Equiv.mulLeft ⟨w, hw⟩)) _ _ fun p ↦ ?_).symm
  have hz : D.twoRho - η (⟨w, hw⟩ * p.1) - η (⟨w, hw⟩ * p.2) + c y =
      c (D.twoRho - η p.1 - η p.2 + y) := h.rootHom_injective <| by
    have hs : D.weightLattice.rootHom D.twoRho = D.weylVector + D.weylVector :=
      h.rootHom_twoRho_eq.trans (two_zsmul _)
    rw [← hroot]
    simp only [map_add, map_sub, hη, hs, Subgroup.coe_mul, LinearEquiv.mul_apply, ← hroot]
    abel
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_mulLeft, hz,
    halfNorm_of_mem_weylGroup hc]
  simp only [Subgroup.coe_mul, map_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (LinearEquiv.det w) with e | e <;> simp [e]

end IsFiniteType

end Canon.CartanDatum

end
