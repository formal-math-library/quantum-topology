import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Published3.Hopf.DerivationPairing
import Canon.Published3.Hopf.EnvelopingToDual
import Canon.Published3.Hopf.InvariantDerivation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for the pairing of functions with differential operators

* On an affine group, with the left-invariant vector fields and the unit as base point, the pairing
  is the one of functions and distributions, and it is a pairing of Hopf algebras.
* On an affine space a product of partial derivatives pairs with a monomial to the product of the
  factorials of the exponents if it has the same exponents, and to zero otherwise.
-/

namespace Published3.DerivationPairingSanity

open Coalgebra HopfAlgebra TensorProduct UniversalEnvelopingAlgebra

section General

variable {k 𝔤 O : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] [CommRing O] [Algebra k O]
  (ρ : 𝔤 →ₗ⁅k⁆ Derivation k O O) (ε : O →ₐ[k] k)

/-- The unit of the enveloping algebra gives the value at the base point. -/
theorem pairing_one (f : O) : derivationPairing ρ ε 1 f = ε f := by
  simp [derivationPairing]

/-- The last factor of a product is the first to differentiate. -/
theorem pairing_mul_ι (u : UniversalEnvelopingAlgebra k 𝔤) (X : 𝔤) (f : O) :
    derivationPairing ρ ε (u * ι k X) f = derivationPairing ρ ε u (ρ X f) := by
  simp [derivationPairing]

/-- **The Leibniz rule** for operators of all orders: a product of functions pairs with the
comultiplication of the enveloping algebra. -/
theorem pairing_mul (u : UniversalEnvelopingAlgebra k 𝔤) (f g : O) :
    derivationPairing ρ ε u (f * g) = LinearMap.mul' k k (TensorProduct.map
      ((derivationPairing ρ ε).flip f) ((derivationPairing ρ ε).flip g)
        (hopfAlgebra.comul k 𝔤 u)) := by
  have key : ∀ (u v : UniversalEnvelopingAlgebra k 𝔤),
      (∀ f g, derivationPairing ρ ε v (f * g) = LinearMap.mul' k k (TensorProduct.map
        ((derivationPairing ρ ε).flip f) ((derivationPairing ρ ε).flip g)
          (hopfAlgebra.comul k 𝔤 v))) →
      ∀ f g, derivationPairing ρ ε (v * u) (f * g) = LinearMap.mul' k k (TensorProduct.map
        ((derivationPairing ρ ε).flip f) ((derivationPairing ρ ε).flip g)
          (hopfAlgebra.comul k 𝔤 (v * u))) := by
    intro u
    induction u using hopfAlgebra.induction k 𝔤 with
    | hr r =>
      intro v hv f g
      simp only [← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearMap.smul_apply, hv]
    | hι X =>
      intro v hv f g
      rw [pairing_mul_ι, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, hv, mul_comm g, hv,
        map_mul, hopfAlgebra.comul_ι]
      induction hopfAlgebra.comul k 𝔤 v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [add_mul, map_add] at hx hy ⊢
        rw [← hx, ← hy]
        ring
      | tmul x y => simp [mul_add, pairing_mul_ι, add_comm, -ι_apply]
    | hmul a b ha hb =>
      intro v hv f g
      rw [← mul_assoc]
      exact hb _ (ha _ hv) f g
    | hadd a b ha hb =>
      intro v hv f g
      simp only [mul_add, map_add, LinearMap.add_apply, ha v hv, hb v hv]
  have h := key u 1 (fun f g => by simp [pairing_one, Algebra.TensorProduct.one_def]) f g
  rwa [one_mul] at h

/-- A constant function pairs with an operator by the counit of the enveloping algebra. -/
theorem pairing_apply_one (u : UniversalEnvelopingAlgebra k 𝔤) :
    derivationPairing ρ ε u 1 = hopfAlgebra.counit k 𝔤 u := by
  have key : ∀ u v : UniversalEnvelopingAlgebra k 𝔤, derivationPairing ρ ε (v * u) 1 =
      derivationPairing ρ ε v 1 * hopfAlgebra.counit k 𝔤 u := by
    intro u
    induction u using hopfAlgebra.induction k 𝔤 with
    | hr r =>
      intro v
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, AlgHom.commutes]
      exact mul_comm _ _
    | hι X => intro v; rw [pairing_mul_ι, Derivation.map_one_eq_zero, map_zero,
        hopfAlgebra.counit_ι, mul_zero]
    | hmul a b ha hb => intro v; rw [← mul_assoc, hb, ha, map_mul, mul_assoc]
    | hadd a b ha hb =>
      intro v
      rw [mul_add, map_add, LinearMap.add_apply, ha, hb, map_add, mul_add]
  have h := key u 1
  rwa [one_mul, pairing_one, map_one ε, one_mul] at h

end General

section Group

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- **On an affine group** with the left-invariant vector fields and the unit as base point the
pairing is the value of the distribution of `u` at the function. -/
theorem group_eq (u : UniversalEnvelopingAlgebra k (PointDerivation k H)) (f : H) :
    derivationPairing (invariantDerivation k H) (Bialgebra.counitAlgHom k H) u f =
      (envelopingToDual k H u).1 f := by
  have key : ∀ u v : UniversalEnvelopingAlgebra k (PointDerivation k H),
      (∀ f, derivationPairing (invariantDerivation k H) (Bialgebra.counitAlgHom k H) v f =
        (envelopingToDual k H v).1 f) →
      ∀ f, derivationPairing (invariantDerivation k H) (Bialgebra.counitAlgHom k H) (v * u) f =
        (envelopingToDual k H (v * u)).1 f := by
    intro u
    induction u using hopfAlgebra.induction k (PointDerivation k H) with
    | hr r =>
      intro v hv f
      rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, map_smul]
      exact congrArg (r * ·) (hv f)
    | hι X =>
      intro v hv f
      rw [pairing_mul_ι, hv, map_mul, envelopingToDual, lift_ι_apply, ← envelopingToDual]
      change (envelopingToDual k H v).1 (TensorProduct.rid k H
        ((PointDerivation.toForm k H X).lTensor H (comul f))) =
          LinearMap.mul' k k (TensorProduct.map
            (Hopf.Dual.linearEquiv k H (envelopingToDual k H v).1)
            (PointDerivation.toForm k H X) (comul f))
      induction comul (R := k) f using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [LinearMap.lTensor_tmul, _root_.TensorProduct.rid_tmul, map_smul, smul_eq_mul, mul_comm]
        rfl
    | hmul a b ha hb =>
      intro v hv f
      rw [← mul_assoc]
      exact hb _ (ha _ hv) f
    | hadd a b ha hb =>
      intro v hv f
      rw [mul_add, map_add, map_add, LinearMap.add_apply, ha v hv, hb v hv]
      rfl
  have h := key u 1 (fun f => by rw [pairing_one, map_one]; rfl) f
  rwa [one_mul] at h

/-- **On an affine group** the pairing is a dual pairing of Hopf algebras: a product on either side
pairs with the comultiplication of the other one, and the units pair by the counits. -/
theorem group_isHopfPairing :
    let κ := derivationPairing (invariantDerivation k H) (Bialgebra.counitAlgHom k H)
    (∀ u v f, κ (u * v) f = LinearMap.mul' k k (TensorProduct.map (κ u) (κ v) (comul f))) ∧
      (∀ u f g, κ u (f * g) = LinearMap.mul' k k
        (TensorProduct.map (κ.flip f) (κ.flip g) (hopfAlgebra.comul k _ u))) ∧
      (∀ f, κ 1 f = counit f) ∧ ∀ u, κ u 1 = hopfAlgebra.counit k _ u := by
  intro κ
  have hκ : ∀ u, κ u = Hopf.Dual.linearEquiv k H (envelopingToDual k H u).1 := fun u =>
    LinearMap.ext (group_eq u)
  refine ⟨fun u v f => ?_, pairing_mul _ _, pairing_one _ _, pairing_apply_one _ _⟩
  rw [hκ, hκ, hκ, map_mul]
  rfl

end Group

section AffineSpace

open MvPolynomial

variable {k σ : Type*} [CommRing k]

/-- The product of the factorials of the exponents. -/
theorem prod_factorial_add_single (c : σ →₀ ℕ) (i : σ) :
    ((c + Finsupp.single i 1).prod fun _ n => (n.factorial : k)) =
      (c i + 1) * c.prod fun _ n => (n.factorial : k) := by
  classical
  rw [Finsupp.prod_of_support_subset (s := insert i c.support) _ ?_ _ (by simp),
    Finsupp.prod_of_support_subset c (s := insert i c.support) (by simp) _ (by simp),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i _),
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i _), ← mul_assoc]
  · congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
  · refine Finsupp.support_add.trans fun j hj => ?_
    rcases Finset.mem_union.1 hj with h | h
    · exact Finset.mem_insert_of_mem h
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
      exact Finset.mem_insert_self i _

/-- **On an affine space** with all vector fields and the origin as base point, a product of partial
derivatives pairs with a monomial to the product of the factorials of the exponents if the
derivatives are those of the monomial, and to zero otherwise. -/
theorem affine_monomial [DecidableEq σ] (l : List σ) (b : σ →₀ ℕ) :
    derivationPairing (LieHom.id : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) →ₗ⁅k⁆ _)
        (aeval 0) (l.map fun i => ι k (pderiv i)).prod (monomial b 1) =
      if Multiset.toFinsupp (l : Multiset σ) = b then b.prod fun _ n => (n.factorial : k)
      else 0 := by
  induction l using List.reverseRecOn generalizing b with
  | nil =>
    rw [List.map_nil, List.prod_nil, pairing_one, aeval_zero, constantCoeff_monomial]
    by_cases hb : b = 0
    · simp [hb]
    · rw [if_neg hb, if_neg (by simpa using Ne.symm hb), map_zero]
  | append_singleton l i ih =>
    have hl : Multiset.toFinsupp ((l ++ [i] : List σ) : Multiset σ) =
        Multiset.toFinsupp (l : Multiset σ) + Finsupp.single i 1 := by
      rw [← Multiset.coe_add, map_add, Multiset.coe_singleton, Multiset.toFinsupp_singleton]
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, pairing_mul_ι,
      LieHom.id_apply, pderiv_monomial, one_mul, ← mul_one (b i : k), ← smul_eq_mul,
      ← smul_monomial, map_smul, ih, hl]
    by_cases hb : b i = 0
    · rw [hb, Nat.cast_zero, zero_smul, if_neg]
      intro h
      have := DFunLike.congr_fun h i
      simp [hb] at this
    · have hc : b - Finsupp.single i 1 + Finsupp.single i 1 = b :=
        tsub_add_cancel_of_le (by simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 hb)
      generalize b - Finsupp.single i 1 = c at hc
      subst hc
      simp [prod_factorial_add_single]

end AffineSpace

end Published3.DerivationPairingSanity
