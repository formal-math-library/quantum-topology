/-
Tests of the elements `ĕ^ev(n)` of the simply connected quantum group.
-/
import Canon.Lemmas.QuantumGroup.SimplyConnected
import Canon.Published3.QuantumGroup.EvenDualElement
import Canon.QuantumGroup.PBWDividedElement.Sanity
import Canon.QuantumGroup.SimplyConnectedQuantumGroup.Sanity

/-!
# Tests of the elements `ĕ^ev(n)`

* `Q̆^ev(0) = 1` and `(1 - q_j) Q̆^ev(e_j) = 1 - K̆_j ^ 2`.
* The elements without Cartan part come from the elements `e^ev(n)` of `U_q`, with the two outer
  indices exchanged: `ĕ^ev(n₁, 0, n₃)` is the image of `e^ev(n₃, 0, n₁)`.
* For a word of one letter `ĕ^ev(1, 0, 0) = E_i` and `ĕ^ev(0, 0, 1) = F_i K_i`.
* In type `A₁` the element `ĕ^ev(0, 1, 0)` is not the image of `e^ev(0, 1, 0)`.
-/

namespace Published3.EvenDualSanity

open QuantumGroup EvenDual

variable {I : Type} [Fintype I] [DecidableEq I] (k : Type) [Field k] (C : CartanDatum I)

/-- Without Cartan exponents the element `Q̆^ev` is `1`. -/
theorem cartanQEv_zero : cartanQEv k C 0 = 1 := by
  rw [cartanQEv, HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one]

/-- The elements without Cartan part come from `U_q`. -/
theorem basisElement_zero (w : List I) (n m : Fin w.length → ℕ) :
    basisElement k C w (n, 0, m) =
      Uq.ofRootLattice _ C.weightDatum (Uq.pbwDividedElementEv k C w (m, 0, n)) := by
  rw [basisElement, cartanQEv_zero, mul_one, ← map_mul, Uq.pbwDividedElementEv,
    HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one, mul_one]

/-- For the `j`-th unit vector `(1 - q_j) Q̆^ev = 1 - K̆_j ^ 2`. -/
theorem smul_cartanQEv_single (j : I) (hj : C.d j ≠ 0) :
    (1 - (RatFunc.X : RatFunc k) ^ (2 * C.d j)) • cartanQEv k C (Pi.single j 1) =
      1 - Uq.K (RatFunc k) _ C.weightDatum (Pi.single j 1) ^ 2 := by
  have h : 1 - (RatFunc.X : RatFunc k) ^ (2 * C.d j) ≠ 0 :=
    sub_ne_zero.2 (HabiroLe.CartanQEvSanity.X_pow_ne_one k (by omega)).symm
  rw [cartanQEv, HabiroLe.CartanQEvSanity.cartanQEv_single_one, map_mul, map_sub, map_one,
    AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul, Uq.K_zero]
  rw [mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ h, one_smul, pow_two, Uq.K_mul_K,
    ← Pi.single_add]
  rfl

/-- For a word of one letter the divided powers of the generators appear. -/
theorem basisElement_singleton (i : I) :
    basisElement k C [i] (fun _ => 1, 0, 0) = Uq.E (RatFunc k) _ C.weightDatum i ∧
      basisElement k C [i] (0, 0, fun _ => 1) =
        Uq.F (RatFunc k) _ C.weightDatum i *
          Uq.K (RatFunc k) _ C.weightDatum (C.weightDatum.root i) := by
  have h1 := PBWDividedElementSanity.pbwDividedElementEv_singleton k C i 0 0 fun _ => 1
  have h2 := (PBWDividedElementSanity.pbwDividedElementEv_singleton_one k C i).1
  rw [HabiroLe.CartanQEvSanity.cartanQEv_zero, map_one] at h1
  simp only [Pi.zero_apply, dividedPower_zero, dividedPower_one, pow_zero, one_mul] at h1
  refine ⟨(basisElement_zero k C [i] _ _).trans ((congrArg _ h1).trans (Uq.ofRootLattice_E _ _ i)),
    (basisElement_zero k C [i] _ _).trans ((congrArg _ h2).trans ?_)⟩
  rw [map_mul]
  exact congrArg₂ _ (Uq.ofRootLattice_F _ _ i) ((Uq.ofRootLattice_K ..).trans
    (congrArg _ (Uq.rootSum_root _ i)))

/-- The order of the factors: for a word of one letter `i` and all exponents at `i` equal to one,
`(1 - q_i) ĕ^ev = F_i K_i (1 - K̆_i ^ 2) E_i`. -/
theorem smul_basisElement_singleton (i : I) (hi : C.d i ≠ 0) :
    (1 - (RatFunc.X : RatFunc k) ^ (2 * C.d i)) •
        basisElement k C [i] (fun _ => 1, Pi.single i 1, fun _ => 1) =
      Uq.F (RatFunc k) _ C.weightDatum i *
          Uq.K (RatFunc k) _ C.weightDatum (C.weightDatum.root i) *
        (1 - Uq.K (RatFunc k) _ C.weightDatum (Pi.single i 1) ^ 2) *
        Uq.E (RatFunc k) _ C.weightDatum i := by
  have hE : Uq.ofRootLattice (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C.weightDatum
      (Uq.posDividedMonomial (RatFunc k) _ C [i] fun _ => 1) =
        Uq.E (RatFunc k) _ C.weightDatum i := by
    refine (congrArg _ ((PBWSanity.uq_posDividedMonomial_singleton _ _ _ i _).trans
      (dividedPower_one _ _))).trans (Uq.ofRootLattice_E _ _ i)
  have hF : Uq.ofRootLattice _ C.weightDatum
      (Uq.negDividedMonomial (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C [i]
          (fun _ => 1) *
        Uq.pbwCartan (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C [i] fun _ => 1) =
      Uq.F (RatFunc k) _ C.weightDatum i *
        Uq.K (RatFunc k) _ C.weightDatum (C.weightDatum.root i) := by
    have h := (basisElement_singleton k C i).2
    have h0 := (PBWSanity.uq_monomials_zero (RatFunc k) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
      C [i]).2.2.1
    change Uq.posDividedMonomial _ _ C [i] 0 = 1 at h0
    rwa [basisElement, cartanQEv_zero, mul_one, h0, map_one, mul_one] at h
  rw [basisElement, hE, ← smul_cartanQEv_single k C i hi, ← hF, mul_smul_comm, smul_mul_assoc]

/-- In type `A₁` the square of `K̆` is the generator `K` of `U_q`, so `(1 - q) ĕ^ev(0, 1, 0)` is
`1 - K`, and not the image `1 - K ^ 2` of `(1 - q) e^ev(0, 1, 0)`. -/
theorem smul_cartanQEv_typeA_one :
    (1 - (RatFunc.X : RatFunc k) ^ 2) • cartanQEv k (CartanDatum.typeA 1) (Pi.single 0 1) =
      1 - Uq.ofRootLattice _ (CartanDatum.typeA 1).weightDatum
        (Uq.K (RatFunc k) _ _ ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) := by
  refine (smul_cartanQEv_single k (CartanDatum.typeA 1) 0 one_ne_zero).trans (congrArg _ ?_)
  refine (CartanDatum.simplyConnectedQuantumGroup.K_root_typeA_one _ _).symm.trans ?_
  exact (congrArg _ (Uq.rootSum_root _ 0)).symm.trans (Uq.ofRootLattice_K ..).symm

end Published3.EvenDualSanity
