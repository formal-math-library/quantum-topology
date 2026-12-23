import Canon.Published.QuantumGroup.PivotalElement
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.RankOneTrace
import Canon.Lemmas.Tilting.Ribbon.HighestWeightRestricted
import Canon.Lemmas.QuantumInvariant.Sl3Module

/-!
# Tests for the pivotal element of Lusztig's quantum group

* `isPivotalElem_pivotalElement`: for a Cartan datum of finite type, at every value of the
  parameter, `K_{2ρ}` is group-like and the square of the antipode is the conjugation by it.
* `apply_pivotalElement`: on a vector of weight `x` it acts as the scalar `ζ ^ (2ρ, x)`.
* `pivotalElement_typeA_one`, `pivotalElement_typeA_two`: it is `K_α` for `𝔰𝔩₂` and
  `K_{α₁} ^ 2 K_{α₂} ^ 2` for `𝔰𝔩₃`.
* `smul_highestWeightVector_typeA_two`: on the highest weight vector of the vector module of
  `𝔰𝔩₃` it acts as `ζ ^ 2`.
* `trace_pivotalElement`: the trace of its action on the Weyl module of highest weight `n` of
  `𝔰𝔩₂`, the quantum dimension, is `ζ ^ n + ζ ^ (n - 2) + ⋯ + ζ ^ (-n)`.
* `not_isPivotalElem_antipode`: its inverse, for `𝔰𝔩₂`, is not pivotal unless `ζ ^ 4 = 1`.
-/

namespace Published.QuantumGroup.PivotalElementSanity

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- **The pivotal element is pivotal.**  For a Cartan datum of finite type `K_{2ρ}` is group-like
and the square of the antipode is the conjugation by it, at every value of the parameter. -/
theorem isPivotalElem_pivotalElement (hC : C.IsFiniteType) (B : Type*) [CommRing B] [Algebra ℚ B]
    (ζ : Bˣ) : Hopf.IsPivotalElem B (pivotalElement R B ζ) := by
  classical
  refine RestrictedUq.isPivotalElem_K R B ζ _ fun i => ?_
  rw [← hC.form_twoRho_simpleRoot i, map_sum]
  simp [CartanDatum.form, CartanDatum.simpleRoot, LatticeDatum.pairing_root]

/-- In the quantum group whose group-like elements are indexed by the root lattice, the pivotal
element is the element `K_{2ρ}` of the sum `2ρ` of the positive roots. -/
theorem pivotalElement_rootLattice (B : Type*) [CommRing B] (ζ : Bˣ) :
    pivotalElement (RootDatum.rootLattice C) B ζ =
      RestrictedUq.K (RootDatum.rootLattice C) B ζ C.twoRho := by
  rw [pivotalElement]
  congr 1
  refine Finsupp.ext fun j => ?_
  simp [RootDatum.rootLattice]

/-- On a vector of weight `x` the pivotal element acts as the scalar `ζ ^ (2ρ, x)`. -/
theorem apply_pivotalElement {B : Type*} [CommRing B] {ζ : Bˣ} {V : Type*} [AddCommGroup V]
    [Module B V] {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x : I → ℤ}
    {v : V} (hv : v ∈ RestrictedUq.weightSpace ρ x) :
    ρ (pivotalElement (RootDatum.rootLattice C) B ζ) v =
      ((ζ ^ C.form C.twoRho x : Bˣ) : B) • v := by
  rw [pivotalElement_rootLattice, RestrictedUq.K_apply_of_mem_weightSpace hv]
  congr 3
  simp [CartanDatum.form, CartanDatum.weight, Finsupp.liftAddHom_apply, Finsupp.sum_fintype]

/-- For `𝔰𝔩₂` the pivotal element is the group-like element `K` of the simple root. -/
theorem pivotalElement_typeA_one (B : Type*) [CommRing B] (ζ : Bˣ) :
    pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ =
      RestrictedUq.K _ B ζ ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) := by
  rw [pivotalElement_rootLattice, CartanDatum.twoRho_typeA_one]

/-- For `𝔰𝔩₃`, with the positive roots `α₁`, `α₂`, `α₁ + α₂`, the pivotal element is
`K_{α₁} ^ 2 K_{α₂} ^ 2`. -/
theorem pivotalElement_typeA_two (B : Type*) [CommRing B] (ζ : Bˣ) :
    pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 2)) B ζ =
      RestrictedUq.K _ B ζ ((RootDatum.rootLattice (CartanDatum.typeA 2)).root 0) ^ 2 *
        RestrictedUq.K _ B ζ ((RootDatum.rootLattice (CartanDatum.typeA 2)).root 1) ^ 2 := by
  rw [pivotalElement_rootLattice, QuantumInvariant.twoRho_typeA_two, sq, sq, RestrictedUq.K_mul_K,
    RestrictedUq.K_mul_K, RestrictedUq.K_mul_K]
  simp [RootDatum.rootLattice, ← Finsupp.single_add]

/-- On the highest weight vector of the Weyl module of `𝔰𝔩₃` whose highest weight is the first
fundamental weight, the vector module, the pivotal element acts as `ζ ^ 2`. -/
theorem smul_highestWeightVector_typeA_two (ζ : ℚˣ) :
    Tilting.WeylModule.action (CartanDatum.typeA 2) ℚ ζ ![1, 0]
        (pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 2)) ℚ ζ)
        (Tilting.WeylModule.highestWeightVector (CartanDatum.typeA 2) ℚ ζ ![1, 0]) =
      (ζ : ℚ) ^ 2 •
        Tilting.WeylModule.highestWeightVector (CartanDatum.typeA 2) ℚ ζ ![1, 0] := by
  have h : (CartanDatum.typeA 2).form (CartanDatum.typeA 2).twoRho ![1, 0] = 2 := by
    have hd : ∀ i, (CartanDatum.typeA 2).d i = 1 := fun _ => rfl
    simp [CartanDatum.form, QuantumInvariant.twoRho_typeA_two, hd]
  rw [apply_pivotalElement (Tilting.WeylModule.highestWeightVector_mem_weightSpace _ ℚ ζ _), h]
  simp

/-- The quantum dimension of the Weyl module of highest weight `n` of `𝔰𝔩₂`, the trace of the
action of the pivotal element, is `ζ ^ n + ζ ^ (n - 2) + ⋯ + ζ ^ (-n)`. -/
theorem trace_pivotalElement (B : Type*) [CommRing B] (ζ : Bˣ) (n : ℕ) :
    LinearMap.trace B (Tilting.WeylModule (CartanDatum.typeA 1) B ζ fun _ => (n : ℤ))
        (Tilting.WeylModule.action _ B ζ _
          (pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 1)) B ζ)) =
      ∑ j : Fin (n + 1), ((ζ ^ ((n : ℤ) - 2 * (j : ℤ)) : Bˣ) : B) := by
  rw [pivotalElement_typeA_one, LinearMap.trace_eq_matrix_trace B (Module.Basis.ofEquivFun
    (Tilting.WeylModule.rankOneCoord (CartanDatum.typeA 1) B ζ (fun _ => (n : ℤ)) n rfl)),
    Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, ← Tilting.WeylModule.smul_eq_action,
    Tilting.WeylModule.rankOneCoord_K_root_smul, LinearEquiv.apply_symm_apply, Pi.single_eq_same,
    mul_one]
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one]

/-- For `𝔰𝔩₂` the inverse of the pivotal element, its image under the antipode, is not pivotal
unless `ζ ^ 4 = 1`: the conjugation by it is the inverse of the square of the antipode. -/
theorem not_isPivotalElem_antipode {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
    (hζ : (ζ : k) ^ 4 ≠ 1) :
    ¬ Hopf.IsPivotalElem k (HopfAlgebra.antipode k
      (pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ)) := by
  have hg := isPivotalElem_pivotalElement (RootDatum.rootLattice (CartanDatum.typeA 1))
    CartanDatum.isFiniteType_typeA_one k ζ
  intro h
  have h1 := (hg.antipode_antipode (RestrictedUq.E _ k ζ 0 1)).symm.trans
    (h.antipode_antipode (RestrictedUq.E _ k ζ 0 1))
  have hp : (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0
      ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) = 2 := by
    rw [LatticeDatum.pairing_root]
    decide
  rw [pivotalElement_typeA_one, RestrictedUq.antipode_K, RestrictedUq.antipode_K, neg_neg,
    RestrictedUq.K_mul_E, RestrictedUq.K_mul_E, smul_mul_assoc, smul_mul_assoc, mul_assoc,
    mul_assoc, RestrictedUq.K_mul_K_neg, RestrictedUq.K_neg_mul_K, map_neg, hp] at h1
  let e := Tilting.WeylModule.naturalCoord (CartanDatum.typeA 1) k ζ (fun _ => 1) rfl
  have h2 := congrArg (fun a => e (a • e.symm ![0, 1]) 0) h1
  have hE : e (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ 0 1 •
      e.symm ![0, 1]) = ![1, 0] := by
    rw [Tilting.naturalCoord_E_one_smul, LinearEquiv.apply_symm_apply]
    rfl
  simp only [mul_one, pow_one, smul_assoc, map_smul, hE] at h2
  have h3 : ζ ^ (2 : ℤ) = ζ ^ (-2 : ℤ) := Units.ext (by simpa using h2)
  refine hζ ?_
  have h4 : ζ ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, zpow_add]
    nth_rw 1 [h3]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
  exact congrArg Units.val h4

end Published.QuantumGroup.PivotalElementSanity
