/-
Tests of the weight spaces and of type 1 representations of the restricted quantum group.
-/
import Canon.QuantumGroup.RestrictedWeight
import Canon.Lemmas.QuantumGroup.RestrictedWeyl
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.Sl2Lattice
import Canon.Lemmas.Tilting.IntegralLattice
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.QuantumGroup.RestrictedWeightIndependence
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Tests for weight spaces at a value of the parameter

* The binomial coefficient with an integer upper argument: it is the Gaussian binomial for a
  natural upper argument, `[m choose 0] = 1`, `[m choose 1] = [m]`, `[-1 choose t] = (-1) ^ t`,
  `[0 choose t + 1] = 0`, it commutes with ring homomorphisms, and over a field with a parameter
  that is not a root of unity it is the product of the quotients `[m - j] / [j + 1]`.
* A weight vector is an eigenvector of each `K_i` with eigenvalue `ζ_i ^ x i`, and
  `[K_i; 0 choose 1]` multiplies it by the quantum integer `[x i]`; in a type 1 representation
  every `K_i` is diagonalisable with eigenvalues powers of `ζ_i`.
* Quantum `sl₂`: in the Weyl module of highest weight `n`, at any parameter of any commutative
  ring, the `j`-th basis vector has weight `n - 2 j`, and the module is of type 1
  (`exists_weyl_weightSpace`).  When the parameter has infinite order in a domain the weight
  spaces are exactly the coordinate lines (`exists_weyl_weightSpace_eq`).  At `ζ = -1` there is
  a representation on `ℚ ^ 3` on which `K` acts as the identity while the three basis vectors
  have the three weights `2`, `0`, `-2`, and the sum of two of them has no weight
  (`exists_weyl_two_neg_one`).
* The product of all Weyl modules of quantum `sl₂` at `ζ = 1` is not of type 1, although `K` acts
  on it as the identity (`exists_K_eq_one_not_isTypeOne`).
* For a long root (`d = 2`) a vector of weight `1` has `K` acting as `ζ ^ 2`, and on a vector of
  weight `2` the element `[K; 0 choose 1]` acts as the quantum integer `[2]` at `ζ ^ 2`
  (`exists_weightSpace_longRoot`, `exists_weightSpace_longRoot_two`).
* A sign character, on which `K` acts as `-1` and the binomial elements act as on a vector of
  weight `0`, has no weight vector other than zero and is not of type 1
  (`exists_sign_not_isTypeOne`).
* Tensor products: the binomial coefficients satisfy Vandermonde's identity, weights add under
  tensor products and tensor products of type 1 representations are of type 1
  (`qBinomialInt_add`, `tmul_mem_weightSpace`, `isTypeOne_tensorRep`, `weylEnd_tensorRep`).
* Duals: the coordinate functionals of a basis of weight vectors have the opposite weights in
  the dual representation, and over a field the dual of a finite-dimensional representation of
  type 1 is of type 1 (`coord_mem_weightSpace_dualRep`, `isTypeOne_dualRep`).
* Link with the weight spaces and type 1 modules of the quantum group `U_q` over a field
  (`QuantumGroup.weightSpace`, `QuantumGroup.IsTypeOne`): when a module over `U_ζ` and a
  representation of the restricted quantum group on the same space agree on the `K_i`, a vector
  of weight `x` for the representation has weight `C.weight x` in the module, and type 1 passes
  from the representation to the module (`weightSpace_le_weightSpace`,
  `isTypeOne_of_isTypeOne`).  When `ζ_i ^ 2 ≠ 1` for all `i`, every representation of the
  restricted quantum group is such a module (`exists_module`).
-/

namespace QuantumGroup.RestrictedWeightSanity

open RestrictedUq TensorProduct

section Binomial

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- For a natural upper argument the integer binomial is the Gaussian binomial. -/
theorem qBinomialInt_natCast (m t : ℕ) : qBinomialInt v (m : ℤ) t = qBinomial v m t := by
  rw [qBinomialInt, if_pos (Int.natCast_nonneg m), Int.toNat_natCast]

/-- `[m choose 0] = 1` for every integer `m`. -/
theorem qBinomialInt_zero_right (m : ℤ) : qBinomialInt v m 0 = 1 := by
  unfold qBinomialInt
  split_ifs
  · exact qBinomial_zero_right v _
  · rw [pow_zero, one_mul, qBinomial_zero_right]

/-- `[m choose 1]` is the quantum integer `[m]`, for every integer `m`. -/
theorem qBinomialInt_one_right (m : ℤ) : qBinomialInt v m 1 = qInt v m := by
  unfold qBinomialInt
  split_ifs with h
  · rw [qBinomial_one_right, Int.toNat_of_nonneg h]
  · have h1 : (-m).toNat + 1 - 1 = (-m).toNat := by omega
    rw [h1, qBinomial_one_right, Int.toNat_of_nonneg (by omega), qInt_neg]
    ring

/-- `[-1 choose t] = (-1) ^ t`. -/
theorem qBinomialInt_neg_one (t : ℕ) : qBinomialInt v (-1) t = (-1) ^ t := by
  have h1 : (-(-1 : ℤ)).toNat + t - 1 = t := by
    have : (-(-1 : ℤ)).toNat = 1 := by decide
    omega
  rw [qBinomialInt, if_neg (by decide), h1, qBinomial_self, mul_one]

/-- `[0 choose t + 1] = 0`. -/
theorem qBinomialInt_zero_succ (t : ℕ) : qBinomialInt v 0 (t + 1) = 0 := by
  rw [qBinomialInt, if_pos le_rfl, Int.toNat_zero]
  exact qBinomial_zero_succ v t

/-- Over a field, for a parameter that is not a root of unity, the integer binomial is the
product formula `[m choose t] = ∏ j < t, [m - j] / [j + 1]`. -/
theorem qBinomialInt_eq_prod {k : Type*} [Field k] (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (m : ℤ) (t : ℕ) :
    qBinomialInt v m t =
      ∏ j ∈ Finset.range t, (qInt v ((j : ℤ) + 1))⁻¹ * qInt v (m - j) :=
  (KBinomial.prod_qInt_eq_ite hv m t).symm

end Binomial


section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V)

/-- A weight space of weight `x` lies in the eigenspace of `K_i` for the eigenvalue
`ζ_i ^ x i`. -/
theorem weightSpace_le_eigenspace (x : I → ℤ) (i : I) :
    RestrictedUq.weightSpace ρ x ≤ Module.End.eigenspace
      (ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)))
      (((ζ ^ C.d i) ^ x i : Bˣ) : B) := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff]
  exact (hv i).1

/-- On a vector of weight `x` the element `[K_i; 0 choose 1]` acts as the quantum integer
`[x i]` at `ζ_i`. -/
theorem kBinomial_one_apply_of_mem {x : I → ℤ} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x) (i : I) :
    ρ (kBinomial (RootDatum.rootLattice C) B ζ i 0 1) v = qInt (ζ ^ C.d i) (x i) • v := by
  have h := (hv i).2 1
  unfold qBinomialInt at h
  split_ifs at h with h0
  · rw [qBinomial_one_right, Int.toNat_of_nonneg h0] at h
    exact h
  · have h1 : (-(x i)).toNat + 1 - 1 = (-(x i)).toNat := by omega
    rw [h1, qBinomial_one_right, Int.toNat_of_nonneg (by omega), qInt_neg, pow_one,
      neg_one_mul, neg_neg] at h
    exact h

/-- In a representation of type 1 the module is the sum of the eigenspaces of `K_i` for the
eigenvalues `ζ_i ^ m`, `m` an integer. -/
theorem iSup_eigenspace_of_isTypeOne (h : RestrictedUq.IsTypeOne ρ) (i : I) :
    ⨆ m : ℤ, Module.End.eigenspace
      (ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)))
      (((ζ ^ C.d i) ^ m : Bˣ) : B) = ⊤ := by
  rw [eq_top_iff, ← h]
  exact iSup_le fun x => (weightSpace_le_eigenspace ρ x i).trans (le_iSup (fun m : ℤ =>
    Module.End.eigenspace (ρ (K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i)))
      (((ζ ^ C.d i) ^ m : Bˣ) : B)) (x i))

/-- The sum is direct.  Over every commutative ring and at every unit, a representation is of
type 1 exactly when the module is the internal direct sum of its weight spaces: the weight
spaces are always independent, because the scalars by which the `K_i` and the binomial elements
`[K_i; 0 choose t]` act separate the integer weights. -/
theorem isTypeOne_iff_isInternal [DecidableEq (I → ℤ)] :
    RestrictedUq.IsTypeOne ρ ↔ DirectSum.IsInternal (RestrictedUq.weightSpace ρ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨fun h => ⟨RestrictedUq.weightSpace_iSupIndep ρ, h⟩, fun h => h.2⟩

end General


/-- The integer binomial commutes with ring homomorphisms. -/
theorem map_qBinomialInt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ) (m : ℤ)
    (t : ℕ) : f (qBinomialInt v m t) = qBinomialInt (Units.map (f : R →* S) v) m t := by
  unfold qBinomialInt
  split_ifs
  · exact map_qBinomial v f _ _
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial v f]

section Weyl

/-- The root datum of quantum `sl₂`: the root lattice of the Cartan datum of type `A₁`. -/
noncomputable abbrev sl2 : LatticeDatum (CartanDatum.typeA 1) (Fin 1 →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.typeA 1)

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- On the Weyl module of highest weight `n` of quantum `sl₂` the binomial element
`[K; c choose t]` acts by the diagonal matrix with entries `[n - 2 j + c choose t]`. -/
theorem weylRep_kBinomial (n : ℕ) (c : ℤ) (t : ℕ) :
    weylRep B ζ n (kBinomial sl2 B ζ 0 c t) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        qBinomialInt ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) t := by
  let _ := specializationAlgebra B ζ
  have h1 := Sl2Weyl.baseChangeRep_one_tmul (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1))
    (wt := Sl2Weyl.rootLatticeWeight _ n) (n := n)
    (hv := genericParameter_typeA_one_sub_inv_ne_zero)
    (hwt := Sl2Weyl.rootLatticeWeight_root _ n) (T := laurentSubalgebra ℤ ℚ)
    (hq := genericParameter_mem_laurentSubalgebra)
    (hq' := genericParameter_inv_mem_laurentSubalgebra) (B := B)
    ⟨kBinom ((genericParameter ℚ) ^ (CartanDatum.typeA 1).d 0)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
          ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) ℤ 0
        (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl
          ((CartanDatum.typeA 1).d_pos 0).ne') c t⟩
  refine h1.trans ?_
  have h2 : Sl2Weyl.integralRep (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
      (Sl2Weyl.rootLatticeWeight _ n) n genericParameter_typeA_one_sub_inv_ne_zero
      (Sl2Weyl.rootLatticeWeight_root _ n) (laurentSubalgebra ℤ ℚ)
      genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
      ⟨kBinom ((genericParameter ℚ) ^ (CartanDatum.typeA 1).d 0)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
          ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))
          (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA 1)) ℤ 0
        (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl
          ((CartanDatum.typeA 1).d_pos 0).ne') c t⟩ =
      Matrix.diagonal fun j : Fin (n + 1) =>
        qBinomialInt (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
          genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra ^
            (CartanDatum.typeA 1).d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) t := by
    apply Sl2Weyl.matrixIncl_injective
    rw [Sl2Weyl.matrixIncl_integralRep]
    refine (Sl2Weyl.rep_kBinom (fun m hm => genericParameter_pow_ne_one ℚ hm) c t).trans ?_
    rw [Sl2Weyl.matrixIncl_eq_map, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    unfold qBinomialInt
    split_ifs
    · exact (coe_qBinomial_unitOfMem _ _ _ _ _ _ _).symm
    · rw [map_mul, map_pow, map_neg, map_one]
      congr 1
      exact (coe_qBinomial_unitOfMem _ _ _ _ _ _ _).symm
  rw [h2, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  rw [map_qBinomialInt, map_pow, map_unitOfMem_genericParameter B ζ]
  have hd : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [hd, pow_one]

/-- The Weyl module of highest weight `n` of quantum `sl₂` at `ζ`, as a representation on
column vectors. -/
noncomputable def weylEnd (n : ℕ) :
    RestrictedUq sl2 B ζ →ₐ[B] Module.End B (Fin (n + 1) → B) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (n + 1)) (Fin (n + 1)) B ≃ₐ[B] _).toAlgHom.comp
    (weylRep B ζ n)

/-- The Weyl module acts on column vectors through its matrices. -/
theorem weylEnd_apply (n : ℕ) (u : RestrictedUq sl2 B ζ) (v : Fin (n + 1) → B) :
    weylEnd B ζ n u v = (weylRep B ζ n u).mulVec v :=
  rfl

/-- The image of a basis vector is a column of the matrix. -/
theorem weylEnd_single (n : ℕ) (u : RestrictedUq sl2 B ζ) (j : Fin (n + 1)) :
    weylEnd B ζ n u (Pi.single j 1) = fun a => weylRep B ζ n u a j := by
  rw [weylEnd_apply]
  funext a
  rw [Matrix.mulVec_single_one]
  rfl

/-- A column of a diagonal matrix is a multiple of a basis vector. -/
theorem diagonal_col {m : Type*} [DecidableEq m] (d : m → B) (j : m) :
    (fun a => Matrix.diagonal d a j) = d j • (Pi.single j 1 : m → B) := by
  funext a
  rw [Matrix.diagonal_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- In the Weyl module of highest weight `n` the `j`-th basis vector has weight `n - 2 j`. -/
theorem single_mem_weightSpace_weylEnd (n : ℕ) (j : Fin (n + 1)) (x : Fin 1 → ℤ)
    (hx : x 0 = (n : ℤ) - 2 * ((j : ℕ) : ℤ)) :
    Pi.single j 1 ∈ RestrictedUq.weightSpace (weylEnd B ζ n) x := by
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  refine ⟨?_, fun t => ?_⟩
  · rw [weylEnd_single, weylRep_K_root, hd, pow_one, hx, Sl2Weyl.K]
    exact diagonal_col B _ j
  · rw [weylEnd_single, weylRep_kBinomial, hd, pow_one, hx]
    simp only [add_zero]
    exact diagonal_col B _ j

/-- The Weyl modules of quantum `sl₂` are of type 1, at every parameter. -/
theorem isTypeOne_weylEnd (n : ℕ) : RestrictedUq.IsTypeOne (weylEnd B ζ n) := by
  rw [RestrictedUq.IsTypeOne, eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact Submodule.mem_iSup_of_mem (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ))
    (single_mem_weightSpace_weylEnd B ζ n j _ rfl)

/-- On the Weyl module `[K; c choose 1]` multiplies the `a`-th coordinate by `[n - 2 a + c]`. -/
theorem weylEnd_kBinomial_one (n : ℕ) (c : ℤ) (v : Fin (n + 1) → B) :
    weylEnd B ζ n (kBinomial sl2 B ζ 0 c 1) v =
      fun a : Fin (n + 1) => qInt ζ ((n : ℤ) - 2 * ((a : ℕ) : ℤ) + c) * v a := by
  rw [weylEnd_apply, weylRep_kBinomial_one]
  funext a
  rw [Matrix.mulVec_diagonal]

/-- On the Weyl module `K` multiplies the `a`-th coordinate by `ζ ^ (n - 2 a)`. -/
theorem weylEnd_K_root (n : ℕ) (v : Fin (n + 1) → B) :
    weylEnd B ζ n (K sl2 B ζ (sl2.root 0)) v =
      fun a : Fin (n + 1) => ((ζ ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : Bˣ) : B) * v a := by
  rw [weylEnd_apply, weylRep_K_root, Sl2Weyl.K]
  funext a
  rw [Matrix.mulVec_diagonal]

/-- Quantum `sl₂` at any unit `ζ` of any commutative ring has a representation on `B ^ (n + 1)`,
the Weyl module of highest weight `n`, in which the divided powers act by Gaussian binomials,
`[K; c choose 1]` multiplies the `j`-th basis vector by `[n - 2 j + c]`, the `j`-th basis vector
has weight `n - 2 j`, and which is of type 1. -/
theorem exists_weyl_weightSpace (n : ℕ) :
    ∃ ρ : RestrictedUq sl2 B ζ →ₐ[B] Module.End B (Fin (n + 1) → B),
      (∀ (r : ℕ) (j : Fin (n + 1)), ρ (E sl2 B ζ 0 r) (Pi.single j 1) =
        fun a : Fin (n + 1) => if (a : ℕ) + r = (j : ℕ) then qBinomial ζ (n - (a : ℕ)) r else 0) ∧
      (∀ (r : ℕ) (j : Fin (n + 1)), ρ (F sl2 B ζ 0 r) (Pi.single j 1) =
        fun a : Fin (n + 1) => if (a : ℕ) = (j : ℕ) + r then qBinomial ζ (a : ℕ) r else 0) ∧
      (∀ (c : ℤ) (j : Fin (n + 1)), ρ (kBinomial sl2 B ζ 0 c 1) (Pi.single j 1) =
        qInt ζ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c) • (Pi.single j 1 : Fin (n + 1) → B)) ∧
      (∀ (j : Fin (n + 1)) (x : Fin 1 → ℤ), x 0 = (n : ℤ) - 2 * ((j : ℕ) : ℤ) →
        Pi.single j 1 ∈ RestrictedUq.weightSpace ρ x) ∧
      RestrictedUq.IsTypeOne ρ := by
  refine ⟨weylEnd B ζ n, fun r j => ?_, fun r j => ?_, fun c j => ?_,
    single_mem_weightSpace_weylEnd B ζ n, isTypeOne_weylEnd B ζ n⟩
  · rw [weylEnd_single, weylRep_E]
    funext a
    rw [Sl2Weyl.EDiv_apply]
  · rw [weylEnd_single, weylRep_F]
    funext a
    rw [Sl2Weyl.FDiv_apply]
  · rw [weylEnd_single, weylRep_kBinomial_one]
    exact diagonal_col B _ j

/-- When `ζ` has infinite order in a domain, a vector of weight `x` of the Weyl module has no
coordinate at an index `a` with `n - 2 a ≠ x`. -/
theorem apply_eq_zero_of_mem_weightSpace [IsDomain B] (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (n : ℕ)
    {x : Fin 1 → ℤ} {v : Fin (n + 1) → B} (hv : v ∈ RestrictedUq.weightSpace (weylEnd B ζ n) x)
    (a : Fin (n + 1)) (ha : x 0 ≠ (n : ℤ) - 2 * ((a : ℕ) : ℤ)) : v a = 0 := by
  have h1 := congrFun ((hv 0).1) a
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [weylEnd_K_root, hd, pow_one, Pi.smul_apply, smul_eq_mul] at h1
  beta_reduce at h1
  have h2 : (((ζ ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : Bˣ) : B) - ((ζ ^ x 0 : Bˣ) : B)) * v a = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    apply ha
    have h4 : ζ ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) = ζ ^ x 0 := Units.ext (sub_eq_zero.mp h3)
    have h5 : ζ ^ (x 0 - ((n : ℤ) - 2 * ((a : ℕ) : ℤ))) = 1 := by
      rw [zpow_sub, h4, mul_inv_cancel]
    have := hζ _ h5
    omega
  · exact h3

/-- When `ζ` has infinite order in a domain, the weight spaces of the Weyl module of highest
weight `n` of quantum `sl₂` are the coordinate lines: the weight space of weight `n - 2 j` is
spanned by the `j`-th basis vector, and the other weight spaces are zero. -/
theorem exists_weyl_weightSpace_eq [IsDomain B] (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (n : ℕ) :
    ∃ ρ : RestrictedUq sl2 B ζ →ₐ[B] Module.End B (Fin (n + 1) → B),
      (∀ (r : ℕ) (j : Fin (n + 1)), ρ (E sl2 B ζ 0 r) (Pi.single j 1) =
        fun a : Fin (n + 1) => if (a : ℕ) + r = (j : ℕ) then qBinomial ζ (n - (a : ℕ)) r else 0) ∧
      (∀ (r : ℕ) (j : Fin (n + 1)), ρ (F sl2 B ζ 0 r) (Pi.single j 1) =
        fun a : Fin (n + 1) => if (a : ℕ) = (j : ℕ) + r then qBinomial ζ (a : ℕ) r else 0) ∧
      (∀ (j : Fin (n + 1)) (x : Fin 1 → ℤ), x 0 = (n : ℤ) - 2 * ((j : ℕ) : ℤ) →
        RestrictedUq.weightSpace ρ x = Submodule.span B {Pi.single j 1}) ∧
      ∀ x : Fin 1 → ℤ, (∀ j : Fin (n + 1), x 0 ≠ (n : ℤ) - 2 * ((j : ℕ) : ℤ)) →
        RestrictedUq.weightSpace ρ x = ⊥ := by
  refine ⟨weylEnd B ζ n, fun r j => ?_, fun r j => ?_, fun j x hx => ?_, fun x hx => ?_⟩
  · rw [weylEnd_single, weylRep_E]
    funext a
    rw [Sl2Weyl.EDiv_apply]
  · rw [weylEnd_single, weylRep_F]
    funext a
    rw [Sl2Weyl.FDiv_apply]
  · refine le_antisymm (fun v hv => ?_) ?_
    · have hv' : v = v j • Pi.single j 1 := by
        funext a
        rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
          refine apply_eq_zero_of_mem_weightSpace B ζ hζ n hv a ?_
          rw [hx]
          intro h'
          exact h (Fin.ext (by omega))
      rw [hv']
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact single_mem_weightSpace_weylEnd B ζ n j x hx
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    funext a
    exact apply_eq_zero_of_mem_weightSpace B ζ hζ n hv a (hx a)

end Weyl

section NegOne

/-- The quantum integer `[2]` at `-1` is `-2`. -/
theorem qInt_neg_one_unit_two : qInt (-1 : ℚˣ) 2 = -2 := by
  rw [qInt_two]
  norm_num

/-- The quantum integer `[4]` at `-1` is `-4`. -/
theorem qInt_neg_one_unit_four : qInt (-1 : ℚˣ) 4 = -4 := by
  have h := qInt_two_mul (-1 : ℚˣ) 3
  have h3 := qInt_two_mul (-1 : ℚˣ) 2
  have h2 := qInt_neg_one_unit_two
  have h1 := qInt_one (-1 : ℚˣ)
  have e1 : (3 : ℤ) + 1 = 4 := by norm_num
  have e2 : (3 : ℤ) - 1 = 2 := by norm_num
  have e3 : (2 : ℤ) + 1 = 3 := by norm_num
  have e4 : (2 : ℤ) - 1 = 1 := by norm_num
  rw [e1, e2, h2] at h
  rw [e3, e4, h2, h1] at h3
  linarith

/-- At `ζ = -1` over the rational numbers, quantum `sl₂` has a representation on `ℚ ^ 3` (in the
proof, the Weyl module of highest weight `2`) on which `K` acts as the identity, yet the basis
vectors have the distinct weights `2`, `0`, `-2`; the sum of the first two has no weight, and
there is no nonzero vector of weight `4`, although `(-1) ^ 4 = 1` is the eigenvalue of `K`.  So
the eigenvalues of `K` alone do not decide the weight. -/
theorem exists_weyl_two_neg_one :
    ∃ ρ : RestrictedUq sl2 ℚ (-1) →ₐ[ℚ] Module.End ℚ (Fin 3 → ℚ),
      ρ (K sl2 ℚ (-1) (sl2.root 0)) = 1 ∧
      Pi.single 0 1 ∈ RestrictedUq.weightSpace ρ (fun _ => 2) ∧
      Pi.single 1 1 ∈ RestrictedUq.weightSpace ρ (fun _ => 0) ∧
      Pi.single 2 1 ∈ RestrictedUq.weightSpace ρ (fun _ => -2) ∧
      (∀ x : Fin 1 → ℤ,
        (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℚ) ∉ RestrictedUq.weightSpace ρ x) ∧
      RestrictedUq.weightSpace ρ (fun _ => 4) = ⊥ := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  refine ⟨weylEnd ℚ (-1) 2, ?_,
    single_mem_weightSpace_weylEnd ℚ (-1) 2 0 _ (by simp),
    single_mem_weightSpace_weylEnd ℚ (-1) 2 1 _ (by simp),
    single_mem_weightSpace_weylEnd ℚ (-1) 2 2 _ (by simp), fun x hx => ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    rw [weylEnd_K_root, Module.End.one_apply]
    funext a
    have he : Even ((2 : ℤ) - 2 * ((a : ℕ) : ℤ)) := ⟨1 - ((a : ℕ) : ℤ), by ring⟩
    have : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [this, he.neg_one_zpow, Units.val_one, one_mul]
  · have h := kBinomial_one_apply_of_mem (weylEnd ℚ (-1) 2) hx 0
    rw [weylEnd_kBinomial_one, hd, pow_one] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    norm_num at h0 h1
    rw [← h1] at h0
    rw [qInt_neg_one_unit_two] at h0
    norm_num at h0
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have h := kBinomial_one_apply_of_mem (weylEnd ℚ (-1) 2) hv 0
    rw [weylEnd_kBinomial_one, hd, pow_one] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    norm_num at h0 h1 h2
    have e2 : qInt (-1 : ℚˣ) (-2) = 2 := by rw [qInt_neg, qInt_neg_one_unit_two]; norm_num
    rw [qInt_neg_one_unit_two, qInt_neg_one_unit_four] at h0
    rw [qInt_neg_one_unit_four] at h1
    rw [e2, qInt_neg_one_unit_four] at h2
    have h0' : v 0 = 0 := h0.resolve_left (by norm_num)
    have h1' : v 1 = 0 := h1.resolve_left (by norm_num)
    have h2' : v 2 = 0 := h2.resolve_left (by norm_num)
    funext a
    fin_cases a
    · exact h0'
    · exact h1'
    · exact h2'

end NegOne

section Product

/-- The representation of quantum `sl₂` on the product of all its Weyl modules, every element
acting in each component. -/
noncomputable def weylPi (B : Type*) [CommRing B] (ζ : Bˣ) :
    RestrictedUq sl2 B ζ →ₐ[B] Module.End B (∀ n : ℕ, Fin (n + 1) → B) :=
  AlgHom.ofLinearMap
    { toFun := fun u => LinearMap.pi fun n => (weylEnd B ζ n u).comp (LinearMap.proj n)
      map_add' := fun u u' => by ext v n a; simp
      map_smul' := fun c u => by ext v n a; simp }
    (by ext v n a; simp) (fun u u' => by ext v n a; simp)

/-- At `ζ = 1` a vector of type 1 of the product of the Weyl modules has only finitely many
components with a nonzero highest weight coordinate. -/
theorem finite_of_mem_iSup_weightSpace {v : ∀ n : ℕ, Fin (n + 1) → ℚ}
    (hv : v ∈ ⨆ x : Fin 1 → ℤ, RestrictedUq.weightSpace (weylPi ℚ 1) x) :
    {n : ℕ | v n 0 ≠ 0}.Finite := by
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    refine (Set.finite_singleton (x 0).toNat).subset fun n hn => ?_
    have h := congrFun (congrFun (kBinomial_one_apply_of_mem (weylPi ℚ 1) hv 0) n) 0
    have h' : weylEnd ℚ 1 n (kBinomial sl2 ℚ 1 0 0 1) (v n) 0 =
      qInt (1 ^ (CartanDatum.typeA 1).d 0) (x 0) * v n 0 := h
    rw [weylEnd_kBinomial_one, one_pow, qInt_one_unit] at h'
    beta_reduce at h'
    rw [qInt_one_unit] at h'
    have h3 := Int.cast_injective (mul_right_cancel₀ hn h')
    rw [Fin.val_zero] at h3
    rw [Set.mem_singleton_iff]
    omega
  | zero => simp
  | add v w _ _ hv hw =>
    refine (hv.union hw).subset fun n hn => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hn (by rw [Pi.add_apply, Pi.add_apply, h.1, h.2, add_zero])

/-- At `ζ = 1` over the rational numbers `K` acts as the identity on the product of all Weyl
modules of quantum `sl₂`, yet the product is not of type 1: a vector with components in
infinitely many weights is no sum of weight vectors.  So it is not enough for type 1 that every
`K_i` is diagonalisable with powers of `ζ_i` as eigenvalues. -/
theorem exists_K_eq_one_not_isTypeOne :
    ∃ ρ : RestrictedUq sl2 ℚ 1 →ₐ[ℚ] Module.End ℚ (∀ n : ℕ, Fin (n + 1) → ℚ),
      ρ (K sl2 ℚ 1 (sl2.root 0)) = 1 ∧ ¬ RestrictedUq.IsTypeOne ρ := by
  refine ⟨weylPi ℚ 1, ?_, fun h => ?_⟩
  · refine LinearMap.ext fun v => funext fun n => ?_
    refine (weylEnd_K_root ℚ 1 n (v n)).trans (funext fun a => ?_)
    rw [one_zpow, Units.val_one, one_mul, Module.End.one_apply]
  · have h1 : (fun n => Pi.single 0 1 : ∀ n : ℕ, Fin (n + 1) → ℚ) ∈
        ⨆ x : Fin 1 → ℤ, RestrictedUq.weightSpace (weylPi ℚ 1) x := by
      rw [show (⨆ x : Fin 1 → ℤ, RestrictedUq.weightSpace (weylPi ℚ 1) x) = ⊤ from h]
      exact Submodule.mem_top
    refine Set.infinite_univ (α := ℕ) ((finite_of_mem_iSup_weightSpace h1).subset fun n _ => ?_)
    rw [Set.mem_ofPred_eq, Pi.single_eq_same]
    exact one_ne_zero

end Product


section Sign

/-- The binomial elements `[K; 0 choose t + 1]` built on two equal elements vanish. -/
theorem kBinom_self_zero_succ {k U : Type*} [Field k] [Ring U] [Algebra k U] (v : kˣ) (a : U)
    (t : ℕ) : kBinom v a a 0 (t + 1) = 0 := by
  induction t with
  | zero =>
    rw [kBinom, kBinom, kBracket]
    simp
  | succ t ih => rw [kBinom, ih, zero_mul]

/-- Every sign character kills the binomial elements `[K_i; 0 choose t]`, `t ≠ 0`. -/
theorem signHom_kBinomial_zero_succ {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (s : Λ →+ ℤ) (i : I) (t : ℕ) :
    signHom R B ζ s (kBinomial R B ζ i 0 (t + 1)) = 0 := by
  refine (signHom_one_tmul R B ζ s _).trans ?_
  have h : Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective s ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
        (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') 0 (t + 1)⟩ = 0 := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralSignHom (genericParameter ℚ) R
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective s _).trans ?_
    rw [map_kBinom, Uq.signHom_K, Uq.signHom_K, map_neg, zpow_neg, ← inv_zpow, inv_neg_one,
      kBinom_self_zero_succ]
    rfl
  exact (congrArg _ h).trans (map_zero _)

/-- A sign character of quantum `sl₂` at the parameter `2` over the rational numbers: the
divided powers act as zero, `K` acts as `-1`, and the binomial elements `[K; 0 choose t]` act as
the binomial coefficients `[0 choose t]` of the weight `0`.  As `-1` is no power of `2`, every
weight space is zero and the representation is not of type 1: the binomial elements alone do
not decide the weight either. -/
theorem exists_sign_not_isTypeOne :
    ∃ ρ : RestrictedUq sl2 ℚ (Units.mk0 2 two_ne_zero) →ₐ[ℚ] Module.End ℚ ℚ,
      (∀ r : ℕ, r ≠ 0 → ρ (E sl2 ℚ (Units.mk0 2 two_ne_zero) 0 r) = 0) ∧
      (∀ r : ℕ, r ≠ 0 → ρ (F sl2 ℚ (Units.mk0 2 two_ne_zero) 0 r) = 0) ∧
      ρ (K sl2 ℚ (Units.mk0 2 two_ne_zero) (sl2.root 0)) = -1 ∧
      (∀ t : ℕ, ρ (kBinomial sl2 ℚ (Units.mk0 2 two_ne_zero) 0 0 t) =
        algebraMap ℚ (Module.End ℚ ℚ) (qBinomialInt (Units.mk0 (2 : ℚ) two_ne_zero) 0 t)) ∧
      (∀ x : Fin 1 → ℤ, RestrictedUq.weightSpace ρ x = ⊥) ∧
      ¬ RestrictedUq.IsTypeOne ρ := by
  have hK : signHom sl2 ℚ (Units.mk0 2 two_ne_zero) (Finsupp.applyAddHom (0 : Fin 1))
      (K sl2 ℚ (Units.mk0 2 two_ne_zero) (sl2.root 0)) = -1 := by
    rw [signHom_K]
    have h1 : (Finsupp.applyAddHom (0 : Fin 1)) (sl2.root 0) = (1 : ℤ) := by
      change (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = 1
      rw [Finsupp.single_eq_same]
    rw [h1, zpow_one]
    rfl
  have hbot : ∀ x : Fin 1 → ℤ, RestrictedUq.weightSpace ((Algebra.lmul ℚ ℚ).comp
      (signHom sl2 ℚ (Units.mk0 2 two_ne_zero) (Finsupp.applyAddHom (0 : Fin 1)))) x = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    have h := (hv 0).1
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [AlgHom.comp_apply, hK, hd, pow_one] at h
    have h2 : (-1 : ℚ) * v = (((Units.mk0 (2 : ℚ) two_ne_zero) ^ x 0 : ℚˣ) : ℚ) * v := h
    have h3 : (0 : ℚ) < (((Units.mk0 (2 : ℚ) two_ne_zero) ^ x 0 : ℚˣ) : ℚ) := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact zpow_pos two_pos _
    have h4 : ((((Units.mk0 (2 : ℚ) two_ne_zero) ^ x 0 : ℚˣ) : ℚ) + 1) * v = 0 := by
      linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · linarith
    · exact h5
  refine ⟨(Algebra.lmul ℚ ℚ).comp
    (signHom sl2 ℚ (Units.mk0 2 two_ne_zero) (Finsupp.applyAddHom (0 : Fin 1))),
    fun r hr => ?_, fun r hr => ?_, ?_, fun t => ?_, hbot, ?_⟩
  · rw [AlgHom.comp_apply, signHom_E _ _ _ _ _ hr, map_zero]
  · rw [AlgHom.comp_apply, signHom_F _ _ _ _ _ hr, map_zero]
  · rw [AlgHom.comp_apply, hK, map_neg, map_one]
  · rcases t with _ | t
    · rw [kBinomial_zero, map_one, qBinomialInt_zero_right, map_one]
    · rw [AlgHom.comp_apply, signHom_kBinomial_zero_succ, map_zero, qBinomialInt_zero_succ,
        map_zero]
  · rw [RestrictedUq.IsTypeOne]
    simp only [hbot, iSup_bot]
    exact bot_ne_top

end Sign

section Link

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] (ζ : kˣ)
variable {V : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k ζ (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k ζ (RootDatum.rootLattice C)) V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- Link with the weight spaces of modules over the quantum group `U_q`.  Let `V` be a module
over `U_ζ` of the root lattice datum, over a field, and let `ρ` be a representation of the
restricted quantum group at `ζ` on the same space, in which every `K_i` acts as it does in the
module.  Then the vectors of weight `x` for `ρ` have weight `C.weight x`, the weight with
coordinates `x`, in the module. -/
theorem weightSpace_le_weightSpace
    (hK : ∀ (i : I) (v : V),
      ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) v =
        Uq.K k ζ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v)
    (x : I → ℤ) :
    RestrictedUq.weightSpace ρ x ≤
      QuantumGroup.weightSpace ζ (RootDatum.rootLattice C) V (C.weight x) := by
  intro v hv
  rw [mem_weightSpace_rootLattice_iff]
  intro i
  have h := (hv i).1
  rw [hK] at h
  rw [CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]
  exact h

/-- Link with the type 1 modules over the quantum group `U_q`: in the situation of
`weightSpace_le_weightSpace`, if `ρ` is of type 1 then so is the module. -/
theorem isTypeOne_of_isTypeOne
    (hK : ∀ (i : I) (v : V),
      ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) v =
        Uq.K k ζ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v)
    (h : RestrictedUq.IsTypeOne ρ) :
    QuantumGroup.IsTypeOne ζ (RootDatum.rootLattice C) V := by
  rw [QuantumGroup.isTypeOne_iff_iSup, eq_top_iff, ← h]
  refine iSup_le fun x => (weightSpace_le_weightSpace ζ ρ hK x).trans ?_
  refine le_iSup₂_of_le (C.weight x) (fun i => ?_) le_rfl
  rw [LatticeDatum.weight_rootLattice_root]
  exact dvd_mul_right _ _

end Link

section Pullback

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] (ζ : kˣ)
variable {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- Link with the weight spaces and the type 1 modules of the quantum group `U_q`, over a field
and at a parameter with `ζ_i ^ 2 ≠ 1` for all `i`: every representation `ρ` of the restricted
quantum group is a module over `U_ζ` in which `E_i`, `F_i`, `K_μ` act as `E_i^(1)`, `F_i^(1)`,
`K_μ`; the vectors of weight `x` for `ρ` have weight `C.weight x` in this module, and the module
is of type 1 when `ρ` is. -/
theorem exists_module (hζ : ∀ i, (ζ ^ C.d i) ^ 2 ≠ 1) :
    ∃ (_ : Module (Uq k ζ (RootDatum.rootLattice C)) V)
      (_ : IsScalarTower k (Uq k ζ (RootDatum.rootLattice C)) V),
      (∀ (i : I) (v : V), Uq.E k ζ (RootDatum.rootLattice C) i • v =
        ρ (E (RootDatum.rootLattice C) k ζ i 1) v) ∧
      (∀ (i : I) (v : V), Uq.F k ζ (RootDatum.rootLattice C) i • v =
        ρ (F (RootDatum.rootLattice C) k ζ i 1) v) ∧
      (∀ (μ : I →₀ ℤ) (v : V), Uq.K k ζ (RootDatum.rootLattice C) μ • v =
        ρ (K (RootDatum.rootLattice C) k ζ μ) v) ∧
      (∀ x : I → ℤ, RestrictedUq.weightSpace ρ x ≤
        QuantumGroup.weightSpace ζ (RootDatum.rootLattice C) V (C.weight x)) ∧
      (RestrictedUq.IsTypeOne ρ → QuantumGroup.IsTypeOne ζ (RootDatum.rootLattice C) V) := by
  have hne : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0 := by
    intro i h
    apply hζ i
    have h1 : ζ ^ C.d i = (ζ ^ C.d i)⁻¹ := Units.ext (sub_eq_zero.mp h)
    rw [pow_two]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  let c := ofUq (RootDatum.rootLattice C) k ζ hne
  let _ : Module (Uq k ζ (RootDatum.rootLattice C)) V := Module.compHom V (ρ.comp c).toRingHom
  have hsmul : ∀ (u : Uq k ζ (RootDatum.rootLattice C)) (v : V), u • v = ρ (c u) v :=
    fun _ _ => rfl
  have : IsScalarTower k (Uq k ζ (RootDatum.rootLattice C)) V := ⟨fun a u v => by
    rw [hsmul, hsmul, map_smul, map_smul, LinearMap.smul_apply]⟩
  have hK : ∀ (i : I) (v : V),
      ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) v =
        Uq.K k ζ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v :=
    fun i v => by rw [hsmul, ofUq_K]
  refine ⟨inferInstance, inferInstance, fun i v => ?_, fun i v => ?_, fun μ v => ?_,
    weightSpace_le_weightSpace ζ ρ hK, isTypeOne_of_isTypeOne ζ ρ hK⟩
  · rw [hsmul, ofUq_E]
  · rw [hsmul, ofUq_F]
  · rw [hsmul, ofUq_K]

end Pullback

section Tensor

/-- Vandermonde's identity for the binomial coefficients with integer upper arguments, at every
unit `v` of every commutative ring:
`[a + b choose t] = ∑ j, v^(a j) [a choose t - j] v^(-b (t - j)) [b choose j]`. -/
theorem qBinomialInt_add {R : Type*} [CommRing R] (v : Rˣ) (a b : ℤ) (t : ℕ) :
    qBinomialInt v (a + b) t =
      ∑ j ∈ Finset.range (t + 1),
        ((v ^ a : Rˣ) : R) ^ j * qBinomialInt v a (t - j) *
          ((((v ^ b)⁻¹ : Rˣ) : R) ^ (t - j) * qBinomialInt v b j) :=
  _root_.QuantumGroup.qBinomialInt_add v a b t

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

/-- Weights add under tensor products: in the tensor product of two representations, on which
the restricted quantum group acts through its coproduct, the tensor product of a vector of
weight `x` and a vector of weight `y` has weight `x + y`. -/
theorem tmul_mem_weightSpace {x y : I → ℤ} {v : V} {w : W}
    (hv : v ∈ RestrictedUq.weightSpace ρ x) (hw : w ∈ RestrictedUq.weightSpace σ y) :
    v ⊗ₜ[B] w ∈ RestrictedUq.weightSpace (Hopf.tensorRep ρ σ) (x + y) :=
  RestrictedUq.tmul_mem_weightSpace hv hw

/-- The tensor product of two representations of type 1 is of type 1. -/
theorem isTypeOne_tensorRep (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    RestrictedUq.IsTypeOne (Hopf.tensorRep ρ σ) :=
  RestrictedUq.isTypeOne_tensorRep hρ hσ

/-- Quantum `sl₂`, at every unit `ζ` of every commutative algebra over the rational numbers: in
the tensor product of the Weyl modules of highest weights `m` and `n` the vector `e_i ⊗ e_j`
has weight `m + n - 2 (i + j)`, and the tensor product is of type 1. -/
theorem weylEnd_tensorRep (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ) (m n : ℕ) :
    (∀ (i : Fin (m + 1)) (j : Fin (n + 1)) (x : Fin 1 → ℤ),
      x 0 = (m : ℤ) + n - 2 * (((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) →
        (Pi.single i 1 : Fin (m + 1) → B) ⊗ₜ[B] (Pi.single j 1 : Fin (n + 1) → B) ∈
          RestrictedUq.weightSpace (Hopf.tensorRep (weylEnd B ζ m) (weylEnd B ζ n)) x) ∧
      RestrictedUq.IsTypeOne (Hopf.tensorRep (weylEnd B ζ m) (weylEnd B ζ n)) := by
  refine ⟨fun i j x hx => ?_, isTypeOne_tensorRep (isTypeOne_weylEnd B ζ m)
    (isTypeOne_weylEnd B ζ n)⟩
  have h := tmul_mem_weightSpace
    (single_mem_weightSpace_weylEnd B ζ m i (fun _ => (m : ℤ) - 2 * ((i : ℕ) : ℤ)) rfl)
    (single_mem_weightSpace_weylEnd B ζ n j (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) rfl)
  have hxy : x = (fun _ => (m : ℤ) - 2 * ((i : ℕ) : ℤ)) + fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by
    funext a
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [hx, Pi.add_apply]
    ring
  rw [hxy]
  exact h

end Tensor

section Dual

variable {I : Type*} {C : CartanDatum I}

/-- Weights change sign on duals: the coordinate functionals of a basis of weight vectors are
weight vectors of the dual representation, on which the restricted quantum group acts through
its antipode, and their weights are the opposite weights. -/
theorem coord_mem_weightSpace_dualRep {B : Type*} [CommRing B] [Algebra ℚ B] {ζ : Bˣ}
    {V : Type*} [AddCommGroup V] [Module B V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {ι : Type*}
    (b : Module.Basis ι B V) (x : ι → I → ℤ) (hb : ∀ j, b j ∈ RestrictedUq.weightSpace ρ (x j))
    (j : ι) : b.coord j ∈ RestrictedUq.weightSpace (Hopf.dualRep ρ) (-(x j)) :=
  RestrictedUq.coord_mem_weightSpace_dualRep b x hb j

/-- Over a field, the dual of a finite-dimensional representation of type 1 is of type 1. -/
theorem isTypeOne_dualRep {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ} {V : Type*}
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
    (h : RestrictedUq.IsTypeOne ρ) : RestrictedUq.IsTypeOne (Hopf.dualRep ρ) :=
  h.dualRep

/-- Quantum `sl₂`: in the dual of the Weyl module of highest weight `n` the `j`-th coordinate
functional has weight `2 j - n`. -/
theorem coord_mem_weightSpace_dualRep_weylEnd (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)
    (n : ℕ) (j : Fin (n + 1)) :
    (Pi.basisFun B (Fin (n + 1))).coord j ∈
      RestrictedUq.weightSpace (Hopf.dualRep (weylEnd B ζ n))
        (fun _ => 2 * ((j : ℕ) : ℤ) - (n : ℤ)) := by
  have h := coord_mem_weightSpace_dualRep (Pi.basisFun B (Fin (n + 1)))
    (fun (l : Fin (n + 1)) (_ : Fin 1) => (n : ℤ) - 2 * ((l : ℕ) : ℤ))
    (fun l => by
      rw [Pi.basisFun_apply]
      exact single_mem_weightSpace_weylEnd B ζ n l _ rfl) j
  have hx : (fun _ : Fin 1 => 2 * ((j : ℕ) : ℤ) - (n : ℤ)) =
      -(fun _ : Fin 1 => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) := by
    funext a
    rw [Pi.neg_apply]
    ring
  rw [hx]
  exact h

end Dual

section Datum

/-- The Cartan datum of quantum `sl₂` used above: Cartan matrix `(2)` and `d = 1`, so that
`ζ_i = ζ`. -/
theorem typeA_one_cartan_d :
    (CartanDatum.typeA 1).cartan 0 0 = 2 ∧ (CartanDatum.typeA 1).d 0 = 1 := by
  exact ⟨by decide, rfl⟩

end Datum


section LongRoot

/-- The Cartan datum of a single long root: Cartan matrix `(2)` and `d = 2`, so that
`ζ_i = ζ ^ 2`. -/
def longRoot : CartanDatum (Fin 1) where
  cartan := !![2]
  d _ := 2
  cartan_diag i := by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  cartan_nonpos i j h := absurd (Subsingleton.elim i j) h
  d_pos _ := two_pos
  symm i j := by rw [Subsingleton.elim i j]

/-- The symmetrizer enters the weights: for the datum `longRoot`, at the parameter `2` over the
rational numbers, there is a vector of weight `1` on which `K` acts as `4 = ζ ^ 2`, not as
`2 = ζ`. -/
theorem exists_weightSpace_longRoot :
    ∃ (ρ : RestrictedUq (RootDatum.rootLattice longRoot) ℚ (Units.mk0 2 two_ne_zero) →ₐ[ℚ]
        Module.End ℚ (Fin 2 → ℚ)) (v : Fin 2 → ℚ), v ≠ 0 ∧
      v ∈ RestrictedUq.weightSpace ρ (fun _ => 1) ∧
      ρ (K (RootDatum.rootLattice longRoot) ℚ (Units.mk0 2 two_ne_zero)
        ((RootDatum.rootLattice longRoot).root 0)) v = (4 : ℚ) • v := by
  let ζ : ℚˣ := Units.mk0 2 two_ne_zero
  let _ := specializationAlgebra ℚ ζ
  have hv : ((genericParameter ℚ ^ longRoot.d default : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ longRoot.d default)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 :=
    val_sub_val_inv_ne_zero _
      (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one (longRoot.d_pos default).ne')
  let R := RootDatum.rootLattice longRoot
  let rep := Sl2Weyl.baseChangeRep (genericParameter ℚ) R (Sl2Weyl.rootLatticeWeight _ 1) 1 hv
    (Sl2Weyl.rootLatticeWeight_root _ 1) (laurentSubalgebra ℤ ℚ)
    genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra ℚ
  have hK : rep (K R ℚ ζ (R.root 0)) = Matrix.diagonal fun j : Fin 2 =>
      (((ζ ^ 2) ^ ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) : ℚˣ) : ℚ) := by
    refine (Sl2Weyl.baseChangeRep_K (R := R) (R.root 0)
      (Algebra.subset_adjoin (Or.inr ⟨R.root 0, rfl⟩))).trans ?_
    rw [map_unitOfMem_genericParameter ℚ ζ]
    congr 1
    funext j
    have h1 : Sl2Weyl.rootLatticeWeight longRoot 1 (R.root 0) = (longRoot.d 0 : ℤ) * (1 : ℕ) :=
      Sl2Weyl.rootLatticeWeight_root longRoot 1
    have h2 : R.pairing default (R.root 0) = (longRoot.d 0 : ℤ) * longRoot.cartan 0 0 :=
      R.pairing_root 0 default
    rw [h1, h2, longRoot.cartan_diag, ← zpow_natCast, ← zpow_mul]
    have hd : (longRoot.d 0 : ℤ) = 2 := rfl
    rw [hd]
    congr 2
    push_cast
    ring
  have hB : ∀ t, rep (kBinomial R ℚ ζ 0 0 t) = Matrix.diagonal fun j : Fin 2 =>
      qBinomialInt (ζ ^ 2) ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) t := by
    intro t
    refine (Sl2Weyl.baseChangeRep_one_tmul (R := R) _).trans ?_
    have h2 : Sl2Weyl.integralRep (genericParameter ℚ) R (Sl2Weyl.rootLatticeWeight _ 1) 1 hv
        (Sl2Weyl.rootLatticeWeight_root _ 1) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        ⟨kBinom ((genericParameter ℚ) ^ longRoot.d 0)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root 0))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root 0)) 0 t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ 0
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (longRoot.d_pos 0).ne') 0 t⟩ =
        Matrix.diagonal fun j : Fin 2 =>
          qBinomialInt (unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
            genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra ^
              longRoot.d default) ((1 : ℤ) - 2 * ((j : ℕ) : ℤ)) t := by
      apply Sl2Weyl.matrixIncl_injective
      rw [Sl2Weyl.matrixIncl_integralRep]
      refine (Sl2Weyl.rep_kBinom (fun m hm => genericParameter_pow_ne_one ℚ hm) 0 t).trans ?_
      rw [Sl2Weyl.matrixIncl_eq_map, Matrix.diagonal_map (map_zero _)]
      congr 1
      funext j
      simp only [Nat.cast_one, add_zero]
      unfold qBinomialInt
      split_ifs
      · exact (coe_qBinomial_unitOfMem _ _ _ _ _ _ _).symm
      · rw [map_mul, map_pow, map_neg, map_one]
        congr 1
        exact (coe_qBinomial_unitOfMem _ _ _ _ _ _ _).symm
    refine (congrArg (fun M => M.map (algebraMap (laurentSubalgebra ℤ ℚ) ℚ)) h2).trans ?_
    refine (Matrix.diagonal_map (map_zero _)).trans ?_
    congr 1
    funext j
    rw [map_qBinomialInt, map_pow, map_unitOfMem_genericParameter ℚ ζ]
    rfl
  refine ⟨(Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom.comp rep,
    Pi.single 0 1, by simp, fun i => ?_, ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨?_, fun t => ?_⟩
    · show Matrix.mulVec (rep (K R ℚ ζ (R.root 0))) (Pi.single 0 1) = _
      rw [hK, Matrix.mulVec_single_one]
      exact diagonal_col ℚ _ 0
    · show Matrix.mulVec (rep (kBinomial R ℚ ζ 0 0 t)) (Pi.single 0 1) = _
      rw [hB, Matrix.mulVec_single_one]
      exact diagonal_col ℚ _ 0
  · show Matrix.mulVec (rep (K R ℚ ζ (R.root 0))) (Pi.single 0 1) = _
    rw [hK, Matrix.mulVec_single_one]
    refine (diagonal_col ℚ _ 0).trans ?_
    congr 1

/-- The symmetrizer enters the binomial elements too: for the datum `longRoot`, at the parameter
`2` over the rational numbers, there is a vector of weight `2` on which `[K; 0 choose 1]` acts as
`17 / 4`, the quantum integer `[2]` at `ζ ^ 2 = 4`, not as `5 / 2`, the one at `ζ`. -/
theorem exists_weightSpace_longRoot_two :
    ∃ (ρ : RestrictedUq (RootDatum.rootLattice longRoot) ℚ (Units.mk0 2 two_ne_zero) →ₐ[ℚ]
        Module.End ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))) (v : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)), v ≠ 0 ∧
      v ∈ RestrictedUq.weightSpace ρ (fun _ => 2) ∧
      ρ (kBinomial (RootDatum.rootLattice longRoot) ℚ (Units.mk0 2 two_ne_zero) 0 0 1) v =
        (17 / 4 : ℚ) • v := by
  obtain ⟨ρ, v, hv, hx, -⟩ := exists_weightSpace_longRoot
  have h := tmul_mem_weightSpace hx hx
  refine ⟨Hopf.tensorRep ρ ρ, v ⊗ₜ[ℚ] v, fun h0 => hv ?_, h, ?_⟩
  · funext i
    have h1 := congrArg
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj i) (LinearMap.proj i)) h0
    exact mul_self_eq_zero.mp h1
  · refine (kBinomial_one_apply_of_mem _ h 0).trans ?_
    congr 1
    have hd : longRoot.d 0 = 2 := rfl
    rw [hd, Pi.add_apply, one_add_one_eq_two, qInt_two]
    norm_num

end LongRoot

end QuantumGroup.RestrictedWeightSanity
