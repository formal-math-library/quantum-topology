import Canon.Published.QuantumGroup.CharacterAt
import Canon.Published.QuantumGroup.SMatrixNumerator.Sanity
import Canon.Lemmas.Tilting.Character.Evaluation
import Canon.Lemmas.Tilting.Character.Tensor
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.TypeA.VectorRepresentation
import Mathlib

/-!
# Tests for the character of a representation at a point of the torus

* The value is the trace of the element `K_{2 (x + ρ)}` of the quantum group, whenever `x` lies in
  the root lattice; at `x = 0` it is the quantum dimension, the trace of `K_{2 ρ}`.
* A basis of weight vectors computes the value; it is additive on direct sums and multiplicative
  on tensor products.
* On a Weyl module the value is the quotient of alternating sums given by Weyl's character
  formula, as in the `S`-matrix of the quantum group.
* The quantum dimension of the natural module of `sl_(n + 1)` is the quantum integer `[n + 1]`.
-/

namespace Published.QuantumGroup.CharacterAtSanity

open _root_.QuantumGroup CartanDatum SMatrixNumeratorSanity

universe u

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type u} [Field K] {q : Kˣ}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (φ : RestrictedUq (RootDatum.rootLattice C) K q →ₐ[K] Module.End K V)
  (ψ : RestrictedUq (RootDatum.rootLattice C) K q →ₐ[K] Module.End K W) (s : Kˣ) (x : I → ℤ)

/-- The value is that of the formal character of `V` under the character `μ ↦ q ^ (2 (x + ρ, μ))`
of the weight lattice. -/
theorem characterAt_eq_expEval [Module.Finite K V] :
    characterAt φ s x = expEval s (twoForm C (x + C.rho)) (RestrictedUq.character φ) := by
  rw [characterAt, expEval_apply]
  refine finsum_congr fun μ => ?_
  rw [RestrictedUq.coeff_character, Int.cast_natCast, C.scaledWeightForm_comm]
  rfl

/-- **The torus acts.** At a weight `x` in the root lattice the value is the trace of the element
`K_{2 (x + ρ)}` of the quantum group. -/
theorem characterAt_toWeight [Module.Finite K V] (hC : C.IsFiniteType)
    (hφ : RestrictedUq.IsTypeOne φ) (hs : s ^ C.index = q) (β : I →₀ ℤ) :
    characterAt φ s (C.toWeight β) = LinearMap.trace K V
      (φ (RestrictedUq.K (RootDatum.rootLattice C) K q ((2 : ℤ) • β + C.twoRho))) := by
  subst hs
  rw [RestrictedUq.trace_K_eq_finsum_finrank φ hφ, characterAt]
  refine finsum_congr fun μ => ?_
  have h : (C.toWeight ((2 : ℤ) • β + C.twoRho : I →₀ ℤ) : I → ℤ) =
      (2 : ℤ) • (C.toWeight β + C.rho) := by
    rw [Finsupp.coe_add, toWeight_add, Finsupp.coe_smul, toWeight_smul, hC.toWeight_twoRho,
      smul_add, ofNat_zsmul, ofNat_zsmul]
  have h2 := C.scaledWeightForm_toWeight_left ((2 : ℤ) • β + C.twoRho : I →₀ ℤ) μ
  rw [h, C.scaledWeightForm_smul_left, C.scaledWeightForm_comm] at h2
  rw [h2, zpow_mul, weight_apply, form, Finsupp.sum_fintype _ _ fun _ => zero_mul _]

/-- **The quantum dimension.** At `x = 0` the value is the trace of `K_{2 ρ}`. -/
theorem characterAt_zero [Module.Finite K V] (hC : C.IsFiniteType)
    (hφ : RestrictedUq.IsTypeOne φ) (hs : s ^ C.index = q) :
    characterAt φ s 0 = LinearMap.trace K V
      (φ (RestrictedUq.K (RootDatum.rootLattice C) K q C.twoRho)) := by
  have h := characterAt_toWeight φ s hC hφ hs 0
  rwa [Finsupp.coe_zero, toWeight_zero, smul_zero, zero_add] at h

/-- A basis of weight vectors computes the value. -/
theorem characterAt_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) (wt : ι → I → ℤ)
    (hb : ∀ j, b j ∈ RestrictedUq.weightSpace φ (wt j)) :
    characterAt φ s x =
      ∑ j, ((s ^ (2 * C.scaledWeightForm (wt j) (x + C.rho)) : Kˣ) : K) := by
  have := Module.Finite.of_basis b
  rw [characterAt_eq_expEval, RestrictedUq.character_eq_sum_of_basis φ b wt hb, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [expEval_single, Int.cast_one, one_mul, C.scaledWeightForm_comm]
  rfl

/-- The value is additive on direct sums. -/
theorem characterAt_prodRep [Module.Finite K V] [Module.Finite K W] :
    characterAt (Hopf.prodRep φ ψ) s x = characterAt φ s x + characterAt ψ s x := by
  rw [characterAt_eq_expEval, characterAt_eq_expEval, characterAt_eq_expEval,
    RestrictedUq.character_prodRep, map_add]

/-- The value is multiplicative on tensor products. -/
theorem characterAt_tensorRep [Algebra ℚ K] [Module.Finite K V] [Module.Finite K W]
    (hφ : RestrictedUq.IsTypeOne φ) (hψ : RestrictedUq.IsTypeOne ψ) :
    characterAt (Hopf.tensorRep φ ψ) s x = characterAt φ s x * characterAt ψ s x := by
  rw [characterAt_eq_expEval, characterAt_eq_expEval, characterAt_eq_expEval,
    RestrictedUq.character_tensorRep φ ψ hφ hψ, map_mul]

/-- **The `S`-matrix.** On the Weyl module of highest weight `y` the value times the numerator of
the quantum dimension of the simple module of highest weight `x` is the numerator of the entry of
the `S`-matrix at `x` and `y`. -/
theorem characterAt_weylModule (hC : C.IsFiniteType) {y : I → ℤ} (hy : C.IsDominant y) :
    characterAt (Tilting.WeylModule.action C K q y) s x *
        sMatrixNumerator C s (x + C.rho) C.rho =
      sMatrixNumerator C s (x + C.rho) (y + C.rho) := by
  obtain ⟨ι, _, b, -⟩ := Tilting.exists_basis_weylModule_mem_weightSpace C hC K q hy
  have := Module.Finite.of_basis b
  rw [characterAt_eq_expEval, Tilting.character_weylModule C q hC hy,
    sMatrixNumerator_eq_expEval C s hC, sMatrixNumerator_eq_expEval C s hC, ← map_mul, mul_comm,
    hC.weylAlternant_rho_mul_weylCharacter]

end General

section Values

variable {K : Type*} [Field K] (q s : Kˣ)

/-- The natural module of `sl_(n + 1)` has the weights `ε_0, …, ε_n`. -/
theorem characterAt_vector (n : ℕ) (x : Fin n → ℤ) :
    characterAt (TypeAVector.restrictedAction n K q) s x = ∑ a : Fin (n + 1),
      ((s ^ (2 * (typeA n).scaledWeightForm (typeAWeight n (Pi.single a 1)) (x + (typeA n).rho)) :
        Kˣ) : K) :=
  characterAt_eq_sum _ s x (Pi.basisFun K (Fin (n + 1))) _ fun a => by
    rw [Pi.basisFun_apply]
    exact TypeAVector.single_mem_weightSpace K q a

/-- The quantum dimension of the natural module of `sl_(n + 1)` is the quantum integer
`[n + 1] = q ^ n + q ^ (n - 2) + ⋯ + q ^ (-n)`. -/
theorem characterAt_vector_zero (n : ℕ) (hs : s ^ (typeA n).index = q) :
    characterAt (TypeAVector.restrictedAction n K q) s 0 =
      ∑ a : Fin (n + 1), ((q ^ ((n : ℤ) - 2 * (a : ℕ)) : Kˣ) : K) := by
  rw [characterAt_vector, ← hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zero_add, ← zpow_mul, ← form_twoRho_typeAWeight_single, ← scaledWeightForm_toWeight_left,
    (isFiniteType_typeA n).toWeight_twoRho, ← ofNat_zsmul, scaledWeightForm_smul_left,
    scaledWeightForm_comm]

/-- For `sl₂` and `s = 2`, so `q = 4`, the quantum dimension of the natural module is `4 + 1 / 4`,
and its value at the weight `1` is `16 + 1 / 16`. -/
theorem characterAt_vector_two :
    characterAt (TypeAVector.restrictedAction 1 ℚ (Units.mk0 4 four_ne_zero))
        (Units.mk0 2 two_ne_zero) (fun _ => 0) = 17 / 4 ∧
      characterAt (TypeAVector.restrictedAction 1 ℚ (Units.mk0 4 four_ne_zero))
        (Units.mk0 2 two_ne_zero) (fun _ => 1) = 257 / 16 := by
  rw [characterAt_vector, characterAt_vector, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Verlinde.TypeA1.scaledWeightForm_eq, typeAWeight_apply]
  norm_num [rho, Pi.single_apply]

end Values

end Published.QuantumGroup.CharacterAtSanity
