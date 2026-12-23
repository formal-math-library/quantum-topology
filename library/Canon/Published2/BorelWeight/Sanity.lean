/-
Tests for the partial order on the weights of the Borel subalgebra.
-/
import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Published2.BorelWeight
import Canon.QuantumGroup.QuantumAffineBorel.Sanity
import Mathlib.Algebra.Group.Submonoid.Finsupp

/-!
# Tests for the partial order on the weights of the Borel subalgebra

It is the order in the definition of the category `O`. The elements `e_i` raise the weights. For a
Cartan datum of finite type and `q` not a root of unity it is a partial order, for which the weights
`1` and `ω̄_1` of `𝔰𝔩₂` are not comparable.
-/

namespace Published2.BorelWeight.Sanity

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {ω ω' ω'' : I → ℂˣ}

/-- Property. The order is reflexive. -/
theorem isBelow_refl (ω : I → ℂˣ) : IsBelow C q ω ω := by
  rw [IsBelow, div_self']
  exact one_mem _

/-- Property. The order is transitive. -/
theorem isBelow_trans (h : IsBelow C q ω ω') (h' : IsBelow C q ω' ω'') : IsBelow C q ω ω'' := by
  rw [IsBelow, ← div_mul_div_cancel ω ω' ω'']
  exact mul_mem h h'

/-- Property. The product with a simple root is above. -/
theorem isBelow_mul_root (ω : I → ℂˣ) (i : I) :
    IsBelow C q ω (ω * Borel.weightCharacter C q fun j => C.cartan j i) := by
  rw [IsBelow, div_mul_cancel_left]
  exact Submonoid.subset_closure ⟨i, rfl⟩

/-- The weight of a sum. -/
private theorem weightCharacter_add (x y : I → ℤ) : Borel.weightCharacter C q (x + y) =
    Borel.weightCharacter C q x * Borel.weightCharacter C q y :=
  funext fun _ => zpow_add _ _ _

private theorem weightCharacter_zero : Borel.weightCharacter C q 0 = 1 :=
  funext fun _ => zpow_zero _

variable [Fintype I]

/-- Property. The weights below `ω'` are the quotients of `ω'` by the products of simple roots. -/
theorem isBelow_iff : IsBelow C q ω ω' ↔ ∃ n : I → ℕ,
    ω = ω' * ∏ i, (Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i)⁻¹ := by
  rw [IsBelow, Submonoid.mem_closure_range_iff_of_fintype]
  refine exists_congr fun n => ?_
  simp only [div_eq_iff_eq_mul', inv_pow]

/-- Property. The weights below `ω'` form the set `D(ω')` in the definition of the characters of the
category `O`. -/
theorem isBelow_iff_mem_weightsBelow [DecidableEq I] :
    IsBelow C q ω ω' ↔ ω ∈ GarsideBaxter.Borel.weightsBelow C q ω' :=
  isBelow_iff

/-- Property. The weight `ω'` is above `ω` if and only if it is the product of `ω` with the weight
of a sum of simple roots. -/
theorem isBelow_iff_weightCharacter : IsBelow C q ω ω' ↔ ∃ n : I → ℕ,
    ω' = ω * Borel.weightCharacter C q (C.cartan.mulVec fun i => n i) := by
  rw [isBelow_iff]
  refine exists_congr fun n => ?_
  have h : Borel.weightCharacter C q (C.cartan.mulVec fun i => n i) =
      ∏ i, Borel.weightCharacter C q (fun j => C.cartan j i) ^ n i := by
    funext j
    rw [Finset.prod_apply]
    refine (map_sum (zmultiplesHom (Additive ℂˣ) (Additive.ofMul (qPow C q j)))
      (fun i => C.cartan j i * (n i : ℤ)) Finset.univ).trans ?_
    exact Finset.prod_congr rfl fun i _ => (zpow_mul (qPow C q j) _ _).trans (zpow_natCast _ _)
  rw [h, Finset.prod_inv_distrib, ← div_eq_mul_inv, eq_div_iff_mul_eq', eq_comm]

omit [Fintype I] in
/-- Property. For `q` not a root of unity different elements of the weight lattice have different
weights. -/
theorem weightCharacter_injective (hq : ¬ IsOfFinOrder q) :
    Function.Injective (Borel.weightCharacter C q) := fun x y h => funext fun i => by
  have h1 : q ^ (C.d i * x i : ℤ) = q ^ (C.d i * y i : ℤ) := by
    rw [zpow_mul, zpow_mul, zpow_natCast]
    exact congrFun h i
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne')
    (injective_zpow_iff_not_isOfFinOrder.2 hq h1)

/-- Property. For a Cartan datum of finite type and `q` not a root of unity the order is
antisymmetric. -/
theorem isBelow_antisymm [DecidableEq I] (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : IsBelow C q ω ω') (h' : IsBelow C q ω' ω) : ω = ω' := by
  obtain ⟨n, hn⟩ := isBelow_iff_weightCharacter.1 h
  obtain ⟨k, hk⟩ := isBelow_iff_weightCharacter.1 h'
  have h0 : C.cartan.mulVec ((fun i => (n i : ℤ)) + fun i => (k i : ℤ)) = 0 := by
    apply weightCharacter_injective (C := C) hq
    rw [Matrix.mulVec_add, weightCharacter_add, weightCharacter_zero]
    rw [hn, mul_assoc, left_eq_mul] at hk
    exact hk
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero hC.det_cartan_pos.ne' h0
  have h2 : (fun i => (n i : ℤ)) = 0 := funext fun i => by
    have := congrFun h1 i
    simp only [Pi.zero_apply, Pi.add_apply, Nat.cast_eq_zero] at this ⊢
    omega
  rw [hn, h2, Matrix.mulVec_zero, weightCharacter_zero, mul_one]

/-- Property. The element `e_i` maps the weight space of `ω` to that of a weight above `ω`. -/
theorem exists_isBelow_e_smul [DecidableEq I] {V : Type} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] (ω : I → ℂˣ) (i : I) :
    ∃ ω', IsBelow C q ω ω' ∧
      ∀ v ∈ Borel.weightSpace C q V ω, Borel.e C q i • v ∈ Borel.weightSpace C q V ω' :=
  ⟨_, isBelow_mul_root ω i, fun _ => QuantumAffineBorelSanity.e_smul_mem_weightSpace C q ω i⟩

/-- Example. For `q` not a root of unity the weights `1` and `ω̄_1` of `𝔰𝔩₂` are not comparable. -/
theorem not_isBelow_fundamental (hq : ¬ IsOfFinOrder q) :
    ¬ IsBelow CartanDatum.slTwo q 1 (Borel.weightCharacter CartanDatum.slTwo q 1) ∧
      ¬ IsBelow CartanDatum.slTwo q (Borel.weightCharacter CartanDatum.slTwo q 1) 1 := by
  have h (n : Fin 1 → ℕ) : CartanDatum.slTwo.cartan.mulVec (fun i => (n i : ℤ)) 0 = 2 * n 0 := by
    simp [Matrix.mulVec, dotProduct, CartanDatum.slTwo.cartan_diag 0]
  constructor <;> rw [isBelow_iff_weightCharacter] <;> rintro ⟨n, hn⟩
  · rw [one_mul] at hn
    have := congrFun (weightCharacter_injective hq hn) 0
    rw [h, Pi.one_apply] at this
    omega
  · rw [← weightCharacter_add, ← weightCharacter_zero (C := CartanDatum.slTwo)] at hn
    have := congrFun (weightCharacter_injective hq hn) 0
    rw [Pi.add_apply, h, Pi.one_apply, Pi.zero_apply] at this
    omega

end Published2.BorelWeight.Sanity
