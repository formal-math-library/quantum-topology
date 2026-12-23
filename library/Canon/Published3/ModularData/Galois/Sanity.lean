import Canon.Published3.ModularData.Galois
import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Canon.Lemmas.Algebra.RootOfUnityOrder
import Canon.Lemmas.Links3.ModularData.Ising
import Canon.StandardForms.CentralCharge
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tests for the Galois symmetry of modular data

* The Galois permutation is the only map of the labels by which an automorphism permutes the
  characters of the fusion ring.
* For the data of a modular category it is the Galois permutation of
  `StandardForms.CentralCharge.IsGaloisPermutation`.
* The automorphisms act on the rows and on the columns of the `S`-matrix by the Galois permutation
  and the Galois signs, and the signs of a composite follow from those of its factors.
* With Galois symmetry, `S` and `γ⁻¹ T` satisfy the relation of the modular group, and the twist of
  the image of the unit label is known.
* For the Ising fusion rules the permutation and the signs are listed. The modular symbol with these
  fusion rules and the twist `θ` has Galois symmetry exactly when `θ⁸ = -1`.
-/

namespace Published3.ModularData.Galois.Sanity

open Matrix

section Properties

variable {L : Type*} [Fintype L] [DecidableEq L] {Λ : LabelSet L}

/-- Property. The Galois permutation is the only map of the labels by which the automorphism `σ`
permutes the columns of quotients `S̃_{ij} / S̃_{0j}`. -/
theorem eq_galoisPermutation_iff (F : ModularFusionRule Λ) (σ : RingAut ℂ) (f : L → L) :
    (∀ i j, σ (F.sTilde i j / F.sTilde Λ.unit j) = F.sTilde i (f j) / F.sTilde Λ.unit (f j)) ↔
      f = galoisPermutation F σ := by
  constructor
  · intro h
    exact funext fun j => fusionCharacter_injective F
      (funext fun i => (h i j).symm.trans (map_fusionCharacter F σ j i))
  · rintro rfl i j
    exact map_fusionCharacter F σ j i

/-- Property. The automorphism `σ` acts on the rows of the normalised `S`-matrix, and on its
columns, by the Galois permutation and the Galois signs. -/
theorem map_S (M : ModularSymbol Λ) (σ : RingAut ℂ) (i j : L) :
    σ (M.S i j) = ((galoisSign M σ i : ℤ) : ℂ) *
        M.S (galoisPermutation M.toModularFusionRule σ i) j ∧
      σ (M.S i j) = ((galoisSign M σ j : ℤ) : ℂ) *
        M.S i (galoisPermutation M.toModularFusionRule σ j) := by
  have h : ∀ i j, σ (M.S i j) = ((galoisSign M σ i : ℤ) : ℂ) *
      M.S (galoisPermutation M.toModularFusionRule σ i) j := fun i j =>
    (existsUnique_map_S M σ (map_fusionCharacter M.toModularFusionRule σ i)).choose_spec.1 j
  have hs : ∀ i j, M.S i j = M.S j i := fun i j => by
    rw [S_eq_mul_sTilde M i j, S_eq_mul_sTilde M j i, M.isSymm.apply]
  exact ⟨h i j, by rw [hs i j, h j i, hs]⟩

/-- Property. The signs of a composite: `ε_{στ}(i) = ε_σ(τ̂(i)) ε_τ(i)`. -/
theorem galoisSign_mul (M : ModularSymbol Λ) (σ τ : RingAut ℂ) (i : L) :
    galoisSign M (σ * τ) i
      = galoisSign M σ (galoisPermutation M.toModularFusionRule τ i) * galoisSign M τ i := by
  have h1 := (map_S M (σ * τ) i Λ.unit).1
  rw [RingAut.mul_apply, (map_S M τ i Λ.unit).1, map_mul, map_intCast, (map_S M σ _ _).1, map_mul,
    Equiv.Perm.mul_apply, ← mul_assoc] at h1
  have h2 : M.S (galoisPermutation M.toModularFusionRule σ
      (galoisPermutation M.toModularFusionRule τ i)) Λ.unit ≠ 0 := by
    rw [S_eq_mul_sTilde]
    exact mul_ne_zero (S_unit_unit_ne_zero M) (M.sTilde_ne_zero _)
  have h3 := mul_right_cancel₀ h2 h1
  exact Units.ext (by rw [Units.val_mul, mul_comm]; exact_mod_cast h3.symm)

/-- The values of the characters of the fusion ring are algebraic numbers. -/
private theorem fusionCharacter_mem (F : ModularFusionRule Λ) (a i : L) :
    fusionCharacter F a i ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  refine ⟨(F.N i).charpoly, (F.N i).charpoly_monic.ne_zero, ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fusionCharacter F a, fun h => one_ne_zero
    ((fusionCharacter_unit F a).symm.trans (congrFun h Λ.unit)), ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero]
  ext j
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  exact (sum_N_mul_fusionCharacter F i j a).symm

open CategoryTheory MonoidalCategory TensorCat in
/-- Comparison. When the labels are the classes of simple objects of a modular category and the
matrix `S̃` is its `S`-matrix, the Galois permutation of an automorphism is that of
`IsGaloisPermutation`, which is stated for the automorphisms of the field of algebraic numbers. -/
theorem isGaloisPermutation_iff {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    [Fintype (TensorCat.SimpleClass C)] [DecidableEq (TensorCat.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsModular ℂ θ) {Λ : LabelSet (TensorCat.SimpleClass C)}
    (hΛ : Λ.unit = TensorCat.SimpleClass.unit ℂ C) {F : ModularFusionRule Λ}
    (hF : F.sTilde = dualSMatrix ℂ θ) {σ : RingAut ℂ} {τ : Gal(algebraicClosure ℚ ℂ/ℚ)}
    (hτ : ∀ x, (τ x : ℂ) = σ x) (π : Equiv.Perm (TensorCat.SimpleClass C)) :
    StandardForms.CentralCharge.IsGaloisPermutation θ τ π ↔ π = galoisPermutation F σ := by
  have h1 : StandardForms.CentralCharge.IsGaloisPermutation θ τ π ↔ ∀ i j,
      σ (F.sTilde i j / F.sTilde Λ.unit j) = F.sTilde i (π j) / F.sTilde Λ.unit (π j) := by
    rw [StandardForms.CentralCharge.IsGaloisPermutation, and_iff_right hθ]
    refine forall₂_congr fun i j => ?_
    have h2 := fusionCharacter_mem F j i
    rw [fusionCharacter, hF, hΛ] at h2
    rw [hF, hΛ]
    exact ⟨fun ⟨h, h'⟩ => (hτ ⟨_, h⟩).symm.trans h', fun h => ⟨h2, (hτ ⟨_, h2⟩).trans h⟩⟩
  exact h1.trans ((eq_galoisPermutation_iff F σ π).trans DFunLike.coe_injective.eq_iff)

/-- The normalised Gauss sum is not zero. -/
private theorem ne_zero {M : ModularSymbol Λ} {γ : ℂ} (h : HasGaloisSymmetry M γ) : γ ≠ 0 := by
  rintro rfl
  have h1 := M.modular_rel
  rw [show (∑ i, M.T i i * M.sTilde i Λ.unit ^ 2) * M.S Λ.unit Λ.unit = 0 ^ 3 by
    rw [h.pow_three, mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _), zero_pow three_ne_zero,
    zero_smul] at h1
  have h2 : (M.S ^ 2) ^ 2 = 1 := by
    rw [M.S_sq, pow_two]
    ext i j
    rw [mul_apply, Finset.sum_eq_single (Λ.dual j)]
    · simp [LabelSet.chargeConjugation, Λ.dual_involutive j, one_apply]
    · intro k _ hk
      simp [LabelSet.chargeConjugation, hk]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h3 : M.T.det ≠ 0 := by
    rw [← M.isDiag_T.diagonal_diag, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ hi => by
      have h4 := M.norm_T i
      rw [show M.T i i = 0 from hi, norm_zero] at h4
      exact zero_ne_one h4
  have : Nonempty L := ⟨Λ.unit⟩
  have h5 := congrArg det h1
  rw [det_pow, det_mul, det_zero] at h5
  have h6 := (mul_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 h5)).resolve_right h3
  have h7 := congrArg det h2
  rw [det_pow, det_pow, h6, det_one] at h7
  norm_num at h7

/-- Property. With Galois symmetry, `S` and `γ⁻¹ T` satisfy the relation `(s t)³ = s²` of the
modular group. -/
theorem pow_three_eq_sq {M : ModularSymbol Λ} {γ : ℂ} (h : HasGaloisSymmetry M γ) :
    (M.S * (γ⁻¹ • M.T)) ^ 3 = M.S ^ 2 := by
  have h1 : (∑ i, M.T i i * M.sTilde i Λ.unit ^ 2) * M.S Λ.unit Λ.unit = γ ^ 3 := by
    rw [h.pow_three, mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  rw [Matrix.mul_smul, smul_pow, M.modular_rel, h1, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 3 (ne_zero h)), one_smul]

/-- Property. With Galois symmetry, the twist of the image of the unit label is `γ / σ² (γ)`. -/
theorem twist_galoisPermutation_unit {M : ModularSymbol Λ} {γ : ℂ} (h : HasGaloisSymmetry M γ)
    (σ : RingAut ℂ) :
    M.twist (galoisPermutation M.toModularFusionRule σ Λ.unit) = γ / σ (σ γ) := by
  have h1 := h.map_map_twist_div σ Λ.unit
  rw [show M.twist Λ.unit = 1 from M.T_unit, map_div₀, map_div₀, map_one, map_one,
    eq_div_iff (ne_zero h)] at h1
  rw [← h1, one_div_mul_eq_div]

end Properties

section Ising

open Ising

/-- Value. An automorphism that fixes `√2` acts trivially on the labels of the Ising category, and
all its signs are `1`. -/
theorem galoisPermutation_ising_of_fixed {σ : RingAut ℂ} (h : σ rootTwo = rootTwo) :
    galoisPermutation rule σ = 1 ∧ ∀ (θ : ℂ) (hθ : ‖θ‖ = 1), galoisSign (symbol θ hθ) σ = 1 := by
  have h1 : galoisPermutation rule σ = 1 := DFunLike.coe_injective
    ((eq_galoisPermutation_iff rule σ id).1 fun i j => by
      fin_cases i <;> fin_cases j <;> simp [rule, sIsing, labels, h]).symm
  refine ⟨h1, fun θ hθ => funext fun i => ?_⟩
  have h2 := (map_S (symbol θ hθ) σ i 0).1
  rw [show galoisPermutation (symbol θ hθ).toModularFusionRule σ = 1 from h1] at h2
  obtain h3 | h3 := Int.units_eq_one_or (galoisSign (symbol θ hθ) σ i)
  · exact h3
  · have h4 := rootTwo_ne_zero
    have h5 : σ 2 = 2 := map_ofNat σ 2
    rw [h3] at h2
    exfalso
    fin_cases i <;> simp [symbol, sIsing, h, h5, self_eq_neg, h4] at h2

/-- Value. An automorphism that does not fix `√2` interchanges the labels `1` and `ψ` of the Ising
category. Its sign is `-1` at the label `σ` only. -/
theorem galoisPermutation_ising_of_moved {σ : RingAut ℂ} (h : σ rootTwo = -rootTwo) :
    galoisPermutation rule σ = Equiv.swap 0 2 ∧
      ∀ (θ : ℂ) (hθ : ‖θ‖ = 1), galoisSign (symbol θ hθ) σ = ![1, -1, 1] := by
  have h4 := rootTwo_ne_zero
  have h1 : galoisPermutation rule σ = Equiv.swap 0 2 := DFunLike.coe_injective
    ((eq_galoisPermutation_iff rule σ (Equiv.swap 0 2)).1 fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [rule, sIsing, labels, h, h4, Equiv.swap_apply_of_ne_of_ne]).symm
  refine ⟨h1, fun θ hθ => funext fun i => ?_⟩
  have h2 := (map_S (symbol θ hθ) σ i 0).1
  have h5 : σ 2 = 2 := map_ofNat σ 2
  rw [show galoisPermutation (symbol θ hθ).toModularFusionRule σ = Equiv.swap 0 2 from h1] at h2
  obtain h3 | h3 := Int.units_eq_one_or (galoisSign (symbol θ hθ) σ i) <;> rw [h3] at h2 ⊢ <;>
    fin_cases i <;>
    simp [symbol, sIsing, h, h5, self_eq_neg, neg_eq_self, h4, Equiv.swap_apply_of_ne_of_ne] at h2 ⊢

/-- Example, and value. The modular symbol with the Ising fusion rules and the twist `θ` of the
label `σ` has Galois symmetry exactly when `θ` is one of the eight primitive sixteenth roots of
unity, the twists in the eight Ising categories. -/
theorem hasGaloisSymmetry_ising_iff (θ : ℂ) (hθ : ‖θ‖ = 1) (γ : ℂ) :
    HasGaloisSymmetry (symbol θ hθ) γ ↔ θ ^ 8 = -1 ∧ γ ^ 3 = θ := by
  constructor
  · intro h
    have h1 : γ ^ 3 = θ := h.pow_three.trans (gaussSum θ hθ)
    refine ⟨?_, h1⟩
    have h0 := ne_zero h
    obtain ⟨m, hm, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 (h.isOfFinOrder_twist 1)
    have h2 : θ ^ m = 1 := h2
    have h3 : θ / γ = γ ^ 2 := by rw [← h1, pow_succ, mul_div_cancel_right₀ _ h0]
    have h4 : (γ ^ 2) ^ 24 = 1 := by
      refine Complex.pow_twentyFour_eq_one_of_forall_apply_apply_eq ⟨3 * m, by lia, ?_⟩ fun σ => ?_
      · rw [← pow_mul, show 2 * (3 * m) = 3 * m * 2 by ring, pow_mul, pow_mul, h1, h2, one_pow]
      · have h5 := h.map_map_twist_div σ 1
        have h6 : galoisPermutation (symbol θ hθ).toModularFusionRule σ 1 = 1 := by
          obtain h7 | h7 := sq_eq_sq_iff_eq_or_eq_neg.1 (show σ rootTwo ^ 2 = rootTwo ^ 2 by
            rw [← map_pow, rootTwo_sq, map_ofNat])
          · exact DFunLike.congr_fun (galoisPermutation_ising_of_fixed h7).1 1
          · exact DFunLike.congr_fun (galoisPermutation_ising_of_moved h7).1 1
        rw [h6] at h5
        rw [← h3]
        exact h5
    obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow (M := 48) (u := 5) (by norm_num)
      (by norm_num)
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
    have h5 := (map_rootTwo hζ (hσ ζ (by
      rw [show 48 = 4 * 12 by rfl, pow_mul, hζ]
      norm_num))).2 (Or.inr rfl)
    have h6 := h.map_map_twist_div σ 0
    rw [show galoisPermutation (symbol θ hθ).toModularFusionRule σ 0 = 2 from
      DFunLike.congr_fun (galoisPermutation_ising_of_moved h5).1 0] at h6
    have h7 : σ γ = γ ^ 5 := hσ γ (by rw [← h4, ← pow_mul])
    have h8 : σ (σ (1 / γ)) = -1 / γ := h6
    rw [map_div₀, map_div₀, map_one, map_one, h7, map_pow, h7, ← pow_mul, div_eq_div_iff
      (pow_ne_zero _ h0) h0] at h8
    rw [← h1, ← pow_mul]
    exact mul_right_cancel₀ h0 (by linear_combination h8)
  · rintro ⟨h1, rfl⟩
    have h0 : γ ≠ 0 := by
      rintro rfl
      norm_num at h1
    have h2 : γ ^ 24 = -1 := by rw [← h1, ← pow_mul]
    have h48 : γ ^ 48 = 1 := by linear_combination (γ ^ 24 - 1) * h2
    refine ⟨fun i => ?_, (gaussSum _ hθ).symm, fun σ i => ?_⟩
    · refine isOfFinOrder_iff_pow_eq_one.2 ⟨16, by norm_num, ?_⟩
      fin_cases i
      · exact one_pow 16
      · exact (pow_mul γ 3 16).symm.trans h48
      · exact (by norm_num : (-1 : ℂ) ^ 16 = 1)
    · obtain ⟨u, hu, hσ⟩ := Complex.exists_coprime_forall_map_eq_pow σ (M := 48) (by norm_num)
      have key : ∀ r < 48, r.Coprime 48 → (r % 8 = 1 ∨ r % 8 = 7) ∧ r ^ 2 % 48 = 1 ∨
          (r % 8 = 3 ∨ r % 8 = 5) ∧ r ^ 2 % 48 = 25 := by decide
      have h3 := key (u % 48) (Nat.mod_lt _ (by norm_num))
        ((Nat.mod_modEq u 48).gcd_eq.trans hu)
      rw [← Nat.pow_mod, Nat.mod_mod_of_dvd u (by norm_num : 8 ∣ 48)] at h3
      have h4 : σ (σ γ) = γ ^ (u ^ 2 % 48) := by
        rw [hσ γ h48, map_pow, hσ γ h48, ← pow_mul, ← pow_two]
        exact pow_eq_pow_mod _ h48
      have h5 := map_rootTwo (show (γ ^ 6) ^ 4 = -1 by rw [← pow_mul, h2])
        (hσ (γ ^ 6) (by rw [← pow_mul, mul_comm, pow_mul, h48, one_pow]))
      obtain ⟨h6, h7⟩ | ⟨h6, h7⟩ := h3
      · rw [h7, pow_one] at h4
        rw [show galoisPermutation (symbol _ hθ).toModularFusionRule σ = 1 from
          (galoisPermutation_ising_of_fixed (h5.1 h6)).1]
        fin_cases i
        · change σ (σ (1 / γ)) = 1 / γ
          simp [h4]
        · change σ (σ (γ ^ 3 / γ)) = γ ^ 3 / γ
          simp [h4]
        · change σ (σ (-1 / γ)) = -1 / γ
          simp [h4]
      · rw [h7, show 25 = 24 + 1 by rfl, pow_succ, h2, neg_one_mul] at h4
        rw [show galoisPermutation (symbol _ hθ).toModularFusionRule σ = Equiv.swap 0 2 from
          (galoisPermutation_ising_of_moved (h5.2 h6)).1]
        fin_cases i
        · change σ (σ (1 / γ)) = -1 / γ
          simp [h4, neg_div]
        · change σ (σ (γ ^ 3 / γ)) = γ ^ 3 / γ
          simp only [map_div₀, map_pow, h4]
          field_simp
        · change σ (σ (-1 / γ)) = 1 / γ
          simp [h4]

end Ising

end Published3.ModularData.Galois.Sanity
