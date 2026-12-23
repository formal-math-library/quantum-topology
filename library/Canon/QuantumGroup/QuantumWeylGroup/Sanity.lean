/-
Tests for the quantum Weyl group in the completion of a quantum group.
-/
import Canon.QuantumGroup.QuantumWeylGroup
import Canon.Lemmas.SharedLemmasB.QuantumWeylOperators
import Canon.Lemmas.QuantumGroup.LusztigOperator
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.QuantumWeyl.WeightModule
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Operator
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoRMatrix
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoHexagon
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoBraiding
import Canon.Lemmas.QuantumGroup.GenericCategory.TypeOne
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.QuantumWeyl.QuantumWeylT
import Canon.Lemmas.QuantumGroup.QuantumWeyl.TensorSimpleSpan
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.HighestWeight.EndomorphismTrace
import Canon.Lemmas.FurtherNotions.CompletionCoproduct
import Canon.Lemmas.FurtherNotions.Namesakes.QuantumCompletion
import Canon.Lemmas.FurtherNotions.QuantumWeylSingleSum
import Canon.Lemmas.FurtherNotions.QuantumWeylWords
import Canon.Lemmas.FurtherNotions.UqCompletion
import Canon.Lemmas.Checks.QuantumGroup.WeylConjugation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the quantum Weyl group

* `quantumWeylT`: the braid relations on the simple modules, the formula on the weight spaces and
  its form as a single sum, the values on the strings of the vectors killed by `E_i`, the square at
  such a vector and the value at a vector killed by `F_i`, the inverse of Lusztig's `T'_{i,1}`, the
  comparisons with his `T''_{i,1}`, which is the same operator for `q⁻¹` and has the values that
  Kamnitzer and Tingley print, and `T'_{i,-1}`, the conjugation of the generators, the values on the
  trivial module and on the simple modules of rank one, the maps of modules, and the vanishing that
  the opposite sign of the weight in the sum would cause; for the elements `w` of the Weyl group the
  operators `T_w`, their conjugation of the generators, with that of the longest element `w₀`, the
  extremal vectors `T_w v_λ` and the lowest weight vector `T_(w₀) v_λ`.
* `IsKirillovReshetikhinOperator`: existence and uniqueness of `w_i`, the comparison with
  Lusztig's operators, the characterisation `w_i T''_{i,-1} = q_i^(H_i²/4)`, the conjugation of
  `E_i` and `F_i`, the square on the strings, the values on the modules of dimension two and three.
* `IsSlTwoRMatrix`: uniqueness, naturality, both hexagons and the braiding property (the flip
  after `R_i` commutes with the coproducts of `E_i`, `F_i` and `K_μ`, and in rank one is a map of
  modules); the operators on the modules of dimension two and three of a quantum group of rank
  one and on the infinite sum of all of them, the index of `R_i` in rank two, and none for a
  module of non-integral weight.
* `Completion` and `IsCoproduct`: the product is componentwise and unrestricted, the quantum
  group embeds in it with dense image, it is the quotient of the ring of pointwise finite series by
  the series that act as zero, the completion in the weak topology of the matrix elements, and the
  algebra of the natural endomorphisms of the forgetful functor of `O_int`; every element of it has
  one and only one coproduct, which extends the coproduct of the quantum group by continuity and is
  multiplicative and linear; the coproduct of the projection to the trivial component, with its
  matrix on the square of the module of dimension two.
-/

namespace QuantumGroup

open scoped TensorProduct

namespace QuantumWeylGroupSanity

open Uq
open FurtherTheory.QuantumWeyl (slTwoRMatrix_apply_tmul existsUnique_slTwoRMatrix
  slTwoRMatrix_comm_apply_E slTwoRMatrix_comm_apply_F slTwoRMatrix_comm_apply_K
  slTwoRMatrix_isRepHom_comm)

section Generic

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

open _root_.Classical in
/-- The formula: at a vector of a weight `μ` with `⟨μ, α_i^∨⟩ = n`, the operator is the sum of
`(-1)^b q_i^(a c - b) E_i^(a) F_i^(b) E_i^(c) x` over `a - b + c = -n`. -/
theorem quantumWeylT_apply_of_mem_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (wt : Λ →+ ℤ) (n : ℤ)
    (hn : wt (R.root i) = (C.d i : ℤ) * n) (x : M) (hx : x ∈ weightSpace q R M wt) :
    quantumWeylT q R M i x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ n + p.1 + p.2 then
          ((-1 : k) ^ (n + p.1 + p.2).toNat *
            (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((n + p.1 + p.2).toNat : ℤ)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (E k q R i) p.1 •
              dividedPowerB (q ^ C.d i) (F k q R i) (n + p.1 + p.2).toNat •
                dividedPowerB (q ^ C.d i) (E k q R i) p.2 • x
        else 0 := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [quantumWeylT, dif_pos ⟨hE, hF⟩, weightwise_apply_of_mem (iSupIndep_weightSpace hq) hsup _ hx,
    IsLinearMap.mk'_apply, hn, Int.mul_ediv_cancel_left _ hd]
  refine (braidSum_toEnd_eq_finsum _ _ _ _ _ _).trans (finsum_congr fun p => ?_)
  simp only [inv_zpow', neg_sub]

/-- The quotient `⟨μ, α_i^∨⟩ = μ (root i) / d i` is exact at the weight `μ` of a non-zero vector. -/
theorem d_dvd_weight_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (wt : Λ →+ ℤ) (x : M)
    (hx : x ∈ weightSpace q R M wt) (hx0 : x ≠ 0) : (C.d i : ℤ) ∣ wt (R.root i) :=
  dvd_weight_root (zpow_ne_one_of_pow_ne_one hq) i hE hF hx hx0

/-- The values on the strings: if `E_i η = 0` and `K_i η = q_i ^ N η`, then
`T_i (F_i^(j) η) = (-1)^(N + j) q_i^(-(N - 2 j + j (N - j + 1))) F_i^(N-j) η` for `j ≤ N`. -/
theorem quantumWeylT_string (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N j : ℕ) (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    quantumWeylT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      ((-1 : k) ^ (N + j) *
          (((q ^ C.d i) ^ (-((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1))) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
  have hη' : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := by
    rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]
  rw [quantumWeylT, dif_pos ⟨hE, hF⟩, weightwise_apply_of_K_root_smul hq hsup i
    (fun n => (isLinearMap_braidSum (q ^ C.d i)⁻¹ (q ^ C.d i) (exists_toEnd_pow_apply_eq_zero hE)
      (exists_toEnd_pow_apply_eq_zero hF) n).mk' _) (K_root_smul_dividedPower_F_smul i hKη j)]
  rw [dividedPower_smul_eq, dividedPower_smul_eq, ← inv_zpow']
  exact braidSum_apply_dividedPower_apply_primitive (pow_ne_one_of_not_root hq i)
    (isQuantumSl2Triple q R M i).K_mul_K' (isQuantumSl2Triple q R M i).K'_mul_K
    (toEnd_K_root_mul_E q R M i) (toEnd_K_root_mul_F q R M i) (toEnd_E_mul_F_sub q R M i)
    (fun n m => qBinomial_inv _ n m) hη' hEη hj

/-- `T_i η = (-1)^N q_i^(-N) F_i^(N) η` and `T_i (F_i^(N) η) = η`. -/
theorem quantumWeylT_primitive (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N : ℕ)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    quantumWeylT q R M i η =
        ((-1 : k) ^ N * (((q ^ C.d i) ^ (-(N : ℤ)) : kˣ) : k)) •
          dividedPowerB (q ^ C.d i) (F k q R i) N • η ∧
      quantumWeylT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) N • η) = η := by
  have h0 := quantumWeylT_string hq i hsup hE hF η N 0 (Nat.zero_le N) hEη hKη
  have h1 := quantumWeylT_string hq i hsup hE hF η N N le_rfl hEη hKη
  have e : (N : ℤ) - 2 * N + N * ((N : ℤ) - N + 1) = 0 := by ring
  refine ⟨by simpa using h0, ?_⟩
  rw [e] at h1
  simpa [← two_mul, pow_mul] using h1

/-- The comparison with `T''_{i,1}`: on the string vector `F_i^(j) η` the two operators differ by
the factor `q_i^(-2 (N - 2 j + j (N - j + 1)))`. -/
theorem quantumWeylT_string_eq_smul_lusztigT (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N j : ℕ) (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    quantumWeylT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) =
      (((q ^ C.d i) ^ (-2 * ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1))) : kˣ) : k) •
        lusztigT q R M i (dividedPowerB (q ^ C.d i) (F k q R i) j • η) := by
  rw [quantumWeylT_string hq i hsup hE hF η N j hj hEη hKη,
    lusztigT_dividedPower_smul hq hsup i hE hF hj hEη hKη, smul_smul]
  congr 1
  rw [mul_left_comm, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

open _root_.Classical in
/-- `T''_{i,-1}` is the inverse of Lusztig's `T'_{i,1}`, as Kamnitzer–Tingley say: it undoes, on
the vector `F_i^(j) η` of a string, the sum `∑ (-1)^b q_i^(b - a c) F_i^(a) E_i^(b) F_i^(c)` over
`a - b + c = N - 2 j`.  With the parameter of `T''_{i,1}` in its place this fails. -/
theorem quantumWeylT_inverse_primedSum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N j : ℕ) (hj : j ≤ N)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    let b (p : ℕ × ℕ) : ℤ := -((N : ℤ) - 2 * j) + p.1 + p.2
    quantumWeylT q R M i
        (∑ᶠ p : ℕ × ℕ,
          if 0 ≤ b p then
            ((-1 : k) ^ (b p).toNat *
              (((q ^ C.d i) ^ (((b p).toNat : ℤ) - p.1 * p.2) : kˣ) : k)) •
              dividedPowerB (q ^ C.d i) (F k q R i) p.1 •
                dividedPowerB (q ^ C.d i) (E k q R i) (b p).toNat •
                  dividedPowerB (q ^ C.d i) (F k q R i) p.2 •
                    dividedPowerB (q ^ C.d i) (F k q R i) j • η
          else 0) =
      dividedPowerB (q ^ C.d i) (F k q R i) j • η := by
  dsimp only
  have hv := pow_ne_one_of_not_root (C := C) hq i
  have hT := isQuantumSl2Triple q R M i
  have hKK' := hT.K_mul_K'
  have hK'K := hT.K'_mul_K
  have hKE := toEnd_K_root_mul_E q R M i
  have hKF := toEnd_K_root_mul_F q R M i
  have hEF := toEnd_E_mul_F_sub q R M i
  have hFE : toEnd q R M (F k q R i) * toEnd q R M (E k q R i) -
      toEnd q R M (E k q R i) * toEnd q R M (F k q R i) =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
        (toEnd q R M (K k q R (-R.root i)) - toEnd q R M (K k q R (R.root i))) := by
    rw [← neg_sub, hEF, ← smul_neg, neg_sub]
  have hη : toEnd q R M (K k q R (R.root i)) η = ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) • η := by
    rw [toEnd_apply, hKη, Units.val_zpow_eq_zpow_val]
  have hξK' : toEnd q R M (K k q R (-R.root i))
      (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) =
      ((q ^ C.d i : kˣ) : k) ^ (N : ℤ) •
        dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η := by
    rw [inv_apply_of_apply_eq_zpow_smul hK'K
      (apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη N)]
    congr 2
    ring
  have hξF : toEnd q R M (F k q R i)
      (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) = 0 := by
    have h := hT.F_pow_succ_apply_eq_zero
      (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i)
      (exists_toEnd_pow_apply_eq_zero hF) (l := N) (u := η)
      (by rw [toEnd_apply, hKη]) hEη
    rw [dividedPowerB, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, ← pow_succ', h,
      smul_zero]
  have hstr : ∀ m : ℕ, m ≤ N →
      dividedPowerB (q ^ C.d i) (toEnd q R M (E k q R i)) m
        (dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) N η) =
      dividedPowerB (q ^ C.d i) (toEnd q R M (F k q R i)) (N - m) η := by
    intro m hm
    rw [dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hEη
      hm (Nat.le_add_right N m), Nat.add_sub_cancel_left, qBinomial_self, one_smul]
  have h := braidSum_apply_dividedPower_apply_primitive (E := toEnd q R M (F k q R i))
    (F := toEnd q R M (E k q R i)) (K := toEnd q R M (K k q R (-R.root i)))
    (K' := toEnd q R M (K k q R (R.root i))) hv hK'K hKK'
    (KBinomial.K'_mul_F hKK' hK'K hKF) (KBinomial.K'_mul_E hKK' hK'K hKE) hFE
    (u := q ^ C.d i) (fun _ _ => rfl) hξK' hξF (j := N - j) (Nat.sub_le N j)
  rw [hstr (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj, hstr j hj,
    show (N : ℤ) - 2 * ((N - j : ℕ) : ℤ) = -((N : ℤ) - 2 * j) by rw [Nat.cast_sub hj]; ring,
    ← dividedPower_smul_eq, ← dividedPower_smul_eq, braidSum_toEnd_eq_finsum] at h
  rw [h, map_smul, quantumWeylT_string hq i hsup hE hF η N (N - j) (Nat.sub_le N j) hEη hKη,
    Nat.sub_sub_self hj, smul_smul]
  refine Eq.trans (congrArg (· • _) ?_) (one_smul k _)
  rw [mul_mul_mul_comm, ← pow_add, Even.neg_one_pow ⟨N + (N - j), by omega⟩, one_mul,
    ← Units.val_mul, ← zpow_add, ← Units.val_one]
  rw [Nat.cast_sub hj]
  refine (congrArg (fun e : ℤ => (((q ^ C.d i) ^ e : kˣ) : k)) (a₂ := 0) (by ring)).trans ?_
  rw [zpow_zero, Units.val_one]

/-- The operator is surjective. -/
theorem quantumWeylT_surjective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) :
    Function.Surjective (quantumWeylT q R M i) := fun x => by
  rw [← Set.mem_range, ← LinearMap.coe_range, SetLike.mem_coe]
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun y => y ∈ LinearMap.range (quantumWeylT q R M i)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) (fun N j η hj hEη hKη => ?_) x
  have h := quantumWeylT_string hq i hsup hE hF η N (N - j) (Nat.sub_le N j) hEη hKη
  rw [Nat.sub_sub_self hj] at h
  have hc : ((-1 : k) ^ (N + (N - j)) * (((q ^ C.d i) ^ (-((N : ℤ) - 2 * ((N - j : ℕ) : ℤ) +
      ((N - j : ℕ) : ℤ) * ((N : ℤ) - ((N - j : ℕ) : ℤ) + 1))) : kˣ) : k)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Units.ne_zero _)
  exact (Submodule.smul_mem_iff _ hc).1 ⟨_, h⟩

/-- The operators of all the modules belong together: they commute with the maps of modules. -/
theorem quantumWeylT_natural (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0)
    {M' : Type*} [AddCommGroup M'] [Module k M'] [Module (Uq k q R) M']
    [IsScalarTower k (Uq k q R) M'] (hsup' : ⨆ wt, weightSpace q R M' wt = ⊤)
    (hE' : ∀ x : M', ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF' : ∀ x : M', ∃ N : ℕ, F k q R i ^ N • x = 0) (f : M →ₗ[Uq k q R] M') (x : M) :
    f (quantumWeylT q R M i x) = quantumWeylT q R M' i (f x) := by
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => f (quantumWeylT q R M i x) = quantumWeylT q R M' i (f x)) (by simp)
    (fun x y hx hy => by rw [map_add, map_add, map_add, map_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  have hk (c : k) (y : M) : f (c • y) = c • f y := by
    rw [← one_smul (Uq k q R) y, ← smul_assoc, f.map_smul, f.map_smul, smul_assoc]
  rw [quantumWeylT_string hq i hsup hE hF η N j hj hEη hKη, hk, f.map_smul, f.map_smul,
    quantumWeylT_string hq i hsup' hE' hF' (f η) N j hj (by rw [← f.map_smul, hEη, map_zero])
      (by rw [← f.map_smul, hKη, hk])]

/-- Were `a - b + c` equal to `⟨μ, α_i^∨⟩` instead of its negative, every term of the sum would
kill a vector of positive weight `N` that is killed by `E_i`, so that no such operator could be
invertible. -/
theorem dividedPower_E_F_E_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N a b c : ℕ) (hN : N ≠ 0)
    (habc : a + c = b + N) (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    dividedPowerB (q ^ C.d i) (E k q R i) a • dividedPowerB (q ^ C.d i) (F k q R i) b •
      dividedPowerB (q ^ C.d i) (E k q R i) c • η = 0 := by
  rcases c with _ | c
  · rw [dividedPower_zero, one_smul]
    suffices h : ∀ b a : ℕ, b < a →
        E k q R i ^ a • dividedPowerB (q ^ C.d i) (F k q R i) b • η = 0 by
      conv_lhs => rw [dividedPowerB, smul_assoc]
      rw [h b a (by omega), smul_zero]
    intro b
    induction b with
    | zero =>
      intro a ha
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [dividedPower_zero, one_smul, pow_succ, mul_smul, hEη, smul_zero]
    | succ b ih =>
      intro a ha
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rcases Nat.lt_or_ge N b with hb | hb
      · rw [pow_succ, mul_smul]
        have h0 : dividedPowerB (q ^ C.d i) (F k q R i) (b + 1) • η = 0 := by
          have hF0 := dividedPower_F_succ_smul_eq_zero hq i hF hEη hKη
          rw [dividedPowerB, smul_assoc, smul_eq_zero] at hF0
          rcases hF0 with h1 | h1
          · rw [Ring.inverse_eq_inv', inv_eq_zero] at h1
            exact absurd h1 (Crystal.qFactorial_ne_zero_of_not_root
              (zpow_ne_one_of_not_root (zpow_ne_one_of_pow_ne_one hq) i) (N + 1))
          rw [dividedPowerB, smul_assoc, show b + 1 = (b - N) + (N + 1) by omega, pow_add,
            mul_smul, h1, smul_zero, smul_zero]
        rw [h0, smul_zero, smul_zero]
      · rw [pow_succ, mul_smul, E_smul_dividedPower_F_smul hq i (by omega) (by omega) hEη hKη,
          smul_comm, Nat.add_sub_cancel, ih a (by omega), smul_zero]
  · have h0 : dividedPowerB (q ^ C.d i) (E k q R i) (c + 1) • η = 0 := by
      rw [dividedPowerB, smul_assoc, pow_succ, mul_smul, hEη, smul_zero, smul_zero]
    rw [h0, smul_zero, smul_zero]

/-- The square of the operator is not the identity: it is multiplication by `(-1)^N q_i^(-N)` at a
vector of weight `N` killed by `E_i`. -/
theorem quantumWeylT_sq_primitive (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N : ℕ)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) :
    quantumWeylT q R M i (quantumWeylT q R M i η) =
      ((-1 : k) ^ N * (((q ^ C.d i) ^ (-(N : ℤ)) : kˣ) : k)) • η := by
  obtain ⟨h0, h1⟩ := quantumWeylT_primitive hq i hsup hE hF η N hEη hKη
  rw [h0, map_smul, h1]

open _root_.Classical in
/-- Outside the stated domain the operator is zero. -/
theorem quantumWeylT_eq_zero_of_not (i : I)
    (h : ¬ (DirectSum.IsInternal (weightSpace q R M) ∧
      (∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0) ∧
      ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0)) :
    quantumWeylT q R M i = 0 := by
  unfold quantumWeylT
  split_ifs with hn
  · unfold weightwise
    rw [dif_neg fun hint => h ⟨hint, hn.1, hn.2⟩]
  · rfl

end Generic

section Conjugation

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- The conjugation action of `T''_{i,-1}` on `E_i`: `T_i (E_i x) = -F_i K_i⁻¹ (T_i x)`
(Lusztig 37.1.3 at `e = -1`). -/
theorem quantumWeylT_E_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (x : M) :
    quantumWeylT q R M i (E k q R i • x) =
      (-(F k q R i * K k q R (-R.root i))) • quantumWeylT q R M i x := by
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => quantumWeylT q R M i (E k q R i • x) =
      (-(F k q R i * K k q R (-R.root i))) • quantumWeylT q R M i x)
    (by simp) (fun x y hx hy => by rw [smul_add, map_add, map_add, smul_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  rw [quantumWeylT_string hq i hsup hE hF η N j hj hEη hKη,
    smul_comm (-(F k q R i * K k q R (-R.root i))), neg_smul, mul_smul (F k q R i)]
  have hKw := K_root_smul_dividedPower_F_smul i hKη (N - j)
  have hK'w : K k q R (-R.root i) • dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η =
      (((q ^ C.d i) ^ (-((N : ℤ) - 2 * ((N - j : ℕ) : ℤ))) : kˣ) : k) •
        dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η := by
    have h := (isQuantumSl2Triple q R M i).K'_apply_of_K_apply
      (v := dividedPowerB (q ^ C.d i) (F k q R i) (N - j) • η) (by rw [toEnd_apply]; exact hKw)
    rw [toEnd_apply] at h
    rw [h, zpow_neg, Units.val_inv_eq_inv_val]
  rw [hK'w, smul_comm (F k q R i), F_smul_dividedPower_F_smul hq i (N - j) η]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [dividedPower_zero, one_smul, hEη, map_zero, Nat.sub_zero, add_comm 1 N,
      dividedPower_F_succ_smul_eq_zero hq i hF hEη hKη, smul_zero, smul_zero, neg_zero,
      smul_zero]
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [E_smul_dividedPower_F_smul hq i (N := N) (m := j + 1) (by omega) (by omega) hEη hKη,
      map_smul, Nat.add_sub_cancel, quantumWeylT_string hq i hsup hE hF η N j (by omega) hEη hKη,
      show 1 + (N - (j + 1)) = N - j by omega, show N + 1 - (j + 1) = N - j by omega, smul_smul,
      ← neg_smul, smul_smul, smul_smul]
    congr 1
    have hc : (((q ^ C.d i) ^ (-((N : ℤ) - 2 * (j : ℤ) + j * ((N : ℤ) - j + 1))) : kˣ) : k) =
        (((q ^ C.d i) ^ (-((N : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) *
          ((N : ℤ) - ((j + 1 : ℕ) : ℤ) + 1))) : kˣ) : k) *
          (((q ^ C.d i) ^ (-((N : ℤ) - 2 * ((N - (j + 1) : ℕ) : ℤ))) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      rw [Nat.cast_sub (by omega : j + 1 ≤ N)]
      push_cast
      ring
    rw [hc, show N + (j + 1) = N + j + 1 by omega, pow_succ]
    ring

/-- The conjugation action of `T''_{i,-1}` on `F_i`: `T_i (F_i x) = -K_i E_i (T_i x)`
(Lusztig 37.1.3 at `e = -1`). -/
theorem quantumWeylT_F_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (x : M) :
    quantumWeylT q R M i (F k q R i • x) =
      (-(K k q R (R.root i) * E k q R i)) • quantumWeylT q R M i x := by
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => quantumWeylT q R M i (F k q R i • x) =
      (-(K k q R (R.root i) * E k q R i)) • quantumWeylT q R M i x)
    (by simp) (fun x y hx hy => by rw [smul_add, map_add, map_add, smul_add, hx, hy])
    (fun N j η hj hEη hKη => ?_) x
  rw [quantumWeylT_string hq i hsup hE hF η N j hj hEη hKη,
    smul_comm (-(K k q R (R.root i) * E k q R i)), neg_smul, mul_smul (K k q R (R.root i)),
    F_smul_dividedPower_F_smul hq i j η, map_smul]
  rcases Nat.lt_or_ge j N with hjN | hjN
  · rw [E_smul_dividedPower_F_smul hq i (N := N) (m := N - j) (by omega) (by omega) hEη hKη,
      smul_comm (K k q R (R.root i)), K_root_smul_dividedPower_F_smul i hKη (N - j - 1),
      quantumWeylT_string hq i hsup hE hF η N (1 + j) (by omega) hEη hKη,
      show N + 1 - (N - j) = 1 + j by omega, show N - j - 1 = N - (1 + j) by omega, smul_smul,
      ← neg_smul, smul_smul, smul_smul]
    congr 1
    have hc : (((q ^ C.d i) ^ (-((N : ℤ) - 2 * ((1 + j : ℕ) : ℤ) + ((1 + j : ℕ) : ℤ) *
          ((N : ℤ) - ((1 + j : ℕ) : ℤ) + 1))) : kˣ) : k) =
        (((q ^ C.d i) ^ (-((N : ℤ) - 2 * (j : ℤ) + j * ((N : ℤ) - j + 1))) : kˣ) : k) *
          (((q ^ C.d i) ^ ((N : ℤ) - 2 * ((N - (1 + j) : ℕ) : ℤ)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      rw [Nat.cast_sub (by omega : 1 + j ≤ N)]
      push_cast
      ring
    rw [hc, show N + (1 + j) = N + j + 1 by omega, pow_succ]
    ring
  · obtain rfl : j = N := le_antisymm hj hjN
    rw [add_comm 1 j, dividedPower_F_succ_smul_eq_zero hq i hF hEη hKη, map_zero, smul_zero,
      Nat.sub_self, dividedPower_zero, one_smul, hEη, smul_zero, neg_zero, smul_zero]

end Conjugation

section Weights

universe w

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- The operator maps the weight `μ` to `s_i μ`, as the reflection of the classical Weyl
group. -/
theorem quantumWeylT_weight [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    {μ : (I →₀ ℤ) →+ ℤ} {v : M} (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M μ) :
    quantumWeylT q (RootDatum.rootLattice C) M i v ∈
      weightSpace q (RootDatum.rootLattice C) M (μ.comp (C.rootLatticeReflection i)) :=
  quantumWeylT_mem_weightSpace hC hq hsup i hv

/-- `T_i K_μ = K_(s_i μ) T_i`. -/
theorem quantumWeylT_K_smul [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) (μ : I →₀ ℤ)
    (x : M) :
    quantumWeylT q (RootDatum.rootLattice C) M i (K k q (RootDatum.rootLattice C) μ • x) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) •
        quantumWeylT q (RootDatum.rootLattice C) M i x := by
  refine Submodule.iSup_induction _
    (motive := fun x => quantumWeylT q (RootDatum.rootLattice C) M i
        (K k q (RootDatum.rootLattice C) μ • x) =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) •
        quantumWeylT q (RootDatum.rootLattice C) M i x)
    (hsup ▸ Submodule.mem_top : x ∈ ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt)
    (fun wt v hv => ?_) (by simp) (fun y z hy hz => by
      rw [smul_add, map_add, map_add, smul_add, hy, hz])
  have h2 : C.rootLatticeReflection i (C.rootLatticeReflection i μ) = μ :=
    DFunLike.congr_fun (C.rootLatticeReflection_comp_self i) μ
  rw [hv μ, map_smul, quantumWeylT_mem_weightSpace hC hq hsup i hv, AddMonoidHom.comp_apply, h2]

/-- Kamnitzer–Tingley's Theorem 5.2: the conjugation by `T''_{i,-1}` preserves the quantum group.
There is one automorphism `σ` of `U_q(𝔤)` with `T_i (x v) = σ(x) (T_i v)` on all finite-dimensional
modules that are sums of weight spaces. -/
theorem exists_algEquiv_quantumWeylT [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∃ σ : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C),
      ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
        [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M],
        ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤ → ∀ x (v : M),
          quantumWeylT q (RootDatum.rootLattice C) M i (x • v) =
            σ x • quantumWeylT q (RootDatum.rootLattice C) M i v := by
  obtain ⟨σ, h, -⟩ := Checks.QuantumWeyl.exists_algEquiv_quantumWeylT hC hq i
  exact ⟨σ, h⟩

/-- The value of that automorphism on `E_j` for `j ≠ i` is Lusztig's (37.1.3 at `e = -1`): with
`r = -a_ij`, `T_i E_j = (∑_{s ≤ r} (-1)^s q_i^s E_i^(r-s) E_j E_i^(s)) T_i`. -/
theorem quantumWeylT_E_smul_of_ne [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {i j : I} (hj : j ≠ i)
    (x : M) :
    quantumWeylT q (RootDatum.rootLattice C) M i (E k q (RootDatum.rootLattice C) j • x) =
      (∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ s : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s) * E k q (RootDatum.rootLattice C) j *
            dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i) s)) •
        quantumWeylT q (RootDatum.rootLattice C) M i x := by
  obtain ⟨σ, h, -, -, -, hσ⟩ := Checks.QuantumWeyl.exists_algEquiv_quantumWeylT hC hq i
  rw [h M hsup, (hσ j hj).1]

/-- Its value on `F_j` for `j ≠ i`: `T_i F_j = (∑_{s ≤ r} (-1)^s q_i^(-s) F_i^(s) F_j F_i^(r-s))
T_i`. -/
theorem quantumWeylT_F_smul_of_ne [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {i j : I} (hj : j ≠ i)
    (x : M) :
    quantumWeylT q (RootDatum.rootLattice C) M i (F k q (RootDatum.rootLattice C) j • x) =
      (∑ s ∈ Finset.range ((-C.cartan i j).toNat + 1),
        ((-1 : k) ^ s * (((q ^ C.d i) ^ (-(s : ℤ)) : kˣ) : k)) •
          (dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i) s *
              F k q (RootDatum.rootLattice C) j *
            dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i)
              ((-C.cartan i j).toNat - s))) •
        quantumWeylT q (RootDatum.rootLattice C) M i x := by
  obtain ⟨σ, h, -, -, -, hσ⟩ := Checks.QuantumWeyl.exists_algEquiv_quantumWeylT hC hq i
  rw [h M hsup, (hσ j hj).2]

end Weights

section SourceValues

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- The values printed in Kamnitzer–Tingley's Theorem 5.2 and Lemma 5.6, `T_i η = (-1)^N q_i^N
F_i^(N) η` and `T_i E_i = -F_i K_i T_i`, are those of Lusztig's `T''_{i,1}`; those of the sum of
their Definition 5.1, which is `T''_{i,-1}`, are `quantumWeylT_primitive` and
`quantumWeylT_E_smul`. -/
theorem lusztigT_source_values (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (η : M) (N : ℕ)
    (hEη : E k q R i • η = 0)
    (hKη : K k q R (R.root i) • η = (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k) • η) (x : M) :
    lusztigT q R M i η =
        ((-1 : k) ^ N * (((q ^ C.d i) ^ (N : ℤ) : kˣ) : k)) •
          dividedPowerB (q ^ C.d i) (F k q R i) N • η ∧
      lusztigT q R M i (E k q R i • x) =
        (-(F k q R i * K k q R (R.root i))) • lusztigT q R M i x := by
  refine ⟨?_, ?_⟩
  · have h := lusztigT_dividedPower_smul hq hsup i hE hF (Nat.zero_le N) hEη hKη
    simpa using h
  · have h1 := E_smul_lusztigTInv hq hsup i hE hF (lusztigT q R M i x)
    rw [← Module.End.mul_apply, lusztigTInv_mul_lusztigT hq hsup i hE hF,
      Module.End.one_apply] at h1
    rw [h1, ← Module.End.mul_apply, lusztigT_mul_lusztigTInv hq hsup i hE hF,
      Module.End.one_apply]

end SourceValues

section Trivial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- On the trivial module the operator is the identity, for `q` not a root of unity. -/
theorem quantumWeylT_trivial (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    quantumWeylT q R (RepModule (scalarRep V (trivialHom q R))) i = 1 := by
  have hsup : ⨆ wt, weightSpace q R (RepModule (scalarRep V (trivialHom q R))) wt = ⊤ :=
    eq_top_iff.mpr (le_iSup_of_le 0 (weightSpace_trivial_zero q R V).ge)
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (RepModule.of (scalarRep V (trivialHom q R))).surjective v
  have h := quantumWeylT_string hq i hsup
    (fun v => ⟨1, by rw [pow_one]; exact (E_smul_trivial q R V i v).1⟩)
    (fun v => ⟨1, by rw [pow_one]; exact (E_smul_trivial q R V i v).2⟩)
    (RepModule.of (scalarRep V (trivialHom q R)) x) 0 0 le_rfl
    (E_smul_trivial q R V i _).1 (by simp)
  simpa using h

/-- At `q = 1` the weights of a vector are not determined and the operator takes its default
value on a non-zero trivial module. -/
theorem quantumWeylT_trivial_one [Nontrivial V] (i : I) :
    quantumWeylT (1 : kˣ) R (RepModule (scalarRep V (trivialHom (1 : kˣ) R))) i = 0 :=
  quantumWeylT_eq_zero_of_not i fun h => not_isInternal_weightSpace_trivial_one R V i h.1

end Trivial

section RootLattice

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- For the root lattice, a vector of weight `C.weight y` has `⟨μ, α_i^∨⟩ = y i`. -/
theorem quantumWeylT_apply_of_mem_weightSpace_weight (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q (RootDatum.rootLattice C) i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q (RootDatum.rootLattice C) i ^ N • x = 0) (y : I → ℤ)
    (x : M) (hx : x ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight y)) :
    quantumWeylT q (RootDatum.rootLattice C) M i x =
      ∑ᶠ p : ℕ × ℕ,
        if 0 ≤ y i + p.1 + p.2 then
          ((-1 : k) ^ (y i + p.1 + p.2).toNat *
            (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2 - ((y i + p.1 + p.2).toNat : ℤ)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i) p.1 •
              dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i)
                  (y i + p.1 + p.2).toNat •
                dividedPowerB (q ^ C.d i) (E k q (RootDatum.rootLattice C) i) p.2 • x
        else 0 :=
  quantumWeylT_apply_of_mem_weightSpace hq i hsup hE hF (C.weight y) (y i)
    (weight_rootLattice_root y i) x hx

end RootLattice

section RankOne

variable {I : Type*} [Unique I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- `q_i - q_i⁻¹` does not vanish. -/
theorem weyl_hv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0 :=
  val_pow_sub_inv_ne_zero hq (C.d_pos default)

variable {hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0}
  {hwt : C.weight (fun _ : I => (n : ℤ)) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * (n : ℤ)}

/-- The Weyl module is the sum of its weight spaces. -/
theorem weyl_iSup_weightSpace :
    ⨆ wt, weightSpace q (RootDatum.rootLattice C)
      (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt)
      wt = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := (RepModule.of _).surjective y
  rw [Sl2Weyl.of_eq_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem ((C.weight fun _ : I => (n : ℤ)) -
      ((j : ℕ) : ℤ) • (RootDatum.rootLattice C).pairing default) fun μ => ?_)
  rw [Sl2Weyl.K_smul_basisVec]
  simp

/-- `K_i e_j = q_i ^ (n - 2 j) e_j`. -/
theorem weyl_K_root_smul (j : Fin (n + 1)) :
    K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) •
        Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt j =
      (((q ^ C.d default) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) : kˣ) : k) •
        Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ))
          n hv hwt j := by
  rw [Sl2Weyl.K_smul_basisVec, hwt, (RootDatum.rootLattice C).pairing_root, C.cartan_diag,
    ← zpow_natCast q (C.d default), ← zpow_mul]
  congr 3
  ring

/-- `e_0` has weight `n`. -/
theorem weyl_basisVec_zero_mem :
    Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt 0 ∈
      weightSpace q (RootDatum.rootLattice C)
        (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt)
        (C.weight fun _ : I => (n : ℤ)) := fun μ => by
  rw [Sl2Weyl.K_smul_basisVec]
  simp

/-- The Weyl module is finite-dimensional. -/
theorem weyl_finiteDimensional :
    FiniteDimensional k
      (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt) :=
  inferInstanceAs (FiniteDimensional k (Fin (n + 1) → k))

variable {hv₁ : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0}
  {hwt₁ : C.weight (fun _ : I => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * ((1 : ℕ) : ℤ)}

/-- `F e_0 = e_1` in the module of dimension two. -/
theorem weyl_dividedPower_one_F :
    dividedPowerB (q ^ C.d default) (F k q (RootDatum.rootLattice C) default) 1 •
        Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
          hwt₁ 0 =
      Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
        hwt₁ 1 := by
  have h := Sl2Weyl.F_smul_basisVec (q := q) (R := RootDatum.rootLattice C) (n := 1)
    (wt := C.weight fun _ : I => ((1 : ℕ) : ℤ)) (hv := hv₁) (hwt := hwt₁) default 0 (by norm_num)
  rw [show qInt (q ^ C.d default) ((0 + 1 : ℕ) : ℤ) = 1 by norm_num [qInt_one], one_smul] at h
  rw [dividedPowerB, qFactorial_one, pow_one, Ring.inverse_one, one_smul]
  exact h

/-- On the module of dimension two: `T e_0 = -q_i⁻¹ e_1` and `T e_1 = e_0`. -/
theorem quantumWeylT_basisVec (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    let V := Sl2Weyl.WeylModule q (RootDatum.rootLattice C)
      (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁ hwt₁
    let e : Fin 2 → V := Sl2Weyl.basisVec q (RootDatum.rootLattice C)
      (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁ hwt₁
    quantumWeylT q (RootDatum.rootLattice C) V default (e 0) =
        (-(((q ^ C.d default)⁻¹ : kˣ) : k)) • e 1 ∧
      quantumWeylT q (RootDatum.rootLattice C) V default (e 1) = e 0 := by
  dsimp only
  have := weyl_finiteDimensional (q := q) (C := C) (hv := hv₁) (hwt := hwt₁)
  have h := quantumWeylT_primitive hq default (weyl_iSup_weightSpace (hv := hv₁) (hwt := hwt₁))
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hq default)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq default)
    (Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
      hwt₁ 0) 1 (Sl2Weyl.E_smul_basisVec_zero default)
    (by rw [weyl_K_root_smul]; simp)
  rw [weyl_dividedPower_one_F] at h
  simpa using h

/-- `F^(j) e_0 = e_j`. -/
theorem weyl_dividedPower_F (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (j : Fin (n + 1)) :
    dividedPowerB (q ^ C.d default) (F k q (RootDatum.rootLattice C) default) j •
        Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt 0 =
      Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt j := by
  have h0 : qFactorial (q ^ C.d default) (j : ℕ) ≠ 0 :=
    KBinomial.qFactorial_ne_zero (pow_ne_one_of_not_root (C := C) hq default) _
  rw [dividedPowerB, smul_assoc, Sl2Weyl.F_pow_smul_basisVec_zero default (j : ℕ) j.isLt, smul_smul,
    Ring.inverse_eq_inv', inv_mul_eq_one₀ h0 |>.mpr, one_smul]
  simp [qFactorial]

/-- On the module of dimension `n + 1` the operator takes `e_j` to
`(-1)^(n + j) q_i^(-(n - 2 j + j (n - j + 1))) e_(n-j)`. -/
theorem quantumWeylT_basisVec_rev (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (j : Fin (n + 1)) :
    quantumWeylT q (RootDatum.rootLattice C)
        (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt)
        default
        (Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt j) =
      ((-1 : k) ^ (n + j : ℕ) *
          (((q ^ C.d default) ^ (-((n : ℤ) - 2 * j + j * ((n : ℤ) - j + 1))) : kˣ) : k)) •
        Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt
          j.rev := by
  have := weyl_finiteDimensional (q := q) (C := C) (hv := hv) (hwt := hwt)
  have h := quantumWeylT_string hq default (weyl_iSup_weightSpace (hv := hv) (hwt := hwt))
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hq default)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq default)
    (Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt 0) n j
    (Nat.lt_succ_iff.mp j.isLt) (Sl2Weyl.E_smul_basisVec_zero default)
    (by rw [weyl_K_root_smul]; simp)
  rw [weyl_dividedPower_F hq j] at h
  rw [h]
  have h2 := weyl_dividedPower_F (hv := hv) (hwt := hwt) hq j.rev
  rw [Fin.val_rev, Nat.add_sub_add_right] at h2
  rw [h2]

/-- On the module of dimension two the operator is not `T''_{i,1}`. -/
theorem quantumWeylT_ne_lusztigT (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    quantumWeylT q (RootDatum.rootLattice C)
        (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
          hwt₁) default ≠
      lusztigT q (RootDatum.rootLattice C)
        (Sl2Weyl.WeylModule q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
          hwt₁) default := by
  intro he
  have := weyl_finiteDimensional (q := q) (C := C) (hv := hv₁) (hwt := hwt₁)
  have h := lusztigT_dividedPower_smul hq (weyl_iSup_weightSpace (hv := hv₁) (hwt := hwt₁))
    default (exists_E_pow_smul_eq_zero_of_finiteDimensional hq default)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hq default)
    (η := Sl2Weyl.basisVec q (RootDatum.rootLattice C) (C.weight fun _ : I => ((1 : ℕ) : ℤ)) 1 hv₁
      hwt₁ 0) (N := 1) (j := 0) (Nat.zero_le 1) (Sl2Weyl.E_smul_basisVec_zero default)
    (by rw [weyl_K_root_smul]; simp)
  rw [dividedPowerB, qFactorial_zero, pow_zero, Ring.inverse_one, one_smul, one_smul, ← he,
    (quantumWeylT_basisVec hq).1, Nat.sub_zero, weyl_dividedPower_one_F] at h
  have h' : (-(((q ^ C.d default)⁻¹ : kˣ) : k)) = -((q ^ C.d default : kˣ) : k) :=
    smul_left_injective k (Sl2Weyl.basisVec_ne_zero 1) (h.trans (by simp))
  exact weyl_hv (C := C) hq (sub_eq_zero.mpr (neg_injective h').symm)

end RankOne

section RankOneModules

variable {I : Type*} [Unique I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ} {n : ℕ}
  (hv : (((s ^ 4) ^ C.d default : Kˣ) : K) - ((((s ^ 4) ^ C.d default)⁻¹ : Kˣ) : K) ≠ 0)
  (hwt : C.weight (fun _ : I => (n : ℤ)) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * (n : ℤ))

/-- The module of dimension `n + 1` at `q = s ^ 4`. -/
abbrev WV : Type _ :=
  Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt

/-- The basis vectors of `WV`. -/
noncomputable abbrev wv (j : Fin (n + 1)) : WV hv hwt :=
  Sl2Weyl.basisVec (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ : I => (n : ℤ)) n hv hwt j

end RankOneModules

section Braid

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- Two operators `T_i`, `T_j` on a simple module satisfy the braid relation with two, three,
four or six factors according to `a_ij a_ji`. -/
theorem quantumWeylT_braid_relation (hC : C.IsFiniteType) {K : Type*} [Field K] [Algebra ℚ K]
    {q : Kˣ} (hq : Transcendental ℚ (q : K)) (hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (x : {x : I → ℤ // C.IsDominant x}) (i j : I) (hij : i ≠ j) :
    let T := quantumWeylT q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
    (C.cartan i j * C.cartan j i = 0 → T i * T j = T j * T i) ∧
      (C.cartan i j * C.cartan j i = 1 → T i * T j * T i = T j * T i * T j) ∧
      (C.cartan i j * C.cartan j i = 2 → T i * T j * T i * T j = T j * T i * T j * T i) ∧
      (C.cartan i j * C.cartan j i = 3 →
        T i * T j * T i * T j * T i * T j = T j * T i * T j * T i * T j * T i) :=
  have := finiteDimensional_simpleModule (k := K) (q := q) hC hq' x.2
  (quantumWeylT_alternating hC hq (iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := q) (C := C) x.1))).2 i j hij

end Braid

section Element

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}

/-- The element `w_i` of the completion exists and is unique, and it fixes the highest weight
vector of the trivial module `V_0`. -/
theorem isKirillovReshetikhinOperator_existsUnique (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) :
    (∃! W : Completion K (s ^ 4) C, IsKirillovReshetikhinOperator s i W) ∧
      ∀ W : Completion K (s ^ 4) C, IsKirillovReshetikhinOperator s i W →
        W ⟨fun _ => 0, fun _ => le_rfl⟩
            (simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ => 0)) =
          simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ => 0) := by
  refine ⟨existsUnique_isKirillovReshetikhinOperator i hC hs, fun W hW => ?_⟩
  have h := hW ⟨fun _ => 0, fun _ => le_rfl⟩ (fun _ => 0) _
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) _) (E_smul_simpleVac _ _ _ i) 0 rfl 0 le_rfl
  simpa [dividedPowerB] using h

/-- The normalisation: on `F_i^(a) v` in `V_λ`, of weight `m = n - 2 a`, the element `w_i` is
`(-1)^m q_i^(m²/4 - m)` times Lusztig's `T''_{i,1}`. -/
theorem isKirillovReshetikhinOperator_string_eq_smul_lusztigT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ)
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z))
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x))
    (hEv : E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0) (n : ℕ) (hn : x i = n) (a : ℕ)
    (ha : a ≤ n) :
    W z (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
      ((-1) ^ ((n : ℤ) - 2 * a) * ((s ^ ((C.d i : ℤ) *
          (((n : ℤ) - 2 * a) ^ 2 - 4 * ((n : ℤ) - 2 * a))) : Kˣ) : K)) •
        lusztigT (s ^ 4) (RootDatum.rootLattice C)
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i
          (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) := by
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hK : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v =
      ((((s ^ 4) ^ C.d i) ^ (n : ℤ) : Kˣ) : K) • v := by
    rw [hv ((RootDatum.rootLattice C).root i), weight_rootLattice_root, hn, zpow_mul,
      zpow_natCast (s ^ 4) (C.d i)]
  rw [hW z x v hv hEv n hn a ha, lusztigT_dividedPower_smul hs hsup i hE hF ha hEv hK, smul_smul]
  congr 1
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← zpow_natCast (-1 : K) (n + a), ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      show (n : ℤ) - 2 * a + ((n + a : ℕ) : ℤ) = (a : ℤ) + 2 * ((n : ℤ) - a) by push_cast; ring,
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, zpow_ofNat, neg_one_sq, one_zpow, mul_one,
      zpow_natCast]
  · rw [pow_string_scalar, ← pow_mul, ← zpow_natCast s (C.d i * (4 * a + n ^ 2)),
      ← zpow_natCast (s ^ 4) (C.d i), ← zpow_mul, ← zpow_natCast s 4, ← zpow_mul,
      ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring

/-- On every vector of `V_λ` of weight `m` for the index `i`, and not only on the strings, `w_i` is
`(-1)^m q_i^(m²/4 - m)` times Lusztig's `T''_{i,1}`. -/
theorem isKirillovReshetikhinOperator_apply_eq_smul_lusztigT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ)
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z))
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x)) :
    W z v = ((-1 : K) ^ x i * ((s ^ ((C.d i : ℤ) * (x i ^ 2 - 4 * x i)) : Kˣ) : K)) •
      lusztigT (s ^ 4) (RootDatum.rootLattice C)
        (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i v := by
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  let c : ℤ → K := fun m => (-1 : K) ^ m * ((s ^ ((C.d i : ℤ) * (m ^ 2 - 4 * m)) : Kˣ) : K)
  let M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)
  let D := weightwise (s ^ 4) (RootDatum.rootLattice C) M fun wt =>
    c (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) • (LinearMap.id : M →ₗ[K] M)
  have h' : Crystal.IsStringReversal (s ^ C.d i)
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (E K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K (s ^ 4) (RootDatum.rootLattice C) i))
      (toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)))
      (lusztigT (s ^ 4) (RootDatum.rootLattice C) M i ∘ₗ D) := by
    refine (isStringReversal_iff hs hsup i _).1 fun y u hu hEu n hn a ha => ?_
    have hK : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u =
        ((((s ^ 4) ^ C.d i) ^ (n : ℤ) : Kˣ) : K) • u := by
      rw [hu ((RootDatum.rootLattice C).root i), weight_rootLattice_root, hn, zpow_mul,
        zpow_natCast (s ^ 4) (C.d i)]
    rw [LinearMap.comp_apply, weightwise_apply_of_K_root_smul hs hsup i
      (fun m => c m • (LinearMap.id : M →ₗ[K] M)) (K_root_smul_dividedPower_F_smul i hK a),
      LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      ← isKirillovReshetikhinOperator_string_eq_smul_lusztigT hC hs i hW z y u hu hEu n hn a ha,
      hW z y u hu hEu n hn a ha]
  rw [(existsUnique_isStringReversal hs hsup i).unique
      ((isStringReversal_iff hs hsup i (W z)).1 (hW z)) h', LinearMap.comp_apply,
    weightwise_apply_of_mem (iSupIndep_weightSpace hs) hsup _ hv, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, weight_rootLattice_root,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]

/-- The two normalisations: on `F_i^(a) v`, of weight `m = n - 2 a` in a string of length `n`,
the element `w_i` is `(-1)^n q_i^(n (n + 2) / 2 - m²/4)` times `T''_{i,-1}`. -/
theorem isKirillovReshetikhinOperator_string_eq_smul_quantumWeylT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ)
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z))
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x))
    (hEv : E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0) (n : ℕ) (hn : x i = n) (a : ℕ)
    (ha : a ≤ n) :
    W z (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
      ((-1) ^ n * ((s ^ ((C.d i : ℤ) *
          (2 * (n : ℤ) * ((n : ℤ) + 2) - ((n : ℤ) - 2 * a) ^ 2)) : Kˣ) : K)) •
        quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i
          (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v) := by
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hK : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v =
      ((((s ^ 4) ^ C.d i) ^ (n : ℤ) : Kˣ) : K) • v := by
    rw [hv ((RootDatum.rootLattice C).root i), weight_rootLattice_root, hn, zpow_mul,
      zpow_natCast (s ^ 4) (C.d i)]
  rw [hW z x v hv hEv n hn a ha, quantumWeylT_string hs i hsup hE hF v n a ha hEv hK, smul_smul]
  congr 1
  rw [mul_mul_mul_comm]
  congr 1
  · rw [← pow_add, show n + (n + a) = 2 * n + a by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  · rw [pow_string_scalar, ← pow_mul, ← zpow_natCast s (C.d i * (4 * a + n ^ 2)),
      ← zpow_natCast (s ^ 4) (C.d i), ← zpow_mul, ← zpow_natCast s 4, ← zpow_mul,
      ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring

/-- On the middle vector `F_i v` of a string of three vectors, of weight zero for the index `i`,
both `w_i` and Lusztig's `T''_{i,1}` are multiplication by `-q_i²`, and `T''_{i,-1}` is
multiplication by `-q_i⁻²`. -/
theorem isKirillovReshetikhinOperator_middle (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ) :
    let V := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)
    ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) V (C.weight x),
      E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0 → x i = 2 →
      let v' := dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) 1 • v
      W z v' = (-(((s ^ 4) ^ C.d i) ^ 2 : Kˣ) : K) • v' ∧
      lusztigT (s ^ 4) (RootDatum.rootLattice C) V i v' =
        (-(((s ^ 4) ^ C.d i) ^ 2 : Kˣ) : K) • v' ∧
      quantumWeylT (s ^ 4) (RootDatum.rootLattice C) V i v' =
        (-((((s ^ 4) ^ C.d i) ^ 2)⁻¹ : Kˣ) : K) • v' := by
  intro V v hv hEv hx
  dsimp only [V]
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C)
    (M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) hs i
  have hK : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • v =
      ((((s ^ 4) ^ C.d i) ^ ((2 : ℕ) : ℤ) : Kˣ) : K) • v := by
    rw [hv ((RootDatum.rootLattice C).root i), weight_rootLattice_root, hx, zpow_mul,
      zpow_natCast (s ^ 4) (C.d i), Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [hW z x v hv hEv 2 (by simpa using hx) 1 (by omega), show (2 : ℕ) - 1 = 1 from rfl]
    congr 1
    rw [pow_string_scalar, ← pow_mul, ← pow_mul, ← pow_mul,
      show C.d i * (4 * 1 + 2 ^ 2) = 4 * (C.d i * 2) by ring]
    simp
  · rw [lusztigT_dividedPower_smul hs hsup i hE hF (show 1 ≤ 2 by omega) hEv hK]
    norm_num
  · rw [quantumWeylT_string hs i hsup hE hF v 2 1 (by omega) hEv hK]
    norm_num

/-- The relation of `w_i` with `T''_{i,-1}`, `w_i T''_{i,-1} = q_i^(H_i²/4)`: on every vector of
weight `m` for the index `i`, the composite is multiplication by `q_i^(m²/4) = s^(d_i m²)`. -/
theorem isKirillovReshetikhinOperator_apply_quantumWeylT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ)
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z))
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x)) :
    W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
        (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i v) =
      ((s ^ ((C.d i : ℤ) * x i ^ 2) : Kˣ) : K) • v := by
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  let M := SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hs i
  have hrev := (isStringReversal_iff hs hsup i (W z)).1 (hW z)
  let D := weightwise (s ^ 4) (RootDatum.rootLattice C) M fun wt =>
    ((s ^ ((C.d i : ℤ) * (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) ^ 2) : Kˣ) : K) •
      (LinearMap.id : M →ₗ[K] M)
  suffices h : ∀ y : M, W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C) M i y) = D y by
    rw [h v, weightwise_apply_of_mem (iSupIndep_weightSpace hs) hsup _ hv, LinearMap.smul_apply,
      LinearMap.id_apply, weight_rootLattice_root,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')]
  refine string_induction_of_iSup_weightSpace hs hsup i hE hF
    (P := fun y => W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C) M i y) = D y) (by simp)
    (fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb]) fun N j η hj hEη hKη => ?_
  rw [quantumWeylT_string hs i hsup hE hF η N j hj hEη hKη, map_smul,
    weightwise_apply_of_K_root_smul hs hsup i (fun m =>
      ((s ^ ((C.d i : ℤ) * m ^ 2) : Kˣ) : K) • (LinearMap.id : M →ₗ[K] M))
      (K_root_smul_dividedPower_F_smul i hKη j), LinearMap.smul_apply, LinearMap.id_apply]
  have h := hrev N (N - j) η (Nat.sub_le N j) hEη
    (by rw [toEnd_apply, hKη, pow_symmetrizer_pow_four])
  rw [pow_symmetrizer_pow_four, dividedPowerInt_toEnd_apply, dividedPowerInt_toEnd_apply,
    Nat.sub_sub_self hj] at h
  rw [h, smul_smul]
  congr 1
  rw [mul_mul_mul_comm, ← pow_add, show N + j + (N - j) = 2 * N by omega, pow_mul, neg_one_sq,
    one_pow, one_mul, ← Units.val_mul]
  congr 1
  rw [← zpow_natCast (s ^ 4) (C.d i), ← zpow_natCast s 4, ← zpow_mul, ← zpow_mul, ← pow_mul,
    ← zpow_natCast s (C.d i * (4 * (N - j) + N ^ 2)), ← zpow_add]
  congr 1
  push_cast [Nat.cast_sub hj]
  ring

/-- Conversely, the relation `w_i T''_{i,-1} = q_i^(H_i²/4)` determines `w_i`: the element with
the prescribed values on the strings is the only one satisfying it. -/
theorem isKirillovReshetikhinOperator_iff_apply_quantumWeylT (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) (W : Completion K (s ^ 4) C) :
    IsKirillovReshetikhinOperator s i W ↔
      ∀ (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ),
        ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x),
          W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
              (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) i v) =
            ((s ^ ((C.d i : ℤ) * x i ^ 2) : Kˣ) : K) • v := by
  classical
  refine ⟨fun hW z x v hv =>
    isKirillovReshetikhinOperator_apply_quantumWeylT hC hs i hW z x v hv, fun h => ?_⟩
  obtain ⟨W', hW', -⟩ := existsUnique_isKirillovReshetikhinOperator (K := K) (s := s) i hC hs
  suffices W = W' from this ▸ hW'
  funext z
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  refine LinearMap.ext fun y => ?_
  obtain ⟨u, rfl⟩ := quantumWeylT_surjective hs i hsup
    (exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) hs i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) hs i) y
  refine Submodule.iSup_induction _
    (motive := fun u => W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C) _ i u) =
      W' z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C) _ i u))
    ((FurtherTheory.QuantumWeyl.iSup_coord_eq_top hs hsup).symm ▸ Submodule.mem_top : u ∈ _)
    (fun x v hv => ?_) (by simp) (fun a b ha hb => by simp [ha, hb])
  rw [h z x v hv, isKirillovReshetikhinOperator_apply_quantumWeylT hC hs i hW' z x v hv]

/-- The action of `w_i` on the quantum `sl₂` of `i`: `w_i E_i = -q_i⁻¹ F_i w_i` and
`w_i F_i = -q_i E_i w_i`. -/
theorem isKirillovReshetikhinOperator_smul_E_F (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x})
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) :
    W z (E K (s ^ 4) (RootDatum.rootLattice C) i • v) =
        -(((((s ^ 4) ^ C.d i)⁻¹ : Kˣ) : K) • F K (s ^ 4) (RootDatum.rootLattice C) i • W z v) ∧
      W z (F K (s ^ 4) (RootDatum.rootLattice C) i • v) =
        -((((s ^ 4) ^ C.d i : Kˣ) : K) • E K (s ^ 4) (RootDatum.rootLattice C) i • W z v) := by
  classical
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs z.2
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := K) (q := s ^ 4) (C := C) z.1)
  have h := (isStringReversal_iff hs hsup i (W z)).1 (hW z)
  have h2 := isSl2_pow_four hs hsup i
  rw [← pow_symmetrizer_pow_four]
  exact ⟨by simpa only [toEnd_apply] using h.apply_raise h2 v,
    by simpa only [toEnd_apply] using h.apply_lower h2 v⟩

/-- On a string of highest weight `n` the square of `w_i` is the scalar
`(-1)^n q_i^(n (n + 2) / 2)`. -/
theorem isKirillovReshetikhinOperator_sq_string (i : I) {W : Completion K (s ^ 4) C}
    (hW : IsKirillovReshetikhinOperator s i W) (z : {x : I → ℤ // C.IsDominant x}) (x : I → ℤ)
    (v : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z))
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x))
    (hEv : E K (s ^ 4) (RootDatum.rootLattice C) i • v = 0) (n : ℕ) (hn : x i = n) (a : ℕ)
    (ha : a ≤ n) :
    W z (W z (dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v)) =
      ((-1) ^ n * ((s ^ (C.d i * (2 * n * (n + 2))) : Kˣ) : K)) •
        dividedPowerB ((s ^ 4) ^ C.d i) (F K (s ^ 4) (RootDatum.rootLattice C) i) a • v := by
  rw [hW z x v hv hEv n hn a ha, map_smul, hW z x v hv hEv n hn (n - a) (Nat.sub_le n a),
    Nat.sub_sub_self ha, smul_smul, mul_mul_mul_comm, ← pow_add, show a + (n - a) = n by omega,
    ← Units.val_mul, pow_string_scalar, pow_string_scalar]
  congr 3
  rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add]
  congr 2
  zify [ha]
  ring

/-- In rank one `w_i` has the values `w v = q_i^(1/4) F v`, `w (F v) = -q_i^(5/4) v` on the
highest weight vector `v` of `V_1` and `w v = q_i F^(2) v` on that of `V_2`, and `F v ≠ 0`. -/
theorem isKirillovReshetikhinOperator_values [Unique I] (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) :
    let f := F K (s ^ 4) (RootDatum.rootLattice C) default
    let v (n : ℤ) := simpleVac (k := K) (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ => n)
    ∃ W : Completion K (s ^ 4) C, IsKirillovReshetikhinOperator s default W ∧
      W ⟨fun _ => 1, fun _ => zero_le_one⟩ (v 1) = ((s ^ C.d default : Kˣ) : K) • (f • v 1) ∧
      W ⟨fun _ => 1, fun _ => zero_le_one⟩ (f • v 1) =
        (-((s ^ (5 * C.d default) : Kˣ) : K)) • v 1 ∧
      W ⟨fun _ => 2, fun _ => zero_le_two⟩ (v 2) = ((s ^ (4 * C.d default) : Kˣ) : K) •
        dividedPowerB ((s ^ 4) ^ C.d default) f 2 • v 2 := by
  dsimp only
  obtain ⟨W, hW, -⟩ := existsUnique_isKirillovReshetikhinOperator (K := K) (s := s) default hC hs
  have h1 := hW ⟨fun _ => 1, fun _ => zero_le_one⟩ (fun _ => 1) _
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) _) (E_smul_simpleVac _ _ _ default) 1
    rfl
  have h2 := hW ⟨fun _ => 2, fun _ => zero_le_two⟩ (fun _ => 2) _
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) _) (E_smul_simpleVac _ _ _ default) 2
    rfl 0 (Nat.zero_le 2)
  have h10 := h1 0 (Nat.zero_le 1)
  have h11 := h1 1 le_rfl
  have hsc : ∀ a n : ℕ, ((s ^ 4) ^ C.d default) ^ a * (s ^ C.d default) ^ n ^ 2 =
      s ^ (C.d default * (4 * a + n ^ 2)) := fun a n => by rw [pow_string_scalar, ← pow_mul]
  rw [hsc] at h10 h11 h2
  exact ⟨W, hW, by simpa [dividedPowerB] using h10,
    by simpa [dividedPowerB, mul_comm] using h11, by simpa [dividedPowerB, mul_comm] using h2⟩

/-- The identity of the completion is not `w_i`. -/
theorem not_isKirillovReshetikhinOperator_one [Unique I]
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) :
    ¬ IsKirillovReshetikhinOperator s default (1 : Completion K (s ^ 4) C) := by
  intro hW
  have h := hW ⟨fun _ => 1, fun _ => zero_le_one⟩ (fun _ => 1) _
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) _) (E_smul_simpleVac _ _ _ default) 1
    rfl 0 (Nat.zero_le 1)
  set v := simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ : I => (1 : ℤ))
  have hv : v = ((s ^ C.d default : Kˣ) : K) •
      (F K (s ^ 4) (RootDatum.rootLattice C) default • v) := by
    simpa [dividedPowerB] using h
  have hF : F K (s ^ 4) (RootDatum.rootLattice C) default • v =
      (((s ^ C.d default : Kˣ) : K))⁻¹ • v := by
    conv_rhs => rw [hv, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
  have hK := F_smul_mem_weightSpace
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ : I => (1 : ℤ))) default
  rw [hF] at hK
  have hmem := (Submodule.smul_mem_iff _ (inv_ne_zero (Units.ne_zero _))).1 hK
  have hdisj := (iSupIndep_weightSpace (R := RootDatum.rootLattice C) (V := SimpleModule (s ^ 4)
    (RootDatum.rootLattice C) (C.weight fun _ : I => (1 : ℤ))) hs).pairwiseDisjoint
  have hne : C.weight (fun _ : I => (1 : ℤ)) - (RootDatum.rootLattice C).pairing default ≠
      C.weight fun _ : I => (1 : ℤ) := by
    intro e
    have e' := DFunLike.congr_fun e ((RootDatum.rootLattice C).root default)
    rw [AddMonoidHom.sub_apply, (RootDatum.rootLattice C).pairing_root, C.cartan_diag] at e'
    have := C.d_pos default
    omega
  exact simpleVac_ne_zero _ _ _ ((Submodule.disjoint_def.1 (hdisj hne)) v hmem
    (K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) _))

end Element

section RMatrix

variable {I : Type*} [Unique I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {hv₁ : (((s ^ 4) ^ C.d default : Kˣ) : K) - ((((s ^ 4) ^ C.d default)⁻¹ : Kˣ) : K) ≠ 0}
  {hwt₁ : C.weight (fun _ : I => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * ((1 : ℕ) : ℤ)}
  {hwt₂ : C.weight (fun _ : I => ((2 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
    (C.d default : ℤ) * ((2 : ℕ) : ℤ)}

/-- The first coefficients of the quasi R-matrix. -/
theorem thetaCoeff_values {v : Kˣ} :
    Crystal.thetaCoeff v 0 = 1 ∧ Crystal.thetaCoeff v 1 = (v : K) - ((v⁻¹ : Kˣ) : K) ∧
      Crystal.thetaCoeff v 2 = (v : K) * ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ 2 * (qInt v 2)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> 
    simp [Crystal.thetaCoeff, qFactorial_zero, qFactorial_one, qFactorial_two, qInt_two]

/-- The R-matrix on the square of the module of dimension two:
`R (e_1 ⊗ e_0) = q_i^(-1/2) (e_1 ⊗ e_0 + (q_i - q_i⁻¹) e_0 ⊗ e_1)`,
`R (e_0 ⊗ e_1) = q_i^(-1/2) e_0 ⊗ e_1` and `R (e_0 ⊗ e_0) = q_i^(1/2) e_0 ⊗ e_0`. -/
theorem isSlTwoRMatrix_basisVec (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    {Rm : Module.End K ((WV hv₁ hwt₁) ⊗[K] (WV hv₁ hwt₁))}
    (hR : IsSlTwoRMatrix (C := C) s (WV hv₁ hwt₁) (WV hv₁ hwt₁) default Rm) :
    let e₀ := wv hv₁ hwt₁ 0
    let e₁ := wv hv₁ hwt₁ 1
    let q := (s ^ 4) ^ C.d default
    let t := s ^ (-2 * (C.d default : ℤ))
    Rm (e₁ ⊗ₜ[K] e₀) =
        (t : K) • (e₁ ⊗ₜ[K] e₀ + ((q : K) - ((q⁻¹ : Kˣ) : K)) • (e₀ ⊗ₜ[K] e₁)) ∧
      Rm (e₀ ⊗ₜ[K] e₁) = (t : K) • (e₀ ⊗ₜ[K] e₁) ∧
      Rm (e₀ ⊗ₜ[K] e₀) = ((s ^ (2 * (C.d default : ℤ)) : Kˣ) : K) • (e₀ ⊗ₜ[K] e₀) := by
  dsimp only
  have := weyl_finiteDimensional (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₁)
  have hsup := weyl_iSup_weightSpace (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₁)
  have hK : ∀ j : Fin 2, toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₁)
      (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default))
      (wv hv₁ hwt₁ j) =
      ((((s ^ C.d default) ^ 4) ^ (((1 : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K) •
        wv hv₁ hwt₁ j := by
    intro j
    rw [toEnd_apply, weyl_K_root_smul, pow_symmetrizer_pow_four]
  have hE0 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₁)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₁ 0) = 0 :=
    Sl2Weyl.E_smul_basisVec_zero default
  have hE1 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₁)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₁ 1) = wv hv₁ hwt₁ 0 := by
    have h := Sl2Weyl.E_smul_basisVec_succ (q := s ^ 4) (R := RootDatum.rootLattice C) (n := 1)
      (wt := C.weight fun _ : I => ((1 : ℕ) : ℤ)) (hv := hv₁) (hwt := hwt₁) default 0
      (by norm_num)
    rw [show qInt ((s ^ 4) ^ C.d default) ((1 - 0 : ℕ) : ℤ) = 1 by norm_num [qInt_one],
      one_smul] at h
    exact h
  have hF0 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₁)
      (F K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₁ 0) = wv hv₁ hwt₁ 1 := by
    have h := weyl_dividedPower_one_F (q := s ^ 4) (C := C) (hv₁ := hv₁) (hwt₁ := hwt₁)
    rw [dividedPowerB, qFactorial_one, pow_one, Ring.inverse_one, one_smul] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [slTwoRMatrix_apply_tmul hs hsup hsup hR _ _ _ _ 2 (hK 1) (hK 0)
      (by rw [pow_two, Module.End.mul_apply, hE1, hE0]), Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_zero, pow_one, pow_one, hE1, hF0,
      Module.End.one_apply, Module.End.one_apply, smul_add, smul_smul]
    congr 1
    · congr 1
      rw [thetaCoeff_values.1, one_mul, ← zpow_natCast s (C.d default), ← zpow_mul]
      congr 2
      norm_num
      ring
    · congr 1
      rw [thetaCoeff_values.2.1, pow_symmetrizer_pow_four, mul_comm]
      congr 1
      rw [← zpow_natCast s (C.d default), ← zpow_mul]
      congr 2
      norm_num
      ring
  · rw [slTwoRMatrix_apply_tmul hs hsup hsup hR _ _ _ _ 1 (hK 0) (hK 1) (by rw [pow_one, hE0]),
      Finset.sum_range_one, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    congr 1
    rw [thetaCoeff_values.1, one_mul, ← zpow_natCast s (C.d default), ← zpow_mul]
    congr 2
    norm_num
    ring
  · rw [slTwoRMatrix_apply_tmul hs hsup hsup hR _ _ _ _ 1 (hK 0) (hK 0) (by rw [pow_one, hE0]),
      Finset.sum_range_one, pow_zero, pow_zero, Module.End.one_apply]
    congr 1
    rw [thetaCoeff_values.1, one_mul, ← zpow_natCast s (C.d default), ← zpow_mul]
    congr 2
    norm_num
    ring

/-- On the square of the module of dimension three,
`R (e_2 ⊗ e_0) = q_i^(-2) e_2 ⊗ e_0 + (q_i - q_i⁻¹) e_1 ⊗ e_1 +
q_i^(-2) q_i (q_i - q_i⁻¹)² [2] e_0 ⊗ e_2`. -/
theorem isSlTwoRMatrix_basisVec_three (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    {Rm : Module.End K ((WV hv₁ hwt₂) ⊗[K] (WV hv₁ hwt₂))}
    (hR : IsSlTwoRMatrix (C := C) s (WV hv₁ hwt₂) (WV hv₁ hwt₂) default Rm) :
    let e := wv hv₁ hwt₂
    let q := (s ^ 4) ^ C.d default
    let t := s ^ (-8 * (C.d default : ℤ))
    Rm (e 2 ⊗ₜ[K] e 0) = (t : K) • (e 2 ⊗ₜ[K] e 0) +
      ((q : K) - ((q⁻¹ : Kˣ) : K)) • (e 1 ⊗ₜ[K] e 1) +
      ((t : K) * (q : K) * ((q : K) - ((q⁻¹ : Kˣ) : K)) ^ 2 * qInt q 2) • (e 0 ⊗ₜ[K] e 2) := by
  dsimp only
  have := weyl_finiteDimensional (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₂)
  have hsup := weyl_iSup_weightSpace (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₂)
  have hK : ∀ j : Fin 3, toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default))
      (wv hv₁ hwt₂ j) =
      ((((s ^ C.d default) ^ 4) ^ (((2 : ℕ) : ℤ) - 2 * ((j : ℕ) : ℤ)) : Kˣ) : K) •
        wv hv₁ hwt₂ j := by
    intro j
    rw [toEnd_apply, weyl_K_root_smul, pow_symmetrizer_pow_four]
  have hE : ∀ (j : ℕ) (hj : j + 1 < 2 + 1), toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ ⟨j + 1, hj⟩) =
      qInt ((s ^ 4) ^ C.d default) ((2 - j : ℕ) : ℤ) • wv hv₁ hwt₂ ⟨j, Nat.lt_of_succ_lt hj⟩ :=
    fun j hj => Sl2Weyl.E_smul_basisVec_succ default j hj
  have hF : ∀ (j : ℕ) (hj : j + 1 < 2 + 1), toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (F K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ ⟨j, Nat.lt_of_succ_lt hj⟩) =
      qInt ((s ^ 4) ^ C.d default) ((j + 1 : ℕ) : ℤ) • wv hv₁ hwt₂ ⟨j + 1, hj⟩ :=
    fun j hj => Sl2Weyl.F_smul_basisVec default j hj
  have hE2 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ 2) = wv hv₁ hwt₂ 1 := by
    have h := hE 1 (by norm_num)
    rw [show qInt ((s ^ 4) ^ C.d default) ((2 - 1 : ℕ) : ℤ) = 1 by norm_num [qInt_one],
      one_smul] at h
    exact h
  have hE1 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ 1) =
      qInt ((s ^ 4) ^ C.d default) 2 • wv hv₁ hwt₂ 0 := hE 0 (by norm_num)
  have hE0 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (E K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ 0) = 0 :=
    Sl2Weyl.E_smul_basisVec_zero default
  have hF0 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (F K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ 0) = wv hv₁ hwt₂ 1 := by
    have h := hF 0 (by norm_num)
    rw [show qInt ((s ^ 4) ^ C.d default) ((0 + 1 : ℕ) : ℤ) = 1 by norm_num [qInt_one],
      one_smul] at h
    exact h
  have hF1 : toEnd (s ^ 4) (RootDatum.rootLattice C) (WV hv₁ hwt₂)
      (F K (s ^ 4) (RootDatum.rootLattice C) default) (wv hv₁ hwt₂ 1) =
      qInt ((s ^ 4) ^ C.d default) 2 • wv hv₁ hwt₂ 2 := hF 1 (by norm_num)
  have h2 : qInt ((s ^ 4) ^ C.d default) 2 ≠ 0 :=
    qInt_pow_ne_zero hs (C.d_pos default) two_ne_zero
  rw [slTwoRMatrix_apply_tmul hs hsup hsup hR _ _ _ _ 3 (hK 2) (hK 0)
    (by rw [Module.End.pow_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_one, hE2, hE1, map_smul, hE0, smul_zero]), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_zero, pow_one, pow_one, pow_two, pow_two, Module.End.mul_apply,
    Module.End.mul_apply, hE2, hE1, hF0, hF1, Module.End.one_apply, Module.End.one_apply]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  congr 1
  · congr 1
    · congr 1
      rw [thetaCoeff_values.1, one_mul, ← zpow_natCast s (C.d default), ← zpow_mul]
      congr 2
      norm_num
      ring
    · congr 1
      rw [thetaCoeff_values.2.1, pow_symmetrizer_pow_four]
      norm_num
  · congr 1
    rw [thetaCoeff_values.2.2, pow_symmetrizer_pow_four, ← zpow_natCast s (C.d default),
      ← zpow_mul]
    field_simp
    norm_num
    ring_nf

/-- The R-matrix exists on the square of the module of dimension two and is not the identity. -/
theorem not_isSlTwoRMatrix_one (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) :
    (∃! Rm, IsSlTwoRMatrix (C := C) s (WV hv₁ hwt₁) (WV hv₁ hwt₁) default Rm) ∧
      ¬ IsSlTwoRMatrix (C := C) s (WV hv₁ hwt₁) (WV hv₁ hwt₁) default 1 := by
  have := weyl_finiteDimensional (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₁)
  have hsup := weyl_iSup_weightSpace (q := s ^ 4) (C := C) (hv := hv₁) (hwt := hwt₁)
  refine ⟨existsUnique_slTwoRMatrix hs hsup hsup default, fun h => ?_⟩
  have h0 := (isSlTwoRMatrix_basisVec hs h).2.2
  rw [Module.End.one_apply] at h0
  have h1 : ((1 : Kˣ) : K) • (wv hv₁ hwt₁ 0 ⊗ₜ[K] wv hv₁ hwt₁ 0) =
      ((s ^ (2 * (C.d default : ℤ)) : Kˣ) : K) • (wv hv₁ hwt₁ 0 ⊗ₜ[K] wv hv₁ hwt₁ 0) := by
    rw [Units.val_one, one_smul]; exact h0
  have hne : wv hv₁ hwt₁ 0 ⊗ₜ[K] wv hv₁ hwt₁ 0 ≠ 0 := by
    intro h2
    let f : (WV hv₁ hwt₁) →ₗ[K] K := (LinearMap.proj (R := K) (φ := fun _ : Fin (1 + 1) => K) 0) ∘ₗ
      (RepModule.of _).symm.toLinearMap
    have h3 := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map f f) h2
    simp [f, wv, Sl2Weyl.basisVec] at h3
  have h2 := Units.ext (smul_left_injective K hne h1)
  refine hs (C.d default) (C.d_pos default).ne' ?_
  rw [← pow_mul, show 4 * C.d default = 2 * C.d default + 2 * C.d default by ring, pow_add]
  have h3 : s ^ (2 * C.d default) = 1 := by
    rw [← zpow_natCast]; push_cast; exact h2.symm
  rw [h3, one_mul]

end RMatrix

section Braiding

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M] [FiniteDimensional K M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N] [FiniteDimensional K N]

/-- The main property of `R_i`: `Flip ∘ R_i : M ⊗ N → N ⊗ M` commutes with the actions of `E_i`,
`F_i` and every `K_μ` given by the coproduct of the quantum group. -/
theorem isSlTwoRMatrix_flip_intertwines (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) (i : I)
    (Rm : Module.End K (M ⊗[K] N)) (hR : IsSlTwoRMatrix (C := C) s M N i Rm)
    (u : Uq K (s ^ 4) (RootDatum.rootLattice C))
    (hu : u = E K (s ^ 4) (RootDatum.rootLattice C) i ∨
      u = F K (s ^ 4) (RootDatum.rootLattice C) i ∨
      ∃ μ, u = Uq.K K (s ^ 4) (RootDatum.rootLattice C) μ) (z : M ⊗[K] N) :
    TensorProduct.comm K M N
        (Rm (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
          (Algebra.lsmul K K M) (Algebra.lsmul K K N) u z)) =
      Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M) u (TensorProduct.comm K M N (Rm z)) := by
  rcases hu with rfl | rfl | ⟨μ, rfl⟩
  · exact slTwoRMatrix_comm_apply_E hs hM hN hR z
  · exact slTwoRMatrix_comm_apply_F hs hM hN hR z
  · exact slTwoRMatrix_comm_apply_K hs hM hN hR μ z

/-- In rank one, `Flip ∘ R` is a homomorphism of modules between the two tensor products, for
two finite-dimensional modules that are the sums of their weight spaces. -/
theorem isSlTwoRMatrix_isRepHom_flip [Subsingleton I] (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) (i : I)
    (Rm : Module.End K (M ⊗[K] N)) (hR : IsSlTwoRMatrix (C := C) s M N i Rm) :
    Hopf.IsRepHom (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N))
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M))
      ((TensorProduct.comm K M N).toLinearMap ∘ₗ Rm) :=
  slTwoRMatrix_isRepHom_comm hs hM hN hR

end Braiding

section RMatrixGeneral

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
variable {P : Type*} [AddCommGroup P] [Module K P]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) P]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) P]

/-- There is never more than one R-matrix, whatever the modules and the parameter. -/
theorem isSlTwoRMatrix_unique (i : I) (Rm Rm' : Module.End K (M ⊗[K] N))
    (h : IsSlTwoRMatrix (C := C) s M N i Rm) (h' : IsSlTwoRMatrix (C := C) s M N i Rm') :
    Rm = Rm' :=
  FurtherTheory.QuantumWeyl.slTwoRMatrix_unique h h'

/-- The R-matrix is natural: it commutes with the homomorphisms of modules in both factors, as
the action of one element of the completed `U ⊗ U` does. -/
theorem isSlTwoRMatrix_natural {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M']
    [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M']
    (i : I) (Rm : Module.End K (M ⊗[K] N)) (Rm' : Module.End K (M' ⊗[K] N))
    (h : IsSlTwoRMatrix (C := C) s M N i Rm) (h' : IsSlTwoRMatrix (C := C) s M' N i Rm')
    (φ : M →ₗ[Uq K (s ^ 4) (RootDatum.rootLattice C)] M') (z : M ⊗[K] N) :
    Rm' (TensorProduct.map (φ.restrictScalars K) LinearMap.id z) =
      TensorProduct.map (φ.restrictScalars K) LinearMap.id (Rm z) :=
  LinearMap.congr_fun (FurtherTheory.QuantumWeyl.slTwoRMatrix_natural h h' φ LinearMap.id) z

variable [FiniteDimensional K M] [FiniteDimensional K N] [FiniteDimensional K P]

/-- The first hexagon `(Δ ⊗ id) R_i = (R_i)₁₃ (R_i)₂₃`: on `(u ⊗ u') ⊗ w` the R-matrix of
`M ⊗ N` and `P` is `R₂₃` followed by `R₁₃`. -/
theorem isSlTwoRMatrix_hexagon_left
    {V : Fin 3 → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)]
    [∀ a, Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) (V a)]
    [∀ a, IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) (V a)]
    [∀ a, FiniteDimensional K (V a)] (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hV : ∀ a, ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) (V a) wt = ⊤) (i : I) :
    let M := V 0
    let N := V 1
    let P := V 2
    let T := Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Algebra.lsmul K K M) (Algebra.lsmul K K N)
    ∀ (R : Module.End K (RepModule T ⊗[K] P)) (R₁₃ : Module.End K (M ⊗[K] P))
      (R₂₃ : Module.End K (N ⊗[K] P)), IsSlTwoRMatrix (C := C) s (RepModule T) P i R →
      IsSlTwoRMatrix (C := C) s M P i R₁₃ → IsSlTwoRMatrix (C := C) s N P i R₂₃ →
      ∀ (u : M) (u' : N) (w : P), R (RepModule.of T (u ⊗ₜ[K] u') ⊗ₜ[K] w) =
        TensorProduct.map (RepModule.of T).toLinearMap LinearMap.id
          (TensorProduct.rightComm K M P N (R₁₃.rTensor N (TensorProduct.rightComm K M N P
            ((TensorProduct.assoc K M N P).symm (u ⊗ₜ[K] R₂₃ (u' ⊗ₜ[K] w)))))) :=
  fun _ _ _ hR h h' u u' w => LinearMap.congr_fun
    (FurtherTheory.QuantumWeyl.slTwoRMatrix_hexagon_left hs (hV 0) (hV 1) (hV 2) hR h h')
    ((u ⊗ₜ[K] u') ⊗ₜ[K] w)

/-- The second hexagon `(id ⊗ Δ) R_i = (R_i)₁₃ (R_i)₁₂`: on `u ⊗ (u' ⊗ w)` the R-matrix of `M`
and `N ⊗ P` is `R₁₂` followed by `R₁₃`. -/
theorem isSlTwoRMatrix_hexagon_right
    {V : Fin 3 → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)]
    [∀ a, Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) (V a)]
    [∀ a, IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) (V a)]
    [∀ a, FiniteDimensional K (V a)] (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hV : ∀ a, ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) (V a) wt = ⊤) (i : I) :
    let M := V 0
    let N := V 1
    let P := V 2
    let T := Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
      (Algebra.lsmul K K N) (Algebra.lsmul K K P)
    ∀ (R : Module.End K (M ⊗[K] RepModule T)) (R₁₂ : Module.End K (M ⊗[K] N))
      (R₁₃ : Module.End K (M ⊗[K] P)), IsSlTwoRMatrix (C := C) s M (RepModule T) i R →
      IsSlTwoRMatrix (C := C) s M N i R₁₂ → IsSlTwoRMatrix (C := C) s M P i R₁₃ →
      ∀ (u : M) (u' : N) (w : P), R (u ⊗ₜ[K] RepModule.of T (u' ⊗ₜ[K] w)) =
        TensorProduct.map LinearMap.id (RepModule.of T).toLinearMap
          (TensorProduct.assoc K M N P (TensorProduct.rightComm K M P N (R₁₃.rTensor N
            (TensorProduct.rightComm K M N P (R₁₂ (u ⊗ₜ[K] u') ⊗ₜ[K] w))))) :=
  fun _ _ _ hR h h' u u' w => LinearMap.congr_fun
    (FurtherTheory.QuantumWeyl.slTwoRMatrix_hexagon_right hs (hV 0) (hV 1) (hV 2) hR h h')
    ((u ⊗ₜ[K] u') ⊗ₜ[K] w)

end RMatrixGeneral

section Completion

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}

/-- The completion is the unrestricted product: an element is an arbitrary family, and it is
determined by the family. -/
theorem completion_exists_unique
    (f : ∀ x : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x))) :
    ∃! W : Completion K q C, ∀ x, W x = f x :=
  ⟨f, fun _ => rfl, fun _ h => funext h⟩

/-- The family of the identities is an element of the completion. -/
theorem completion_exists_id :
    ∃ W : Completion K q C, ∀ x, W x = LinearMap.id :=
  ⟨fun _ => LinearMap.id, fun _ => rfl⟩

/-- Products are componentwise, and the quantum group maps to the completion by its action. -/
theorem completion_mul_apply (W W' : Completion K q C) (x : {x : I → ℤ // C.IsDominant x})
    (v : SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :
    (W * W') x v = W x (W' x v) ∧ (1 : Completion K q C) x v = v ∧
      ∀ u u' : Uq K q (RootDatum.rootLattice C),
        ((fun _ => Algebra.lsmul K K _ u : Completion K q C) *
          (fun _ => Algebra.lsmul K K _ u' : Completion K q C)) x v = (u * u') • v :=
  ⟨rfl, rfl, fun u u' => (mul_smul u u' v).symm⟩

/-- An element of the completion has at most one coproduct. -/
theorem isCoproduct_unique {W : Completion K q C}
    {Y Y' : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y))}
    (hY : IsCoproduct W Y) (hY' : IsCoproduct W Y') : Y = Y' := by
  funext x y
  refine LinearMap.ext_on (hY x y).2 ?_
  rintro _ ⟨z, φ, hφ, v, rfl⟩
  exact LinearMap.congr_fun (((hY x y).1 z φ hφ).trans ((hY' x y).1 z φ hφ).symm) v

/-- For finite type, `q` not a root of unity and any field in which `2 ≠ 0`, every element of
the completion has one and only one coproduct. -/
theorem existsUnique_isCoproduct (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (W : Completion K q C) :
    ∃! Y, IsCoproduct W Y := by
  classical
  -- a homomorphism between the simple modules commutes with the components of `W`
  have schur : ∀ (z z' : {x : I → ℤ // C.IsDominant x})
      (g : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[Uq K q
        (RootDatum.rootLattice C)] SimpleModule q (RootDatum.rootLattice C) (C.weight z'))
      (v : SimpleModule q (RootDatum.rootLattice C) (C.weight z)), W z' (g v) = g (W z v) := by
    intro z z' g v
    by_cases h0 : g (simpleVac q (RootDatum.rootLattice C) (C.weight z)) = 0
    · have hg : ∀ v, g v = 0 := fun v => by
        obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
          ((span_simpleVac q (RootDatum.rootLattice C) (C.weight z)).ge
            (Submodule.mem_top (x := v)))
        rw [map_smul, h0, smul_zero]
      rw [hg, hg, map_zero]
    · have hmem : g (simpleVac q (RootDatum.rootLattice C) (C.weight z)) ∈
          highestSpace q (RootDatum.rootLattice C)
            (SimpleModule q (RootDatum.rootLattice C) (C.weight z')) (C.weight z) :=
        mem_highestSpace.2 ⟨map_mem_weightSpace g (K_smul_simpleVac q _ _), fun i => by
          rw [← map_smul, E_smul_simpleVac, map_zero]⟩
      obtain rfl : z = z' :=
        Subtype.ext (eq_of_mem_highestSpace_simpleModule hC hq z.2 z'.2 hmem h0).1
      obtain ⟨a, ha⟩ := exists_smul_of_linearMap_simpleModule hC hq z.2 g
      rw [ha, ha, map_smul]
  have key : ∀ x y : {x : I → ℤ // C.IsDominant x},
      ∃ T : Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
          SimpleModule q (RootDatum.rootLattice C) (C.weight y)),
        ∀ (z : {x : I → ℤ // C.IsDominant x})
          (φ : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[K]
            SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
              SimpleModule q (RootDatum.rootLattice C) (C.weight y)),
          Hopf.IsRepHom (Algebra.lsmul K K _)
              (Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
                (Algebra.lsmul K K _) (Algebra.lsmul K K _)) φ →
            T ∘ₗ φ = φ ∘ₗ W z := by
    intro x y
    have := finiteDimensional_simpleModule (k := K) (q := q) hC hq x.2
    have := finiteDimensional_simpleModule (k := K) (q := q) hC hq y.2
    let ρ : Uq K q (RootDatum.rootLattice C) →ₐ[K] Module.End K
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
          SimpleModule q (RootDatum.rootLattice C) (C.weight y)) :=
      Hopf.tensorRep (Algebra.lsmul K K _) (Algebra.lsmul K K _)
    have : FiniteDimensional K (RepModule ρ) :=
      inferInstanceAs (FiniteDimensional K
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
          SimpleModule q (RootDatum.rootLattice C) (C.weight y)))
    have : IsSemisimpleModule (Uq K q (RootDatum.rootLattice C)) (RepModule ρ) :=
      Uq.isSemisimpleModule_of_two_ne_zero h2 hC hq (addSubgroup_closure_range_single_one I)
    obtain ⟨n, w, hw, ⟨e⟩⟩ := exists_equiv_pi_simpleModule (V := RepModule ρ) hC hq
      (isTypeOne_tensorRep hq (isTypeOne_simpleModule x.1) (isTypeOne_simpleModule y.1))
    let e' := (RepModule.of ρ).trans (e.restrictScalars K)
    refine ⟨e'.symm.toLinearMap ∘ₗ
      (LinearMap.pi fun j => W ⟨w j, hw j⟩ ∘ₗ LinearMap.proj j) ∘ₗ e'.toLinearMap,
      fun z φ hφ => LinearMap.ext fun v => e'.injective <| funext fun j => ?_⟩
    let g : SimpleModule q (RootDatum.rootLattice C) (C.weight z) →ₗ[Uq K q
        (RootDatum.rootLattice C)] SimpleModule q (RootDatum.rootLattice C) (C.weight (w j)) :=
      { toFun := fun u => e' (φ u) j
        map_add' := fun a b => by simp
        map_smul' := fun a u => by
          have h : φ (a • u) = ρ a (φ u) := LinearMap.congr_fun (hφ a) u
          have h' : RepModule.of ρ (φ (a • u)) = a • RepModule.of ρ (φ u) := by
            rw [h, RepModule.smul_of]
          exact congrFun ((congrArg e h').trans (map_smul e a (RepModule.of ρ (φ u)))) j }
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply, LinearMap.proj_apply]
    exact schur z ⟨w j, hw j⟩ g v
  choose T hT using key
  exact ⟨T, fun x y => ⟨hT x y, span_range_isRepHom_tensorRep_eq_top h2 hC hq x y⟩,
    fun _ hY => isCoproduct_unique hY fun x y =>
      ⟨hT x y, span_range_isRepHom_tensorRep_eq_top h2 hC hq x y⟩⟩

/-- For finite type, an algebraically closed field and `q` not a root of unity, the coproduct of
the element given by `u` of the quantum group is the action of `u` on the tensor products. -/
theorem isCoproduct_smul [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (u : Uq K q (RootDatum.rootLattice C)) :
    IsCoproduct (fun _ => Algebra.lsmul K K _ u : Completion K q C) fun x y =>
      Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
        (Algebra.lsmul K K (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
        (Algebra.lsmul K K (SimpleModule q (RootDatum.rootLattice C) (C.weight y))) u := by
  classical
  intro x y
  refine ⟨fun z φ hφ => (hφ u).symm, ?_⟩
  have := finiteDimensional_simpleModule (k := K) (q := q) hC hq x.2
  have := finiteDimensional_simpleModule (k := K) (q := q) hC hq y.2
  have hx : IsTypeOne q (RootDatum.rootLattice C) (RepModule (Algebra.lsmul K K
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) :
        Uq K q (RootDatum.rootLattice C) →ₐ[K] _)) :=
    IsTypeOne.of_surjective_linearMap (isTypeOne_simpleModule x.1)
      (RepModule.equivOfIsRepHom (LinearEquiv.refl K _) fun _ => rfl).symm.toLinearMap
      (RepModule.equivOfIsRepHom (LinearEquiv.refl K _) fun _ => rfl).symm.surjective
  have hy : IsTypeOne q (RootDatum.rootLattice C) (RepModule (Algebra.lsmul K K
      (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) :
        Uq K q (RootDatum.rootLattice C) →ₐ[K] _)) :=
    IsTypeOne.of_surjective_linearMap (isTypeOne_simpleModule y.1)
      (RepModule.equivOfIsRepHom (LinearEquiv.refl K _) fun _ => rfl).symm.toLinearMap
      (RepModule.equivOfIsRepHom (LinearEquiv.refl K _) fun _ => rfl).symm.surjective
  obtain ⟨n, z, hz, f, hf⟩ := (exists_isRepHom_pi_simpleModule_iff h2 hC hq
    (Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
      (Algebra.lsmul K K (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
      (Algebra.lsmul K K (SimpleModule q (RootDatum.rootLattice C) (C.weight y))))).2
    (isTypeOne_repModule_tensorRep hq _ _ hx hy)
  rw [eq_top_iff]
  rintro w -
  have e : w = ∑ j, f.symm (LinearMap.single K
      (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) j (f w j)) := by
    rw [← map_sum]
    simp only [LinearMap.coe_single, Finset.univ_sum_single, LinearEquiv.symm_apply_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span
    ⟨⟨z j, hz j⟩, f.symm.toLinearMap ∘ₗ LinearMap.single K
      (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) j, fun a => ?_,
      f w j, rfl⟩
  refine LinearMap.ext fun v => f.injective ?_
  have h := hf.apply a (f.symm (LinearMap.single K
    (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) j v))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
  rw [h]
  exact Pi.single_smul
    (f := fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (z j))) j a v

/-- The coproduct of `1` is `1`, and not `0`. -/
theorem isCoproduct_one [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    IsCoproduct (1 : Completion K q C) (fun _ _ => 1) ∧
      ¬ IsCoproduct (1 : Completion K q C) fun _ _ => 0 := by
  have h : IsCoproduct (1 : Completion K q C) (fun _ _ => 1) := by
    intro x y
    exact ⟨fun z φ hφ => by rw [Pi.one_apply]; rfl, (isCoproduct_smul h2 hC hq 1 x y).2⟩
  classical
  refine ⟨h, fun h0 => ?_⟩
  have e := congrFun (congrFun (isCoproduct_unique h h0) ⟨fun _ => 0, fun _ => le_rfl⟩)
    ⟨fun _ => 0, fun _ => le_rfl⟩
  have := finiteDimensional_simpleModule (k := K) (q := q) hC hq
    (x := fun _ : I => (0 : ℤ)) fun _ => le_rfl
  have : Nontrivial (SimpleModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (0 : ℤ))) :=
    ⟨⟨_, 0, simpleVac_ne_zero q (RootDatum.rootLattice C) _⟩⟩
  exact one_ne_zero (α := Module.End K
    (SimpleModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (0 : ℤ)) ⊗[K]
      SimpleModule q (RootDatum.rootLattice C) (C.weight fun _ : I => (0 : ℤ)))) e

/-- The coproduct is multiplicative and linear. -/
theorem isCoproduct_mul_and_add {W W' : Completion K q C}
    {Y Y' : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y))}
    (h : IsCoproduct W Y) (h' : IsCoproduct W' Y') :
    IsCoproduct (W * W') (fun x y => Y x y * Y' x y) ∧
      ∀ a : K, IsCoproduct (a • W + W') fun x y => a • Y x y + Y' x y := by
  refine ⟨fun x y => ⟨fun z φ hφ => LinearMap.ext fun v => ?_, (h x y).2⟩,
    fun a x y => ⟨fun z φ hφ => LinearMap.ext fun v => ?_, (h x y).2⟩⟩
  · exact (congrArg (Y x y) (LinearMap.congr_fun ((h' x y).1 z φ hφ) v)).trans
      (LinearMap.congr_fun ((h x y).1 z φ hφ) (W' z v))
  · exact (congrArg₂ (fun s t => a • s + t) (LinearMap.congr_fun ((h x y).1 z φ hφ) v)
      (LinearMap.congr_fun ((h' x y).1 z φ hφ) v)).trans
        (((map_add φ _ _).trans (congrArg (· + _) (map_smul φ a _))).symm)

/-- In rank one, an element that is `1` on `V_0` and `0` on `V_2` has as coproduct on `V_1 ⊗ V_1`
the projection to the invariant line: with `v` the highest weight vector of `V_1`, `f = F v` and
`r = q_i`, the operator `(r + r⁻¹) Δ(W)` kills `v ⊗ v` and `f ⊗ f` and maps `v ⊗ f` to
`r v ⊗ f - f ⊗ v` and `f ⊗ v` to `r⁻¹ f ⊗ v - v ⊗ f`.  So `Δ(W)` is not `W ⊗ W` when `W` is zero
on `V_1`. -/
theorem isCoproduct_apply_of_projection {I : Type*} [Unique I] {C : CartanDatum I} {s : Kˣ}
    (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType) (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    {W : Completion K (s ^ 4) C}
    {Y : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y))}
    (hY : IsCoproduct W Y) (h0 : W ⟨fun _ => 0, fun _ => le_rfl⟩ = 1)
    (hW : W ⟨fun _ => 2, fun _ => zero_le_two⟩ = 0) :
    let x : {x : I → ℤ // C.IsDominant x} := ⟨fun _ => 1, fun _ => zero_le_one⟩
    let v := simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight x)
    let f := F K (s ^ 4) (RootDatum.rootLattice C) default • v
    let r : Kˣ := (s ^ 4) ^ C.d default
    Y x x (v ⊗ₜ[K] v) = 0 ∧ Y x x (f ⊗ₜ[K] f) = 0 ∧
      ((r : K) + (r⁻¹ : Kˣ)) • Y x x (v ⊗ₜ[K] f) = (r : K) • (v ⊗ₜ[K] f) - f ⊗ₜ[K] v ∧
      ((r : K) + (r⁻¹ : Kˣ)) • Y x x (f ⊗ₜ[K] v) = ((r⁻¹ : Kˣ) : K) • (f ⊗ₜ[K] v) - v ⊗ₜ[K] f :=
  FurtherNotions.isCoproduct_apply_of_projection h2 hC hs hY h0 hW

end Completion

section CompletionDensity

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {K : Type v} [Field K] {q : Kˣ}

/-- The quantum group embeds in the completion by its action on the modules `V_λ`. -/
theorem completion_smul_injective (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (h2 : (2 : K) ≠ 0) :
    Function.Injective fun u : Uq K q (RootDatum.rootLattice C) =>
      (fun _ => Algebra.lsmul K K _ u : Completion K q C) := by
  classical
  intro u u' h
  rw [← sub_eq_zero]
  refine Uq.eq_zero_of_forall_smul_simpleModule_eq_zero hC hq h2 fun x v => ?_
  rw [sub_smul, sub_eq_zero]
  exact LinearMap.congr_fun (congrFun h ⟨_, fun i => Int.natCast_nonneg (x i)⟩) v

/-- The quantum group is dense in the completion: on any finite set of the modules `V_λ` every
element of the completion is the action of an element of the quantum group.  In particular the
quantum group maps onto each `End V_λ`. -/
theorem completion_exists_smul_eq (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (s : Finset {x : I → ℤ // C.IsDominant x}) (W : Completion K q C) :
    ∃ u : Uq K q (RootDatum.rootLattice C), ∀ x ∈ s, Algebra.lsmul K K _ u = W x := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC)
  let V : s → Type _ := fun j =>
    SimpleModule q (RootDatum.rootLattice C) (C.weight j.1.1)
  have : ∀ j, IsSimpleModule (Uq K q (RootDatum.rootLattice C)) (V j) := fun j =>
    isSimpleModule_simpleModule hsep
  have : ∀ j, FiniteDimensional K (V j) := fun j => finiteDimensional_simpleModule hC hq j.1.2
  let M := ∀ j, V j
  let f : Module.End (Module.End (Uq K q (RootDatum.rootLattice C)) M) M :=
    { toFun := fun m j => W j.1 (m j)
      map_add' := fun m m' => funext fun j => map_add (W j.1) _ _
      map_smul' := fun φ m => funext fun j => by
        let φc : ∀ i, V i →ₗ[Uq K q (RootDatum.rootLattice C)] V j := fun i =>
          LinearMap.proj j ∘ₗ φ ∘ₗ LinearMap.single _ V i
        have hdec : ∀ m' : M, φ m' j = ∑ i, φc i (m' i) := fun m' => by
          conv_lhs => rw [← Finset.univ_sum_single m', map_sum, Finset.sum_apply]
          rfl
        have hoff : ∀ i, i ≠ j → ∀ v, φc i v = 0 := by
          intro i hij v
          have h0 : φc i (simpleVac q (RootDatum.rootLattice C) (C.weight i.1.1)) = 0 := by
            by_contra hne
            refine hij (Subtype.ext (Subtype.ext (eq_of_mem_highestSpace_simpleModule hC hq i.1.2
              j.1.2 (mem_highestSpace.2 ⟨map_mem_weightSpace (φc i)
                (K_smul_simpleVac q (RootDatum.rootLattice C) _), fun a => ?_⟩) hne).1))
            rw [← map_smul, E_smul_simpleVac, map_zero]
          obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
            ((span_simpleVac q (RootDatum.rootLattice C) (C.weight i.1.1)).ge
              (Submodule.mem_top (x := v)))
          rw [map_smul, h0, smul_zero]
        obtain ⟨a, ha⟩ := exists_smul_of_linearMap_simpleModule hC hq j.1.2 (φc j)
        have hφ : ∀ m' : M, φ m' j = a • m' j := fun m' => by
          rw [hdec, Finset.sum_eq_single j (fun i _ hij => hoff i hij _)
            (fun h => absurd (Finset.mem_univ j) h), ha]
        show W j.1 (φ m j) = φ (fun j => W j.1 (m j)) j
        rw [hφ, hφ, map_smul] }
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := K) (M := M)
  obtain ⟨u, hu⟩ := jacobson_density f b
  refine ⟨u, fun x hx => LinearMap.ext fun v => ?_⟩
  have hall : ∀ m : M, f m = u • m := fun m => by
    have hm : m ∈ Submodule.span K (b : Set M) := hb ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem m hm => exact hu m hm
    | zero => rw [map_zero, smul_zero]
    | add m m' _ _ h h' => rw [map_add, h, h', smul_add]
    | smul c m _ h =>
      funext j
      show W j.1 (c • m j) = u • (c • m j)
      rw [map_smul, show W j.1 (m j) = u • m j from congrFun h j, smul_comm]
  have h : W x (Pi.single (M := V) ⟨x, hx⟩ v ⟨x, hx⟩) =
      u • Pi.single (M := V) ⟨x, hx⟩ v ⟨x, hx⟩ :=
    congrFun (hall (Pi.single (M := V) ⟨x, hx⟩ v)) ⟨x, hx⟩
  rw [Pi.single_eq_same] at h
  exact h.symm

/-- The coproduct extends that of the quantum group by continuity for the weak topology: `Y` is
the coproduct of `W` if and only if on each `V_λ ⊗ V_μ` it is the action of `Δ(u)` for every
element `u` of the quantum group that acts as `W` on certain finitely many modules `V_ν`. -/
theorem isCoproduct_iff_continuous (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {W : Completion K q C}
    {Y : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule q (RootDatum.rootLattice C) (C.weight y))} :
    IsCoproduct W Y ↔ ∀ x y : {x : I → ℤ // C.IsDominant x},
      ∃ S : Finset {x : I → ℤ // C.IsDominant x}, ∀ u : Uq K q (RootDatum.rootLattice C),
        (∀ z ∈ S, Algebra.lsmul K K _ u = W z) →
          Y x y = Hopf.tensorRep (A := Uq K q (RootDatum.rootLattice C))
            (Algebra.lsmul K K _) (Algebra.lsmul K K _) u := by
  classical
  refine ⟨fun h x y => ?_, fun h x y => ⟨fun z φ hφ => ?_,
    span_range_isRepHom_tensorRep_eq_top h2 hC hq x y⟩⟩
  · have := finiteDimensional_simpleModule (k := K) (q := q) hC hq x.2
    have := finiteDimensional_simpleModule (k := K) (q := q) hC hq y.2
    obtain ⟨t, ht, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.1
      ((h x y).2 ▸ Module.Finite.fg_top)
    choose z φ hφ v hv using fun w : t => ht w.2
    refine ⟨Finset.univ.image z, fun u hu => LinearMap.ext_on (hspan.symm.trans (h x y).2)
      fun w hw => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w' : t, w'.1 = w := ⟨⟨w, hw⟩, rfl⟩
    have e := (h x y).1 _ _ (hφ w)
    rw [← hu _ (Finset.mem_image_of_mem z (Finset.mem_univ w)), hφ w u] at e
    rw [← hv w]
    exact LinearMap.congr_fun e _
  · obtain ⟨S, hS⟩ := h x y
    obtain ⟨u, hu⟩ := completion_exists_smul_eq hC hq (insert z S) W
    rw [hS u fun z' hz' => hu z' (Finset.mem_insert_of_mem hz'),
      ← hu z (Finset.mem_insert_self z S)]
    exact (hφ u).symm

/-- The completion is the quotient `R / I` of series.  For finite type and `q` not a root of unity,
let `R` be the ring of the formal series `∑ X_k` of elements of the quantum group such that each
`V_λ` is killed by all but finitely many `X_k`, and `J` its ideal of the series that act as zero on
every `V_λ`.  Then `R / J` is isomorphic as an algebra to the completion, and the class of a series
goes to its actions on the modules `V_λ`. -/
theorem completion_exists_algEquiv_series (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    ∃ (R : Subalgebra K (PowerSeries (Uq K q (RootDatum.rootLattice C)))) (J : Ideal R)
      (_ : J.IsTwoSided) (e : (R ⧸ J) ≃ₐ[K] Completion K q C),
      (∀ X, X ∈ R ↔ ∀ x : {x : I → ℤ // C.IsDominant x},
        {k | ∃ v : SimpleModule q (RootDatum.rootLattice C) (C.weight x),
          PowerSeries.coeff k X • v ≠ 0}.Finite) ∧
      (∀ X : R, X ∈ J ↔ ∀ (x : {x : I → ℤ // C.IsDominant x})
        (v : SimpleModule q (RootDatum.rootLattice C) (C.weight x)),
          ∑ᶠ k, PowerSeries.coeff k X.1 • v = 0) ∧
      ∀ (X : R) (x : {x : I → ℤ // C.IsDominant x})
        (v : SimpleModule q (RootDatum.rootLattice C) (C.weight x)),
          e (Ideal.Quotient.mk J X) x v = ∑ᶠ k, PowerSeries.coeff k X.1 • v := by
  refine ⟨_, _, inferInstance, FurtherNotions.UqCompletion.seriesQuotientEquiv hC hq, fun X => Iff.rfl,
    fun X => ?_, fun X x v => FurtherNotions.UqCompletion.seriesQuotientEquiv_mk hC hq X x v⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,
    ← map_eq_zero_iff _ (FurtherNotions.UqCompletion.seriesQuotientEquiv hC hq).injective]
  refine ⟨fun h x v => ?_, fun h => funext fun x => LinearMap.ext fun v => ?_⟩
  · rw [← FurtherNotions.UqCompletion.seriesQuotientEquiv_mk hC hq X x v, h]
    rfl
  · rw [FurtherNotions.UqCompletion.seriesQuotientEquiv_mk hC hq X x v, h]
    rfl

/-- The completion is the completion of the quantum group in the weak topology that is generated by
the matrix elements `a ↦ φ (a • m)` of all finite-dimensional modules of type 1: for finite type
and `q` not a root of unity there is an isomorphism of topological rings to the product of the
discrete algebras `End V_λ`, and it carries an element of the quantum group to its actions. -/
theorem completion_exists_ringEquiv_weak (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    let _ : UniformSpace (Uq K q (RootDatum.rootLattice C)) :=
      sInf {u | ∃ (M : Type max u v) (_ : AddCommGroup M) (_ : Module K M)
        (_ : Module (Uq K q (RootDatum.rootLattice C)) M)
        (_ : IsScalarTower K (Uq K q (RootDatum.rootLattice C)) M),
        FiniteDimensional K M ∧ IsTypeOne q (RootDatum.rootLattice C) M ∧
          ∃ (m : M) (φ : Module.Dual K M), u = UniformSpace.comap (fun a => φ (a • m)) ⊥}
    let _ : ∀ x : {x : I → ℤ // C.IsDominant x},
      UniformSpace (Module.End K (SimpleModule q (RootDatum.rootLattice C) (C.weight x))) :=
        fun _ => ⊥
    ∃ (_ : IsTopologicalRing (Uq K q (RootDatum.rootLattice C)))
      (_ : IsUniformAddGroup (Uq K q (RootDatum.rootLattice C)))
      (e : UniformSpace.Completion (Uq K q (RootDatum.rootLattice C)) ≃+* Completion K q C),
      UniformContinuous e ∧ UniformContinuous e.symm ∧
        ∀ (a : Uq K q (RootDatum.rootLattice C)) (x : {x : I → ℤ // C.IsDominant x})
          (v : SimpleModule q (RootDatum.rootLattice C) (C.weight x)),
          e (a : UniformSpace.Completion _) x v = a • v :=
  FurtherNotions.UqCompletion.exists_ringEquiv_completion h2 hC hq

/-- The completion is the algebra of the natural endomorphisms of the forgetful functor from the
category `O_int` to vector spaces: exactly one isomorphism of algebras between the two is compatible
with all homomorphisms of representations from a module `V_λ` to an object of the category. -/
theorem completion_existsUnique_algEquiv_oIntRep [Fact C.IsFiniteType]
    [Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (h2 : (2 : K) ≠ 0) :
    ∃! e : OIntRep.completion C q ≃ₐ[K] Completion K q C,
      ∀ (X : OIntRep.completion C q) (x : {x : I → ℤ // C.IsDominant x}) (M : OIntRep C q)
        (φ : SimpleModule q (RootDatum.rootLattice C) (C.weight x) →ₗ[K] M.V),
          Hopf.IsRepHom (Algebra.lsmul K K _) M.ρ φ → X.1 M ∘ₗ φ = φ ∘ₗ e X x :=
  FurtherNotions.QuantumCompletion.existsUnique_algEquiv h2

end CompletionDensity

section RationalExamples

/-- `T e_0 = -q_i⁻¹ e_1` over the rational numbers. -/
theorem quantumWeylT_basisVec_rat :
    ∀ (C : CartanDatum Unit) (q : ℚˣ)
      (hv : ((q ^ C.d default : ℚˣ) : ℚ) - (((q ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : C.weight (fun _ : Unit => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((1 : ℕ) : ℤ)),
      (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) →
      quantumWeylT q (RootDatum.rootLattice C)
          (Sl2Weyl.WeylModule q (RootDatum.rootLattice C)
            (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt) default
          (Sl2Weyl.basisVec q (RootDatum.rootLattice C)
            (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt 0) =
        (-(((q ^ C.d default)⁻¹ : ℚˣ) : ℚ)) •
          Sl2Weyl.basisVec q (RootDatum.rootLattice C)
            (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt 1 :=
  fun _ _ _ _ hq => (quantumWeylT_basisVec hq).1

/-- On the module of dimension three, over the rational numbers: `T e_0 = q_i⁻² e_2`,
`T e_1 = -q_i⁻² e_1` and `T e_2 = e_0`. -/
theorem quantumWeylT_basisVec_two_rat :
    ∀ (C : CartanDatum Unit) (q : ℚˣ)
      (hv : ((q ^ C.d default : ℚˣ) : ℚ) - (((q ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : C.weight (fun _ : Unit => ((2 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((2 : ℕ) : ℤ)),
      (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) →
      let e := Sl2Weyl.basisVec q (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((2 : ℕ) : ℤ)) 2 hv hwt
      let T := quantumWeylT q (RootDatum.rootLattice C)
        (Sl2Weyl.WeylModule q (RootDatum.rootLattice C)
          (C.weight fun _ : Unit => ((2 : ℕ) : ℤ)) 2 hv hwt) default
      T (e 0) = (((q ^ C.d default) ^ (-2 : ℤ) : ℚˣ) : ℚ) • e 2 ∧
        T (e 1) = (-(((q ^ C.d default) ^ (-2 : ℤ) : ℚˣ) : ℚ)) • e 1 ∧ T (e 2) = e 0 := by
  intro C q hv hwt hq
  refine ⟨?_, ?_, ?_⟩
  · have h := quantumWeylT_basisVec_rev (hv := hv) (hwt := hwt) hq 0
    simpa using h
  · have h := quantumWeylT_basisVec_rev (hv := hv) (hwt := hwt) hq 1
    rw [h]
    norm_num
    rfl
  · have h := quantumWeylT_basisVec_rev (hv := hv) (hwt := hwt) hq 2
    rw [h]
    norm_num
    rfl

/-- The values of `w_i` in rank one, over the rational numbers. -/
theorem isKirillovReshetikhinOperator_values_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ), C.IsFiniteType → (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      let f := F ℚ (s ^ 4) (RootDatum.rootLattice C) ()
      let v (n : ℤ) := simpleVac (k := ℚ) (s ^ 4) (RootDatum.rootLattice C) (C.weight fun _ => n)
      ∃ W : Completion ℚ (s ^ 4) C, IsKirillovReshetikhinOperator s () W ∧
        W ⟨fun _ => 1, fun _ => zero_le_one⟩ (v 1) = ((s ^ C.d () : ℚˣ) : ℚ) • (f • v 1) ∧
        W ⟨fun _ => 1, fun _ => zero_le_one⟩ (f • v 1) =
          (-((s ^ (5 * C.d ()) : ℚˣ) : ℚ)) • v 1 ∧
        W ⟨fun _ => 2, fun _ => zero_le_two⟩ (v 2) =
          ((s ^ (4 * C.d ()) : ℚˣ) : ℚ) • dividedPowerB ((s ^ 4) ^ C.d ()) f 2 • v 2 :=
  fun _ _ hC hs => isKirillovReshetikhinOperator_values hC hs

/-- `w_i` is the element with `w_i T''_{i,-1} = q_i^(H_i²/4)`, over the rational numbers. -/
theorem isKirillovReshetikhinOperator_iff_apply_quantumWeylT_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ), C.IsFiniteType → (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      ∀ W : Completion ℚ (s ^ 4) C, IsKirillovReshetikhinOperator s () W ↔
        ∀ (z : {x : Unit → ℤ // C.IsDominant x}) (x : Unit → ℤ),
          ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
              (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) (C.weight x),
            W z (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
                (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight z)) () v) =
              ((s ^ ((C.d () : ℤ) * x () ^ 2) : ℚˣ) : ℚ) • v :=
  fun _ _ hC hs W => isKirillovReshetikhinOperator_iff_apply_quantumWeylT hC hs () W

/-- The R-matrix at `e_0 ⊗ e_1`, over the rational numbers. -/
theorem isSlTwoRMatrix_e01_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ)
      (hv : (((s ^ 4) ^ C.d default : ℚˣ) : ℚ) - ((((s ^ 4) ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : C.weight (fun _ : Unit => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((1 : ℕ) : ℤ)),
      let V := Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt
      let e : Fin 2 → V := Sl2Weyl.basisVec (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt
      ∀ Rm : Module.End ℚ (V ⊗[ℚ] V), (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      IsSlTwoRMatrix (C := C) s V V default Rm →
      Rm (e 0 ⊗ₜ[ℚ] e 1) = ((s ^ (-2 * (C.d default : ℤ)) : ℚˣ) : ℚ) • (e 0 ⊗ₜ[ℚ] e 1) :=
  fun _ _ _ _ _ hs hR => (isSlTwoRMatrix_basisVec hs hR).2.1

/-- The R-matrix at `e_0 ⊗ e_0`, over the rational numbers. -/
theorem isSlTwoRMatrix_e00_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ)
      (hv : (((s ^ 4) ^ C.d default : ℚˣ) : ℚ) - ((((s ^ 4) ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : C.weight (fun _ : Unit => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((1 : ℕ) : ℤ)),
      let V := Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt
      let e : Fin 2 → V := Sl2Weyl.basisVec (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv hwt
      ∀ Rm : Module.End ℚ (V ⊗[ℚ] V), (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      IsSlTwoRMatrix (C := C) s V V default Rm →
      Rm (e 0 ⊗ₜ[ℚ] e 0) = ((s ^ (2 * (C.d default : ℤ)) : ℚˣ) : ℚ) • (e 0 ⊗ₜ[ℚ] e 0) :=
  fun _ _ _ _ _ hs hR => (isSlTwoRMatrix_basisVec hs hR).2.2

/-- The R-matrix at `e_2 ⊗ e_0` in dimension three, over the rational numbers. -/
theorem isSlTwoRMatrix_basisVec_three_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ)
      (hv : (((s ^ 4) ^ C.d default : ℚˣ) : ℚ) - ((((s ^ 4) ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : C.weight (fun _ : Unit => ((2 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((2 : ℕ) : ℤ)),
      let V := Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((2 : ℕ) : ℤ)) 2 hv hwt
      let e : Fin 3 → V := Sl2Weyl.basisVec (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((2 : ℕ) : ℤ)) 2 hv hwt
      let q := (s ^ 4) ^ C.d default
      let t := s ^ (-8 * (C.d default : ℤ))
      ∀ Rm : Module.End ℚ (V ⊗[ℚ] V), (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      IsSlTwoRMatrix (C := C) s V V default Rm →
      Rm (e 2 ⊗ₜ[ℚ] e 0) = (t : ℚ) • (e 2 ⊗ₜ[ℚ] e 0) +
        ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) • (e 1 ⊗ₜ[ℚ] e 1) +
        ((t : ℚ) * (q : ℚ) * ((q : ℚ) - ((q⁻¹ : ℚˣ) : ℚ)) ^ 2 * qInt q 2) • (e 0 ⊗ₜ[ℚ] e 2) :=
  fun _ _ _ _ _ hs hR => isSlTwoRMatrix_basisVec_three hs hR

/-- In rank two the map `Q` pairs the weights at the index of `R_i` alone: at the weight `(0, 1)`
the R-matrix of the index `0` fixes the square of the highest weight vector. -/
theorem isSlTwoRMatrix_index_rat :
    ∀ (C : CartanDatum (Fin 2)) (s : ℚˣ), C.IsFiniteType → (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      ∃ Rm, IsSlTwoRMatrix (C := C) s
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]))
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1])) 0 Rm ∧
        Rm (simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]) ⊗ₜ[ℚ]
            simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1])) =
          simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]) ⊗ₜ[ℚ]
            simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]) := by
  intro C s hC hs
  have hx : C.IsDominant ![0, 1] := by intro j; fin_cases j <;> simp
  have := finiteDimensional_simpleModule (k := ℚ) (q := s ^ 4) hC hs hx
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := ℚ) (q := s ^ 4) (C := C) ![0, 1])
  obtain ⟨Rm, hR, -⟩ := existsUnique_slTwoRMatrix hs hsup hsup (0 : Fin 2)
  refine ⟨Rm, hR, ?_⟩
  have hK : toEnd (s ^ 4) (RootDatum.rootLattice C)
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]))
      (Uq.K ℚ (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root 0))
      (simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1])) =
      ((((s ^ C.d 0) ^ 4) ^ (0 : ℤ) : ℚˣ) : ℚ) •
        simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight ![0, 1]) := by
    rw [toEnd_apply, K_smul_simpleVac, weight_rootLattice_root]
    simp
  rw [slTwoRMatrix_apply_tmul hs hsup hsup hR _ _ 0 0 1 hK hK
    (by rw [pow_one, toEnd_apply, E_smul_simpleVac])]
  simp [thetaCoeff_values.1]

/-- The braiding of the module of dimension two with that of dimension three, over the rational
numbers: an operator of `R` exists, and the flip after it is a homomorphism of modules. -/
theorem isSlTwoRMatrix_isRepHom_flip_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ)
      (hv : (((s ^ 4) ^ C.d default : ℚˣ) : ℚ) - ((((s ^ 4) ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt₁ : C.weight (fun _ : Unit => ((1 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((1 : ℕ) : ℤ))
      (hwt₂ : C.weight (fun _ : Unit => ((2 : ℕ) : ℤ)) ((RootDatum.rootLattice C).root default) =
        (C.d default : ℤ) * ((2 : ℕ) : ℤ)),
      (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      ∃ Rm, IsSlTwoRMatrix (C := C) s (WV hv hwt₁) (WV hv hwt₂) default Rm ∧
        Hopf.IsRepHom (A := Uq ℚ (s ^ 4) (RootDatum.rootLattice C))
          (Hopf.tensorRep (A := Uq ℚ (s ^ 4) (RootDatum.rootLattice C))
            (Algebra.lsmul ℚ ℚ (WV hv hwt₁)) (Algebra.lsmul ℚ ℚ (WV hv hwt₂)))
          (Hopf.tensorRep (A := Uq ℚ (s ^ 4) (RootDatum.rootLattice C))
            (Algebra.lsmul ℚ ℚ (WV hv hwt₂)) (Algebra.lsmul ℚ ℚ (WV hv hwt₁)))
          ((TensorProduct.comm ℚ (WV hv hwt₁) (WV hv hwt₂)).toLinearMap ∘ₗ Rm) := by
  intro C s hv hwt₁ hwt₂ hs
  have h₁ := weyl_iSup_weightSpace (hv := hv) (hwt := hwt₁)
  have h₂ := weyl_iSup_weightSpace (hv := hv) (hwt := hwt₂)
  have := weyl_finiteDimensional (hv := hv) (hwt := hwt₁)
  have := weyl_finiteDimensional (hv := hv) (hwt := hwt₂)
  obtain ⟨Rm, hR, -⟩ := existsUnique_slTwoRMatrix hs h₁ h₂ (default : Unit)
  exact ⟨Rm, hR, slTwoRMatrix_isRepHom_comm hs h₁ h₂ hR⟩

open scoped DirectSum in
/-- On the integrable module `⨁ n, V_n`, where no power of `E` vanishes identically, the R-matrix
exists: it is the sum that is finite at each vector, and not zero. -/
theorem isSlTwoRMatrix_directSum_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ)
      (hv : (((s ^ 4) ^ C.d default : ℚˣ) : ℚ) - ((((s ^ 4) ^ C.d default)⁻¹ : ℚˣ) : ℚ) ≠ 0)
      (hwt : ∀ n : ℕ, C.weight (fun _ : Unit => (n : ℤ))
          ((RootDatum.rootLattice C).root default) = (C.d default : ℤ) * (n : ℤ)),
      (∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) →
      let V (n : ℕ) := Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => (n : ℤ)) n hv (hwt n)
      let e : ⨁ n, V n := DirectSum.of V 1 (Sl2Weyl.basisVec (s ^ 4) (RootDatum.rootLattice C)
        (C.weight fun _ : Unit => ((1 : ℕ) : ℤ)) 1 hv (hwt 1) 0)
      ∃ Rm, IsSlTwoRMatrix (C := C) s (⨁ n, V n) (⨁ n, V n) default Rm ∧
        Rm (e ⊗ₜ[ℚ] e) = ((s ^ (2 * (C.d default : ℤ)) : ℚˣ) : ℚ) • (e ⊗ₜ[ℚ] e) := by
  intro C s hv hwt hs
  let V : ℕ → Type := fun n => Sl2Weyl.WeylModule (s ^ 4) (RootDatum.rootLattice C)
    (C.weight fun _ : Unit => (n : ℤ)) n hv (hwt n)
  let ι : ∀ n, V n →ₗ[Uq ℚ (s ^ 4) (RootDatum.rootLattice C)] ⨁ n, V n := fun n =>
    DirectSum.lof _ ℕ V n
  have hfd : ∀ n, FiniteDimensional ℚ (V n) := fun n => weyl_finiteDimensional
  have hV : ∀ n, ⨆ x : Unit → ℤ,
      weightSpace (s ^ 4) (RootDatum.rootLattice C) (V n) (C.weight x) = ⊤ := fun n =>
    FurtherTheory.QuantumWeyl.iSup_coord_eq_top hs weyl_iSup_weightSpace
  have hsum : ⨆ x : Unit → ℤ,
      weightSpace (s ^ 4) (RootDatum.rootLattice C) (⨁ n, V n) (C.weight x) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | of n v =>
      refine Submodule.iSup_induction _
        (motive := fun v => ι n v ∈ ⨆ x : Unit → ℤ, weightSpace (s ^ 4) _ _ (C.weight x))
        ((hV n).symm ▸ Submodule.mem_top : v ∈ _) (fun x u hu => ?_)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      refine Submodule.mem_iSup_of_mem x fun μ => ?_
      rw [← map_smul, hu μ]
      exact map_smul ((ι n).restrictScalars ℚ) _ _
  have hE : ∀ z : ⨁ n, V n, ∃ k : ℕ,
      E ℚ (s ^ 4) (RootDatum.rootLattice C) default ^ k • z = 0 := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, smul_zero _⟩
    | add a b ha hb =>
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hb
      exact ⟨k + l, by rw [smul_add, pow_add, mul_smul _ _ b, hl, smul_zero, add_zero, ← pow_add,
        Nat.add_comm, pow_add, mul_smul, hk, smul_zero]⟩
    | of n v =>
      obtain ⟨k, hk⟩ := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) hs default v
      refine ⟨k, ?_⟩
      show _ • ι n v = 0
      rw [← map_smul, hk, map_zero]
  obtain ⟨Rm, hR⟩ := FurtherTheory.QuantumWeyl.exists_isSlTwoRMatrix hs hsum hsum default hE
  refine ⟨Rm, hR, ?_⟩
  obtain ⟨R₁, hR₁, -⟩ := existsUnique_slTwoRMatrix (C := C) (M := V 1) (N := V 1) hs
    weyl_iSup_weightSpace weyl_iSup_weightSpace default
  have h := LinearMap.congr_fun (FurtherTheory.QuantumWeyl.slTwoRMatrix_natural hR₁ hR (ι 1) (ι 1))
    (wv hv (hwt 1) 0 ⊗ₜ[ℚ] wv hv (hwt 1) 0)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (isSlTwoRMatrix_basisVec hs hR₁).2.2,
    map_smul] at h
  exact h

/-- A module whose weights are not integral has no R-matrix: on the sign character, where
`K` acts by `-1`, neither `0` nor the identity is one, so there is none to choose. -/
theorem not_isSlTwoRMatrix_sign_rat :
    ∀ (C : CartanDatum Unit) (s : ℚˣ), (∀ a : ℤ, (s ^ a : ℚˣ) ≠ -1) →
      ∀ Rm, ¬ IsSlTwoRMatrix (C := C) s
        (RepModule (scalarRep ℚ (signHom (s ^ 4) (RootDatum.rootLattice C)
          (Finsupp.liftAddHom fun _ : Unit => AddMonoidHom.id ℤ))))
        (RepModule (scalarRep ℚ (trivialHom (s ^ 4) (RootDatum.rootLattice C)))) default Rm := by
  intro C s hs Rm h
  have hzero : ∀ x : Unit → ℤ, weightSpace (s ^ 4) (RootDatum.rootLattice C)
      (RepModule (scalarRep ℚ (signHom (s ^ 4) (RootDatum.rootLattice C)
        (Finsupp.liftAddHom fun _ : Unit => AddMonoidHom.id ℤ)))) (C.weight x) = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨y, rfl⟩ := (RepModule.of _).surjective v
    have h1 := hv ((RootDatum.rootLattice C).root default)
    rw [RepModule.smul_of, scalarRep_apply, signHom_K, ← map_smul] at h1
    have h2 := (RepModule.of _).injective h1
    rw [show (Finsupp.liftAddHom fun _ : Unit => AddMonoidHom.id ℤ)
      ((RootDatum.rootLattice C).root default) = (1 : ℤ) from
        Finsupp.liftAddHom_apply_single _ _ _, zpow_one] at h2
    by_contra hy
    have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0, map_zero]; exact Submodule.zero_mem _)
    have h3 := Units.ext (smul_left_injective ℚ hy0 h2)
    rw [← zpow_natCast s 4, ← zpow_mul] at h3
    exact hs _ h3.symm
  have hne : (RepModule.of (scalarRep ℚ (signHom (s ^ 4) (RootDatum.rootLattice C)
      (Finsupp.liftAddHom fun _ : Unit => AddMonoidHom.id ℤ)))) 1 ≠ 0 :=
    (map_ne_zero_iff _ (LinearEquiv.injective _)).2 one_ne_zero
  have h0 := h.1
  rw [iSup_eq_bot.2 hzero] at h0
  exact hne ((Submodule.mem_bot ℚ).1 (h0 ▸ Submodule.mem_top))

/-- The coproduct of an element of the quantum group of rank one, over `ℂ`. -/
theorem isCoproduct_smul_complex :
    ∀ (C : CartanDatum Unit) (q : ℂˣ), C.IsFiniteType → (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) →
      ∀ u : Uq ℂ q (RootDatum.rootLattice C),
        IsCoproduct (fun _ => Algebra.lsmul ℂ ℂ _ u : Completion ℂ q C) fun x y =>
          Hopf.tensorRep (A := Uq ℂ q (RootDatum.rootLattice C))
            (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))
            (Algebra.lsmul ℂ ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight y))) u :=
  fun _ _ hC hq u => isCoproduct_smul two_ne_zero hC hq u

/-- The coproduct is unique, over `ℂ` and in rank one. -/
theorem isCoproduct_unique_complex :
    ∀ (C : CartanDatum Unit) (q : ℂˣ) (W : Completion ℂ q C)
      (Y Y' : ∀ x y : {x : Unit → ℤ // C.IsDominant x},
        Module.End ℂ (SimpleModule q (RootDatum.rootLattice C) (C.weight x) ⊗[ℂ]
          SimpleModule q (RootDatum.rootLattice C) (C.weight y))),
      IsCoproduct W Y → IsCoproduct W Y' → Y = Y' :=
  fun _ _ _ _ _ hY hY' => isCoproduct_unique hY hY'

/-- Over the field `ℂ(q)` of rational functions, which is not algebraically closed, and with `q`
the indeterminate: every element of the completion of rank one has one and only one coproduct. -/
theorem existsUnique_isCoproduct_ratFunc :
    ∀ (C : CartanDatum Unit), C.IsFiniteType →
      ∀ W : Completion (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) C,
        ∃! Y, IsCoproduct W Y :=
  fun _ hC W => existsUnique_isCoproduct two_ne_zero hC
    (fun n hn h => hn (Int.ofNat_eq_zero.1 (ratFuncX_zpow_eq_one (n : ℤ)
      (by rwa [zpow_natCast])))) W

/-- The quantum group of rank one embeds in its completion, over the rational numbers. -/
theorem completion_smul_injective_rat :
    ∀ (C : CartanDatum Unit) (q : ℚˣ), C.IsFiniteType → (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) →
      Function.Injective fun u : Uq ℚ q (RootDatum.rootLattice C) =>
        (fun _ => Algebra.lsmul ℚ ℚ _ u : Completion ℚ q C) :=
  fun _ _ hC hq => completion_smul_injective hC hq two_ne_zero

/-- The completion of rank one is not countable: it is the unrestricted product. -/
theorem completion_uncountable_rat :
    ∀ (C : CartanDatum Unit) (q : ℚˣ), ¬ Countable (Completion ℚ q C) := by
  classical
  intro C q hcount
  let x : ℕ → {x : Unit → ℤ // C.IsDominant x} := fun n =>
    ⟨fun _ => (n : ℤ), fun _ => Int.natCast_nonneg n⟩
  have hx : Function.Injective x := fun a b hab => by
    simpa [x] using congrFun (congrArg Subtype.val hab) ()
  let W : (ℕ → Bool) → Completion ℚ q C := fun b y =>
    if ∃ n, x n = y ∧ b n = true then LinearMap.id else 0
  have hW : Function.Injective W := by
    intro b b' hb
    funext n
    have h : W b (x n) = W b' (x n) := by rw [hb]
    have e : ∀ c : ℕ → Bool, (∃ m, x m = x n ∧ c m = true) ↔ c n = true := fun c =>
      ⟨fun ⟨m, hm, hc⟩ => hx hm ▸ hc, fun hc => ⟨n, rfl, hc⟩⟩
    have hne : (LinearMap.id : Module.End ℚ (SimpleModule q (RootDatum.rootLattice C)
        (C.weight (x n).1))) ≠ 0 := fun h0 =>
      simpleVac_ne_zero q (RootDatum.rootLattice C) (C.weight (x n).1)
        (LinearMap.congr_fun h0 _)
    simp only [W, e] at h
    rcases hb' : b n <;> rcases hb'' : b' n <;> simp only [hb', hb''] at h ⊢ <;>
      first | rfl | exact absurd h (by simpa using hne) | exact absurd h.symm (by simpa using hne)
  have := hW.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun n => !(f n n)
  simpa using congrFun hn n

end RationalExamples

section LusztigOperators

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]

/-- The comparison with Lusztig's `T'_{i,-1}`: on the vectors with `K_i x = q_i^m x` the operator is
`(-q_i)^(-m)` times it. -/
theorem quantumWeylT_eq_smul_lusztigTInv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {m : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ m : kˣ) : k) • x) :
    quantumWeylT q R M i x = (((-(q ^ C.d i)) ^ (-m) : kˣ) : k) • lusztigTInv q R M i x :=
  SharedLemmasB.QuantumWeylOperators.quantumWeylT_apply_eq_smul_lusztigTInv hq hsup i hE hF hx

/-- The triple sum is a single one (Cautis–Kamnitzer–Morrison, after Chuang and Rouquier): on the
vectors with `K_i x = q_i^n x` the operator is `∑ (-q_i)^(-b) E_i^(a) F_i^(b)` over `b - a = n`. -/
theorem quantumWeylT_eq_single_sum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) {n : ℤ} {x : M}
    (hx : K k q R (R.root i) • x = (((q ^ C.d i) ^ n : kˣ) : k) • x) :
    quantumWeylT q R M i x = ∑ᶠ a : ℕ, if 0 ≤ n + a then
      (((-(q ^ C.d i)⁻¹) ^ (n + a).toNat : kˣ) : k) • dividedPowerB (q ^ C.d i) (E k q R i) a •
        dividedPowerB (q ^ C.d i) (F k q R i) (n + a).toNat • x else 0 :=
  FurtherNotions.QuantumWeylSingleSum.quantumWeylT_apply_eq_finsum hq i hsup hE hF hx

/-- The value on a vector of weight `-r` for the index `i` that is killed by `F_i`: `T_i x` is
`E_i^(r) x`, as Cautis, Kamnitzer and Morrison quote it from Lusztig. -/
theorem quantumWeylT_of_F_smul_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ N : ℕ, E k q R i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q R i ^ N • x = 0) (x : M) (r : ℕ)
    (hFx : F k q R i • x = 0)
    (hKx : K k q R (R.root i) • x = (((q ^ C.d i) ^ (-(r : ℤ)) : kˣ) : k) • x) :
    quantumWeylT q R M i x = dividedPowerB (q ^ C.d i) (E k q R i) r • x := by
  rw [quantumWeylT_eq_single_sum hq hsup i hE hF hKx, finsum_eq_single _ r]
  · simp [dividedPowerB]
  · intro a ha
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b, (-(r : ℤ) + a).toNat = b + 1 :=
        ⟨(-(r : ℤ) + a).toNat - 1, by omega⟩
      have h0 : dividedPowerB (q ^ C.d i) (F k q R i) (b + 1) • x = 0 := by
        rw [dividedPowerB, smul_assoc, pow_succ, mul_smul, hFx, smul_zero, smul_zero]
      rw [hb, h0, smul_zero, smul_zero]
    · rfl

end LusztigOperators

section InverseParameter

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- The two conventions differ by `q ↦ q⁻¹` alone: a module at `q` is a module at `q⁻¹`, with the
same `E_j`, `F_j` and with `K_(-μ)` in the place of `K_μ`, and `T''_{i,-1}` of the latter is
`T''_{i,1}` of the former, whose values Kamnitzer–Tingley print (`lusztigT_source_values`). -/
theorem quantumWeylT_inv_eq_lusztigT (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    (hE : ∀ x : M, ∃ N : ℕ, E k q (RootDatum.rootLattice C) i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, F k q (RootDatum.rootLattice C) i ^ N • x = 0) :
    ∃ ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M,
      (∀ j x, ρ (E k q⁻¹ (RootDatum.rootLattice C) j) x =
        E k q (RootDatum.rootLattice C) j • x) ∧
      (∀ j x, ρ (F k q⁻¹ (RootDatum.rootLattice C) j) x =
        F k q (RootDatum.rootLattice C) j • x) ∧
      (∀ μ x, ρ (K k q⁻¹ (RootDatum.rootLattice C) μ) x =
        K k q (RootDatum.rootLattice C) (-μ) • x) ∧
      ∀ x, quantumWeylT q⁻¹ (RootDatum.rootLattice C) (RepModule ρ) i (RepModule.of ρ x) =
        RepModule.of ρ (lusztigT q (RootDatum.rootLattice C) M i x) := by
  let ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M :=
    (Algebra.lsmul k k M).comp (ofRootLatticeInv q (RootDatum.rootLattice C))
  have hρE (j : I) (x : M) : ρ (E k q⁻¹ (RootDatum.rootLattice C) j) x =
      E k q (RootDatum.rootLattice C) j • x := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_E, Algebra.lsmul_coe]
  have hρF (j : I) (x : M) : ρ (F k q⁻¹ (RootDatum.rootLattice C) j) x =
      F k q (RootDatum.rootLattice C) j • x := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_F, Algebra.lsmul_coe]
  have hρK (μ : I →₀ ℤ) (x : M) : ρ (K k q⁻¹ (RootDatum.rootLattice C) μ) x =
      K k q (RootDatum.rootLattice C) (-μ) • x := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply, Algebra.lsmul_coe]
  refine ⟨ρ, hρE, hρF, hρK, fun x => ?_⟩
  refine FurtherNotions.QuantumWeylWords.quantumWeylT_inv_apply_equiv hq i hsup hE hF (RepModule.of ρ)
    (fun x => congrArg (RepModule.of ρ) (hρE i x).symm)
    (fun x => congrArg (RepModule.of ρ) (hρF i x).symm)
    (fun μ x => congrArg (RepModule.of ρ) ((hρK (-μ) x).trans (by rw [neg_neg])).symm) x

end InverseParameter

section SourceFormulas

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M]
  [IsScalarTower k (Uq k q R) M]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module (Uq k q⁻¹ R) N]
  [IsScalarTower k (Uq k q⁻¹ R) N]

/-- The value printed in Kamnitzer–Tingley's Lemma 5.6 is that of the operator for `q⁻¹`: if `φ`
makes `M` a module for `q⁻¹`, with the same `E_j` and `F_j` and with `K_(-μ)` in the place of `K_μ`,
the operator takes a vector `η` with `E_i η = 0` to `(-1)^n q_i^n F_i^(n) η`. -/
theorem quantumWeylT_inv_primitive (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ n : ℕ, E k q R i ^ n • x = 0)
    (hF : ∀ x : M, ∃ n : ℕ, F k q R i ^ n • x = 0) (φ : M ≃ₗ[k] N)
    (hφE : ∀ x, φ (E k q R i • x) = E k q⁻¹ R i • φ x)
    (hφF : ∀ x, φ (F k q R i • x) = F k q⁻¹ R i • φ x)
    (hφK : ∀ μ x, φ (K k q R μ • x) = K k q⁻¹ R (-μ) • φ x) (η : M) (n : ℕ)
    (hη : E k q R i • η = 0)
    (hK : K k q R (R.root i) • η = (((q ^ C.d i) ^ (n : ℤ) : kˣ) : k) • η) :
    φ.symm (quantumWeylT q⁻¹ R N i (φ η)) =
      ((-1 : k) ^ n * (((q ^ C.d i) ^ (n : ℤ) : kˣ) : k)) •
        dividedPowerB (q ^ C.d i) (F k q R i) n • η := by
  rw [FurtherNotions.QuantumWeylWords.quantumWeylT_inv_apply_equiv hq i hsup hE hF φ hφE hφF hφK,
    φ.symm_apply_apply, (lusztigT_source_values hq i hsup hE hF η n hη hK 0).1]

/-- The formulas printed in Kamnitzer–Tingley's Theorem 5.2, `T_i E_i = -F_i K_i T_i` and
`T_i F_i = -K_i⁻¹ E_i T_i`, are those of the operator for `q⁻¹`, in the same way. -/
theorem quantumWeylT_inv_conjugation (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ n : ℕ, E k q R i ^ n • x = 0)
    (hF : ∀ x : M, ∃ n : ℕ, F k q R i ^ n • x = 0) (φ : M ≃ₗ[k] N)
    (hφE : ∀ x, φ (E k q R i • x) = E k q⁻¹ R i • φ x)
    (hφF : ∀ x, φ (F k q R i • x) = F k q⁻¹ R i • φ x)
    (hφK : ∀ μ x, φ (K k q R μ • x) = K k q⁻¹ R (-μ) • φ x) (x : M) :
    φ.symm (quantumWeylT q⁻¹ R N i (φ (E k q R i • x))) =
        (-(F k q R i * K k q R (R.root i))) • φ.symm (quantumWeylT q⁻¹ R N i (φ x)) ∧
      φ.symm (quantumWeylT q⁻¹ R N i (φ (F k q R i • x))) =
        (-(K k q R (-R.root i) * E k q R i)) • φ.symm (quantumWeylT q⁻¹ R N i (φ x)) := by
  simp only [FurtherNotions.QuantumWeylWords.quantumWeylT_inv_apply_equiv hq i hsup hE hF φ hφE hφF hφK,
    φ.symm_apply_apply]
  have h1 := E_smul_lusztigTInv hq hsup i hE hF (lusztigT q R M i x)
  have h2 := F_smul_lusztigTInv hq hsup i hE hF (lusztigT q R M i x)
  rw [← Module.End.mul_apply, lusztigTInv_mul_lusztigT hq hsup i hE hF,
    Module.End.one_apply] at h1 h2
  constructor
  · rw [h1, ← Module.End.mul_apply, lusztigT_mul_lusztigTInv hq hsup i hE hF, Module.End.one_apply]
  · rw [h2, ← Module.End.mul_apply, lusztigT_mul_lusztigTInv hq hsup i hE hF, Module.End.one_apply]

end SourceFormulas

section ReducedWords

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
variable {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

omit [Fintype I] [DecidableEq I] in
/-- The operators are invertible on the finite-dimensional modules. -/
theorem quantumWeylT_bijective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) :
    Function.Bijective (quantumWeylT q (RootDatum.rootLattice C) M i) :=
  FurtherNotions.QuantumWeylWords.quantumWeylT_bijective hq hsup i

/-- The operators `T_w = T_(i_1) ⋯ T_(i_r)`: two reduced words of an element `w` of the Weyl group
give the same product, on every finite-dimensional module that is a sum of weight spaces. -/
theorem prod_quantumWeylT_eq [Algebra ℚ k] (hC : C.IsFiniteType) (hq : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {u v : List I}
    (hu : C.IsReducedWord u) (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    (u.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod =
      (v.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod :=
  FurtherNotions.QuantumWeylWords.prod_quantumWeylT_eq_of_isReducedWord hC hq hsup hu hv h

/-- Kamnitzer–Tingley's Lemma 5.3: if `w α_l = α_m`, then `T_w E_l = E_m T_w`, and so for the
`F`. -/
theorem prod_quantumWeylT_smul [Algebra ℚ k] (hC : C.IsFiniteType) (hq : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {w : List I}
    (hw : C.IsReducedWord w) {l m : I}
    (h : C.wordProd w (Finsupp.single l 1) = Finsupp.single m 1) (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (E k q (RootDatum.rootLattice C) l • v) =
        E k q (RootDatum.rootLattice C) m •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v ∧
      (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (F k q (RootDatum.rootLattice C) l • v) =
        F k q (RootDatum.rootLattice C) m •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v :=
  FurtherNotions.QuantumWeylWords.prod_quantumWeylT_E_F_smul_of_wordProd hC hq hsup hw h v

/-- The conjugation by the longest element, as in Kamnitzer–Tingley's Lemma 5.4 with `K` replaced by
`K⁻¹`: if `w₀ α_l = -α_m`, then `T_(w₀) E_l = -F_m K_m⁻¹ T_(w₀)` and
`T_(w₀) F_l = -K_m E_m T_(w₀)`. -/
theorem prod_quantumWeylT_longest_smul [Algebra ℚ k] (hC : C.IsFiniteType)
    (hq : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {w : List I}
    (hw : C.IsLongestWord w) {l m : I}
    (h : C.wordProd w (Finsupp.single l 1) = -Finsupp.single m 1) (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (E k q (RootDatum.rootLattice C) l • v) =
        (-(F k q (RootDatum.rootLattice C) m *
            K k q (RootDatum.rootLattice C) (Finsupp.single m (-1)))) •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v ∧
      (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (F k q (RootDatum.rootLattice C) l • v) =
        (-(K k q (RootDatum.rootLattice C) (Finsupp.single m 1) *
            E k q (RootDatum.rootLattice C) m)) •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v :=
  FurtherNotions.QuantumWeylWords.prod_quantumWeylT_longest_smul hC hq hsup hw h v

/-- Kamnitzer–Tingley's Proposition 5.7 for `T''_{i,-1}`: if `[i, i_1, …, i_r]` is a reduced word
and `v_λ` a highest weight vector, then `E_i` kills `x = T_(i_1) ⋯ T_(i_r) v_λ`, the number
`n = ⟨s_(i_1) ⋯ s_(i_r) λ, α_i^∨⟩` is natural, and `T_i x = (-1)^n q_i^(-n) F_i^(n) x`. -/
theorem quantumWeylT_extremal (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ}
    (hx : C.IsDominant x) {i : I} {u : List I} (hu : C.IsReducedWord (i :: u)) :
    E k q (RootDatum.rootLattice C) i •
        (u.map (quantumWeylT q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
            (simpleVac q (RootDatum.rootLattice C) (C.weight x)) = 0 ∧
      ∃ n : ℕ, C.weightWord u x i = n ∧
        quantumWeylT q (RootDatum.rootLattice C)
            (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) i
            ((u.map (quantumWeylT q (RootDatum.rootLattice C)
              (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
                (simpleVac q (RootDatum.rootLattice C) (C.weight x))) =
          ((-1 : k) ^ n * (((q ^ C.d i) ^ (-(n : ℤ)) : kˣ) : k)) •
            dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i) n •
              (u.map (quantumWeylT q (RootDatum.rootLattice C)
                (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
                  (simpleVac q (RootDatum.rootLattice C) (C.weight x)) :=
  ⟨FurtherNotions.QuantumWeylWords.E_smul_prod_quantumWeylT_simpleVac hC hq hx hu,
    FurtherNotions.QuantumWeylWords.quantumWeylT_prod_simpleVac hC hq hx hu⟩

/-- Kamnitzer–Tingley's Proposition 5.7 (ii) for `T''_{i,-1}`: for a reduced word `[i_1, …, i_r]`
the numbers `n_j = ⟨s_(i_(j+1)) ⋯ s_(i_r) λ, α_(i_j)^∨⟩` are natural, and `T_(i_1) ⋯ T_(i_r) v_λ` is
the product of the `(-1)^(n_j) q_(i_j)^(-n_j)` times `F_(i_1)^(n_1) ⋯ F_(i_r)^(n_r) v_λ`. -/
theorem prod_quantumWeylT_simpleVac (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {x : I → ℤ} (hx : C.IsDominant x) {w : List I} (hw : C.IsReducedWord w) :
    ∃ n : Fin w.length → ℕ,
      (∀ j : Fin w.length, C.weightWord (w.drop (j + 1)) x (w.get j) = n j) ∧
      (w.map (quantumWeylT q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
          (simpleVac q (RootDatum.rootLattice C) (C.weight x)) =
      (∏ j, (-1 : k) ^ n j * (((q ^ C.d (w.get j)) ^ (-(n j : ℤ)) : kˣ) : k)) •
        (List.ofFn fun j => dividedPowerB (q ^ C.d (w.get j))
          (F k q (RootDatum.rootLattice C) (w.get j)) (n j)).prod •
            simpleVac q (RootDatum.rootLattice C) (C.weight x) := by
  induction w with
  | nil => exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
  | cons i u ih =>
    have hu : C.IsReducedWord u := fun w' h => by
      simpa using hw (i :: w') (by rw [C.wordProd_cons, C.wordProd_cons, h])
    obtain ⟨n, hn, h⟩ := ih hu
    obtain ⟨m, hm, h'⟩ := (quantumWeylT_extremal (k := k) hC hq hx hw).2
    refine ⟨Fin.cons m n, Fin.cases hm hn, ?_⟩
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h', h,
      smul_comm (dividedPowerB _ _ _) (∏ j, _), smul_smul, ← mul_smul]
    refine congrArg₂ (· • ·) ?_ (congrArg (· • _) ?_)
    · symm
      exact Fin.prod_univ_succ _
    · symm
      exact congrArg List.prod List.ofFn_succ

/-- The lowest weight vector: for the longest element `w₀`, the vector `T_(w₀) v_λ` of the simple
module of highest weight `λ` is not zero and is killed by every `F_l`. -/
theorem prod_quantumWeylT_lowest (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {x : I → ℤ} (hx : C.IsDominant x) {w : List I} (hw : C.IsLongestWord w) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
          (simpleVac q (RootDatum.rootLattice C) (C.weight x)) ≠ 0 ∧
      ∀ l, F k q (RootDatum.rootLattice C) l •
        (w.map (quantumWeylT q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
            (simpleVac q (RootDatum.rootLattice C) (C.weight x)) = 0 :=
  FurtherNotions.QuantumWeylWords.F_smul_prod_quantumWeylT_simpleVac hC hq hx hw

end ReducedWords

end QuantumWeylGroupSanity

end QuantumGroup
