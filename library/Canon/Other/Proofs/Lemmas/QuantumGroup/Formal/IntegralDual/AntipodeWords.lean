import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Basic

/-!
# The antipode on words in the generators of one half

Multiplied by elements `K`, the antipode takes a word in the `E i`, and one in the `F i`, to the
reversed word times a scalar that only depends on the degree of the word.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 3.1.

## Main definitions

* `Canon.FormalQuantumGroup.twistedAntipode`: the map `x ↦ K β * S x * K γ`.
* `Canon.FormalQuantumGroup.reversalScalar`: the scalar.

## Main results

* `Canon.FormalQuantumGroup.twistedAntipode_E_word`, `twistedAntipode_F_word`: the two halves.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Finsupp (single)
open Canon.RootDatum.TriangularModel.Pos (wordDegree wordDegree_reverse wordDegree_cons)

namespace Canon.FormalQuantumGroup

variable {I : Type*}

/-- The scalar `(-1)^|ν| v ^ ((ν, ν) / 2 - s ∑ ν_i d_i)`, for the sign `s` of a half. -/
def reversalScalar (D : CartanDatum I) (s : ℤ) (ν : I →₀ ℤ) : ℤ[T;T⁻¹] :=
  (-1) ^ (ν.sum fun _ n ↦ n).natAbs * T (D.form ν ν / 2 - s * ν.sum fun i n ↦ n * D.d i)

variable {D : CartanDatum I}

variable [Fintype I] [DecidableEq I] {d : I → ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- The sum of the exponents of the degree of a word is its length. -/
theorem sum_wordDegree (w : List I) : ((wordDegree w).sum fun _ n ↦ n) = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordDegree_cons, Finsupp.sum_add_index' (by simp) (by simp),
      Finsupp.sum_single_index rfl, ih]
    push_cast [List.length_cons]
    ring

omit [Fintype I] [DecidableEq I] in
/-- The scalar of a longer word. -/
theorem reversalScalar_cons (s : ℤ) (i : I) (w : List I) :
    reversalScalar D s (wordDegree (i :: w)) = reversalScalar D s (wordDegree w) *
      (T (D.form (single i 1) (wordDegree w)) * (-T ((1 - s) * D.d i))) := by
  have hν : wordDegree (i :: w) = single i (1 : ℤ) + wordDegree w := by simp [wordDegree]
  have hsum : ((wordDegree (i :: w)).sum fun j n ↦ n * (D.d j : ℤ)) =
      D.d i + (wordDegree w).sum fun j n ↦ n * (D.d j : ℤ) := by
    rw [hν, Finsupp.sum_add_index' (by simp) (fun j m n ↦ by ring),
      Finsupp.sum_single_index (by simp), one_mul]
  have hform : D.form (wordDegree (i :: w)) (wordDegree (i :: w)) / 2 =
      D.d i + D.form (single i 1) (wordDegree w) + D.form (wordDegree w) (wordDegree w) / 2 := by
    simp only [hν, map_add, LinearMap.add_apply]
    rw [D.form_comm (wordDegree w) (single i 1), form_single_self,
      show 2 * (D.d i : ℤ) + D.form (single i 1) (wordDegree w) +
        (D.form (single i 1) (wordDegree w) + D.form (wordDegree w) (wordDegree w)) =
        D.form (wordDegree w) (wordDegree w) +
          2 * ((D.d i : ℤ) + D.form (single i 1) (wordDegree w)) by ring,
      Int.add_mul_ediv_left _ _ two_ne_zero]
    ring
  rw [reversalScalar, reversalScalar, sum_wordDegree, sum_wordDegree, hsum, hform,
    Int.natAbs_natCast, Int.natAbs_natCast, List.length_cons, pow_succ,
    show (D.d i : ℤ) + D.form (single i 1) (wordDegree w) +
        D.form (wordDegree w) (wordDegree w) / 2 -
        s * ((D.d i : ℤ) + (wordDegree w).sum fun j n ↦ n * (D.d j : ℤ)) =
      (D.form (wordDegree w) (wordDegree w) / 2 -
        s * (wordDegree w).sum fun j n ↦ n * (D.d j : ℤ)) +
        (D.form (single i 1) (wordDegree w) + (1 - s) * D.d i) by ring,
    LaurentPolynomial.T_add, LaurentPolynomial.T_add]
  ring

variable (hsym : ∀ i j, (d i : ℂ) * (D.a i j : ℂ) = (d j : ℂ) * (D.a j i : ℂ))

/-- The linear map `x ↦ K β * S x * K γ`. -/
def twistedAntipode (β γ : I →₀ ℤ) :
    FormalQuantumGroup D.a d →ₗ[PowerSeries ℂ] FormalQuantumGroup D.a d :=
  LinearMap.mulRight _ (K D.a d γ) ∘ₗ LinearMap.mulLeft _ (K D.a d β) ∘ₗ
    (MulOpposite.opLinearEquiv (PowerSeries ℂ)).symm.toLinearMap ∘ₗ
      (antipodeHom hsym fun _ _ hij ↦ D.a_nonpos hij).toLinearMap

omit [DecidableEq I] in
theorem twistedAntipode_apply (β γ : I →₀ ℤ) (x : FormalQuantumGroup D.a d) :
    twistedAntipode hsym β γ x =
      K D.a d β * (antipodeHom hsym (fun _ _ hij ↦ D.a_nonpos hij) x).unop * K D.a d γ := rfl

/-- The twisted antipode on words in elements `g i` of degree `s α_i` that `K (s α_i) * S`
multiplies by `-v ^ ((1 - s) d i)`. -/
theorem K_mul_antipode_word {s : ℤ} (hs : s * s = 1) (g : I → FormalQuantumGroup D.a d)
    (hg : ∀ β i, K D.a d β * g i =
      formalParameterHom (T (s * D.form β (single i 1))) • (g i * K D.a d β))
    (hS : ∀ i, K D.a d (s • single i (1 : ℤ)) *
      (antipodeHom hsym (fun _ _ hij ↦ D.a_nonpos hij) (g i)).unop =
        formalParameterHom (-T ((1 - s) * D.d i)) • g i) (w : List I) :
    K D.a d (s • wordDegree w) *
        (antipodeHom hsym (fun _ _ hij ↦ D.a_nonpos hij) (w.map g).prod).unop =
      formalParameterHom (reversalScalar D s (wordDegree w)) • (w.reverse.map g).prod := by
  have move : ∀ (v : List I) β, K D.a d β * (v.map g).prod =
      formalParameterHom (T (s * D.form β (wordDegree v))) • ((v.map g).prod * K D.a d β) := by
    intro v β
    induction v with
    | nil => simp [wordDegree]
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hg, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, ← map_mul, ← LaurentPolynomial.T_add, ← mul_assoc,
        wordDegree_cons, map_add, mul_add]
  induction w with
  | nil => simp [wordDegree, reversalScalar, K_zero_eq_one]
  | cons i w ih =>
    rw [reversalScalar_cons, List.map_cons, List.prod_cons, map_mul, MulOpposite.unop_mul,
      show s • wordDegree (i :: w) = s • single i (1 : ℤ) + s • wordDegree w by
        rw [← smul_add]; simp [wordDegree],
      ← K_mul_K, mul_assoc, ← mul_assoc (K D.a d (s • wordDegree w)), ih, smul_mul_assoc,
      mul_smul_comm, ← mul_assoc, move, wordDegree_reverse, smul_mul_assoc, mul_assoc, hS,
      mul_smul_comm, smul_smul, smul_smul, ← map_mul, ← map_mul, List.reverse_cons, List.map_append,
      List.prod_append]
    congr 2
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc s s, hs, one_mul]
      ring
    · simp

variable (hd : ∀ i, (d i : ℂ) = D.d i)
include hd

/-- `K ν * S` takes a word of degree `ν` in the `E i` to the reversed word, up to the scalar. -/
theorem twistedAntipode_E_word (w : List I) :
    twistedAntipode hsym (wordDegree w) 0 (w.map (E D.a d)).prod =
      formalParameterHom (reversalScalar D 1 (wordDegree w)) •
        (w.reverse.map (E D.a d)).prod := by
  rw [twistedAntipode_apply, K_zero_eq_one, mul_one, ← one_smul ℤ (wordDegree w)]
  nth_rw 2 [one_smul]
  refine K_mul_antipode_word hsym (one_mul 1) _ (fun β i ↦ ?_) (fun i ↦ ?_) w
  · rw [one_mul, K_mul_E hd, formalParameterHom, LaurentPolynomial.eval₂_T]
  · rw [one_smul, antipodeHom_E, ← K_single_neg_one, mul_neg, ← mul_assoc, K_mul_K,
      ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, K_zero_eq_one, one_mul, sub_self,
      zero_mul, LaurentPolynomial.T_zero, map_neg, map_one, neg_smul, one_smul]

/-- `K (-2 ν) * S * K ν` takes a word of degree `ν` in the `F i` to the reversed word, up to the
scalar. -/
theorem twistedAntipode_F_word (w : List I) :
    twistedAntipode hsym (-(2 • wordDegree w)) (wordDegree w) (w.map (F D.a d)).prod =
      formalParameterHom (reversalScalar D (-1) (wordDegree w) *
          T (D.form (wordDegree w) (wordDegree w))) •
        (w.reverse.map (F D.a d)).prod := by
  have hg : ∀ β i, K D.a d β * F D.a d i =
      formalParameterHom (T (-1 * D.form β (single i 1))) • (F D.a d i * K D.a d β) :=
    fun β i ↦ by rw [neg_one_mul, K_mul_F hd, formalParameterHom, LaurentPolynomial.eval₂_T]
  have key := K_mul_antipode_word hsym (s := -1) (by norm_num) _ hg (fun i ↦ by
    rw [antipodeHom_F, ← K_single_one, mul_neg, ← mul_assoc, hg, smul_mul_assoc, mul_assoc,
      K_mul_K, neg_one_smul, neg_add_cancel, K_zero_eq_one, mul_one, map_neg, LinearMap.neg_apply,
      form_single_self, map_neg, neg_smul]
    congr 3
    ring_nf) w
  rw [neg_one_smul] at key
  rw [twistedAntipode_apply, show -(2 • wordDegree w) = -wordDegree w + -wordDegree w by
      rw [two_nsmul, neg_add],
    ← K_mul_K, mul_assoc (K D.a d (-wordDegree w)) (K D.a d (-wordDegree w)), key,
    mul_smul_comm, smul_mul_assoc, map_mul, mul_smul]
  congr 1
  have : ∀ v : List I, K D.a d (-wordDegree w) * (v.map (F D.a d)).prod =
      formalParameterHom (T (D.form (wordDegree w) (wordDegree v))) •
        ((v.map (F D.a d)).prod * K D.a d (-wordDegree w)) := by
    intro v
    induction v with
    | nil => simp [wordDegree]
    | cons i v ih =>
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hg, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, ← map_mul, ← LaurentPolynomial.T_add, ← mul_assoc,
        map_neg, LinearMap.neg_apply, neg_one_mul, neg_neg, wordDegree_cons, map_add]
  rw [this, smul_mul_assoc, mul_assoc, K_mul_K, neg_add_cancel, K_zero_eq_one, mul_one]
  congr 3
  rw [wordDegree_reverse]

end Canon.FormalQuantumGroup

end
