import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Reduction of monomials in three cores by weight

A module spanned by products of powers of three variables, the `i`-th weighted by `w i`, is
finitely generated if in each variable some relation has one term of strictly largest weight,
with a unit coefficient and a large exponent of that variable. Such relations come from four
terms, two that act on two of the variables and two on the third, whose degrees are absolute
values of affine functions of an integer parameter: one of them is largest as soon as the
constants of these functions do not balance.

## Main results

* `Canon.WeightReduction.finite_of_forall_exists`
-/

noncomputable section

open Polynomial Submodule

namespace Canon.WeightReduction

variable {R : Type*} [CommRing R] {S : Type*} [AddCommGroup S] [Module R S]

/-- An operator on polynomials that raises degrees by at most `D`, with a unit leading coefficient
when `D` is positive. -/
structure RaisesBy (f : R[X] →ₗ[R] R[X]) (D : ℕ) : Prop where
  natDegree_le : ∀ r, (f (X ^ r)).natDegree ≤ r + D
  isUnit_coeff : 0 < D → ∀ r, IsUnit ((f (X ^ r)).coeff (r + D))

variable (Ψ : R[X] →ₗ[R] R[X] →ₗ[R] R[X] →ₗ[R] S) (w : Fin 3 → ℕ)

/-- The weight of a triple of exponents. -/
def weight (r : Fin 3 → ℕ) : ℕ := r 0 * w 0 + r 1 * w 1 + r 2 * w 2

/-- The product of three powers. -/
def monomialValue (r : Fin 3 → ℕ) : S := Ψ (X ^ r 0) (X ^ r 1) (X ^ r 2)

/-- The span of the products of powers of weight below `N`. -/
def below (N : ℤ) : Submodule R S :=
  span R (monomialValue Ψ '' {r | (weight w r : ℤ) < N})

variable {Ψ w}

/-- Polynomials of small degrees have a product of small weight. -/
lemma apply_mem_below {f g k : R[X]} {a b c : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b)
    (hk : k.natDegree ≤ c) {N : ℤ} (h : ((a * w 0 + b * w 1 + c * w 2 : ℕ) : ℤ) < N) :
    Ψ f g k ∈ below Ψ w N := by
  rw [f.as_sum_range_C_mul_X_pow, g.as_sum_range_C_mul_X_pow, k.as_sum_range_C_mul_X_pow]
  simp only [← smul_eq_C_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  refine sum_mem fun x hx => sum_mem fun y hy => sum_mem fun z hz => Submodule.smul_mem _ _ ?_
  simp only [Finset.mem_range] at hx hy hz
  refine subset_span ⟨![_, _, _], ?_, rfl⟩
  refine lt_of_le_of_lt (Int.ofNat_le.2 ?_) h
  simp only [weight, Matrix.cons_val]
  gcongr <;> omega

/-- An operator with a unit leading coefficient on the third variable, up to lower weight. -/
lemma apply_sub_mem_below {k : R[X]} {a b c : ℕ} (hk : k.natDegree ≤ c) (hw : 0 < w 2) :
    Ψ (X ^ a) (X ^ b) k - k.coeff c • monomialValue Ψ ![a, b, c] ∈
      below Ψ w ((weight w ![a, b, c] : ℕ) : ℤ) := by
  rw [show Ψ (X ^ a) (X ^ b) k - k.coeff c • monomialValue Ψ ![a, b, c] =
    Ψ (X ^ a) (X ^ b) (k - k.coeff c • X ^ c) by simp [monomialValue]]
  rcases c with _ | c
  · rw [show k - k.coeff 0 • X ^ 0 = 0 by
      rw [pow_zero, smul_eq_C_mul, mul_one, sub_eq_zero]
      exact eq_C_of_natDegree_le_zero hk, map_zero]
    exact zero_mem _
  refine apply_mem_below (natDegree_X_pow_le a) (natDegree_X_pow_le b) (c := c) ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [coeff_sub, coeff_smul, coeff_X_pow, smul_eq_mul]
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hlt
    · simp
    · rw [if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
  · simp only [weight, Matrix.cons_val, Nat.cast_lt]
    gcongr
    omega

/-- Four terms, two acting on the first two variables and two on the third with the degrees of
the slopes `(1, a)`, reduce all large exponents of the third variable. -/
theorem exists_forall_le_mem_below {u : Fin 4 → Rˣ} {op : Fin 3 → ℤ → R[X] →ₗ[R] R[X]}
    (hrel : ∀ a b f g k, (u 0 : R) • Ψ (op 0 a f) (op 1 b g) k +
      (u 1 : R) • Ψ (op 0 (a + 1) f) (op 1 (b + 1) g) k + (u 2 : R) • Ψ f g (op 2 (-(a + b)) k) +
      (u 3 : R) • Ψ f g (op 2 (-(a + b + 2)) k) = 0)
    {s : Fin 3 → ℕ} {t : Fin 3 → ℤ} (hop : ∀ i a, RaisesBy (op i a) (s i * a - t i : ℤ).natAbs)
    {P : ℕ} (hP : 0 < P) (hs : ∀ i, s i * w i = P) (he : ∑ i, t i * w i ≠ 0) :
    ∃ G, ∀ r : Fin 3 → ℕ, G ≤ r 2 → monomialValue Ψ r ∈ below Ψ w (weight w r) := by
  have hw : ∀ i, 0 < w i := fun i => Nat.pos_of_mul_pos_left (hP.trans_eq (hs i).symm)
  have hs0 : ∀ i, (1 : ℤ) ≤ s i := fun i => by
    exact_mod_cast Nat.pos_of_mul_pos_right (hP.trans_eq (hs i).symm)
  have hsP : ∀ i, (s i : ℤ) * w i = P := fun i => by exact_mod_cast hs i
  rw [Fin.sum_univ_three] at he
  set M : ℤ := |t 0| + |t 1| + |t 2| + 3
  have ht : ∀ i, |t i| ≤ M - 3 := fun i => by
    fin_cases i <;> simp [M] <;> linarith [abs_nonneg (t 0), abs_nonneg (t 1), abs_nonneg (t 2)]
  have hlarge : ∀ i, ∀ x : ℤ, M - 2 ≤ x → 1 ≤ s i * x + t i ∧ 1 ≤ s i * x - t i := fun i x hx => by
    have h1 : x ≤ s i * x := le_mul_of_one_le_left (by linarith [ht i, abs_nonneg (t i)]) (hs0 i)
    constructor <;> linarith [ht i, le_abs_self (t i), neg_abs_le (t i)]
  have hM : 3 ≤ M := by linarith [ht 0, abs_nonneg (t 0)]
  -- the top term is the fourth if the constants are positive, the third if they are negative
  obtain ⟨a, top, rest, htop⟩ : ∃ (a top rest : ℤ),
      (top = -(a + a + 2) ∧ rest = -(a + a) ∧ a = M ∧ 0 < t 0 * w 0 + t 1 * w 1 + t 2 * w 2) ∨
        (top = -(a + a) ∧ rest = -(a + a + 2) ∧ a = -M ∧
          t 0 * w 0 + t 1 * w 1 + t 2 * w 2 < 0) := by
    rcases he.lt_or_gt with h | h
    · exact ⟨-M, _, _, .inr ⟨rfl, rfl, rfl, h⟩⟩
    · exact ⟨M, _, _, .inl ⟨rfl, rfl, rfl, h⟩⟩
  set G := (s 2 * top - t 2 : ℤ).natAbs
  refine ⟨G, fun r hr => ?_⟩
  set k := r 2 - G
  set N : ℕ := weight w r
  have hN : (N : ℤ) = r 0 * w 0 + r 1 * w 1 + (k + G : ℤ) * w 2 := by
    simp only [N, weight]
    push_cast
    rw [show ((r 2 : ℕ) : ℤ) = k + G by omega]
  have hG : 0 < G ∧
      (((s 2 * rest - t 2 : ℤ).natAbs * w 2 : ℕ) : ℤ) < G * w 2 ∧
      (((s 0 * a - t 0 : ℤ).natAbs * w 0 + (s 1 * a - t 1 : ℤ).natAbs * w 1 : ℕ) : ℤ) < G * w 2 ∧
      (((s 0 * (a + 1) - t 0 : ℤ).natAbs * w 0 + (s 1 * (a + 1) - t 1 : ℤ).natAbs * w 1 : ℕ) : ℤ) <
        G * w 2 := by
    have h2 : 0 < 2 * (P : ℤ) := by exact_mod_cast Nat.mul_pos two_pos hP
    rcases htop with ⟨rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, h⟩
    · have e0 := (hlarge 0 M (by linarith)).2
      have e1 := (hlarge 1 M (by linarith)).2
      have e0' := (hlarge 0 (M + 1) (by linarith)).2
      have e1' := (hlarge 1 (M + 1) (by linarith)).2
      have e2 := (hlarge 2 (M + M) (by linarith)).1
      have e2' := (hlarge 2 (M + M + 2) (by linarith)).1
      refine ⟨Int.natAbs_pos.2 (ne_of_lt (by linarith)), ?_, ?_, ?_⟩ <;>
        (simp only [G]; push_cast
         rw [abs_of_neg (show (s 2 : ℤ) * -(M + M + 2) - t 2 < 0 by linarith)])
      · rw [abs_of_neg (show (s 2 : ℤ) * -(M + M) - t 2 < 0 by linarith)]
        linear_combination h2 - 2 * hsP 2
      · rw [abs_of_pos (e0.trans_lt' one_pos), abs_of_pos (e1.trans_lt' one_pos)]
        linear_combination h + h2 + M * hsP 0 + M * hsP 1 + (-2 * M - 2) * hsP 2
      · rw [abs_of_pos (e0'.trans_lt' one_pos), abs_of_pos (e1'.trans_lt' one_pos)]
        linear_combination h + (M + 1) * hsP 0 + (M + 1) * hsP 1 + (-2 * M - 2) * hsP 2
    · have e0 := (hlarge 0 M (by linarith)).1
      have e1 := (hlarge 1 M (by linarith)).1
      have e0' := (hlarge 0 (M - 1) (by linarith)).1
      have e1' := (hlarge 1 (M - 1) (by linarith)).1
      have e2 := (hlarge 2 (M + M) (by linarith)).2
      have e2' := (hlarge 2 (M + M - 2) (by linarith)).2
      refine ⟨Int.natAbs_pos.2 (ne_of_gt (by linarith)), ?_, ?_, ?_⟩ <;>
        (simp only [G]; push_cast
         rw [abs_of_pos (show 0 < (s 2 : ℤ) * -(-M + -M) - t 2 by linarith)])
      · rw [abs_of_pos (show 0 < (s 2 : ℤ) * -(-M + -M + 2) - t 2 by linarith)]
        linear_combination h2 - 2 * hsP 2
      · rw [abs_of_neg (show (s 0 : ℤ) * -M - t 0 < 0 by linarith),
          abs_of_neg (show (s 1 : ℤ) * -M - t 1 < 0 by linarith)]
        linear_combination h + M * hsP 0 + M * hsP 1 - 2 * M * hsP 2
      · rw [abs_of_neg (show (s 0 : ℤ) * (-M + 1) - t 0 < 0 by linarith),
          abs_of_neg (show (s 1 : ℤ) * (-M + 1) - t 1 < 0 by linarith)]
        linear_combination h + h2 + (M - 1) * hsP 0 + (M - 1) * hsP 1 - 2 * M * hsP 2
  obtain ⟨hG0, hrest, h01, h01'⟩ := hG
  set x : S := Ψ (X ^ r 0) (X ^ r 1) (op 2 top (X ^ k))
  have hxr : x - (op 2 top (X ^ k)).coeff (k + G) • monomialValue Ψ r ∈ below Ψ w N := by
    have := apply_sub_mem_below (Ψ := Ψ) (a := r 0) (b := r 1)
      ((hop 2 top).natDegree_le k) (hw 2)
    have er : ![r 0, r 1, k + G] = r := by
      funext i
      fin_cases i <;> simp; omega
    rwa [show (s 2 * top - t 2 : ℤ).natAbs = G from rfl, er] at this
  have hx : x ∈ below Ψ w N := by
    have hd : ∀ i a, (op i a (X ^ r i)).natDegree ≤ r i + (s i * a - t i : ℤ).natAbs :=
      fun i a => (hop i a).natDegree_le _
    have m0 : Ψ (op 0 a (X ^ r 0)) (op 1 a (X ^ r 1)) (X ^ k) ∈ below Ψ w N := by
      refine apply_mem_below (hd 0 a) (hd 1 a) (natDegree_X_pow_le k) ?_
      push_cast at h01 ⊢
      linarith
    have m1 : Ψ (op 0 (a + 1) (X ^ r 0)) (op 1 (a + 1) (X ^ r 1)) (X ^ k) ∈ below Ψ w N := by
      refine apply_mem_below (hd 0 _) (hd 1 _) (natDegree_X_pow_le k) ?_
      push_cast at h01' ⊢
      linarith
    have m2 : Ψ (X ^ r 0) (X ^ r 1) (op 2 rest (X ^ k)) ∈ below Ψ w N := by
      refine apply_mem_below (natDegree_X_pow_le _) (natDegree_X_pow_le _)
        ((hop 2 rest).natDegree_le k) ?_
      push_cast at hrest ⊢
      linarith
    have h := hrel a a (X ^ r 0) (X ^ r 1) (X ^ k)
    rcases htop with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · refine (Submodule.smul_mem_iff_of_isUnit _ (u 3).isUnit).1 ?_
      rw [← neg_eq_of_add_eq_zero_right h]
      exact neg_mem (add_mem (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)) (smul_mem _ _ m2))
    · refine (Submodule.smul_mem_iff_of_isUnit _ (u 2).isUnit).1 ?_
      rw [show (u 2 : R) • x = -((u 0 : R) • Ψ (op 0 a (X ^ r 0)) (op 1 a (X ^ r 1)) (X ^ k) +
        (u 1 : R) • Ψ (op 0 (a + 1) (X ^ r 0)) (op 1 (a + 1) (X ^ r 1)) (X ^ k) +
        (u 3 : R) • Ψ (X ^ r 0) (X ^ r 1) (op 2 (-(a + a + 2)) (X ^ k))) from
          eq_neg_of_add_eq_zero_left (by linear_combination (norm := module) h)]
      exact neg_mem (add_mem (add_mem (smul_mem _ _ m0) (smul_mem _ _ m1)) (smul_mem _ _ m2))
  exact (Submodule.smul_mem_iff_of_isUnit _ ((hop 2 top).isUnit_coeff hG0 k)).1
    (by simpa using sub_mem hx hxr)

/-- If the products of powers span and each variable reduces above some exponent, finitely many
of them span. -/
theorem finite_of_forall_exists (hspan : span R (Set.range (monomialValue Ψ)) = ⊤)
    (hred : ∀ i, ∃ G, ∀ r : Fin 3 → ℕ, G ≤ r i → monomialValue Ψ r ∈ below Ψ w (weight w r)) :
    Module.Finite R S := by
  choose G hG using hred
  set T := {r : Fin 3 → ℕ | ∀ i, r i < G i}
  have hT : T.Finite := (Set.Finite.pi fun i => Set.finite_Iio (G i)).subset
    fun r hr i _ => hr i
  have key : ∀ N : ℕ, ∀ r, weight w r = N → monomialValue Ψ r ∈ span R (monomialValue Ψ '' T) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rintro r rfl
      by_cases hr : r ∈ T
      · exact subset_span ⟨r, hr, rfl⟩
      · obtain ⟨i, hi⟩ : ∃ i, G i ≤ r i := by simpa [T] using hr
        refine span_le.2 ?_ (hG i r hi)
        rintro _ ⟨r', hr', rfl⟩
        exact ih _ (Int.ofNat_lt.1 hr') r' rfl
  refine ⟨(hT.image (monomialValue Ψ)).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff, ← hspan, span_le]
  rintro _ ⟨r, rfl⟩
  exact key _ r rfl

end Canon.WeightReduction
