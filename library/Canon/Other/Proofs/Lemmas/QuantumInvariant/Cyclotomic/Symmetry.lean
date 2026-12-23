import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Choose

/-!
# Divisibility of the cyclotomic coefficients from the symmetry of a cut

Let `G` be a function of the colour `n` which, modulo every `{M}!`, is the value of one Laurent
polynomial both at `v ^ (2n)` and at `v ^ (2(-n-2))`. Such is the scalar of a component that has
been cut open, read at the label `0` and at the label `n + 1`. Then `G` is an integral combination
of the products `{n+1+k}_k {n}_k`, so that the coefficient of `s_k` in `[n+1] G(n)` is a multiple
of `{2k+1}_k [k+1]`.

No completion is used: for fixed `k` the factors that appear divide `{M}!` for a large `M`.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The product `{n+1+k}_k {n}_k`, symmetric under `n ↦ -n-2`. -/
def cutBasis (k n : ℕ) : R :=
  qBraceProd v ((n : ℤ) + 1 + k) k * qBraceProd v n k

/-- The value of `v ^ (2 (n + 1)) + v ^ (-2 (n + 1))`. -/
private def symmetricPoint (n : ℕ) : R := qSymmPow v (2 * ((n : ℤ) + 1))

lemma cutBasis_succ (k n : ℕ) : cutBasis v (k + 1) n = cutBasis v k n *
    (qSymmPow v (2 * ((n : ℤ) + 1)) - qSymmPow v (2 * ((k : ℤ) + 1))) := by
  rw [cutBasis, cutBasis, qBraceProd_succ', qBraceProd_succ v (n : ℤ) k]
  push_cast
  rw [show (n : ℤ) + 1 + (k + 1) - 1 = n + 1 + k by ring,
    show 2 * ((n : ℤ) + 1) = n + 1 + (k + 1) + (n - k) by ring,
    show 2 * ((k : ℤ) + 1) = n + 1 + (k + 1) - (n - k) by ring]
  rw [← qBrace_mul_qBrace]
  ring

lemma cutBasis_eq_zero_of_lt {k n : ℕ} (h : n < k) : cutBasis v k n = 0 := by
  rw [cutBasis, qBraceProd_eq_zero v (a := (n : ℤ)) h (by simp), mul_zero]

/-- `{i}` divides `{m i}`. -/
lemma qBrace_dvd_qBrace_mul (i m : ℕ) : qBrace v i ∣ qBrace v ((m * i : ℕ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.cast_add, qBrace_add]
    exact dvd_add (ih.mul_left _) (dvd_mul_left _ _)

lemma qBraceProd_self_dvd {M N : ℕ} (h : M ≤ N) : qBraceProd v M M ∣ qBraceProd v N N := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih =>
    rw [qBraceProd_succ', Nat.cast_succ, add_sub_cancel_right]
    exact ih.mul_left _

/-- A product of brackets with positive arguments divides some `{M}!`. -/
lemma exists_mul_qBraceProd_dvd {x : R} {M : ℕ} (hx : x ∣ qBraceProd v M M) {a m : ℕ}
    (hm : m ≤ a) : ∃ N, M ≤ N ∧ x * qBraceProd v a m ∣ qBraceProd v N N := by
  induction m with
  | zero => exact ⟨M, le_rfl, by rwa [qBraceProd_zero, mul_one]⟩
  | succ m ih =>
    obtain ⟨N, hN, hd⟩ := ih (by omega)
    obtain ⟨N', hN'⟩ : ∃ N', (N + 1) * (a - m) = N' + 1 :=
      ⟨(N + 1) * (a - m) - 1, by
        have : 0 < (N + 1) * (a - m) := Nat.mul_pos (by omega) (by omega)
        omega⟩
    have hle : N + 1 ≤ N' + 1 := hN' ▸ Nat.le_mul_of_pos_right _ (by omega)
    refine ⟨N' + 1, by omega, ?_⟩
    rw [qBraceProd_succ v (a : ℤ) m, ← mul_assoc, ← Nat.cast_sub (by omega : m ≤ a),
      qBraceProd_succ' v ((N' + 1 : ℕ) : ℤ) N', mul_comm (qBrace v ((N' + 1 : ℕ) : ℤ))]
    refine mul_dvd_mul ?_ (hN' ▸ qBrace_dvd_qBrace_mul v (a - m) (N + 1))
    rw [Nat.cast_succ, add_sub_cancel_right]
    exact hd.trans (qBraceProd_self_dvd v (by omega))

/-- A Laurent polynomial is `P(W + W⁻¹) + W Q(W + W⁻¹)`, also after a substitution `T = u W`. -/
private lemma exists_symmetric_decomposition (u : Rˣ) (H : R[T;T⁻¹]) :
    ∃ P Q : Polynomial R, ∀ w : Rˣ, eval₂ (RingHom.id R) (u * w) H =
      P.eval ((w : R) + ((w⁻¹ : Rˣ) : R)) + w * Q.eval ((w : R) + ((w⁻¹ : Rˣ) : R)) := by
  induction H using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, Q, hP⟩ := hp
    obtain ⟨P', Q', hP'⟩ := hq
    exact ⟨P + P', Q + Q', fun w => by
      rw [map_add, hP, hP', Polynomial.eval_add, Polynomial.eval_add]; ring⟩
  | C_mul_T m r =>
    suffices ∃ P Q : Polynomial R, ∀ w : Rˣ, ((w ^ m : Rˣ) : R) =
        P.eval ((w : R) + ((w⁻¹ : Rˣ) : R)) + w * Q.eval ((w : R) + ((w⁻¹ : Rˣ) : R)) by
      obtain ⟨P, Q, h⟩ := this
      refine ⟨Polynomial.C (r * ((u ^ m : Rˣ) : R)) * P,
        Polynomial.C (r * ((u ^ m : Rˣ) : R)) * Q, fun w => ?_⟩
      rw [eval₂_C_mul_T, RingHom.id_apply, mul_zpow, Units.val_mul, h w, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C]
      ring
    induction m using Int.induction_on with
    | zero => exact ⟨1, 0, fun w => by simp⟩
    | succ m ih =>
      obtain ⟨P, Q, h⟩ := ih
      refine ⟨-Q, P + Polynomial.X * Q, fun w => ?_⟩
      rw [zpow_add_one, Units.val_mul, h]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      linear_combination (-(Q.eval ((w : R) + ((w⁻¹ : Rˣ) : R)))) * Units.mul_inv w
    | pred m ih =>
      obtain ⟨P, Q, h⟩ := ih
      refine ⟨Polynomial.X * P + Q, -P, fun w => ?_⟩
      rw [zpow_sub_one, Units.val_mul, h]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      linear_combination (Q.eval ((w : R) + ((w⁻¹ : Rˣ) : R))) * Units.mul_inv w

/-- A polynomial in `v^(2(n+1)) + v^(-2(n+1))` is an integral combination of the symmetric
products. -/
private lemma exists_eval_symmetricPoint_eq_sum (P : Polynomial R) :
    ∃ p : ℕ → R, ∀ n : ℕ,
      P.eval (symmetricPoint v n) = ∑ i ∈ range (n + 1), p i * cutBasis v i n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨p, hp⟩ := hP
    obtain ⟨q, hq⟩ := hQ
    exact ⟨fun i => p i + q i, fun n => by
      simp only [Polynomial.eval_add, hp, hq, add_mul, sum_add_distrib]⟩
  | monomial m r =>
    suffices ∃ p : ℕ → R, ∀ n : ℕ,
        symmetricPoint v n ^ m = ∑ i ∈ range (n + 1), p i * cutBasis v i n by
      obtain ⟨p, hp⟩ := this
      exact ⟨fun i => r * p i, fun n => by
        simp only [Polynomial.eval_monomial, hp, mul_sum, mul_assoc]⟩
    induction m with
    | zero =>
      refine ⟨fun i => if i = 0 then 1 else 0, fun n => ?_⟩
      simp [cutBasis]
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨fun i => p i * qSymmPow v (2 * ((i : ℤ) + 1)) + if i = 0 then 0 else p (i - 1),
        fun n => ?_⟩
      rw [pow_succ, hp, sum_mul]
      simp only [add_mul, sum_add_distrib]
      have hshift : ∑ i ∈ range (n + 1), (if i = 0 then 0 else p (i - 1)) * cutBasis v i n =
          ∑ i ∈ range (n + 1), p i * cutBasis v (i + 1) n := by
        rw [sum_range_succ' _ n, sum_range_succ (fun i => p i * cutBasis v (i + 1) n) n,
          cutBasis_eq_zero_of_lt v (Nat.lt_succ_self n)]
        simp
      rw [hshift, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [cutBasis_succ, symmetricPoint]
      ring

/-- `[n+1] {n+1+k}_k {n}_k = {2k+1}_k [k+1] s_k(n)`. -/
lemma qNat_mul_cutBasis [IsDomain R] (h1 : qBrace v 1 ≠ 0) (k n : ℕ) :
    qNat v (n + 1) * cutBasis v k n =
      qBraceProd v (2 * k + 1 : ℕ) k * qNat v (k + 1) * cyclotomicBasis v k n := by
  refine mul_left_cancel₀ (show (v : R) - ((v⁻¹ : Rˣ) : R) ≠ 0 by simpa [qBrace] using h1) ?_
  have hn := (qBrace_natCast v (n + 1)).symm
  have hk := (qBrace_natCast v (k + 1)).symm
  have hB := qBraceProd_eq_qBinom_mul v (n + k + 1) (2 * k + 1)
  rw [show qBraceProd v ((n + k + 1 : ℕ) : ℤ) (2 * k + 1) =
      qBraceProd v ((n + k + 1 : ℕ) : ℤ) (k + (k + 1)) by congr 1; omega,
    qBraceProd_add v ((n + k + 1 : ℕ) : ℤ) k (k + 1),
    show qBraceProd v ((2 * k + 1 : ℕ) : ℤ) (2 * k + 1) =
      qBraceProd v ((2 * k + 1 : ℕ) : ℤ) (k + (k + 1)) by congr 1; omega,
    qBraceProd_add v ((2 * k + 1 : ℕ) : ℤ) k (k + 1),
    qBraceProd_succ' v _ k, qBraceProd_succ' v _ k] at hB
  push_cast at hn hk hB
  rw [show (n : ℤ) + k + 1 - k = n + 1 by ring, show 2 * (k : ℤ) + 1 - k = k + 1 by ring,
    add_sub_cancel_right, add_sub_cancel_right, show (n : ℤ) + k + 1 = n + 1 + k by ring] at hB
  rw [cutBasis, cyclotomicBasis]
  push_cast
  linear_combination (qBraceProd v ((n : ℤ) + 1 + k) k * qBraceProd v (n : ℤ) k) * hn -
    (qBraceProd v (2 * (k : ℤ) + 1) k * qBinom v (n + k + 1) (2 * k + 1) *
      qBraceProd v (k : ℤ) k) * hk + hB

variable [IsDomain R]

private lemma eq_of_sum_cutBasis_eq (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0) {d d' : ℕ → R}
    {k : ℕ} (h : ∀ n < k, ∑ i ∈ range (n + 1), d i * cutBasis v i n =
      ∑ i ∈ range (n + 1), d' i * cutBasis v i n) : ∀ i < k, d i = d' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have h' := h i hi
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun j hj => by
      rw [ih j (mem_range.1 hj) ((mem_range.1 hj).trans hi)], add_right_inj] at h'
    refine mul_right_cancel₀ ?_ h'
    have hne : ∀ a m : ℕ, m ≤ a → qBraceProd v a m ≠ 0 := fun a m hm =>
      prod_ne_zero_iff.2 fun j hj => by
        have := mem_range.1 hj
        rw [← Nat.cast_sub (by omega)]
        exact hv _ (by omega)
    rw [cutBasis, show (i : ℤ) + 1 + i = ((i + 1 + i : ℕ) : ℤ) by push_cast; ring]
    exact mul_ne_zero (hne _ _ (by omega)) (hne _ _ le_rfl)

variable {G : ℕ → R}

private lemma exists_partial (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0)
    (hG : ∀ M : ℕ, ∃ H : R[T;T⁻¹], ∀ n ≤ M,
      qBraceProd v M M ∣ G n - eval₂ (RingHom.id R) (v ^ (2 * (n : ℤ))) H ∧
      qBraceProd v M M ∣ G n - eval₂ (RingHom.id R) (v ^ (2 * (-(n : ℤ) - 2))) H) (k : ℕ) :
    ∃ d : ℕ → R, ∀ n < k, G n = ∑ i ∈ range (n + 1), d i * cutBasis v i n := by
  induction k with
  | zero => exact ⟨0, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    let Δ : ℕ → R := fun j =>
      ∏ i ∈ range j, qBrace v (2 * ((i : ℤ) + 1)) * cutBasis v i i
    have hΔ : ∀ j, ∃ M, j ≤ M ∧ Δ j ∣ qBraceProd v M M := by
      intro j
      induction j with
      | zero => exact ⟨0, le_rfl, by simp [Δ]⟩
      | succ j ihj =>
        obtain ⟨M, hM, hdvd⟩ := ihj
        obtain ⟨M₁, hM₁, h₁⟩ := exists_mul_qBraceProd_dvd v hdvd (a := 2 * (j + 1)) (m := 1)
          (by omega)
        obtain ⟨M₂, hM₂, h₂⟩ := exists_mul_qBraceProd_dvd v h₁ (a := j + 1 + j) (m := j) (by omega)
        obtain ⟨M₃, hM₃, h₃⟩ := exists_mul_qBraceProd_dvd v h₂ (a := j) (m := j) le_rfl
        refine ⟨max M₃ (j + 1), le_max_right _ _,
          dvd_trans ?_ (h₃.trans (qBraceProd_self_dvd v (le_max_left _ _)))⟩
        refine dvd_of_eq ?_
        simp only [Δ, prod_range_succ, cutBasis, qBraceProd_succ, qBraceProd_zero, one_mul,
          Nat.cast_zero, sub_zero]
        push_cast
        ring
    obtain ⟨M, hkM, hM⟩ := hΔ (k + 1)
    obtain ⟨H, hH⟩ := hG M
    obtain ⟨P, Q, hPQ⟩ := exists_symmetric_decomposition (v ^ (-2 : ℤ)) H
    obtain ⟨p, hp⟩ := exists_eval_symmetricPoint_eq_sum v P
    have hkey : ∀ n ≤ k, qBraceProd v M M ∣
        qBrace v (2 * ((n : ℤ) + 1)) *
          (G n - ∑ i ∈ range (n + 1), p i * cutBasis v i n) := by
      intro n hn
      obtain ⟨h₁, h₂⟩ := hH n (by omega)
      rw [← hp, show v ^ (2 * (n : ℤ)) = v ^ (-2 : ℤ) * v ^ (2 * ((n : ℤ) + 1)) by
        rw [← zpow_add]; congr 1; ring, hPQ] at *
      rw [show v ^ (2 * (-(n : ℤ) - 2)) = v ^ (-2 : ℤ) * v ^ (-(2 * ((n : ℤ) + 1))) by
        rw [← zpow_add]; congr 1; ring, hPQ] at h₂
      simp only [← zpow_neg, neg_neg, symmetricPoint, qSymmPow, qBrace] at h₁ h₂ ⊢
      rw [add_comm ((v ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R) _] at h₂
      have := dvd_sub (h₂.mul_left ((v ^ (2 * ((n : ℤ) + 1)) : Rˣ) : R))
        (h₁.mul_left ((v ^ (-(2 * ((n : ℤ) + 1))) : Rˣ) : R))
      convert this using 1
      ring
    have hlow : ∀ i < k, qBraceProd v M M ∣ Δ (i + 1) * (d i - p i) := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ihi =>
        intro hi
        have h := (hkey i hi.le).mul_left (Δ i)
        rw [hd i hi, ← sum_sub_distrib, sum_range_succ, mul_add, mul_add] at h
        have hrest : qBraceProd v M M ∣ Δ i * (qBrace v (2 * ((i : ℤ) + 1)) *
            ∑ j ∈ range i, (d j * cutBasis v j i - p j * cutBasis v j i)) := by
          rw [mul_sum, mul_sum]
          refine dvd_sum fun j hj => ?_
          have hji := mem_range.1 hj
          have hsub : Δ (j + 1) ∣ Δ i :=
            prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 hji)
          obtain ⟨q, hq⟩ := hsub
          rw [hq]
          exact ((ihi j hji (hji.trans hi)).mul_right
            (q * qBrace v (2 * ((i : ℤ) + 1)) * cutBasis v j i)).trans
              (dvd_of_eq (by ring))
        rw [dvd_add_right hrest] at h
        exact h.trans (dvd_of_eq (by simp only [Δ, prod_range_succ]; ring))
    have hX : qBraceProd v M M ∣ Δ k * (qBrace v (2 * ((k : ℤ) + 1)) *
        (G k - (∑ i ∈ range k, d i * cutBasis v i k) - p k * cutBasis v k k)) := by
      have h := (hkey k le_rfl).mul_left (Δ k)
      have hrest : qBraceProd v M M ∣ Δ k * (qBrace v (2 * ((k : ℤ) + 1)) *
          ∑ j ∈ range k, (d j - p j) * cutBasis v j k) := by
        rw [mul_sum, mul_sum]
        refine dvd_sum fun j hj => ?_
        obtain ⟨q, hq⟩ : Δ (j + 1) ∣ Δ k :=
          prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 (mem_range.1 hj))
        rw [hq]
        exact ((hlow j (mem_range.1 hj)).mul_right
          (q * qBrace v (2 * ((k : ℤ) + 1)) * cutBasis v j k)).trans (dvd_of_eq (by ring))
      convert dvd_sub h hrest using 1
      simp only [sub_mul, sum_sub_distrib, sum_range_succ]
      ring
    have hEne : ∀ i : ℕ, qBrace v (2 * ((i : ℤ) + 1)) * cutBasis v i i ≠ 0 := by
      intro i
      have hne : ∀ a m : ℕ, m ≤ a → qBraceProd v a m ≠ 0 := fun a m hm =>
        prod_ne_zero_iff.2 fun j hj => by
          have := mem_range.1 hj
          rw [← Nat.cast_sub (by omega)]
          exact hv _ (by omega)
      rw [cutBasis, show (i : ℤ) + 1 + i = ((i + 1 + i : ℕ) : ℤ) by push_cast; ring,
        show 2 * ((i : ℤ) + 1) = ((2 * (i + 1) : ℕ) : ℤ) by push_cast; ring]
      exact mul_ne_zero (hv _ (by omega)) (mul_ne_zero (hne _ _ (by omega)) (hne _ _ le_rfl))
    obtain ⟨c, hc⟩ : cutBasis v k k ∣
        G k - (∑ i ∈ range k, d i * cutBasis v i k) - p k * cutBasis v k k := by
      have h := hM.trans hX
      simp only [Δ, prod_range_succ] at h
      rw [mul_dvd_mul_iff_left (prod_ne_zero_iff.2 fun i _ => hEne i),
        mul_dvd_mul_iff_left (left_ne_zero_of_mul (hEne k))] at h
      exact h
    refine ⟨Function.update d k (c + p k), fun n hn => ?_⟩
    rcases (Nat.lt_succ_iff.1 hn).eq_or_lt with rfl | hn'
    · rw [sum_range_succ, Function.update_self, sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (mem_range.1 hi).ne]]
      linear_combination hc
    · rw [hd n hn']
      exact sum_congr rfl fun i hi => by
        rw [Function.update_of_ne]
        have := mem_range.1 hi
        omega

/-- If a function of the colour is, modulo every `{M}!`, one Laurent polynomial at `v ^ (2n)` and
at `v ^ (2(-n-2))`, then the coefficient of `s_k` in `[n+1] G(n)` is a multiple of
`{2k+1}_k [k+1]`. -/
theorem exists_coeff_dvd_of_symmetric (hv : ∀ i : ℕ, 0 < i → qBrace v i ≠ 0)
    (hG : ∀ M : ℕ, ∃ H : R[T;T⁻¹], ∀ n ≤ M,
      qBraceProd v M M ∣ G n - eval₂ (RingHom.id R) (v ^ (2 * (n : ℤ))) H ∧
      qBraceProd v M M ∣ G n - eval₂ (RingHom.id R) (v ^ (2 * (-(n : ℤ) - 2))) H) :
    ∃ c : ℕ → R, (∀ k, qBraceProd v (2 * k + 1 : ℕ) k * qNat v (k + 1) ∣ c k) ∧
      ∀ n, qNat v (n + 1) * G n = ∑ k ∈ range (n + 1), c k * cyclotomicBasis v k n := by
  choose f hf using exists_partial v hv hG
  refine ⟨fun k => qBraceProd v (2 * k + 1 : ℕ) k * qNat v (k + 1) * f (k + 1) k,
    fun k => dvd_mul_right _ _, fun n => ?_⟩
  have h1 : qBrace v 1 ≠ 0 := by simpa using hv 1 one_pos
  rw [hf (n + 1) n n.lt_succ_self, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [eq_of_sum_cutBasis_eq v hv (d := f (n + 1)) (d' := f (i + 1)) (k := i + 1)
    (fun m hm => (hf (n + 1) m (by omega)).symm.trans (hf (i + 1) m hm)) i i.lt_succ_self]
  linear_combination f (i + 1) i * qNat_mul_cutBasis v h1 i n

end Canon
