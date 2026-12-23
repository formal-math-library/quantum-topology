import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Weight sums in the cyclotomic basis

For `l : ℕ` and `j : ℤ` put `e = 2j + 1 + l` and
`h_{l,j}(n) = ∑_{a+b=n} v^(e (l+b-a)) [a, l] {b+l}_l`.
Then `h_{l,j}(n) = ∑_p [j+p, p-l] {j}_(p-l) s_p(n)`, the sum over `l ≤ p ≤ n`: both sides satisfy
the same recursion in `n`, which lowers `l` and raises `j`.
-/

noncomputable section

open Finset Finset.Nat

namespace Canon

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The weight sum `h_{l,j}(n)`. -/
def cyclotomicWeightSum (l : ℕ) (j : ℤ) (n : ℕ) : R :=
  ∑ x ∈ antidiagonal n, ((v ^ ((2 * j + 1 + l) * (l + x.2 - x.1)) : Rˣ) : R) *
    qBinom v x.1 l * qBraceProd v (x.2 + l) l

/-- The coefficient of `s_p` in `h_{l,j}`. -/
def cyclotomicWeightCoeff (p l : ℕ) (j : ℤ) : R :=
  if l ≤ p then qChoose v (j + p) (p - l) * qBraceProd v j (p - l) else 0

section Convolution

variable (f f' g g' : ℕ → R) (x y : R)

/-- Convolutions of two sequences with first-order recursions satisfy a second-order one. -/
lemma sum_antidiagonal_add_two (hxy : x * y = 1) (hf : ∀ a, f (a + 1) = x * f a + f' a)
    (hf0 : f 0 = 0) (hg : ∀ b, g (b + 1) = y * g b + g' (b + 1)) (hg0 : g 0 = g' 0) (n : ℕ) :
    (∑ z ∈ antidiagonal (n + 2), f z.1 * g z.2) + ∑ z ∈ antidiagonal n, f z.1 * g z.2 =
      (x + y) * (∑ z ∈ antidiagonal (n + 1), f z.1 * g z.2) +
        ∑ z ∈ antidiagonal (n + 1), f' z.1 * g' z.2 := by
  have hF : ∀ m, ∑ z ∈ antidiagonal (m + 1), f z.1 * g z.2 =
      x * (∑ z ∈ antidiagonal m, f z.1 * g z.2) + ∑ z ∈ antidiagonal m, f' z.1 * g z.2 := by
    intro m
    rw [sum_antidiagonal_succ, hf0, zero_mul, zero_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [hf]; ring
  have hG : ∑ z ∈ antidiagonal (n + 1), f' z.1 * g z.2 =
      y * (∑ z ∈ antidiagonal n, f' z.1 * g z.2) +
        ∑ z ∈ antidiagonal (n + 1), f' z.1 * g' z.2 := by
    rw [sum_antidiagonal_succ', sum_antidiagonal_succ' (f := fun z => f' z.1 * g' z.2), hg0,
      mul_sum]
    conv_lhs => rw [sum_congr rfl fun z (_ : z ∈ antidiagonal n) => by rw [hg, mul_add]]
    rw [sum_add_distrib]
    simp only [mul_left_comm]
    ring
  linear_combination hF (n + 1) + hG - y * hF n -
    (∑ z ∈ antidiagonal n, f z.1 * g z.2) * hxy

end Convolution

/-- The raising half of a weight term. -/
private def raisePart (l : ℕ) (j : ℤ) (a : ℕ) : R :=
  ((v ^ ((2 * j + 1 + l) * (l - a)) : Rˣ) : R) * qBinom v a l

/-- The lowering half of a weight term. -/
private def lowerPart (l : ℕ) (j : ℤ) (b : ℕ) : R :=
  ((v ^ ((2 * j + 1 + l) * b) : Rˣ) : R) * qBraceProd v (b + l) l

private lemma cyclotomicWeightSum_eq (l : ℕ) (j : ℤ) (n : ℕ) : cyclotomicWeightSum v l j n =
    ∑ z ∈ antidiagonal n, raisePart v l j z.1 * lowerPart v l j z.2 := by
  refine sum_congr rfl fun z _ => ?_
  rw [raisePart, lowerPart, show (2 * j + 1 + (l : ℤ)) * (l + z.2 - z.1) =
    (2 * j + 1 + l) * (l - z.1) + (2 * j + 1 + l) * z.2 by ring, zpow_add, Units.val_mul]
  ring

private lemma raisePart_succ (l : ℕ) (j : ℤ) (a : ℕ) : raisePart v (l + 1) j (a + 1) =
    ((v ^ (-(2 * j + 1)) : Rˣ) : R) * raisePart v (l + 1) j a + raisePart v l (j + 1) a := by
  simp only [raisePart, qBinom_succ_succ, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  push_cast
  ring_nf

private lemma lowerPart_succ (l : ℕ) (j : ℤ) (b : ℕ) : lowerPart v (l + 1) j (b + 1) =
    ((v ^ (2 * j + 1) : Rˣ) : R) * lowerPart v (l + 1) j b +
      qBrace v ((l : ℤ) + 1) * lowerPart v l (j + 1) (b + 1) := by
  have h := qBrace_add v ((l : ℤ) + 1) ((b : ℤ) + 1)
  simp only [lowerPart]
  rw [qBraceProd_succ', qBraceProd_succ]
  push_cast
  rw [show (b : ℤ) + 1 + (l + 1) - 1 = b + 1 + l by ring,
    show (b : ℤ) + (l + 1) - (l : ℤ) = b + 1 by ring,
    show (b : ℤ) + 1 + (l + 1) = l + 1 + (b + 1) by ring, h,
    show (b : ℤ) + (l + 1) = b + 1 + l by ring]
  simp only [add_mul, mul_add, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  have e : ∀ (s : ℤ) (A B : R), ((v ^ s : Rˣ) : R) * A * B = ((v ^ s : Rˣ) : R) * B * A :=
    fun s A B => by ring
  rw [e, e]
  ring_nf

lemma cyclotomicWeightSum_zero_left (j : ℤ) (n : ℕ) : cyclotomicWeightSum v 0 j n =
    ∑ x ∈ antidiagonal n, ((v ^ ((2 * j + 1) * ((x.2 : ℤ) - x.1)) : Rˣ) : R) :=
  sum_congr rfl fun x _ => by simp

lemma cyclotomicWeightSum_zero_right (l : ℕ) (j : ℤ) :
    cyclotomicWeightSum v l j 0 = if l = 0 then 1 else 0 := by
  rcases l with _ | l
  · simp [cyclotomicWeightSum]
  · simp [cyclotomicWeightSum, qBinom_zero_succ]

lemma cyclotomicWeightSum_one (l : ℕ) (j : ℤ) :
    cyclotomicWeightSum v l j 1 = qSymmPow v (2 * j + 1) * cyclotomicWeightSum v l j 0 +
      qBrace v l * cyclotomicWeightSum v (l - 1) (j + 1) 0 := by
  rcases l with _ | l
  · simp [cyclotomicWeightSum_zero_left, qSymmPow, sum_antidiagonal_succ, add_comm]
  · simp only [cyclotomicWeightSum_eq, Nat.add_sub_cancel, sum_antidiagonal_succ, zero_add,
      antidiagonal_zero, sum_singleton]
    have h0 : ∀ b, lowerPart v (l + 1) j b * raisePart v (l + 1) j 0 = 0 := fun b => by
      simp [raisePart, qBinom_zero_succ]
    have hg : lowerPart v (l + 1) j 0 = qBrace v ((l : ℤ) + 1) * lowerPart v l (j + 1) 0 := by
      simp [lowerPart, qBraceProd_succ']
    rw [mul_comm (raisePart v (l + 1) j 0), h0, mul_comm (raisePart v (l + 1) j 0), h0,
      raisePart_succ, hg]
    have h00 : raisePart v (l + 1) j 0 = 0 := by simp [raisePart, qBinom_zero_succ]
    rw [h00]
    push_cast
    ring

lemma cyclotomicWeightSum_add_two (l : ℕ) (j : ℤ) (n : ℕ) :
    cyclotomicWeightSum v l j (n + 2) + cyclotomicWeightSum v l j n =
      qSymmPow v (2 * j + 1) * cyclotomicWeightSum v l j (n + 1) +
        qBrace v l * cyclotomicWeightSum v (l - 1) (j + 1) (n + 1) := by
  rcases l with _ | l
  · rw [Nat.cast_zero, qBrace_zero, zero_mul, add_zero]
    simp only [cyclotomicWeightSum_zero_left, qSymmPow]
    have key : ∀ m : ℕ,
        ∑ x ∈ antidiagonal (m + 1), ((v ^ ((2 * j + 1) * ((x.2 : ℤ) - x.1)) : Rˣ) : R) =
          ((v ^ ((2 * j + 1) * ((m : ℤ) + 1)) : Rˣ) : R) + ((v ^ (-(2 * j + 1)) : Rˣ) : R) *
            ∑ x ∈ antidiagonal m, ((v ^ ((2 * j + 1) * ((x.2 : ℤ) - x.1)) : Rˣ) : R) := by
      intro m
      rw [sum_antidiagonal_succ, mul_sum]
      refine congrArg₂ (· + ·) (by push_cast; ring_nf) (sum_congr rfl fun x _ => ?_)
      rw [← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
    have e₁ : ((v ^ (2 * j + 1) : Rˣ) : R) * ((v ^ ((2 * j + 1) * ((n : ℤ) + 1)) : Rˣ) : R) =
        ((v ^ ((2 * j + 1) * (((n + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add]; push_cast; ring_nf
    have e₂ : ((v ^ (2 * j + 1) : Rˣ) : R) * ((v ^ (-(2 * j + 1)) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    linear_combination key (n + 1) - ((v ^ (2 * j + 1) : Rˣ) : R) * key n - e₁ -
      (∑ x ∈ antidiagonal n, ((v ^ ((2 * j + 1) * ((x.2 : ℤ) - x.1)) : Rˣ) : R)) * e₂
  · have h := sum_antidiagonal_add_two (raisePart v (l + 1) j) (raisePart v l (j + 1))
      (lowerPart v (l + 1) j) (fun b => qBrace v ((l : ℤ) + 1) * lowerPart v l (j + 1) b)
      ((v ^ (-(2 * j + 1)) : Rˣ) : R) ((v ^ (2 * j + 1) : Rˣ) : R)
      (by rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one])
      (raisePart_succ v l j) (by simp [raisePart, qBinom_zero_succ]) (lowerPart_succ v l j)
      (by simp [lowerPart, qBraceProd_succ']) n
    simp only [cyclotomicWeightSum_eq, Nat.add_sub_cancel, qSymmPow]
    rw [h, mul_sum (a := qBrace v ((l + 1 : ℕ) : ℤ)), add_comm ((v ^ (2 * j + 1) : Rˣ) : R)]
    push_cast
    simp only [mul_left_comm]

/-- The recursion of the coefficients. -/
lemma cyclotomicWeightCoeff_succ (p l : ℕ) (j : ℤ) :
    qSymmPow v (2 * (p : ℤ) + 1) * cyclotomicWeightCoeff v p l j +
        qBrace v ((p : ℤ) + 1) * cyclotomicWeightCoeff v (p + 1) l j =
      qSymmPow v (2 * j + 1) * cyclotomicWeightCoeff v p l j +
        qBrace v l * cyclotomicWeightCoeff v p (l - 1) (j + 1) := by
  rcases le_or_gt l p with hl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hW : ∀ i : ℤ, qBrace v l * cyclotomicWeightCoeff v (l + k) (l - 1) i =
        qBrace v l * (qChoose v (i + (l + k : ℕ)) (k + 1) * qBraceProd v i (k + 1)) := by
      intro i
      rcases l with _ | l
      · simp
      · rw [cyclotomicWeightCoeff, if_pos (by omega), show l + 1 + k - (l + 1 - 1) = k + 1 by omega]
    rw [hW, cyclotomicWeightCoeff, cyclotomicWeightCoeff, if_pos hl, if_pos (by omega),
      show l + k - l = k by omega, show l + k + 1 - l = k + 1 by omega,
      qBraceProd_succ v j k, qBraceProd_succ' v (j + 1) k, add_sub_cancel_right]
    push_cast
    have hA := qBrace_mul_qChoose_succ v (j + ((l : ℤ) + k)) k
    have hB := qBrace_mul_qBrace v (j - ((l : ℤ) + k)) (j + ((l : ℤ) + k) + 1)
    rw [show j - ((l : ℤ) + k) + (j + ((l : ℤ) + k) + 1) = 2 * j + 1 by ring,
      show j - ((l : ℤ) + k) - (j + ((l : ℤ) + k) + 1) = -(2 * ((l : ℤ) + k) + 1) by ring] at hB
    have hC : qSymmPow v (-(2 * ((l : ℤ) + k) + 1)) = qSymmPow v (2 * ((l : ℤ) + k) + 1) := by
      simp only [qSymmPow, neg_neg]; ring
    have hD : qBrace v ((l : ℤ) + k + 1) * qBrace v (j - k) -
        qBrace v l * qBrace v (j + 1) - qBrace v (j - ((l : ℤ) + k)) * qBrace v ((k : ℤ) + 1) =
          0 := by
      simp only [qBrace_mul_qBrace, qSymmPow]
      ring_nf
    rw [show j + ((l : ℤ) + k + 1) = j + ((l : ℤ) + k) + 1 by ring,
      show j + 1 + ((l : ℤ) + k) = j + ((l : ℤ) + k) + 1 by ring]
    linear_combination qChoose v (j + ((l : ℤ) + k) + 1) (k + 1) * qBraceProd v j k * hD +
      qBrace v (j - ((l : ℤ) + k)) * qBraceProd v j k * hA +
      qChoose v (j + ((l : ℤ) + k)) k * qBraceProd v j k * (hB - hC)
  · rcases (Nat.succ_le_of_lt hl).eq_or_lt with rfl | hl'
    · simp [cyclotomicWeightCoeff]
    · simp [cyclotomicWeightCoeff, show ¬ l ≤ p by omega, show ¬ l ≤ p + 1 by omega,
        show ¬ l - 1 ≤ p by omega]

/-- The expansion of the weight sums in the cyclotomic basis. -/
theorem cyclotomicWeightSum_eq_sum (l : ℕ) (j : ℤ) (n : ℕ) : cyclotomicWeightSum v l j n =
    ∑ p ∈ range (n + 1), cyclotomicWeightCoeff v p l j * cyclotomicBasis v p n := by
  induction n using Nat.strong_induction_on generalizing l j with
  | _ n ih =>
    match n with
    | 0 =>
      rw [cyclotomicWeightSum_zero_right, sum_range_one, cyclotomicBasis_zero_zero, mul_one]
      rcases l with _ | l <;> simp [cyclotomicWeightCoeff]
    | 1 =>
      have h := cyclotomicWeightCoeff_succ v 0 l j
      rw [cyclotomicWeightSum_one, ih 0 one_pos, ih 0 one_pos]
      simp only [zero_add, sum_range_succ, range_zero, sum_empty, cyclotomicBasis_self,
        cyclotomicBasis_zero_one]
      simp only [Nat.cast_zero, mul_zero, zero_add] at h
      simp only [qBraceProd_succ, qBraceProd_zero, Nat.cast_zero, Nat.cast_one, sub_zero, one_mul]
      linear_combination -h
    | m + 2 =>
      have h := cyclotomicWeightSum_add_two v l j m
      rw [ih (m + 1) (by omega), ih (m + 1) (by omega), ih m (by omega), mul_sum, mul_sum,
        ← sum_add_distrib] at h
      have ext : ∑ p ∈ range (m + 1), cyclotomicWeightCoeff v p l j * cyclotomicBasis v p m =
          ∑ p ∈ range (m + 3), cyclotomicWeightCoeff v p l j * cyclotomicBasis v p m := by
        simp [sum_range_succ _ (m + 2), sum_range_succ _ (m + 1),
          cyclotomicBasis_eq_zero_of_lt]
      have key : ∑ p ∈ range (m + 3), cyclotomicWeightCoeff v p l j *
          (cyclotomicBasis v p (m + 2) + cyclotomicBasis v p m) =
          ∑ p ∈ range (m + 2), (qSymmPow v (2 * j + 1) *
            (cyclotomicWeightCoeff v p l j * cyclotomicBasis v p (m + 1)) +
            qBrace v l * (cyclotomicWeightCoeff v p (l - 1) (j + 1) *
              cyclotomicBasis v p (m + 1))) := by
        calc
          _ = (∑ p ∈ range (m + 3), qSymmPow v (2 * (p : ℤ) + 1) *
                cyclotomicWeightCoeff v p l j * cyclotomicBasis v p (m + 1)) +
              ∑ p ∈ range (m + 2), qBrace v ((p : ℤ) + 1) *
                cyclotomicWeightCoeff v (p + 1) l j * cyclotomicBasis v p (m + 1) := by
            rw [sum_range_succ' _ (m + 2), sum_range_succ' _ (m + 2), cyclotomicBasis_zero_add_two,
              Nat.cast_zero, mul_zero, zero_add, add_right_comm, ← sum_add_distrib]
            refine congrArg₂ (· + ·) (sum_congr rfl fun p _ => ?_) (by ring)
            rw [cyclotomicBasis_succ_add_two]
            push_cast
            ring_nf
          _ = _ := by
            rw [sum_range_succ _ (m + 2), cyclotomicBasis_eq_zero_of_lt v (Nat.lt_succ_self _),
              mul_zero, add_zero, ← sum_add_distrib]
            refine sum_congr rfl fun p _ => ?_
            rw [← add_mul, cyclotomicWeightCoeff_succ]
            ring
      simp only [mul_add, sum_add_distrib] at key h
      linear_combination h - ext - key

end Canon
