/-
The Gauss sums behind the normalisation of the SO(3) invariant of the small quantum group of sl₂.
-/
import Canon.Lemmas.HenningsSmall.GaussSum
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep

/-!
# The values of `tr_q^ω` that normalise the SO(3) invariant

For odd `ℓ ≥ 3` and characteristic other than `2` the numbers `tr_q^ω(r^(±1))` are Gauss sums and
do not vanish, and `∑_{a, b} [2a+1] [2b+1] [(2a+1)(2b+1)]`, the value of the Hopf link, is their
product.

## Main results

* `QuantumGroup.SmallSlTwo.mul_omegaTrace_ribbonElement`,
  `QuantumGroup.SmallSlTwo.mul_omegaTrace_inverse_ribbonElement`: the values.
* `QuantumGroup.SmallSlTwo.sum_hopfLink`: the double sum.
-/

noncomputable section

open HenningsSmall

namespace QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

/-- `(q⁻¹)^x = q^(-x)`. -/
theorem rootExp_inv (hq : (q : k) ^ ℓ = 1) (x : ZMod ℓ) : rootExp q⁻¹ x = rootExp q (-x) := by
  rw [rootExp_neg hq, rootExp, rootExp, Units.val_inv_eq_inv_val, inv_pow]

/-- The quantum numbers are the same for `q` and for `q⁻¹`. -/
theorem quantumNumber_inv (hq : (q : k) ^ ℓ = 1) (x : ZMod ℓ) :
    quantumNumber q⁻¹ x = quantumNumber q x := by
  rw [quantumNumber, quantumNumber, rootExp_inv hq, rootExp_inv hq, neg_neg,
    Units.val_inv_eq_inv_val, inv_inv, ← neg_sub (rootExp q x), ← neg_sub (q : k), neg_div_neg_eq]

variable (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0)

include hζ hodd hℓ h2 in
/-- `(q - q⁻¹) ∑_{i} q^(2i(i+1)) [2i+1]² = -q^(-3/2) g` with the Gauss sum `g`, a non-zero
number. -/
theorem mul_sum_twist :
    ((q : k) - (q : k)⁻¹) * ∑ i ∈ Finset.range ((ℓ - 1) / 2),
        omegaSummand q ℓ 1 ((2 * i + 1 : ℕ) : ZMod ℓ) =
      -(gaussHalf q ℓ 1 * rootExp q (-(2 : ZMod ℓ)⁻¹ * (1 * 1) - 2 * (2 : ZMod ℓ)⁻¹)) := by
  have h := sum_omegaSummand hζ hodd hℓ (1 : ZMod ℓ)
  have e := two_mul_sum_odd hodd (omegaSummand q ℓ (1 : ZMod ℓ)) fun x => by
    simp [omegaSummand, quantumNumber_neg]
  rw [rootExp_neg hζ.pow_eq_one 1, rootExp_one hζ.pow_eq_one] at h
  rw [show omegaSummand q ℓ (1 : ZMod ℓ) 0 = 0 by simp [omegaSummand], sub_zero] at e
  refine mul_left_cancel₀ (mul_ne_zero h2 (rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ hℓ)) ?_
  linear_combination h + ((q : k) - (q : k)⁻¹) * ((q : k) - (q : k)⁻¹) * e

omit [NeZero ℓ] in
include hζ hodd in
/-- `q^(2i(i+1)) [2i+1]²` as a Gauss summand. -/
theorem omegaSummand_odd (i : ℕ) :
    omegaSummand q ℓ 1 ((2 * i + 1 : ℕ) : ZMod ℓ) =
      (q : k) ^ (2 * i * (i + 1)) * quantumNumber q ((2 * i + 1 : ℕ) : ZMod ℓ) ^ 2 := by
  rw [omegaSummand, one_mul, sq, ← mul_assoc, ← rootExp_natCast hζ.pow_eq_one]
  congr 3
  push_cast
  linear_combination (2 * (i : ZMod ℓ) * (i + 1)) * two_mul_inv (ℓ := ℓ) hodd

include hζ hodd hℓ h2 in
/-- `∑_{a, b} [2a+1] [2b+1] [(2a+1)(2b+1)] = -ℓ / (q - q⁻¹)²`. -/
theorem sum_quantumNumber_mul :
    ((q : k) - (q : k)⁻¹) * ((q : k) - (q : k)⁻¹) *
      ∑ a ∈ Finset.range ((ℓ - 1) / 2), ∑ b ∈ Finset.range ((ℓ - 1) / 2),
        quantumNumber q ((2 * a + 1 : ℕ) : ZMod ℓ) * quantumNumber q ((2 * b + 1 : ℕ) : ZMod ℓ) *
          quantumNumber q (((2 * a + 1 : ℕ) : ZMod ℓ) * ((2 * b + 1 : ℕ) : ZMod ℓ)) =
      -(ℓ : k) := by
  set d := (q : k) - (q : k)⁻¹ with hd'
  have hd : d ≠ 0 := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ hℓ
  have hq := hζ.pow_eq_one
  let f : ZMod ℓ → ZMod ℓ → k := fun x y =>
    quantumNumber q x * quantumNumber q y * quantumNumber q (x * y)
  have e1 : ∀ x : ZMod ℓ, 2 * ∑ b ∈ Finset.range ((ℓ - 1) / 2),
      f x ((2 * b + 1 : ℕ) : ZMod ℓ) = ∑ y : ZMod ℓ, f x y := fun x => by
    rw [two_mul_sum_odd hodd (f x) fun y => by simp [f, quantumNumber_neg],
      show f x 0 = 0 by simp [f], sub_zero]
  have e2 : 2 * ∑ a ∈ Finset.range ((ℓ - 1) / 2),
      ∑ y : ZMod ℓ, f ((2 * a + 1 : ℕ) : ZMod ℓ) y = ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, f x y := by
    rw [two_mul_sum_odd hodd (fun x => ∑ y : ZMod ℓ, f x y) fun x => by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [f, quantumNumber_neg], show ∑ y : ZMod ℓ, f 0 y = 0 by simp [f], sub_zero]
  have e3 : ∑ a ∈ Finset.range ((ℓ - 1) / 2), ∑ y : ZMod ℓ, f ((2 * a + 1 : ℕ) : ZMod ℓ) y =
      2 * ∑ a ∈ Finset.range ((ℓ - 1) / 2), ∑ b ∈ Finset.range ((ℓ - 1) / 2),
        f ((2 * a + 1 : ℕ) : ZMod ℓ) ((2 * b + 1 : ℕ) : ZMod ℓ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (e1 _).symm
  rw [e3] at e2
  have key : d * d * d * ∑ x : ZMod ℓ, ∑ y : ZMod ℓ, f x y = -(4 * (ℓ : k)) * d := by
    have hy : ∀ x y : ZMod ℓ, d * d * d * f x y =
        (rootExp q x - rootExp q (-x)) *
          (rootExp q (y * (1 + x)) - rootExp q (y * (1 - x)) - rootExp q (y * (x - 1)) +
            rootExp q (y * (-(1 + x)))) := by
      intro x y
      simp only [f, quantumNumber, ← hd']
      rw [show d * d * d * ((rootExp q x - rootExp q (-x)) / d *
          ((rootExp q y - rootExp q (-y)) / d) *
          ((rootExp q (x * y) - rootExp q (-(x * y))) / d)) =
        (rootExp q x - rootExp q (-x)) * ((rootExp q y - rootExp q (-y)) *
          (rootExp q (x * y) - rootExp q (-(x * y)))) by field_simp]
      simp only [mul_sub, mul_add, sub_mul, ← rootExp_add hq]
      ring_nf
    have hin : ∀ x : ZMod ℓ, d * d * d * ∑ y : ZMod ℓ, f x y =
        (if x = -1 then 2 * (ℓ : k) * (rootExp q x - rootExp q (-x)) else 0) -
          (if x = 1 then 2 * (ℓ : k) * (rootExp q x - rootExp q (-x)) else 0) := by
      intro x
      rw [Finset.mul_sum, Finset.sum_congr rfl fun y _ => hy x y, ← Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_rootExp_mul hζ, sum_rootExp_mul hζ, sum_rootExp_mul hζ, sum_rootExp_mul hζ]
      simp only [sub_eq_zero, neg_eq_zero, eq_comm (a := (1 : ZMod ℓ)) (b := x),
        add_eq_zero_iff_eq_neg']
      split_ifs <;> ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => hin x, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), neg_neg, rootExp_neg hq 1, rootExp_one hq, hd']
    ring
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) hd) ?_
  linear_combination key + d * d * d * e2

section Trace

variable {ζ : kˣ} [hodd' : Fact (Odd ℓ)] [hζ' : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

omit hodd' in
/-- `[m]` of the definition of `tr_q^ω` is the quantum number of the residue of `m`. -/
theorem balancedInt_eq_quantumNumber_natCast (hℓ : 3 ≤ ℓ) (m : ℕ) :
    balancedInt ζ (m : ℤ) = quantumNumber ζ (m : ZMod ℓ) := by
  have hq := hζ'.out.pow_eq_one
  rw [quantumNumber, eq_div_iff (rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ'.out hℓ),
    rootExp_neg hq, rootExp_natCast hq, ← Units.val_inv_eq_inv_val,
    balancedInt_natCast_mul_sub, ← inv_pow, Units.val_inv_eq_inv_val]

/-- `tr_q^ω(r)` is a multiple of a Gauss sum. -/
theorem mul_omegaTrace_ribbonElement (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0) :
    ((ζ : k) - (ζ : k)⁻¹) * omegaTrace ζ ℓ (ribbonElement ζ ℓ) =
      -(gaussHalf ζ ℓ 1 * rootExp ζ (-(2 : ZMod ℓ)⁻¹ * (1 * 1) - 2 * (2 : ZMod ℓ)⁻¹)) := by
  rw [omegaTrace_ribbonElement, ← mul_sum_twist hζ'.out hodd'.out hℓ h2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [omegaSummand_odd hζ'.out hodd'.out, ← balancedInt_eq_quantumNumber_natCast hℓ]
  push_cast
  rfl

/-- `tr_q^ω(r⁻¹)` is a multiple of the conjugate Gauss sum. -/
theorem mul_omegaTrace_inverse_ribbonElement (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0) :
    ((ζ : k) - (ζ : k)⁻¹) * omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) =
      gaussHalf ζ ℓ (-1) *
        rootExp ζ (-(-(2 : ZMod ℓ)⁻¹ * (1 * 1) - 2 * (2 : ZMod ℓ)⁻¹)) := by
  have hq := hζ'.out.pow_eq_one
  have hi : IsPrimitiveRoot ((ζ⁻¹ : kˣ) : k) ℓ := by
    rw [Units.val_inv_eq_inv_val]; exact hζ'.out.inv
  have hg : gaussHalf ζ⁻¹ ℓ 1 = gaussHalf ζ ℓ (-1) :=
    Finset.sum_congr rfl fun x _ => by rw [rootExp_inv hq]; congr 1; ring
  have h := mul_sum_twist hi hodd'.out hℓ h2
  rw [hg, rootExp_inv hq, Units.val_inv_eq_inv_val, inv_inv] at h
  rw [omegaTrace_inverse_ribbonElement,
    show ∑ i ∈ Finset.range ((ℓ - 1) / 2),
      ((ζ : k) ^ (2 * i * (i + 1)))⁻¹ * balancedInt ζ (2 * (i : ℤ) + 1) ^ 2 =
      ∑ i ∈ Finset.range ((ℓ - 1) / 2), omegaSummand ζ⁻¹ ℓ 1 ((2 * i + 1 : ℕ) : ZMod ℓ) from
    Finset.sum_congr rfl fun i _ => by
      rw [omegaSummand_odd hi hodd'.out, quantumNumber_inv hq,
        ← balancedInt_eq_quantumNumber_natCast hℓ, Units.val_inv_eq_inv_val, inv_pow]
      push_cast
      rfl]
  linear_combination -h

/-- The quantum traces of the ribbon element and of its inverse do not vanish. -/
theorem omegaTrace_ribbonElement_pm_ne_zero (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0) :
    omegaTrace ζ ℓ (ribbonElement ζ ℓ) ≠ 0 ∧
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) ≠ 0 := by
  have hg := gaussHalf_ne_zero hζ'.out hodd'.out
  constructor <;> intro h
  · have e := mul_omegaTrace_ribbonElement (ζ := ζ) hℓ h2
    rw [h, mul_zero, zero_eq_neg] at e
    exact mul_ne_zero hg.1 (rootExp_ne_zero _) e
  · have e := mul_omegaTrace_inverse_ribbonElement (ζ := ζ) hℓ h2
    rw [h, mul_zero] at e
    exact mul_ne_zero hg.2 (rootExp_ne_zero _) e.symm

/-- `∑_{a, b} [2a+1] [2b+1] [(2a+1)(2b+1)] = tr_q^ω(r⁻¹) tr_q^ω(r)`. -/
theorem sum_hopfLink (hℓ : 3 ≤ ℓ) (h2 : (2 : k) ≠ 0) :
    ∑ a ∈ Finset.range ((ℓ - 1) / 2), ∑ b ∈ Finset.range ((ℓ - 1) / 2),
        quantumNumber ζ ((2 * a + 1 : ℕ) : ZMod ℓ) * quantumNumber ζ ((2 * b + 1 : ℕ) : ZMod ℓ) *
          quantumNumber ζ (((2 * a + 1 : ℕ) : ZMod ℓ) * ((2 * b + 1 : ℕ) : ZMod ℓ)) =
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ)) *
        omegaTrace ζ ℓ (ribbonElement ζ ℓ) := by
  have hq := hζ'.out.pow_eq_one
  have hd := rootExp_sub_inv_ne_zero (ℓ := ℓ) hζ'.out hℓ
  have e1 := mul_omegaTrace_ribbonElement (ζ := ζ) hℓ h2
  have e2 := mul_omegaTrace_inverse_ribbonElement (ζ := ζ) hℓ h2
  have e3 := sum_quantumNumber_mul hζ'.out hodd'.out hℓ h2
  have e4 := gaussHalf_mul_gaussHalf_neg hζ'.out hodd'.out
  set u := -(2 : ZMod ℓ)⁻¹ * (1 * 1) - 2 * (2 : ZMod ℓ)⁻¹
  have e5 : rootExp ζ u * rootExp ζ (-u) = 1 := by
    rw [← rootExp_add hq, add_neg_cancel, rootExp_zero]
  refine mul_left_cancel₀ (mul_ne_zero hd hd) (e3.trans ?_)
  linear_combination -(((ζ : k) - (ζ : k)⁻¹) *
      omegaTrace ζ ℓ (Ring.inverse (ribbonElement ζ ℓ))) * e1 +
    (gaussHalf ζ ℓ 1 * rootExp ζ u) * e2 + gaussHalf ζ ℓ 1 * gaussHalf ζ ℓ (-1) * e5 + e4

end Trace

end QuantumGroup.SmallSlTwo

end
