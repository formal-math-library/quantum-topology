import Canon.Lemmas.Cluster.PathOrdered
import Canon.Published3.Cluster.RankTwoMatrix
import Canon.Published3.Cluster.WallDerivation
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic

/-!
# Tests for the log derivations of a seed

The derivations are computed on monomials, with the exponent map and the pairing of the walls of the
library. Their bracket is `{n', n}` times the derivation of the sum; so the derivations of the
multiples of one element commute.
-/

namespace Published3.Cluster.WallDerivation.Sanity

open _root_.Cluster AddMonoidAlgebra Matrix

variable {ι : Type*} {ex : Finset ι} {k : Type*} [CommRing k] {B : Matrix ι ex ℤ}

/-- Property. The derivation on monomials: `z ^ m` is sent to `⟨n, m⟩ z ^ (m + p*(n))`. -/
theorem wallDerivation_single (n : ex → ℤ) (m : ι → ℤ) (c : k) :
    wallDerivation k B n (single m c) = single (m + B *ᵥ n) ((∑ j, n j * m j : ℤ) * c) := by
  rw [wallDerivation, Derivation.smul_apply, eulerDerivation_single, smul_eq_mul, single_mul_single,
    one_mul, add_comm]
  simp

/-- Property. For `n` in `N⁺` the exponent and the pairing are those of the walls with the normal
`n` of the scattering diagrams of the library. -/
theorem wallDerivation_natCast [Fintype ι] (n : ex →₀ ℕ) (m : ι → ℤ) :
    wallDerivation k B (fun j => n j) (single m 1) =
      single (m + wallExponent B n) (wallHeight n m : k) := by
  rw [wallDerivation_single, mul_one, wallHeight, dotProduct_wallNormal_eq]
  simp only [mul_comm]
  rfl

/-- Property. The values `{n', n} = ⟨n, p*(n')⟩` form a skew-symmetric form. -/
theorem form_skew (hB : ∀ i j : ex, B i j = -B j i) (n n' : ex → ℤ) :
    ∑ j, n' j * (B *ᵥ n) j = -∑ j, n j * (B *ᵥ n') j := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hB j i]; ring

/-- Property. The bracket of two of the derivations is `{n', n}` times the derivation of the sum. -/
theorem lie_wallDerivation (hB : ∀ i j : ex, B i j = -B j i) (n n' : ex → ℤ) :
    ⁅wallDerivation k B n, wallDerivation k B n'⁆ =
      (∑ j, n j * (B *ᵥ n') j : ℤ) • wallDerivation k B (n + n') := by
  refine Derivation.ext fun a => ?_
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | single m c =>
    rw [Derivation.commutator_apply, Derivation.smul_apply, wallDerivation_single,
      wallDerivation_single, wallDerivation_single, wallDerivation_single, wallDerivation_single,
      ← Int.cast_smul_eq_zsmul k, smul_single', mulVec_add, add_right_comm m, ← add_assoc,
      ← single_sub]
    congr 1
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, form_skew hB n n']
    push_cast
    ring

/-- Property. The derivations of the multiples of one element commute. -/
theorem lie_wallDerivation_smul (hB : ∀ i j : ex, B i j = -B j i) (n : ex → ℤ) (a b : ℤ) :
    ⁅wallDerivation k B (a • n), wallDerivation k B (b • n)⁆ = 0 := by
  have h0 := form_skew hB n n
  have h : ∑ j, (a • n) j * (B *ᵥ (b • n)) j = a * b * ∑ j, n j * (B *ᵥ n) j := by
    rw [Finset.mul_sum, mulVec_smul]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [lie_wallDerivation hB, h, show ∑ j, n j * (B *ᵥ n) j = 0 by omega, mul_zero, zero_smul]

/-- Value. In type `A₂`, with the exponents `p*(e₀) = (0, 1)` and `p*(e₁) = (-1, 0)`: the derivation
of `e₀ + 2 e₁` sends `x₀ x₁ ^ 2` to `5 x₀⁻¹ x₁ ^ 3`. -/
theorem a2_value : wallDerivation (ex := Finset.univ) ℤ
    ((rankTwoMatrix 1 1 1).submatrix id fun j => j.1) (fun j => ![1, 2] j.1) (single ![1, 2] 1) =
      single ![-1, 3] 5 := by
  rw [wallDerivation_single]
  exact congrArg₂ AddMonoidAlgebra.single (by decide) (by decide)

end Published3.Cluster.WallDerivation.Sanity
