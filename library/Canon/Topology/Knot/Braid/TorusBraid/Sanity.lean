import Canon.Lemmas.BraidGroup.SigmaPositive
import Canon.Lemmas.BraidGroup.TorusBraid
import Canon.Topology.Knot.Braid.TorusBraid

/-!
# Tests for the torus braids of `BraidGroup`

* Values: no strand or one strand, no twist, two, three and four strands, negative numbers of
  twists.
* Properties: additivity in the number of twists, the exponent sum, the permutation (a power of
  the cyclic rotation), the central torus braids, injectivity in the number of twists.
* Braids that are not torus braids, a torus braid that is not central.
* The link with `Braid.torusBraid`, the torus braid of the braid group of Artin's presentation.
-/

namespace BraidGroup

open SigmaWord

/-- With at most one strand there is no generator, and every torus braid is trivial. -/
theorem torusBraid_eq_one_of_le_one {m : ℕ} (hm : m ≤ 1) (n : ℤ) : torusBraid m n = 1 := by
  have h : List.finRange (m - 1) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_finRange]; omega)
  rw [torusBraid, h, List.map_nil, List.prod_nil, one_zpow]

/-- The torus braid with no twist is the trivial braid. -/
theorem torusBraid_zero_twists (m : ℕ) : torusBraid m 0 = 1 :=
  zpow_zero _

/-- On two strands the torus braid with `n` twists is `σ₁ ^ n`. -/
theorem torusBraid_two_eq (n : ℤ) : torusBraid 2 n = (sigma 0 : BraidGroup 2) ^ n := by
  rw [torusBraid, show List.finRange (2 - 1) = [0] from rfl]
  simp

/-- On three strands the torus braid with `n` twists is `(σ₁ σ₂) ^ n`. -/
theorem torusBraid_three_eq (n : ℤ) :
    torusBraid 3 n = (sigma 0 * sigma 1 : BraidGroup 3) ^ n := by
  rw [torusBraid, show List.finRange (3 - 1) = [0, 1] from rfl]
  simp

/-- On four strands the torus braid with one twist is `σ₁ σ₂ σ₃`. -/
theorem torusBraid_four_one_eq :
    torusBraid 4 1 = (sigma 0 * sigma 1 * sigma 2 : BraidGroup 4) := by
  rw [torusBraid, show List.finRange (4 - 1) = [0, 1, 2] from rfl]
  simp [mul_assoc]

/-- On three strands the torus braid with `-1` twist is `σ₂⁻¹ σ₁⁻¹`. -/
theorem torusBraid_three_neg_one_eq :
    torusBraid 3 (-1) = ((sigma 1)⁻¹ * (sigma 0)⁻¹ : BraidGroup 3) := by
  rw [torusBraid_three_eq, zpow_neg_one, mul_inv_rev]

/-- The torus braid with `-n` twists is the inverse of the torus braid with `n` twists. -/
theorem torusBraid_neg_eq_inv (m : ℕ) (n : ℤ) : torusBraid m (-n) = (torusBraid m n)⁻¹ :=
  zpow_neg _ _

/-- Adding numbers of twists multiplies the torus braids. -/
theorem torusBraid_add_eq_mul (m : ℕ) (a b : ℤ) :
    torusBraid m (a + b) = torusBraid m a * torusBraid m b :=
  zpow_add _ _ _

/-- The exponent sum of the torus braid on `m` strands with `n` twists is `n * (m - 1)`. -/
theorem toAdd_exponentSum_torusBraid (m : ℕ) (n : ℤ) :
    Multiplicative.toAdd (exponentSum m (torusBraid m n)) = n * ((m - 1 : ℕ) : ℤ) := by
  rw [torusBraid, map_zpow, toAdd_zpow, toAdd_exponentSum_prod_map_sigma, List.length_finRange]
  simp

/-- The permutation of the torus braid with `n` twists is the `n`-th power of the cyclic
rotation `x ↦ x + 1`. -/
theorem toPerm_torusBraid (m : ℕ) (n : ℤ) : toPerm m (torusBraid m n) = finRotate m ^ n :=
  toPerm_torusBraid_eq m n

/-- The permutation of the torus braid with one twist on three strands is the cyclic rotation
`0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem toPerm_torusBraid_three_one_apply :
    toPerm 3 (torusBraid 3 1) 0 = 1 ∧ toPerm 3 (torusBraid 3 1) 1 = 2 ∧
      toPerm 3 (torusBraid 3 1) 2 = 0 := by
  rw [toPerm_torusBraid_eq]
  decide

/-- With at least two strands, torus braids with different numbers of twists are different. -/
theorem torusBraid_injective {m : ℕ} (hm : 2 ≤ m) : Function.Injective (torusBraid m) := by
  intro a b h
  have h1 := congrArg (fun x => Multiplicative.toAdd (exponentSum m x)) h
  simp only [toAdd_exponentSum_torusBraid] at h1
  have hpos : (0 : ℤ) < ((m - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < m - 1)
  exact mul_right_cancel₀ hpos.ne' h1

/-- A generator of the braid group on three strands is not a torus braid: the exponent sum of a
torus braid on three strands is even. -/
theorem torusBraid_three_ne_sigma (n : ℤ) (i : Fin (3 - 1)) : torusBraid 3 n ≠ sigma i := by
  intro h
  have h1 := congrArg (fun x => Multiplicative.toAdd (exponentSum 3 x)) h
  simp only [toAdd_exponentSum_torusBraid, exponentSum_sigma, toAdd_ofAdd] at h1
  have h2 : ((3 - 1 : ℕ) : ℤ) = 2 := rfl
  omega

/-- A torus braid whose number of twists is a multiple of the number of strands is central. -/
theorem torusBraid_strands_mul_mem_center (m : ℕ) (k : ℤ) :
    torusBraid m (m * k) ∈ Subgroup.center (BraidGroup m) :=
  torusBraid_mul_mem_center m k

/-- The torus braid on three strands with one twist is not central: it does not commute with
`σ₁`. -/
theorem torusBraid_three_one_notMem_center :
    torusBraid 3 1 ∉ Subgroup.center (BraidGroup 3) := by
  intro h
  have h1 := Subgroup.mem_center_iff.1 h (sigma 0)
  rw [torusBraid_three_eq, zpow_one, mul_assoc] at h1
  exact sigma_zero_mul_sigma_one_ne (mul_left_cancel h1)

/-- The isomorphism with the braid group of Artin's presentation that matches the generators
carries the torus braid to the torus braid `Braid.torusBraid`. -/
theorem artinEquiv_torusBraid_eq (m : ℕ) (n : ℤ) :
    artinEquiv m (torusBraid m n) = Braid.torusBraid m n :=
  artinEquiv_torusBraid m n

end BraidGroup
