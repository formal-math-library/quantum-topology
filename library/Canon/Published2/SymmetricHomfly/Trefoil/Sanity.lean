import Canon.Models.StatementNotions.TrefoilInvariants
import Canon.Published2.SymmetricHomfly.Recursion.Sanity
import Canon.Published2.SymmetricHomfly.Trefoil

/-!
# Tests for the symmetrically coloured HOMFLY-PT invariants of the trefoil

The closed formula gives the invariants of the right-handed trefoil in space and of no other kind,
its values in the colours `S^0` and `S^1`, and the recursion that it satisfies.
-/

namespace Published2.SymmetricHomflyTrefoilTests

open Homfly SymmetricHomfly Finset

section Sum

variable {K : Type*} [Field K]

/-- The Gaussian binomial as a quotient of `q`-Pochhammer symbols. -/
noncomputable def gauss (x : K) (r k : ℕ) : K :=
  Ring.qPochhammer x x r / (Ring.qPochhammer x x k * Ring.qPochhammer x x (r - k))

variable {x : K} (h1 : ∀ n : ℕ, x ^ (n + 1) ≠ 1)

include h1

/-- The denominators do not vanish. -/
theorem qPochhammer_ne_zero (n : ℕ) : Ring.qPochhammer x x n ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun h => h1 j (by rw [pow_succ', ← h])

/-- The extreme Gaussian binomials. -/
theorem gauss_self (r : ℕ) : gauss x r r = 1 ∧ gauss x r 0 = 1 := by
  have h := qPochhammer_ne_zero h1 r
  have h0 : Ring.qPochhammer x x 0 = 1 := prod_range_zero _
  constructor <;> simp [gauss, h0, h]

/-- The rule of Pascal. -/
theorem gauss_succ {r k : ℕ} (hk : k < r) :
    gauss x (r + 1) (k + 1) = gauss x r (k + 1) + x ^ (r - k) * gauss x r k := by
  obtain ⟨m, rfl⟩ : ∃ m, r = k + 1 + m := ⟨r - (k + 1), by omega⟩
  have e1 : k + 1 + m + 1 - (k + 1) = m + 1 := by omega
  have e2 : k + 1 + m - (k + 1) = m := by omega
  have e3 : k + 1 + m - k = m + 1 := by omega
  have hs (n : ℕ) : Ring.qPochhammer x x (n + 1) = Ring.qPochhammer x x n * (1 - x * x ^ n) :=
    prod_range_succ _ _
  have hn (n : ℕ) : 1 - x * x ^ n ≠ 0 := sub_ne_zero.2 fun h => h1 n (by rw [pow_succ', ← h])
  have h2 := qPochhammer_ne_zero h1 k
  have h3 := qPochhammer_ne_zero h1 m
  have h4 := hn k
  have h5 := hn m
  rw [gauss, gauss, gauss, e1, e2, e3, hs (k + 1 + m), hs k, hs m]
  field_simp
  ring

/-- The sum `∑_k [r; k] w ^ k (-Z; x)_k` has the recursion that removes the last of `r` places. -/
theorem sum_eq_trefoilSum (hx : x ≠ 0) (Z : K) (r : ℕ) (w : K) :
    ∑ k ∈ range (r + 1), gauss x r k * w ^ k * Ring.qPochhammer (-Z) x k =
      StatementNotions.trefoilSum Z x r w := by
  induction r generalizing w with
  | zero => simp [gauss, StatementNotions.trefoilSum, Ring.qPochhammer]
  | succ r ih =>
    have h2 : ∑ k ∈ range (r + 2), gauss x (r + 1) k * w ^ k * Ring.qPochhammer (-Z) x k =
        ∑ k ∈ range (r + 1), gauss x r k * w ^ k * Ring.qPochhammer (-Z) x k +
          ∑ k ∈ range (r + 1), x ^ (r - k) * gauss x r k * w ^ (k + 1) *
            Ring.qPochhammer (-Z) x (k + 1) := by
      rw [sum_range_succ', sum_range_succ, sum_range_succ' (n := r), (gauss_self h1 _).2,
        (gauss_self h1 _).2, (gauss_self h1 _).1, sum_range_succ (n := r), (gauss_self h1 _).1,
        sum_congr rfl fun k hk => by rw [gauss_succ h1 (mem_range.1 hk)]]
      simp only [add_mul, sum_add_distrib, Nat.sub_self, pow_zero]
      ring
    rw [h2, StatementNotions.trefoilSum, ← ih, ← ih, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have h3 : x ^ r = x ^ (r - k) * x ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hk))]
    rw [show Ring.qPochhammer (-Z) x (k + 1) = Ring.qPochhammer (-Z) x k * (1 - -Z * x ^ k) from
      prod_range_succ _ _, h3, div_pow]
    field_simp
    ring

end Sum

/-- The closed formula without the factor of the unknot. -/
theorem trefoilValue_eq :
    trefoilValue = fun r => StatementNotions.trefoilReduced r * symmetricUnknotValue r := by
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  have h1 (n : ℕ) : (((AQField.q : AQField) ^ 2)⁻¹) ^ (n + 1) ≠ 1 := fun h2 =>
    StatementNotions.q_pow_ne_one (m := 2 * (n + 1)) (by omega) (by
      rwa [inv_pow, inv_eq_one, ← pow_mul] at h2)
  funext r
  rw [trefoilValue, StatementNotions.trefoilReduced, ← sum_eq_trefoilSum h1 (by simp [hq]),
    inv_div_inv, neg_neg, mul_comm]
  simp only [gauss, ← pow_mul, mul_comm (r + 1)]

/-- Link. The closed formula gives the invariants of the right-handed trefoil in space, which are
values of satellites in the skein of space, and no other sequence does. -/
theorem isSymmetricColouredHomfly_iff {P : ℕ → AQField} :
    IsSymmetricColouredHomfly Knot.rightTrefoil P ↔ P = trefoilValue := by
  have h : IsSymmetricColouredHomfly Knot.rightTrefoil trefoilValue :=
    trefoilValue_eq ▸ StatementNotions.isReducedSymmetricColouredHomfly_rightTrefoil
  exact ⟨fun h' => SymmetricColouredSanity.unique_knot _ h' h, fun h' => h' ▸ h⟩

/-- Non-example. They are not the invariants of the left-handed trefoil. -/
theorem not_isSymmetricColouredHomfly_leftTrefoil :
    ¬ IsSymmetricColouredHomfly Knot.leftTrefoil trefoilValue := by
  rw [trefoilValue_eq]
  exact fun h => (SymmetricColouredSanity.trefoils_reduced_colour_one
    StatementNotions.isReducedSymmetricColouredHomfly_rightTrefoil h).2.2 rfl

/-- Value. The colour `S^0` gives `1`. -/
theorem trefoilValue_zero : trefoilValue 0 = 1 := by
  simp [trefoilValue, symmetricUnknotValue, Ring.qPochhammer]

/-- Value. The colour `S^1` gives the HOMFLY-PT polynomial `a⁻² (q² + q⁻²) - a⁻⁴` of the trefoil
times the value of the unknot. -/
theorem trefoilValue_one : trefoilValue 1 = symmetricUnknotValue 1 *
    (((AQField.q : AQField) ^ 2 + ((AQField.q : AQField) ^ 2)⁻¹) / (AQField.a : AQField) ^ 2 -
      1 / (AQField.a : AQField) ^ 4) := by
  rw [trefoilValue_eq, mul_comm (symmetricUnknotValue 1)]
  exact congrArg (· * symmetricUnknotValue 1)
    (SymmetricColouredSanity.rightTrefoil_reduced_colour_one
      StatementNotions.isReducedSymmetricColouredHomfly_rightTrefoil)

/-- Link. The recursion of the right-handed trefoil kills the sequence. -/
theorem isRecursion_trefoilRecursion :
    QHolonomic.IsRecursion ((AQField.q : AQField) ^ 2) trefoilValue
      (trefoilRecursion (AQField.a : AQField) AQField.q) :=
  SymmetricHomflyTests.isRecursion_trefoilRecursion (isSymmetricColouredHomfly_iff.2 rfl)

end Published2.SymmetricHomflyTrefoilTests
