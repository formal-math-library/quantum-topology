/-
The absolute values of the invariants of a two-parameter family of stars.
-/
import Canon.Lemmas.WRT.SO3Star.Density
import Canon.WRT.LarsenWang.Proofs.Value

/-!
# A dense family of absolute values

Let `{k, l} = {1, 2}` with `|s k| < |s l|`.  The stars of `i + 1` chains `[l, l⁻¹]` and `n` single
components framed `l / k` have invariants of absolute value `a β ^ (i + 1) ρ ^ n` with
`a = |s l|² / r`, `β = √r / |s l| > 1` and `ρ = |s k| / |s l| < 1`, which are multiplicatively
independent.

## Main results

* `WRT.SO3Star.exists_family_norm_value`
-/

noncomputable section

open Canon
open scoped Manifold ContDiff

namespace WRT.SO3Star

variable {r : ℕ} [Fact r.Prime] {A : ℂˣ}

theorem star_norm_identity {a S K M : ℝ} (ha : a ≠ 0) (hS : S ≠ 0) (hM : M ≠ 0) (m n : ℕ) :
    (a / S) ^ (2 + (2 * m + n)) *
        ((M / a) ^ 2 * (S * S ^ 2 / a ^ 3 / (M / a)) ^ m * (S * (K / a ^ 2) / (M / a)) ^ n) =
      M ^ 2 / S ^ 2 * (S / M) ^ m * (K / M) ^ n := by
  have h0 : (a / S) ^ 2 * (M / a) ^ 2 = M ^ 2 / S ^ 2 := by field_simp
  have h1 : (a / S) ^ 2 * (S * S ^ 2 / a ^ 3 / (M / a)) = S / M := by field_simp
  have h2 : a / S * (S * (K / a ^ 2) / (M / a)) = K / M := by field_simp
  rw [← h0, ← h1, ← h2, mul_pow, mul_pow, pow_add, pow_add, pow_mul]
  ring

variable (h5 : 5 ≤ r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r))
include h5 hA

/-- **The dense family.**  There are `a > 0`, `β > 1` and `0 < ρ < 1` without relations whose
products `a β ^ (i + 1) ρ ^ n` are absolute values of invariants of closed manifolds. -/
theorem exists_family_norm_value :
    ∃ a β ρ : ℝ, 0 < a ∧ 1 < β ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ p q : ℕ, 0 < p → 0 < q → β ^ p * ρ ^ q ≠ 1) ∧
      ∀ i n : ℕ, ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (z : ℂ),
          IsPairValue r A M oM ∅ z ∧ ‖z‖ = a * β ^ (i + 1) * ρ ^ n := by
  set hv := isPrimitiveRoot_sq hA
  have h2 : (2 : ZMod r) ≠ 0 := two_ne_zero_of_le h5
  obtain ⟨k, l, hk, hl, hlt⟩ : ∃ k l : ℤ, (k : ZMod r) ≠ 0 ∧ (l : ZMod r) ≠ 0 ∧
      ‖charSine (rootChar hv) (k : ZMod r)‖ < ‖charSine (rootChar hv) (l : ZMod r)‖ := by
    rcases lt_or_gt_of_ne (norm_charSine_one_ne_two hv h5) with h | h
    · exact ⟨1, 2, by simp, by exact_mod_cast h2, by exact_mod_cast h⟩
    · exact ⟨2, 1, by exact_mod_cast h2, by simp, by exact_mod_cast h⟩
  have h1 : 0 < ‖charSine (rootChar hv) 1‖ :=
    norm_pos_iff.2 (charSine_ne_zero hv h5 one_ne_zero)
  have hK : 0 < ‖charSine (rootChar hv) (k : ZMod r)‖ :=
    norm_pos_iff.2 (charSine_ne_zero hv h5 hk)
  have hL : 0 < ‖charSine (rootChar hv) (l : ZMod r)‖ := hK.trans hlt
  have hr : 0 < Real.sqrt r := (norm_nonneg _).trans_lt (norm_charSine_lt_sqrt hv h5 1)
  refine ⟨‖charSine (rootChar hv) (l : ZMod r)‖ ^ 2 / r,
    Real.sqrt r / ‖charSine (rootChar hv) (l : ZMod r)‖,
    ‖charSine (rootChar hv) (k : ZMod r)‖ / ‖charSine (rootChar hv) (l : ZMod r)‖,
    div_pos (pow_pos hL 2) (Nat.cast_pos.2 (by omega)),
    (one_lt_div hL).2 (norm_charSine_lt_sqrt hv h5 _), div_pos hK hL, (div_lt_one hL).2 hlt,
    fun p q hp _ => pow_mul_pow_ne_one hv h5 hl hk hp q, fun i n => ?_⟩
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective ((l : ZMod r)⁻¹)
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective ((l : ZMod r) * (k : ZMod r)⁻¹)
  have hj0 : (j : ZMod r) ≠ 0 := by rw [hj]; exact mul_ne_zero hl (inv_ne_zero hk)
  have hlj : (l : ZMod r) * (j : ZMod r)⁻¹ = k := by
    rw [hj, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  obtain ⟨M, _, _, _, _, _, _, oM, z, hz, hval⟩ :=
    exists_manifold_norm_value h5 hA (List.replicate (i + 1) [l, b] ++ List.replicate n [j])
  refine ⟨M, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, oM, z, hz, hval.trans ?_⟩
  have hlen : (List.replicate (i + 1) [l, b] ++ List.replicate n [j]).flatten.length =
      2 * (i + 1) + n := by
    simp [mul_comm]
  rw [hlen, norm_starSum (rootChar_isPrimitive hv) h2 (by rw [hb, mul_inv_cancel₀ hl]) hj0, hlj]
  have h := star_norm_identity (K := ‖charSine (rootChar hv) (k : ZMod r)‖) h1.ne' hr.ne' hL.ne'
    (i + 1) n
  rw [Real.sq_sqrt (Nat.cast_nonneg r)] at h
  exact h

end WRT.SO3Star
