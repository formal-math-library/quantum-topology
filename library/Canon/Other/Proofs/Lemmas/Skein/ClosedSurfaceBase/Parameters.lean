import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The parameters of the Chebyshev–Frobenius homomorphism

For a root of unity `ζ` of order not divisible by `4`, with `N` the order of `ζ⁴`: `N` is odd,
`ζ ^ (2 N) = 1` and `ε = ζ ^ (N²)` is a square root of one, equal to `1` exactly when the order of
`ζ` is odd.
-/

namespace Canon

variable {G : Type*} [Monoid G] {ζ : G}

/-- If the order of `ζ` is not divisible by `4`, the order `N` of `ζ⁴` is odd, and the order of `ζ`
is `N` or `2 N`, according to its parity. -/
theorem orderOf_eq_or_eq_two_mul (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ) :
    Odd (orderOf (ζ ^ 4)) ∧ (Odd (orderOf ζ) ∧ orderOf ζ = orderOf (ζ ^ 4) ∨
      Even (orderOf ζ) ∧ orderOf ζ = 2 * orderOf (ζ ^ 4)) := by
  have hn := hζ.orderOf_pos
  rw [hζ.orderOf_pow ζ 4]
  rcases Nat.even_or_odd (orderOf ζ) with ⟨m, hm⟩ | h
  · have hm' : Odd m := by
      rcases Nat.even_or_odd m with ⟨j, hj⟩ | h
      · exact absurd ⟨j, by omega⟩ h4
      · exact h
    have hg : Nat.gcd (orderOf ζ) 4 = 2 := by
      rw [hm, ← two_mul, show (4 : ℕ) = 2 * 2 from rfl, Nat.gcd_mul_left]
      rw [Nat.Coprime.gcd_eq_one (Nat.coprime_two_right.2 hm'), mul_one]
    rw [hg, show orderOf ζ / 2 = m by omega]
    exact ⟨hm', Or.inr ⟨⟨m, hm⟩, by omega⟩⟩
  · have hg : Nat.gcd (orderOf ζ) 4 = 1 :=
      Nat.Coprime.pow_right 2 (Nat.coprime_two_right.2 h)
    rw [hg, Nat.div_one]
    exact ⟨h, Or.inl ⟨h, rfl⟩⟩

/-- If the order of `ζ` is not divisible by `4`, then `ζ ^ (2 N) = 1`, `N` the order of `ζ⁴`. -/
theorem pow_two_mul_orderOf_pow_four (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ) :
    ζ ^ (2 * orderOf (ζ ^ 4)) = 1 := by
  refine orderOf_dvd_iff_pow_eq_one.1 ?_
  obtain ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ := orderOf_eq_or_eq_two_mul hζ h4 <;> rw [h]
  exact Dvd.intro_left 2 rfl

/-- Whatever the order of `ζ`, the fourth power has a primitive root of that order as value. -/
theorem isPrimitiveRoot_pow_four_orderOf {ζ : ℂˣ} :
    IsPrimitiveRoot ((ζ : ℂ) ^ 4) (orderOf (ζ ^ 4)) := by
  have h := (IsPrimitiveRoot.orderOf (ζ ^ 4)).map_of_injective (f := Units.coeHom ℂ)
    Units.val_injective
  simpa using h

/-- For a root of unity of order not divisible by `4` the parameter `ε = ζ ^ (N²)` is `1` when the
order of `ζ` is odd and `-1` when it is even. -/
theorem pow_sq_orderOf_pow_four {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ) :
    ζ ^ (orderOf (ζ ^ 4) ^ 2) = if Odd (orderOf ζ) then 1 else -1 := by
  obtain ⟨hN, ⟨ho, h⟩ | ⟨he, h⟩⟩ := orderOf_eq_or_eq_two_mul hζ h4
  · rw [if_pos ho, sq, pow_mul]
    conv_lhs => enter [1, 2]; rw [← h]
    rw [pow_orderOf_eq_one, one_pow]
  · rw [if_neg (Nat.not_odd_iff_even.2 he), sq, pow_mul]
    have hhalf : ζ ^ orderOf (ζ ^ 4) = -1 := by
      have h2 : (ζ ^ orderOf (ζ ^ 4)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm]; exact pow_two_mul_orderOf_pow_four hζ h4
      refine (Units.eq_or_eq_neg_of_sq_eq_sq (ζ ^ orderOf (ζ ^ 4)) 1
        (by rw [h2, one_pow])).resolve_left fun h1 => ?_
      have := orderOf_dvd_of_pow_eq_one h1
      rw [h] at this
      have := Nat.le_of_dvd hN.pos this
      have := hN.pos
      omega
    rw [hhalf, hN.neg_one_pow]

/-- For a root of unity of order not divisible by `4`, `ε = ζ ^ (N²)` is `1` or `-1`. -/
theorem pow_sq_orderOf_pow_four_eq_or {ζ : ℂˣ} (hζ : IsOfFinOrder ζ) (h4 : ¬4 ∣ orderOf ζ) :
    ζ ^ (orderOf (ζ ^ 4) ^ 2) = 1 ∨ ζ ^ (orderOf (ζ ^ 4) ^ 2) = -1 := by
  rw [pow_sq_orderOf_pow_four hζ h4]
  split_ifs <;> simp

/-- For `ζ` of odd order `ℓ`, the order of `ζ⁴` is `ℓ` and `ζ ^ (ℓ²) = 1`. -/
theorem orderOf_pow_four_eq_and_pow_sq {ℓ : ℕ} (hℓ : Odd ℓ) (hζ : orderOf ζ = ℓ) :
    orderOf (ζ ^ 4) = ℓ ∧ ζ ^ (ℓ ^ 2) = 1 :=
  ⟨by rw [(Nat.Coprime.orderOf_pow (hζ ▸ (Nat.coprime_two_right.2 hℓ).pow_right 2)), hζ],
    by rw [sq, pow_mul, ← hζ, pow_orderOf_eq_one, one_pow]⟩

end Canon
