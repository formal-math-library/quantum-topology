import Canon.RingTheory.OreCondition
import Canon.Skein.Stated.Reduced
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.OreLocalization.Ring

namespace Submonoid.OreCondition.Tests

open Matrix

/-- A submonoid whose elements commute with everything satisfies the Ore condition, with
`b₁ = b` and `s₁ = s`. -/
theorem of_commute {M : Type*} [Monoid M] (S : Submonoid M) (h : ∀ (b : M) (s : S), Commute b s) :
    S.OreCondition :=
  fun b s => ⟨b, s, (h b s).eq⟩

/-- A submonoid of units satisfies the Ore condition, with `s₁ = 1` and `b₁ = s⁻¹ * b`. -/
theorem of_isUnit {M : Type*} [Monoid M] (S : Submonoid M) (h : ∀ s : S, IsUnit (s : M)) :
    S.OreCondition := by
  intro b s
  obtain ⟨u, hu⟩ := h s
  exact ⟨↑u⁻¹ * b, 1, by rw [← hu, Submonoid.coe_one, mul_one, Units.mul_inv_cancel_left]⟩

/-- Example in a ring that is not commutative: the powers of the scalar matrix `2` in the ring of
`2 × 2` integer matrices. -/
theorem powers_two_matrix : (Submonoid.powers (2 : Matrix (Fin 2) (Fin 2) ℤ)).OreCondition := by
  refine of_commute _ fun b s => ?_
  obtain ⟨n, hn⟩ := s.2
  rw [← hn]
  exact ((Nat.cast_commute (2 : ℕ) b).symm.pow_right n)

/-- Non-example in a ring that is not commutative: the multiplicative set `{1, E₁₁}` of `2 × 2`
integer matrices, which does not contain `0`. For `b = E₂₁` and `s = E₁₁` neither `E₂₁ * 1` nor
`E₂₁ * E₁₁ = E₂₁` is of the form `E₁₁ * b₁`, whose second row is zero. -/
theorem not_powers_single :
    ¬ (Submonoid.powers (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ)).OreCondition := by
  intro h
  obtain ⟨b₁, ⟨s₁, n, hn⟩, h1⟩ :=
    h (Matrix.single 1 0 1) ⟨Matrix.single 0 0 1, Submonoid.mem_powers _⟩
  simp only at h1
  have hidem : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have hpow : ∀ k : ℕ, (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ^ k = 1 ∨
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ^ k = Matrix.single 0 0 1 := by
    intro k
    induction k with
    | zero => exact Or.inl (pow_zero _)
    | succ k ih =>
      rcases ih with ih | ih
      · exact Or.inr (by rw [pow_succ, ih, one_mul])
      · exact Or.inr (by rw [pow_succ, ih, hidem])
  have hrow : (Matrix.single 0 0 1 * b₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rw [Matrix.single_mul_apply_of_ne]
    decide
  have hn' : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ^ n = s₁ := hn
  have hval : (Matrix.single 1 0 1 * s₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rcases hpow n with h2 | h2
    · rw [← hn', h2, mul_one, Matrix.single_apply_same]
    · rw [← hn', h2, Matrix.single_mul_single_same, mul_one, Matrix.single_apply_same]
  rw [h1, hrow] at hval
  exact zero_ne_one hval

/-- The standing assumption `0 ∉ S` of the source only excludes a trivial case: a multiplicative
subset that contains `0` satisfies the condition, with `s₁ = 0` and `b₁ = 0`. -/
theorem of_zero_mem {M : Type*} [MonoidWithZero M] (S : Submonoid M) (h : (0 : M) ∈ S) :
    S.OreCondition :=
  fun b s => ⟨0, ⟨0, h⟩, by rw [mul_zero, mul_zero]⟩

/-- The side matters. In the monoid of self-maps of `Bool` under composition the whole monoid
does not satisfy the Ore condition: for the two constant maps `b`, `s` the maps `b ∘ s₁` and
`s ∘ b₁` are different constants. (The mirror condition `s₁ * b = b₁ * s` holds there, with
`s₁ = b₁` a constant map.) -/
theorem not_top_end_bool : ¬ (⊤ : Submonoid (Function.End Bool)).OreCondition := by
  intro h
  obtain ⟨b₁, s₁, h1⟩ := h (fun _ => true) ⟨fun _ => false, Submonoid.mem_top _⟩
  have h2 := congrFun h1 true
  exact Bool.noConfusion h2

/-- In the opposite monoid of the self-maps of `Bool`, the whole monoid satisfies the Ore
condition: `s₁ ∘ b = b₁ ∘ s` for `s₁ = b₁` a constant map. -/
theorem top_end_bool_op : (⊤ : Submonoid (Function.End Bool)ᵐᵒᵖ).OreCondition :=
  fun _ _ => ⟨MulOpposite.op fun _ => true, ⟨MulOpposite.op fun _ => true, Submonoid.mem_top _⟩,
    rfl⟩

/-- Common denominators: under the Ore condition two elements `s`, `t` of `S` have a common right
multiple `s * a = t * s₁` that lies in `S`. -/
theorem exists_common_right_multiple {M : Type*} [Monoid M] {S : Submonoid M}
    (h : S.OreCondition) (s t : S) : ∃ (a : M) (s₁ : S), (s : M) * a = t * s₁ ∧ (s : M) * a ∈ S := by
  obtain ⟨a, s₁, h1⟩ := h t s
  exact ⟨a, s₁, h1.symm, h1 ▸ S.mul_mem t.2 s₁.2⟩

/-- Link with Mathlib: an Ore set of Mathlib in the opposite monoid (Mathlib's condition is
`u * r = v * s`, on the other side) gives the Ore condition. -/
theorem of_oreSet_op {M : Type*} [Monoid M] (S : Submonoid M) [OreLocalization.OreSet S.op] :
    S.OreCondition := by
  intro b s
  have h := OreLocalization.ore_eq (MulOpposite.op b)
    (⟨MulOpposite.op (s : M), Submonoid.mem_op.2 s.2⟩ : S.op)
  refine ⟨(OreLocalization.oreNum (MulOpposite.op b)
      (⟨MulOpposite.op (s : M), Submonoid.mem_op.2 s.2⟩ : S.op)).unop,
    ⟨(OreLocalization.oreDenom (MulOpposite.op b)
      (⟨MulOpposite.op (s : M), Submonoid.mem_op.2 s.2⟩ : S.op) : Mᵐᵒᵖ).unop,
      Submonoid.mem_op.1 (OreLocalization.oreDenom (MulOpposite.op b) _).2⟩, ?_⟩
  exact MulOpposite.op_injective h

/-- The source's product of fractions, in Mathlib's Ore localization of the opposite ring: if
`b * s₁ = s * b₁` then `(a * s⁻¹) * (b * t⁻¹) = (a * b₁) * (t * s₁)⁻¹`, where `a * s⁻¹` is the
fraction `op a /ₒ op s`. -/
theorem oreDiv_mul_oreDiv {R : Type*} [Ring R] (S : Submonoid R) [OreLocalization.OreSet S.op]
    (a b b₁ : R) (s t s₁ : S) (h : b * s₁ = s * b₁) :
    (MulOpposite.op b /ₒ (⟨MulOpposite.op (t : R), Submonoid.mem_op.2 t.2⟩ : S.op)) *
        (MulOpposite.op a /ₒ (⟨MulOpposite.op (s : R), Submonoid.mem_op.2 s.2⟩ : S.op)) =
      MulOpposite.op (a * b₁) /ₒ
        (⟨MulOpposite.op ((t : R) * s₁), Submonoid.mem_op.2 (S.mul_mem t.2 s₁.2)⟩ : S.op) :=
  OreLocalization.oreDiv_mul_char (MulOpposite.op b) (MulOpposite.op a) _ _ (MulOpposite.op b₁)
    (⟨MulOpposite.op (s₁ : R), Submonoid.mem_op.2 s₁.2⟩ : S.op) (congrArg MulOpposite.op h)

end Submonoid.OreCondition.Tests
