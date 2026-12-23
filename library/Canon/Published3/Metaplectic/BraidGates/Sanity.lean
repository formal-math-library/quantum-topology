/-
Tests for the braid generators of metaplectic anyons.
-/
import Canon.Published3.Metaplectic.BraidGates
import Mathlib.Data.Matrix.Reflection
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp

namespace Published3.Metaplectic.BraidGatesSanity

instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### The matrices of the source for five

The field of eleven elements has the fifth root of unity `4` in the place of `e^(2πi/5)`; the
character is `ψ x = 4 ^ (-x) = 3 ^ x`, and `4` is also the square root of five. -/

/-- The character `x ↦ e^(-2πix/5)`, modulo eleven. -/
def fifthRoot : AddChar (ZMod 5) (ZMod 11) :=
  AddChar.zmodChar 5 (show (3 : ZMod 11) ^ 5 = 1 by decide)

/-- The basis `|Y₂Y₂⟩, |1Y₁⟩, |Y₂Y₁⟩, |Y₁Y₂⟩, |Y₁1⟩` by the charges of the two pairs. -/
def basisFive : Fin 5 → Fin 2 → ZMod 5 :=
  ![![3, 3], ![0, 1], ![2, 4], ![4, 2], ![1, 0]]

/-- The generator `σ₁` for five. -/
theorem sigmaOne_five :
    ∀ p : Fin 5 × Fin 5, pairExchange fifthRoot 0 (basisFive p.1) (basisFive p.2) =
      (Matrix.diagonal ![4, 1, 4, 3, 3] : Matrix (Fin 5) (Fin 5) (ZMod 11)) p.1 p.2 := by
  decide

/-- The generator `σ₃` for five. -/
theorem sigmaThree_five :
    ∀ p : Fin 5 × Fin 5, pairExchange fifthRoot 1 (basisFive p.1) (basisFive p.2) =
      (Matrix.diagonal ![4, 3, 3, 4, 1] : Matrix (Fin 5) (Fin 5) (ZMod 11)) p.1 p.2 := by
  decide

/-- The generator `σ₂` for five, multiplied by the square root of five. -/
theorem sigmaTwo_five :
    ∀ p : Fin 5 × Fin 5, 4 * linkExchange fifthRoot 0 1 (basisFive p.1) (basisFive p.2) =
      (!![1, 3, 4, 4, 3; 3, 1, 3, 4, 4; 4, 3, 1, 3, 4; 4, 4, 3, 1, 3; 3, 4, 4, 3, 1] :
        Matrix (Fin 5) (Fin 5) (ZMod 11)) p.1 p.2 := by
  have h : ∑ k, fifthRoot (-k ^ 2) = 4 := by decide
  have h' : (4 : ZMod 11) ≠ 0 := by decide
  simp only [linkExchange, Matrix.of_apply, h, mul_div_cancel₀ _ h']
  decide

/-- The entry of `σ₂` for five between the states `|1Y₁⟩` and `|Y₂Y₁⟩`, multiplied by the square
root of five, is `e^(-2πi/5)`. -/
theorem sigmaTwo_entry :
    4 * linkExchange (AddChar.zmodChar 5 (show (3 : ZMod 11) ^ 5 = 1 by decide)) (0 : Fin 2) 1
      ![2, 4] ![0, 1] = 3 :=
  sigmaTwo_five (2, 1)

/-! ### The braid relations -/

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exchanges of the anyons of two pairs commute. -/
theorem pairExchange_comm (ψ : AddChar (ZMod N) K) (i j : ι) :
    pairExchange ψ i * pairExchange ψ j = pairExchange ψ j * pairExchange ψ i := by
  simp only [pairExchange, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The entry of the exchange of neighbouring anyons between two states. -/
theorem linkExchange_add (ψ : AddChar (ZMod N) K) {i j : ι} (h : i ≠ j) (a : ι → ZMod N)
    (k : ZMod N) :
    linkExchange ψ i j (a + Pi.single i k - Pi.single j k) a = ψ (-k ^ 2) / ∑ k, ψ (-k ^ 2) := by
  have hk (l : ZMod N) : a + Pi.single i k - Pi.single j k = a + Pi.single i l - Pi.single j l ↔
      l = k := by
    refine ⟨fun h' => ?_, fun h' => by rw [h']⟩
    simpa [h] using (congrFun h' i).symm
  simp [linkExchange, hk]

/-- The braid relation between the exchange in a pair and the exchange of neighbouring anyons. -/
theorem braid_relation (ψ : AddChar (ZMod N) K) {i j : ι} (h : i ≠ j) :
    pairExchange ψ i * linkExchange ψ i j * pairExchange ψ i =
      linkExchange ψ i j * pairExchange ψ i * linkExchange ψ i j := by
  let T (k : ZMod N) (a : ι → ZMod N) : ι → ZMod N := a + Pi.single i k - Pi.single j k
  let n (b a : ι → ZMod N) : K := ∑ k, if b = T k a then ψ (-k ^ 2) else 0
  let g : K := ∑ k, ψ (-k ^ 2)
  have hTi (k : ZMod N) (a : ι → ZMod N) : T k a i = a i + k := by simp [T, h]
  have hn (l : ZMod N) (b a : ι → ZMod N) :
      n b (T l a) = ∑ m, if b = T m a then ψ (-(m - l) ^ 2) else 0 := by
    refine (Equiv.sum_comp (Equiv.subRight l) _).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    have hT : T (m - l) (T l a) = T m a := by
      funext x
      simp only [T, Pi.add_apply, Pi.sub_apply, Pi.single_sub]
      ring
    simp only [Equiv.subRight_apply, hT]
  have hg (u : ZMod N) : ∑ l, ψ (-(l - u) ^ 2) = g :=
    Equiv.sum_comp (Equiv.subRight u) fun l => ψ (-l ^ 2)
  have key (b a : ι → ZMod N) : ∑ c, n b c * ψ (c i ^ 2) * n c a =
      g * (ψ (b i ^ 2) * n b a * ψ (a i ^ 2)) := by
    calc ∑ c, n b c * ψ (c i ^ 2) * n c a
        = ∑ l, n b (T l a) * ψ ((a i + l) ^ 2) * ψ (-l ^ 2) := by
          simp only [n, Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          simp [hTi]
      _ = ∑ m, if b = T m a then
            ψ (b i ^ 2) * ψ (-m ^ 2) * ψ (a i ^ 2) * ∑ l, ψ (-(l - (m + a i)) ^ 2) else 0 := by
          simp only [hn, Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with hb
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [← AddChar.map_add_eq_mul, hb, hTi]
            congr 1
            ring
          · simp
      _ = g * (ψ (b i ^ 2) * n b a * ψ (a i ^ 2)) := by
          simp only [hg, n, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, zero_mul, mul_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
  ext b a
  have hl (b a : ι → ZMod N) : linkExchange ψ i j b a = n b a / g := rfl
  rw [pairExchange, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, hl]
  have hs : ∑ c, n b c / g * ψ (c i ^ 2) * (n c a / g) =
      (∑ c, n b c * ψ (c i ^ 2) * n c a) / (g * g) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [div_mul_eq_mul_div, div_mul_div_comm]
  rw [hs, key]
  by_cases h0 : g = 0
  · simp [h0]
  · field_simp

end Published3.Metaplectic.BraidGatesSanity
