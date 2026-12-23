/-
Tests for the encoding of qudits in metaplectic anyons.
-/
import Canon.Lemmas.Links3.Metaplectic.Exchange
import Canon.Published3.Metaplectic.Charges
import Canon.Published3.Metaplectic.QuditEncoding
import Canon.Published3.Quantum.QuditGate

/-!
# Tests for the encoding of qudits in metaplectic anyons

* The five basis states of one qudit for `N = 5` and the total charge `Y₁`.
* A state encodes a state of the register exactly when it is supported on the charges that add up to
  the given total charge in every block of two pairs.
* Braiding two anyons of one pair and one of the other gives the generalised Hadamard gate on the
  encoded qudit, and the exchanges in the two pairs give a power of the generalised gate `Z`.
-/

namespace Published3.Metaplectic.QuditEncodingSanity

variable {n N : ℕ}

/-- The five basis states of one qudit for `N = 5` and the total charge `Y₁`: they are `|1 Y₁⟩`,
`|Y₁ 1⟩`, `|Y₂ Y₁⟩`, `|Y₂ Y₂⟩` and `|Y₁ Y₂⟩`. -/
theorem pairCharges_five (h : Odd 5) (x : Fin 1 → ZMod 5) :
    (chargeLabel h (pairCharges 1 x 0), chargeLabel h (pairCharges 1 x 1)) =
      ![(.one, .Y 1 (by decide)), (.Y 1 (by decide), .one), (.Y 2 (by decide), .Y 1 (by decide)),
        (.Y 2 (by decide), .Y 2 (by decide)), (.Y 1 (by decide), .Y 2 (by decide))] (x 0) := by
  revert x h
  decide

theorem pairCharges_zero (ε x : Fin n → ZMod N) (i : Fin n) :
    pairCharges ε x (finProdFinEquiv (i, 0)) = x i := by
  have h := finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2))
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [pairCharges, if_pos h.2, h.1]

theorem pairCharges_one (ε x : Fin n → ZMod N) (i : Fin n) :
    pairCharges ε x (finProdFinEquiv (i, 1)) = ε i - x i := by
  have h := finProdFinEquiv.symm_apply_apply (i, (1 : Fin 2))
  rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [pairCharges, if_neg (by rw [h.2]; exact one_ne_zero), h.1]

theorem pairCharges_injective (ε : Fin n → ZMod N) : Function.Injective (pairCharges ε) := by
  intro x y h
  funext i
  rw [← pairCharges_zero ε x, h, pairCharges_zero]

/-- Passing a charge `k` from the second pair of a qudit to the first adds `k` to the qudit. -/
theorem transfer_pairCharges (ε x : Fin n → ZMod N) (i : Fin n) (k : ZMod N) :
    transfer (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) k (pairCharges ε x) =
      pairCharges ε (x + Pi.single i k) := by
  funext p
  obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  · by_cases h : j = i
    · subst h
      simp [transfer, pairCharges_zero]
    · simp [transfer, pairCharges_zero, h]
  · by_cases h : j = i
    · subst h
      simp [transfer, pairCharges_one, sub_sub]
    · simp [transfer, pairCharges_one, h]

section Semiring

variable {R : Type*} [Semiring R]

theorem quditEncoding_pairCharges (ε x : Fin n → ZMod N) (f : (Fin n → ZMod N) → R) :
    quditEncoding R ε f (pairCharges ε x) = f x :=
  (pairCharges_injective ε).extend_apply _ _ _

theorem quditEncoding_eq_zero {ε : Fin n → ZMod N} {a : Fin (n * 2) → ZMod N}
    (h : ∀ x, pairCharges ε x ≠ a) (f : (Fin n → ZMod N) → R) : quditEncoding R ε f a = 0 :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h x hx

/-- The states that encode a state of the register. -/
theorem mem_range_quditEncoding (ε : Fin n → ZMod N) (g : (Fin (n * 2) → ZMod N) → R) :
    g ∈ LinearMap.range (quditEncoding R ε) ↔ ∀ a, g a ≠ 0 →
      ∀ i, a (finProdFinEquiv (i, 0)) + a (finProdFinEquiv (i, 1)) = ε i := by
  constructor
  · rintro ⟨f, rfl⟩ a ha i
    by_cases h : ∃ x, pairCharges ε x = a
    · obtain ⟨x, rfl⟩ := h
      rw [pairCharges_zero, pairCharges_one, add_sub_cancel]
    · exact absurd (quditEncoding_eq_zero (not_exists.1 h) f) ha
  · intro h
    refine ⟨fun x => g (pairCharges ε x), funext fun a => ?_⟩
    by_cases hx : ∃ x, pairCharges ε x = a
    · obtain ⟨x, rfl⟩ := hx
      exact quditEncoding_pairCharges _ _ _
    · rw [quditEncoding_eq_zero (not_exists.1 hx)]
      by_contra ha
      refine hx ⟨fun i => a (finProdFinEquiv (i, 0)), funext fun p => ?_⟩
      obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · exact pairCharges_zero _ _ i
      · rw [pairCharges_one, ← h a (Ne.symm ha) i, add_sub_cancel_left]

end Semiring

/-! ### Gates on the encoded qudits -/

open Quantum Matrix

theorem clock_matrix (ψ : AddChar (ZMod N) ℂ) (i : Fin n) :
    (HZXSumGate.clock i).matrix ψ = Matrix.diagonal fun y => ψ (y i) := by
  ext y x
  rw [HZXSumGate.matrix, onQudit, Matrix.of_apply, clockMatrix]
  by_cases hyx : y = x
  · simp [hyx]
  · rw [Matrix.diagonal_apply_ne _ hyx]
    split_ifs with h
    · refine Matrix.diagonal_apply_ne _ fun hi => hyx (funext fun j => ?_)
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact h j hj
    · rfl

variable [NeZero N]

theorem mulVec_quditEncoding (ε : Fin n → ZMod N) (f : (Fin n → ZMod N) → ℂ)
    (M : Matrix (Fin (n * 2) → ZMod N) (Fin (n * 2) → ZMod N) ℂ) (b : Fin (n * 2) → ZMod N) :
    (M *ᵥ quditEncoding ℂ ε f) b = ∑ x, M b (pairCharges ε x) * f x := by
  refine (Finset.sum_of_injOn (pairCharges ε) (pairCharges_injective ε).injOn
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun a _ ha => ?_) fun x _ => ?_).symm
  · rw [quditEncoding_eq_zero fun x hx => ha ⟨x, Finset.mem_coe.2 (Finset.mem_univ x), hx⟩,
      mul_zero]
  · rw [quditEncoding_pairCharges]

/-- The exchange of anyons of the two pairs of a qudit, between encoded basis states. -/
theorem linkExchange_pairCharges (ψ : AddChar (ZMod N) ℂ) (ε x y : Fin n → ZMod N) (i : Fin n) :
    linkExchange ψ (finProdFinEquiv (i, (0 : Fin 2))) (finProdFinEquiv (i, 1)) (pairCharges ε y)
        (pairCharges ε x) =
      if ∀ j, j ≠ i → y j = x j then ψ (-(y i - x i) ^ 2) / ∑ k, ψ (-k ^ 2) else 0 := by
  have h01 : finProdFinEquiv (i, (0 : Fin 2)) ≠ finProdFinEquiv (i, 1) := by simp
  split_ifs with h
  · have hy : y = x + Pi.single i (y i - x i) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj, h j hj]
    rw [hy, ← transfer_pairCharges, linkExchange_transfer ψ h01, ← hy]
  · refine linkExchange_eq_zero ψ fun k hk => h fun j hj => ?_
    rw [transfer_pairCharges] at hk
    rw [pairCharges_injective ε hk]
    simp [hj]

/-- The generalised Hadamard gate on the qudit `i`, up to a factor, from braiding: two exchanges in
the first pair and one with the second pair. -/
theorem braid_hadamard (ψ : AddChar (ZMod N) ℂ) (ε : Fin n → ZMod N) (i : Fin n)
    (f : (Fin n → ZMod N) → ℂ) :
    (pairExchange ψ (finProdFinEquiv (i, 0)) *
        linkExchange ψ (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) *
          pairExchange ψ (finProdFinEquiv (i, 0))) *ᵥ quditEncoding ℂ ε f =
      ((√(N : ℝ) : ℂ) / ∑ k, ψ (-k ^ 2)) •
        quditEncoding ℂ ε ((HZXSumGate.hadamard i).matrix (ψ.mulShift 2) *ᵥ f) := by
  funext b
  rw [mulVec_quditEncoding, Pi.smul_apply, smul_eq_mul]
  simp only [pairExchange, Matrix.mul_diagonal, Matrix.diagonal_mul, pairCharges_zero]
  by_cases hb : ∃ y, pairCharges ε y = b
  · obtain ⟨y, rfl⟩ := hb
    rw [quditEncoding_pairCharges, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [linkExchange_pairCharges, HZXSumGate.matrix, onQudit, Matrix.of_apply, quditHadamard,
      Matrix.of_apply, pairCharges_zero]
    split_ifs with h
    · have h1 : ψ (y i ^ 2) * ψ (-(y i - x i) ^ 2) * ψ (x i ^ 2) = ψ (2 * (y i * x i)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      have h2 : (√(N : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (Nat.cast_nonneg N)]
        exact Nat.cast_ne_zero.2 (NeZero.ne N)
      rw [AddChar.mulShift_apply, ← h1]
      field_simp
    · ring
  · rw [quditEncoding_eq_zero (not_exists.1 hb), mul_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hk (k : ZMod N) : b ≠ transfer (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, 1)) k
        (pairCharges ε x) := fun h => hb ⟨_, (transfer_pairCharges ε x i k).symm.trans h.symm⟩
    rw [linkExchange_eq_zero ψ hk, mul_zero, zero_mul, zero_mul]

/-- The exchanges in the two pairs of the qudit `i` differ, up to a factor, by the generalised gate
`Z` for the character `x ↦ ψ (2 ε_i x)`. -/
theorem braid_clock (ψ : AddChar (ZMod N) ℂ) (ε : Fin n → ZMod N) (i : Fin n)
    (f : (Fin n → ZMod N) → ℂ) :
    pairExchange ψ (finProdFinEquiv (i, 0)) *ᵥ quditEncoding ℂ ε f =
      ψ (-ε i ^ 2) • pairExchange ψ (finProdFinEquiv (i, 1)) *ᵥ
        quditEncoding ℂ ε ((HZXSumGate.clock i).matrix (ψ.mulShift (2 * ε i)) *ᵥ f) := by
  funext b
  rw [pairExchange, pairExchange, Matrix.mulVec_diagonal, Pi.smul_apply, Matrix.mulVec_diagonal]
  by_cases hb : ∃ y, pairCharges ε y = b
  · obtain ⟨y, rfl⟩ := hb
    rw [quditEncoding_pairCharges, quditEncoding_pairCharges, pairCharges_zero, pairCharges_one,
      clock_matrix, Matrix.mulVec_diagonal, AddChar.mulShift_apply, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · rw [quditEncoding_eq_zero (not_exists.1 hb), quditEncoding_eq_zero (not_exists.1 hb), mul_zero,
      mul_zero, smul_zero]

end Published3.Metaplectic.QuditEncodingSanity
