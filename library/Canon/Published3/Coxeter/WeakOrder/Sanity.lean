import Canon.GroupTheory.Coxeter.Exchange
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Published3.Coxeter.WeakOrder

/-!
# Tests for the weak order of a Coxeter group

* `v` is below `w` when a reduced word of `w` begins with a reduced word of `v`, and when every
  left inversion of `v` is one of `w`.
* The identity is the least element; the simple reflections below `w` are its left descents; a
  finite Coxeter group has a greatest element.
* The symmetric group of degree three: the reflection `s₁` is not below `s₀ s₁`.
-/

namespace Published3.Coxeter.WeakOrderSanity

open Equiv Equiv.Perm

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `v` is below `w` when some reduced word of `w` begins with a word of `v`. -/
theorem le_iff_exists_isReduced {v w : W} : (weakOrder cs).le v w ↔
    ∃ α β : List B, cs.IsReduced (α ++ β) ∧ cs.wordProd α = v ∧ cs.wordProd (α ++ β) = w := by
  constructor
  · intro h
    obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced v
    obtain ⟨β, hβ, hw⟩ := cs.exists_isReduced ((cs.wordProd α)⁻¹ * w)
    have hαβ : cs.wordProd (α ++ β) = w := by rw [cs.wordProd_append, ← hw, mul_inv_cancel_left]
    refine ⟨α, β, ?_, rfl, hαβ⟩
    rw [CoxeterSystem.IsReduced, hαβ, List.length_append, ← hα, ← hβ, ← hw]
    exact h.symm
  · rintro ⟨α, β, h, rfl, rfl⟩
    change _ + _ = _
    have h1 := cs.length_wordProd_le α
    have h2 := cs.length_wordProd_le β
    have h3 := cs.length_mul_le (cs.wordProd α) (cs.wordProd β)
    rw [CoxeterSystem.IsReduced, List.length_append] at h
    rw [cs.wordProd_append] at h ⊢
    rw [inv_mul_cancel_left]
    lia

/-- The identity is the least element. -/
theorem one_le (w : W) : (weakOrder cs).le 1 w := by
  change _ + _ = _
  simp

/-- The simple reflections below `w` are its left descents. -/
theorem simple_le_iff {i : B} {w : W} :
    (weakOrder cs).le (cs.simple i) w ↔ cs.IsLeftDescent w i := by
  change _ + _ = _ ↔ _
  rw [cs.isLeftDescent_iff, cs.inv_simple, cs.length_simple, add_comm]

/-- The element `v s_i` covers `v` when it is longer than `v`. -/
theorem le_mul_simple_iff {i : B} {v : W} :
    (weakOrder cs).le v (v * cs.simple i) ↔ ¬ cs.IsRightDescent v i := by
  change _ + _ = _ ↔ _
  rw [cs.not_isRightDescent_iff, inv_mul_cancel_left, cs.length_simple, eq_comm]

/-- The left inversions of the product of a word lie in its left inversion sequence. -/
theorem mem_leftInvSeq {α : List B} {t : W} (ht : cs.IsLeftInversion (cs.wordProd α) t) :
    t ∈ cs.leftInvSeq α := by
  rw [← cs.isRightInversion_inv_iff, ← cs.wordProd_reverse] at ht
  simpa [cs.rightInvSeq_reverse] using cs.mem_rightInvSeq_of_isRightInversion ht

/-- `v` is below `w` when every left inversion of `v` is one of `w`. -/
theorem le_iff_isLeftInversion {v w : W} : (weakOrder cs).le v w ↔
    ∀ t, cs.IsLeftInversion v t → cs.IsLeftInversion w t := by
  constructor
  · intro h t ht
    refine ⟨ht.1, ?_⟩
    have h1 := cs.length_mul_le (t * v) (v⁻¹ * w)
    rw [mul_assoc, mul_inv_cancel_left] at h1
    have h2 : cs.length v + cs.length (v⁻¹ * w) = cs.length w := h
    have h3 := ht.2
    lia
  · intro h
    obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced v
    induction α generalizing w with
    | nil => exact one_le cs w
    | cons i α ih =>
      have hα' : cs.IsReduced α := by simpa using hα.drop 1
      have hi : cs.length (cs.wordProd (i :: α)) = cs.length (cs.wordProd α) + 1 := by
        rw [hα, hα', List.length_cons]
      have hw : cs.length (cs.simple i * w) + 1 = cs.length w := by
        refine cs.isLeftDescent_iff.1 ((cs.isLeftInversion_simple_iff_isLeftDescent w i).1 (h _ ?_))
        rw [cs.isLeftInversion_simple_iff_isLeftDescent, cs.isLeftDescent_iff, hi]
        simp [cs.wordProd_cons]
      obtain ⟨β, hβ, hβw⟩ := cs.exists_isReduced (cs.simple i * w)
      have hwβ : w = cs.wordProd (i :: β) := by simp [cs.wordProd_cons, ← hβw]
      have key := ih hα' (w := cs.simple i * w) fun t ht => by
        have hne : t ≠ cs.simple i := by
          rintro rfl
          have := ht.2
          rw [← cs.wordProd_cons] at this
          lia
        have hinv : cs.IsLeftInversion w (cs.simple i * t * cs.simple i) := by
          refine h _ ⟨by simpa using ht.1.conj (cs.simple i), ?_⟩
          have h1 := cs.length_mul_le (cs.simple i) (t * cs.wordProd α)
          have h2 := ht.2
          rw [cs.length_simple] at h1
          rw [hi, cs.wordProd_cons]
          simp only [mul_assoc, cs.simple_mul_simple_cancel_left]
          lia
        rw [hwβ] at hinv
        have hmem := mem_leftInvSeq cs hinv
        rw [CoxeterSystem.leftInvSeq, List.mem_cons, List.mem_map] at hmem
        rw [hβw]
        refine cs.isLeftInversion_of_mem_leftInvSeq hβ ?_
        rcases hmem with h0 | ⟨u, hu, hut⟩
        · refine absurd ?_ hne
          simpa [mul_assoc] using congrArg (fun x => cs.simple i * x * cs.simple i) h0
        · have : u = t := by
            simpa [mul_assoc] using congrArg (fun x => cs.simple i * x * cs.simple i) hut
          rwa [← this]
      have key' : cs.length (cs.wordProd α) + cs.length ((cs.wordProd α)⁻¹ * (cs.simple i * w)) =
        cs.length (cs.simple i * w) := key
      change _ + _ = _
      rw [hi, cs.wordProd_cons, mul_inv_rev, cs.inv_simple, mul_assoc]
      lia

/-- A finite Coxeter group has a greatest element. -/
theorem exists_greatest [Finite W] : ∃ w₀, ∀ v, (weakOrder cs).le v w₀ := by
  obtain ⟨w₀, hw₀⟩ := Finite.exists_max cs.length
  exact ⟨w₀, fun v => (le_iff_isLeftInversion cs).2 fun t ht =>
    ⟨ht.1, lt_of_le_of_ne (hw₀ _) (ht.1.length_mul_right_ne w₀)⟩⟩

/-- In the symmetric group of degree three `s₀` is below `s₀ s₁`, but `s₁` is not. -/
theorem symmetricGroup_three :
    (weakOrder (coxeterSystem 2)).le (swap 0 1) (swap 0 1 * swap 1 2) ∧
      ¬ (weakOrder (coxeterSystem 2)).le (swap 1 2) (swap 0 1 * swap 1 2) := by
  have h0 : (coxeterSystem 2).simple 0 = swap 0 1 := coxeterSystem_simple 2 0
  have h1 : (coxeterSystem 2).simple 1 = swap 1 2 := coxeterSystem_simple 2 1
  rw [← h0, ← h1, le_mul_simple_iff, simple_le_iff, CoxeterSystem.isRightDescent_iff,
    CoxeterSystem.isLeftDescent_iff]
  constructor
  · intro h
    have h2 : (coxeterSystem 2).length ((coxeterSystem 2).simple 0 * (coxeterSystem 2).simple 1) =
        0 := by simpa using h
    rw [CoxeterSystem.length_eq_zero_iff, h0, h1] at h2
    exact absurd h2 (by decide)
  · intro h
    have h2 := (coxeterSystem 2).length_mul_le ((coxeterSystem 2).simple 0)
      ((coxeterSystem 2).simple 1)
    simp only [CoxeterSystem.length_simple] at h2
    have h3 : (coxeterSystem 2).length ((coxeterSystem 2).simple 1 *
        ((coxeterSystem 2).simple 0 * (coxeterSystem 2).simple 1)) ≤ 1 := by lia
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h3 with h4 | h4
    · rw [CoxeterSystem.length_eq_zero_iff, h0, h1] at h4
      exact absurd h4 (by decide)
    · obtain ⟨i, hi⟩ := (coxeterSystem 2).length_eq_one_iff.1 h4
      rw [h0, h1, coxeterSystem_simple] at hi
      exact absurd hi (by revert i; decide)

end Published3.Coxeter.WeakOrderSanity
