/-
Tests for the gates from braiding metaplectic anyons.
-/
import Canon.Lemmas.Links3.Metaplectic.Exchange
import Canon.Published3.Metaplectic.BraidGroup

/-!
# Tests for the gates from braiding metaplectic anyons

* For odd `N` and a primitive character the exchanges and the phases are braid gates.
* Braid gates keep the total charge and commute with the conjugation of all charges.  So the shift
  of one charge is no braid gate, nor is a phase on a single state of one pair.
-/

namespace Published3.Metaplectic.BraidGroupSanity

variable {N n : ℕ} [NeZero N]

/-- The exchange in a pair is a braid gate. -/
theorem pairExchange_mem (ψ : AddChar (ZMod N) ℂ) (i : Fin n) :
    ⟨pairExchange ψ i, pairExchange_mem_unitaryGroup ψ i⟩ ∈ braidGates ψ n :=
  Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)

/-- The exchange of neighbouring anyons of consecutive pairs is a braid gate. -/
theorem linkExchange_mem (hN : Odd N) {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive)
    {i j : Fin n} (h : i ⋖ j) :
    ⟨linkExchange ψ i j, linkExchange_mem_unitaryGroup hN hψ i j⟩ ∈ braidGates ψ n :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨i, j, h, rfl⟩))

/-- The phases are braid gates. -/
theorem phase_mem (ψ : AddChar (ZMod N) ℂ) {U : Matrix.unitaryGroup (Fin n → ZMod N) ℂ} {c : ℂ}
    (h : U.1 = c • 1) : U ∈ braidGates ψ n :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨c, h⟩))

/-- Braid gates keep the total charge. -/
theorem sum_eq_of_ne_zero {ψ : AddChar (ZMod N) ℂ} {U : Matrix.unitaryGroup (Fin n → ZMod N) ℂ}
    (hU : U ∈ braidGates ψ n) {a b : Fin n → ZMod N} (h : U.1 b a ≠ 0) : ∑ i, b i = ∑ i, a i := by
  induction hU using Subgroup.closure_induction generalizing a b with
  | mem U hU =>
    rcases hU with ⟨i, hU⟩ | ⟨i, j, -, hU⟩ | ⟨c, hU⟩ <;> rw [hU] at h
    · by_contra hab
      exact h (Matrix.diagonal_apply_ne _ fun h' => hab (by rw [h']))
    · by_contra hab
      refine h (div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun k _ => if_neg ?_)))
      rintro rfl
      simp [Finset.sum_add_distrib] at hab
    · by_contra hab
      refine h ?_
      rw [Matrix.smul_apply, Matrix.one_apply_ne fun h' => hab (by rw [h']), smul_zero]
  | one =>
    by_contra hab
    exact h (Matrix.one_apply_ne fun h' => hab (by rw [h']))
  | mul U V _ _ hU hV =>
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h : ∑ c, U.1 b c * V.1 c a ≠ 0)
    exact (hU (left_ne_zero_of_mul hc)).trans (hV (right_ne_zero_of_mul hc))
  | inv U _ hU => exact (hU ((star_ne_zero (x := U.1 a b)).1 h)).symm

/-- Braid gates commute with the conjugation of all charges. -/
theorem apply_neg_neg {ψ : AddChar (ZMod N) ℂ} {U : Matrix.unitaryGroup (Fin n → ZMod N) ℂ}
    (hU : U ∈ braidGates ψ n) (a b : Fin n → ZMod N) : U.1 (-b) (-a) = U.1 b a := by
  induction hU using Subgroup.closure_induction generalizing a b with
  | mem U hU =>
    rcases hU with ⟨i, hU⟩ | ⟨i, j, -, hU⟩ | ⟨c, hU⟩ <;> rw [hU]
    · simp [pairExchange, Matrix.diagonal_apply]
    · refine congrArg (· / ∑ k, ψ (-k ^ 2)) ((Equiv.sum_comp (Equiv.neg (ZMod N)) _).symm.trans
        (Finset.sum_congr rfl fun k _ => ?_))
      have h : -b = -a + Pi.single i (-k) - Pi.single j (-k) ↔
          b = a + Pi.single i k - Pi.single j k := by
        rw [← neg_inj (a := b), Pi.single_neg, Pi.single_neg, neg_sub', neg_add]
      simp only [Equiv.neg_apply, h, neg_sq]
    · simp [Matrix.one_apply]
  | one => simp [Matrix.one_apply]
  | mul U V _ _ hU hV =>
    refine (Equiv.sum_comp (Equiv.neg _) fun c => U.1 (-b) c * V.1 c (-a)).symm.trans ?_
    exact Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (hU c b) (hV a c)
  | inv U _ hU => exact congrArg star (hU b a)

/-- The shift of the charge of one pair is no braid gate. -/
theorem shift_notMem (hN : N ≠ 1) {ψ : AddChar (ZMod N) ℂ}
    {U : Matrix.unitaryGroup (Fin n → ZMod N) ℂ} {i : Fin n}
    (h : ∀ b a, U.1 b a = if b = a + Pi.single i 1 then 1 else 0) : U ∉ braidGates ψ n := by
  intro hU
  have h1 := sum_eq_of_ne_zero hU (a := 0) (b := Pi.single i 1) (by rw [h]; simp)
  have : Fact (1 < N) := ⟨(Nat.two_le_iff N).2 ⟨NeZero.ne N, hN⟩⟩
  simp at h1

end Published3.Metaplectic.BraidGroupSanity
