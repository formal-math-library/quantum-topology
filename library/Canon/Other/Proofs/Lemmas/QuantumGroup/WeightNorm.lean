import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence

/-!
# The norm of weights below a dominant weight

The invariant form of the weight lattice is invariant under simple reflections. So a reflection
invariant set of weights below a dominant weight `λ` has norms at most that of `λ`, and the norm
grows strictly from a dominant weight in the direction of a simple root.

## Main statements

* `Canon.CartanDatum.IsFiniteType.weightForm_self_le_of_below`
* `Canon.CartanDatum.IsFiniteType.weightForm_self_lt_add_root`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

lemma weightForm_neg_left (μ ν : I → ℤ) : D.weightForm (-μ) ν = -D.weightForm μ ν := by
  have h0 : D.weightForm 0 ν = 0 := by
    have := D.weightForm_add_left 0 0 ν
    rw [add_zero] at this
    linarith
  have := D.weightForm_add_left μ (-μ) ν
  rw [add_neg_cancel, h0] at this
  linarith

lemma weightForm_neg_self (μ : I → ℤ) : D.weightForm (-μ) (-μ) = D.weightForm μ μ := by
  rw [weightForm_neg_left, weightForm_comm, weightForm_neg_left, neg_neg]

namespace IsFiniteType

variable (h : D.IsFiniteType)
include h

/-- The norm of a translate of a weight by a combination of simple roots. -/
lemma weightForm_self_add_rootHom (μ : I → ℤ) (x : I →₀ ℤ) :
    D.weightForm (μ + D.weightLattice.rootHom x) (μ + D.weightLattice.rootHom x) =
      D.weightForm μ μ +
        (2 * (D.weightPairing μ x : ℚ) + D.weightPairing (D.weightLattice.rootHom x) x) /
          D.symmetriserGcd := by
  rw [weightForm_add_left, weightForm_add_right, weightForm_add_right,
    weightForm_comm (D.weightLattice.rootHom x) μ, h.weightForm_rootHom μ x,
    h.weightForm_rootHom (D.weightLattice.rootHom x) x]
  ring

/-- A simple reflection preserves the norm. -/
lemma weightForm_self_reflection (μ : I → ℤ) (i : I) :
    D.weightForm (D.weightLattice.reflection i μ) (D.weightLattice.reflection i μ) =
      D.weightForm μ μ := by
  rw [RootDatum.reflection_apply, sub_eq_add_neg, ← neg_smul, ← RootDatum.rootHom_single,
    h.weightForm_self_add_rootHom, add_eq_left]
  refine div_eq_zero_iff.2 (Or.inl ?_)
  simp [weightPairing_single, weightLattice, D.a_self]
  ring

/-- The norm grows strictly from a dominant weight in the direction of a simple root. -/
lemma weightForm_self_lt_add_root {μ : I → ℤ} (hμ : D.weightLattice.IsDominant μ) (i : I)
    {r : ℕ} (hr : r ≠ 0) :
    D.weightForm μ μ < D.weightForm (μ + (r : ℤ) • D.weightLattice.root i)
      (μ + (r : ℤ) • D.weightLattice.root i) := by
  rw [← RootDatum.rootHom_single, h.weightForm_self_add_rootHom, lt_add_iff_pos_right]
  have : Nonempty I := ⟨i⟩
  refine div_pos ?_ (Nat.cast_pos.2 D.symmetriserGcd_pos)
  have h1 : 0 ≤ D.weightPairing μ (single i (r : ℤ)) := by
    rw [weightPairing_single]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (hμ i))
  have h2 : 0 < D.weightPairing (D.weightLattice.rootHom (single i (r : ℤ)))
    (single i (r : ℤ)) := by
    have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
    have hr' : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
    simp [weightPairing_single, weightLattice, D.a_self]
    positivity
  have h1' : (0 : ℚ) ≤ D.weightPairing μ (single i (r : ℤ)) := by exact_mod_cast h1
  have h2' : (0 : ℚ) < D.weightPairing (D.weightLattice.rootHom (single i (r : ℤ)))
      (single i (r : ℤ)) := by exact_mod_cast h2
  linarith

/-- A reflection invariant set of weights below a dominant weight has norms at most its norm. -/
theorem weightForm_self_le_of_below {l : I → ℤ} (hl : D.weightLattice.IsDominant l)
    {P : (I → ℤ) → Prop} (hP : ∀ μ i, P μ → P (D.weightLattice.reflection i μ))
    (hbelow : ∀ μ, P μ → ∃ η, 0 ≤ η ∧ l = μ + D.weightLattice.rootHom η) {μ : I → ℤ} (hμ : P μ) :
    D.weightForm μ μ ≤ D.weightForm l l := by
  obtain ⟨η, hη, e⟩ := hbelow μ hμ
  induction hN : (∑ i, η i).toNat using Nat.strong_induction_on generalizing η μ with
  | _ N ih =>
  by_cases hdom : D.weightLattice.IsDominant μ
  · rw [e, h.weightForm_self_add_rootHom, le_add_iff_nonneg_right]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    have h1 : 0 ≤ D.weightPairing μ η + D.weightPairing l η := by
      simp only [weightPairing, linearCombination_apply]
      exact add_nonneg
        (Finset.sum_nonneg fun j _ => mul_nonneg (hη j) (mul_nonneg (by positivity) (hdom j)))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hη j) (mul_nonneg (by positivity) (hl j)))
    rw [e, weightPairing_add_left] at h1
    have h1' : (0 : ℚ) ≤ 2 * D.weightPairing μ η +
        D.weightPairing (D.weightLattice.rootHom η) η := by exact_mod_cast (by linarith)
    exact h1'
  · obtain ⟨i, hi⟩ := not_forall.1 hdom
    have hneg : μ i < 0 := not_le.1 hi
    obtain ⟨η', hη', e'⟩ := hbelow _ (hP μ i hμ)
    obtain rfl : η' = η + single i (μ i) := h.rootHom_injective (by
      rw [map_add, RootDatum.rootHom_single]
      have h2 := e.symm.trans e'
      rw [RootDatum.reflection_apply] at h2
      simp only [weightLattice, LinearMap.coe_proj, Function.eval] at h2 ⊢
      linear_combination (norm := module) -h2)
    rw [← h.weightForm_self_reflection μ i]
    have h0 : 0 ≤ ∑ j, (η + single i (μ i)) j := Finset.sum_nonneg fun j _ => hη' j
    refine ih _ ?_ (hP μ i hμ) _ hη' e' rfl
    have hsum : ∑ j, (η + single i (μ i)) j = ∑ j, η j + μ i := by
      simp [Finset.sum_add_distrib]
    omega

end IsFiniteType

end Canon.CartanDatum
