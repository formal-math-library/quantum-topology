import Canon.Braid.PositiveStabilisation
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ExponentSum
import Canon.Published3.Braid.Shift.Sanity
import Canon.Published3.Braid.Stabilisation

/-!
# Tests for the stabilisation of a braid

Values, the exponent sum and the permutation, the agreement with the Markov moves, and the closure.
-/

namespace Published3.Braid.StabilisationSanity

open scoped Manifold

open _root_.Braid _root_.Braid.BraidGroup Published3.Braid.ShiftSanity

variable {n : ℕ}

/-- The stabilisations of the braid with one strand are the crossing of two strands and its
inverse. -/
theorem stabilisation_one (ε : ℤˣ) (β : BraidGroup 1) :
    stabilisation one_pos ε β = σ (n := 2) 0 ^ (ε : ℤ) := by
  obtain rfl : β = 1 := by
    have : IsEmpty (Fin (1 - 1)) := Fin.isEmpty'
    obtain ⟨w, rfl⟩ := mk_surjective 1 β
    rw [Subsingleton.elim w 1, map_one]
  rw [stabilisation, map_one, one_mul]
  rfl

/-- The positive stabilisation of the crossing of two strands is `σ₁ σ₂`. -/
theorem stabilisation_two : stabilisation (n := 2) two_pos 1 (σ 0) = σ (n := 3) 0 * σ 1 := by
  rw [stabilisation, inclusion_σ, Units.val_one, zpow_one]
  rfl

/-- The crossing comes after the braid: `σ₂ σ₁` is not the positive stabilisation of the crossing
of two strands. -/
theorem stabilisation_two_ne : stabilisation (n := 2) two_pos 1 (σ 0) ≠ σ (n := 3) 1 * σ 0 := by
  intro h
  have h' := congrArg (toPerm 3) h
  rw [stabilisation_two, map_mul, map_mul, toPerm_σ, toPerm_σ] at h'
  exact absurd h' (by decide)

/-- The sign is added to the exponent sum. -/
theorem toAdd_exponentSum_stabilisation (hn : 0 < n) (ε : ℤˣ) (β : BraidGroup n) :
    (exponentSum (n + 1) (stabilisation hn ε β)).toAdd = (exponentSum n β).toAdd + ε := by
  rw [stabilisation, toAdd_exponentSum_mul, toAdd_exponentSum_σ_zpow, inclusion,
    exponentSum_shift]

/-- The new strand is linked with the others: the last place is taken from the place `n`. -/
theorem toPerm_stabilisation_last (hn : 0 < n) (ε : ℤˣ) (β : BraidGroup n) :
    toPerm (n + 1) (stabilisation hn ε β) ⟨n - 1, by omega⟩ = Fin.last n := by
  have h : toPerm (n + 1) (σ (n := n + 1) ⟨n - 1, Nat.sub_lt hn one_pos⟩ ^ (ε : ℤ))
      ⟨n - 1, by omega⟩ = Fin.last n := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, zpow_one, toPerm_σ_apply_left]
      exact Fin.ext (Nat.sub_add_cancel hn)
    · rw [Units.val_neg, Units.val_one, zpow_neg_one, toPerm_σ_inv, ← toPerm_σ,
        toPerm_σ_apply_left]
      exact Fin.ext (Nat.sub_add_cancel hn)
  rw [stabilisation, map_mul, Equiv.Perm.mul_apply, h, inclusion]
  exact toPerm_shift_of_notMem _ β _ (Or.inr (Nat.zero_add n).le)

/-- The stabilisations of a braid are the braids that a Markov move with a new strand gives. -/
theorem isStabilisation_iff (hn : 0 < n) (β : BraidGroup n) (y : Σ n, BraidGroup n) :
    IsStabilisation ⟨n, β⟩ y ↔ ∃ ε, y = ⟨n + 1, stabilisation hn ε β⟩ := by
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    all_goals
      obtain rfl : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.ext (by simp only at hi ⊢; omega)
    · exact ⟨1, by simp [stabilisation, inclusion_succ, Export.strandInclusion]⟩
    · exact ⟨-1, by simp [stabilisation, inclusion_succ, Export.strandInclusion]⟩
  · rintro ⟨ε, rfl⟩
    refine ⟨⟨n - 1, Nat.sub_lt hn one_pos⟩, Nat.sub_add_cancel hn, ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · left
      simp [stabilisation, inclusion_succ, Export.strandInclusion]
    · right
      simp [stabilisation, inclusion_succ, Export.strandInclusion]

/-- The stabilisation with the sign `1` is the positive Markov move. -/
theorem positiveMarkovMove_iff (hn : 0 < n) (β : BraidGroup n) (y : Σ n, BraidGroup n) :
    PositiveMarkovMove ⟨n, β⟩ y ↔ y = ⟨n + 1, stabilisation hn 1 β⟩ := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain rfl : i = ⟨n - 1, Nat.sub_lt hn one_pos⟩ := Fin.ext (by simp only at hi ⊢; omega)
    simp [stabilisation, inclusion_succ, Export.strandInclusion]
  · rintro rfl
    refine ⟨⟨n - 1, Nat.sub_lt hn one_pos⟩, Nat.sub_add_cancel hn, ?_⟩
    simp [stabilisation, inclusion_succ, Export.strandInclusion]

/-- A braid and its stabilisations have the same closures. -/
theorem isClosure_stabilisation (hn : 0 < n) (ε : ℤˣ) (β : BraidGroup n) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    IsClosure (stabilisation hn ε β) L ↔ IsClosure β L :=
  isClosure_stabilisation_iff ((isStabilisation_iff hn β _).2 ⟨ε, rfl⟩)

end Published3.Braid.StabilisationSanity
