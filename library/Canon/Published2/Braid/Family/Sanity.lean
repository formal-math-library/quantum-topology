/-
Tests for families of elements that satisfy the relations of the braid group.
-/
import Canon.Published2.Braid.Family
import Canon.Lemmas.Braid.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Tests for braid families

* The generators of the braid group, and transpositions of neighbours, are braid families; two
  families that are not.
* A family is a braid family exactly when it is the family of values of a homomorphism out of the
  braid group on its generators, and then of only one.
-/

namespace Published2.Braid.FamilySanity

open _root_.Braid

/-- Example. The generators of the braid group on `n` strands. -/
theorem isBraidFamily_σ (n : ℕ) : IsBraidFamily (BraidGroup.σ : Fin (n - 1) → BraidGroup n) where
  comm _ _ := BraidGroup.σ_comm
  braid _ _ := BraidGroup.σ_braid

/-- Example. The five transpositions of neighbours among six points. -/
theorem isBraidFamily_swap :
    IsBraidFamily fun i : Fin 5 => Equiv.swap i.castSucc i.succ :=
  ⟨by decide, by decide⟩

/-- Non-example. Neighbours that commute without being equal do not satisfy the braid relation. -/
theorem not_isBraidFamily_far :
    ¬ IsBraidFamily ![Equiv.swap (0 : Fin 4) 1, Equiv.swap 2 3] :=
  fun h => absurd (h.braid 0 1 rfl) (by decide)

/-- Non-example. Three transpositions any two of which satisfy the braid relation: the first and the
last one do not commute. -/
theorem not_isBraidFamily_triangle :
    ¬ IsBraidFamily ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2, Equiv.swap 0 2] :=
  fun h => absurd (h.comm 0 2 le_rfl) (by decide)

/-- Characterization. Elements of a group satisfy the relations of the braid group exactly when one
homomorphism out of the braid group, and no other, sends the generators to them. -/
theorem isBraidFamily_iff {G : Type*} [Group G] {n : ℕ} (g : Fin (n - 1) → G) :
    IsBraidFamily g ↔ ∃! φ : BraidGroup n →* G, ∀ i, φ (BraidGroup.σ i) = g i := by
  constructor
  · exact fun h => ⟨BraidGroup.lift g h.comm h.braid, BraidGroup.lift_σ g h.comm h.braid,
      fun φ hφ => BraidGroup.hom_ext fun i => by rw [hφ i, BraidGroup.lift_σ]⟩
  · rintro ⟨φ, hφ, -⟩
    constructor
    · intro i j h
      rw [← hφ, ← hφ, ← map_mul, BraidGroup.σ_comm h, map_mul]
    · intro i j h
      rw [← hφ, ← hφ, ← map_mul, ← map_mul, BraidGroup.σ_braid h, map_mul, map_mul]

/-- Property. Five elements satisfy the relations of the braid group on six strands exactly when the
six pairs at distance at least two commute and the four pairs of neighbours satisfy the braid
relation. -/
theorem isBraidFamily_five {G : Type*} [Group G] (a b c d e : G) :
    IsBraidFamily ![a, b, c, d, e] ↔
      (a * c = c * a ∧ a * d = d * a ∧ a * e = e * a ∧ b * d = d * b ∧ b * e = e * b ∧
        c * e = e * c) ∧ a * b * a = b * a * b ∧ b * c * b = c * b * c ∧
          c * d * c = d * c * d ∧ d * e * d = e * d * e := by
  constructor
  · exact fun h => ⟨⟨h.comm 0 2 (by decide), h.comm 0 3 (by decide), h.comm 0 4 (by decide),
      h.comm 1 3 (by decide), h.comm 1 4 (by decide), h.comm 2 4 (by decide)⟩,
      h.braid 0 1 rfl, h.braid 1 2 rfl, h.braid 2 3 rfl, h.braid 3 4 rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10⟩
    constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> first | assumption | simp at h

end Published2.Braid.FamilySanity
