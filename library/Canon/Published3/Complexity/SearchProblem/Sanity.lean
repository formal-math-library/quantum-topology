import Canon.Published3.Complexity.SearchProblem
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Disjoint

/-!
# Tests for search problems with a promise
-/

namespace Published3.SearchProblem

/-- Every search problem is solved by some function. -/
theorem exists_isSolvedBy {Γ Γ' : Type*} (P : SearchProblem Γ Γ') : ∃ f, P.IsSolvedBy f := by
  have h (x : List Γ) : ∃ y, x ∈ P.promise → P.IsAnswer x y := by
    by_cases hx : x ∈ P.promise
    · exact (P.exists_isAnswer x hx).imp fun _ h _ => h
    · exact ⟨[], fun h => absurd h hx⟩
  choose f hf using h
  exact ⟨f, hf⟩

/-- **Proper divisors.**  A number is given by a word of this length over one letter.  The promise
is that it is composite, and the valid answers are its proper divisors greater than one. -/
def properDivisor : SearchProblem Unit Unit where
  promise := {x | 2 ≤ x.length ∧ ¬x.length.Prime}
  IsAnswer x y := 1 < y.length ∧ y.length < x.length ∧ y.length ∣ x.length
  exists_isAnswer x hx := ⟨List.replicate x.length.minFac (), by
    rw [List.length_replicate]
    exact ⟨(Nat.minFac_prime (by have := hx.1; omega)).one_lt,
      (Nat.not_prime_iff_minFac_lt hx.1).1 hx.2, Nat.minFac_dvd _⟩⟩

/-- The least prime divisor is a solution. -/
theorem isSolvedBy_minFac :
    properDivisor.IsSolvedBy fun x => List.replicate x.length.minFac () := fun x hx => by
  change 1 < (List.replicate _ _).length ∧ (List.replicate _ _).length < _ ∧
    (List.replicate _ _).length ∣ _
  rw [List.length_replicate]
  exact ⟨(Nat.minFac_prime (by have := hx.1; omega)).one_lt,
    (Nat.not_prime_iff_minFac_lt hx.1).1 hx.2, Nat.minFac_dvd _⟩

/-- The number itself is not a solution. -/
theorem not_isSolvedBy_id : ¬properDivisor.IsSolvedBy id := fun h =>
  lt_irrefl _ (h (List.replicate 4 ()) ⟨by decide, by decide⟩).2.1

/-- The promise cannot be left out: a prime number has no proper divisor. -/
theorem not_isAnswer_of_prime {x y : List Unit} (hx : x.length.Prime) :
    ¬properDivisor.IsAnswer x y := fun h =>
  (hx.eq_one_or_self_of_dvd _ h.2.2).elim h.1.ne' h.2.1.ne

/-- **Decisions.**  A promise problem with yes-instances `Y` and no-instances `N` as a search
problem: the answer is one letter. -/
def decision (Y N : Set (List Bool)) (h : Disjoint Y N) : SearchProblem Bool Bool where
  promise := Y ∪ N
  IsAnswer x y := (x ∈ Y → y = [true]) ∧ (x ∈ N → y = [false])
  exists_isAnswer := by
    rintro x (hx | hx)
    · exact ⟨_, fun _ => rfl, fun hN => absurd hN (Set.disjoint_left.1 h hx)⟩
    · exact ⟨_, fun hY => absurd hY (Set.disjoint_right.1 h hx), fun _ => rfl⟩

/-- A function solves the decision problem exactly when it answers the instances correctly. -/
theorem isSolvedBy_decision {Y N : Set (List Bool)} (h : Disjoint Y N) {f : List Bool → List Bool} :
    (decision Y N h).IsSolvedBy f ↔ (∀ x ∈ Y, f x = [true]) ∧ ∀ x ∈ N, f x = [false] :=
  ⟨fun hf => ⟨fun x hx => (hf x (Or.inl hx)).1 hx, fun x hx => (hf x (Or.inr hx)).2 hx⟩,
    fun hf x _ => ⟨hf.1 x, hf.2 x⟩⟩

end Published3.SearchProblem
