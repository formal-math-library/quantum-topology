import Canon.SetTheory.Cardinal.Countable
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.Cardinal.Regular

universe u

namespace Set

/-- The positive integers `ℤ⁺ = ℕ+` are countably infinite, via the identity bijection.
Catalogue: nt-def-countably-infinite-set. -/
theorem countablyInfinite_univ_pnat : (Set.univ : Set ℕ+).CountablyInfinite :=
  ⟨(Equiv.Set.univ ℕ+).symm⟩

/-- The natural numbers `{0, 1, 2, …}` are countably infinite: the shift `n ↦ n - 1` is a
bijection `ℕ+ → ℕ`.
Catalogue: nt-def-countably-infinite-set. -/
theorem countablyInfinite_univ_nat : (Set.univ : Set ℕ).CountablyInfinite :=
  ⟨Equiv.pnatEquivNat.trans (Equiv.Set.univ ℕ).symm⟩

/-- A one-point set is not countably infinite (it is countable, but finite).
Catalogue: nt-def-countably-infinite-set. -/
theorem not_countablyInfinite_singleton : ¬ ({0} : Set ℕ).CountablyInfinite := by
  rintro ⟨e⟩
  have h : e 1 = e 2 := Subtype.ext ((e 1).2.trans (e 2).2.symm)
  exact absurd (e.injective h) (by decide)

/-- The set of all subsets of `ℕ+` is not countably infinite (Cantor): there is no surjection,
a fortiori no bijection, from `ℕ+` onto it.
Catalogue: nt-def-countably-infinite-set. -/
theorem not_countablyInfinite_univ_set_pnat : ¬ (Set.univ : Set (Set ℕ+)).CountablyInfinite := by
  rintro ⟨e⟩
  refine Function.cantor_surjective (fun p ↦ (e p : Set ℕ+)) fun s ↦ ?_
  exact ⟨e.symm ⟨s, Set.mem_univ s⟩, by simp⟩

/-- The empty set and `ℤ⁺ = ℕ+` are both countable (Mathlib's `Set.Countable`).
Catalogue: nt-def-countable-set. -/
theorem countable_empty_and_univ_pnat :
    (∅ : Set ℕ+).Countable ∧ (Set.univ : Set ℕ+).Countable :=
  ⟨Set.countable_empty, Set.countable_univ⟩

end Set

namespace Cardinal

open scoped Cardinal Ordinal

/-- The cardinals `0` and `ℵ₀` are strongly inaccessible in Poonen's sense.
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
theorem isStronglyInaccessible_zero_and_aleph0 :
    IsStronglyInaccessible.{u} 0 ∧ IsStronglyInaccessible.{u} ℵ₀ :=
  ⟨⟨IsStrongPrelimit.zero, fun _ _ h _ ↦ absurd (h.trans_le zero_le) (lt_irrefl _)⟩,
    ⟨isStrongLimit_aleph0.isStrongPrelimit,
      fun _ _ hι hf ↦ sum_lt_of_isRegular isRegular_aleph0 hι hf⟩⟩

/-- `ℵ₀` is strongly inaccessible in Poonen's sense: the source's own non-trivial example, stated
right after Definition A.3.1 (`0` and `ℵ₀` are the two smallest strongly inaccessible cardinals).
Clause (1) is the strong pre-limit property of `ℵ₀`, clause (2) its regularity.
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
theorem isStronglyInaccessible_aleph0 : IsStronglyInaccessible.{u} ℵ₀ :=
  isStronglyInaccessible_zero_and_aleph0.2

/-- `0` and `ℵ₀` are the two smallest strongly inaccessible cardinals: a nonzero strongly
inaccessible cardinal is infinite (no finite `n ≥ 1` satisfies `2 ^ (n - 1) < n`).
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
theorem IsStronglyInaccessible.eq_zero_or_aleph0_le {κ : Cardinal.{u}}
    (h : IsStronglyInaccessible κ) : κ = 0 ∨ ℵ₀ ≤ κ := by
  rcases lt_or_ge κ ℵ₀ with hκ | hκ
  · obtain ⟨n, rfl⟩ := lt_aleph0.1 hκ
    rcases n with _ | n
    · exact Or.inl Nat.cast_zero
    · exfalso
      have h2 : (2 : Cardinal.{u}) ^ (n : Cardinal.{u}) < ((n + 1 : ℕ) : Cardinal.{u}) :=
        h.isStrongPrelimit (by exact_mod_cast Nat.lt_succ_self n)
      rw [power_natCast] at h2
      have h3 : 2 ^ n < n + 1 := by exact_mod_cast h2
      exact n.lt_two_pow_self.not_ge (Nat.lt_succ_iff.1 h3)
  · exact Or.inr hκ

/-- `ℶ_ω` is not strongly inaccessible, although it is a strong limit: it is the sum of the
countably many smaller cardinals `ℶ_n`.
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
theorem not_isStronglyInaccessible_beth_omega0 : ¬ IsStronglyInaccessible.{0} (ℶ_ ω) := by
  intro h
  have hlt : ∀ n : ℕ, ℶ_ (n : Ordinal) < ℶ_ ω :=
    fun n ↦ beth_lt_beth.2 (Ordinal.natCast_lt_omega0 n)
  have hι : #ℕ < ℶ_ ω := by
    rw [mk_nat, ← beth_zero]
    exact beth_lt_beth.2 Ordinal.omega0_pos
  refine (h.sum_lt ℕ (fun n ↦ ℶ_ (n : Ordinal)) hι hlt).not_ge ?_
  rw [beth_limit Ordinal.isSuccLimit_omega0]
  refine ciSup_le' fun a ↦ ?_
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 a.2
  rw [hn]
  exact le_sum (fun m : ℕ ↦ ℶ_ (m : Ordinal)) n

/-- An inaccessible cardinal in Mathlib's sense (uncountable, regular, strong limit) is strongly
inaccessible in Poonen's sense.
Catalogue: nt-def-strongly-inaccessible-cardinal. -/
theorem IsInaccessible.isStronglyInaccessible {κ : Cardinal.{u}} (h : IsInaccessible κ) :
    IsStronglyInaccessible κ :=
  ⟨h.isStrongPrelimit, fun _ _ hι hf ↦ sum_lt_of_isRegular h.isRegular hι hf⟩

end Cardinal
