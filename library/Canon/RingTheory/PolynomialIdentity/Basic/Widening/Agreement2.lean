import Canon.RingTheory.PolynomialIdentity.Basic

universe v

namespace IsPrimeRing

variable (R : Type v) [Ring R]

/-- On a nontrivial ring `IsPrimeRing` is the printed condition: `R` is prime if and only if,
for all `a, b ∈ R`, `a r b = 0` for every `r ∈ R` forces `a = 0` or `b = 0`.
Catalogue: qt-def-prime-ring. -/
theorem iff_forall_mul_mul_eq_zero_of_nontrivial [Nontrivial R] :
    IsPrimeRing R ↔ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 :=
  ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- A subsingleton ring satisfies the printed condition: for all `a, b ∈ R`, `a r b = 0` for
every `r ∈ R` forces `a = 0` or `b = 0` (every element is `0`).
Catalogue: qt-def-prime-ring. -/
theorem forall_mul_mul_eq_zero_of_subsingleton [Subsingleton R] :
    ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 :=
  fun a _ _ => Or.inl (Subsingleton.elim a 0)

/-- A subsingleton ring is not prime in the module's sense.
Catalogue: qt-def-prime-ring. -/
theorem not_of_subsingleton [Subsingleton R] : ¬ IsPrimeRing R :=
  fun h => not_nontrivial R h.1

/-- A subsingleton ring satisfies the printed condition but is not `IsPrimeRing`.
Catalogue: qt-def-prime-ring. -/
theorem forall_mul_mul_eq_zero_and_not_of_subsingleton [Subsingleton R] :
    (∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) ∧ ¬ IsPrimeRing R :=
  ⟨forall_mul_mul_eq_zero_of_subsingleton R, not_of_subsingleton R⟩

/-- The addition of `Nontrivial R` excludes the zero ring and nothing else: a ring satisfies the
printed condition if and only if it is prime in the module's sense or is a subsingleton.
Catalogue: qt-def-prime-ring. -/
theorem forall_mul_mul_eq_zero_iff_or_subsingleton :
    (∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) ↔
      IsPrimeRing R ∨ Subsingleton R := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial R with hs | hn
    · exact Or.inr hs
    · exact Or.inl ⟨hn, h⟩
  · rintro (h | hs)
    · exact h.2
    · exact forall_mul_mul_eq_zero_of_subsingleton R

/-- A nontrivial ring with no zero divisors is a prime ring. Such a ring need not be
commutative.
Catalogue: qt-def-prime-ring. -/
theorem of_noZeroDivisors [Nontrivial R] [NoZeroDivisors R] : IsPrimeRing R :=
  ⟨inferInstance, fun a b h => mul_eq_zero.1 (by simpa using h 1)⟩

/-- A ring with no zero divisors is prime if and only if it is nontrivial: the printed statement
that a ring with no zero divisors is prime needs `Nontrivial R` here.
Catalogue: qt-def-prime-ring. -/
theorem iff_nontrivial_of_noZeroDivisors [NoZeroDivisors R] : IsPrimeRing R ↔ Nontrivial R :=
  ⟨fun h => h.1, fun _ => of_noZeroDivisors R⟩

/-- The zero ring has no zero divisors and is not prime: the implication from having no zero
divisors to being prime fails without `Nontrivial R`.
Catalogue: qt-def-prime-ring. -/
theorem noZeroDivisors_punit_and_not_isPrimeRing_punit :
    NoZeroDivisors PUnit.{v + 1} ∧ ¬ IsPrimeRing PUnit.{v + 1} :=
  ⟨⟨fun {a} _ _ => Or.inl (Subsingleton.elim a 0)⟩, not_of_subsingleton PUnit.{v + 1}⟩

end IsPrimeRing
