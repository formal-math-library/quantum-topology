import Canon.Skein.Cluster.FockGoncharov.Quantum
import Canon.Skein.Cluster.FockGoncharov.Quantum.Widening.HighestTermOnLaurentPolynomials

namespace FockGoncharovQuantumSide

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (b : Module.Basis (I → ℤ) R M)

/-- A highest term is unique: two highest terms of the same element coincide. -/
theorem isHighestTerm_unique {F : M} {a a' : I → ℤ} (h : b.IsHighestTerm F a)
    (h' : b.IsHighestTerm F a') : a = a' :=
  le_antisymm (h'.2 a h.1) (h.2 a' h'.1)

/-- The zero element has no highest term. -/
theorem not_isHighestTerm_zero (a : I → ℤ) : ¬ b.IsHighestTerm (0 : M) a := by
  rintro ⟨h, -⟩
  simp at h

/-- A monomial is its own highest term. -/
theorem isHighestTerm_basis [Nontrivial R] (a : I → ℤ) : b.IsHighestTerm (b a) a := by
  classical
  refine ⟨?_, fun c hc => ?_⟩
  · simp [b.repr_self]
  · rw [b.repr_self, Finsupp.mem_support_iff, Finsupp.single_apply] at hc
    split_ifs at hc with h
    · exact h.ge
    · exact absurd rfl hc

/-- The highest term of a monomial is its exponent and no other. -/
theorem isHighestTerm_basis_iff [Nontrivial R] (a a' : I → ℤ) :
    b.IsHighestTerm (b a) a' ↔ a' = a :=
  ⟨fun h => isHighestTerm_unique b h (isHighestTerm_basis b a), fun h => h ▸ isHighestTerm_basis b a⟩

/-- Of two comparable monomials the larger one is the highest term of their sum: the highest
term of `X^a + X^a'` with `a < a'` is `X^a'`, and it is not `X^a`. -/
theorem isHighestTerm_basis_add_basis_of_lt [Nontrivial R] {a a' : I → ℤ} (h : a < a') :
    b.IsHighestTerm (b a + b a') a' ∧ ¬ b.IsHighestTerm (b a + b a') a := by
  classical
  have hne : a ≠ a' := h.ne
  have hsupp : ∀ c, c ∈ (b.repr (b a + b a')).support ↔ c = a ∨ c = a' := by
    intro c
    rw [map_add, b.repr_self, b.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : a = c
    · subst h1
      simp [hne, hne.symm]
    · by_cases h2 : a' = c
      · subst h2
        simp [h1]
      · simp [h1, h2, eq_comm]
  have key : b.IsHighestTerm (b a + b a') a' := by
    refine ⟨(hsupp a').2 (Or.inr rfl), fun c hc => ?_⟩
    rcases (hsupp c).1 hc with rfl | rfl
    · exact h.le
    · exact le_rfl
  exact ⟨key, fun h' => hne (isHighestTerm_unique b h' key)⟩

/-- The sum of two incomparable monomials has no highest term. -/
theorem not_isHighestTerm_basis_add_basis_of_not_le [Nontrivial R] {a a' : I → ℤ}
    (h : ¬ a ≤ a') (h' : ¬ a' ≤ a) (c : I → ℤ) : ¬ b.IsHighestTerm (b a + b a') c := by
  classical
  have hne : a ≠ a' := fun e => h e.le
  have ha : a ∈ (b.repr (b a + b a')).support := by
    rw [map_add, b.repr_self, b.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    simp [hne.symm]
  have ha' : a' ∈ (b.repr (b a + b a')).support := by
    rw [map_add, b.repr_self, b.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    simp [hne]
  rintro ⟨hc, hle⟩
  have hc' : c = a ∨ c = a' := by
    rw [map_add, b.repr_self, b.repr_self, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hc
    by_contra hcon
    obtain ⟨h1, h2⟩ := not_or.1 hcon
    simp [Ne.symm h1, Ne.symm h2] at hc
  rcases hc' with rfl | rfl
  · exact h' (hle a' ha')
  · exact h (hle a ha)

/-- In the Laurent polynomials in two variables over `ℤ`, the highest term of `X₀ + X₀X₁` is
`X₀X₁`, and it is not `X₀`. -/
theorem isHighestTerm_laurent_example :
    (AddMonoidAlgebra.basis (Fin 2 → ℤ) ℤ).IsHighestTerm
        (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![1, 1] 1) ![1, 1] ∧
      ¬ (AddMonoidAlgebra.basis (Fin 2 → ℤ) ℤ).IsHighestTerm
        (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![1, 1] 1) ![1, 0] := by
  have h : (![1, 0] : Fin 2 → ℤ) < ![1, 1] := by
    constructor
    · intro i
      fin_cases i <;> simp
    · intro hle
      have := hle 1
      simp at this
  simpa using isHighestTerm_basis_add_basis_of_lt (AddMonoidAlgebra.basis (Fin 2 → ℤ) ℤ) h

/-- In the Laurent polynomials in two variables over `ℤ`, the polynomial `X₀ + X₁` has no highest
term: the order on monomials is the product order of the exponents and is not total. -/
theorem not_isHighestTerm_laurent_example (c : Fin 2 → ℤ) :
    ¬ (AddMonoidAlgebra.basis (Fin 2 → ℤ) ℤ).IsHighestTerm
      (AddMonoidAlgebra.single ![1, 0] 1 + AddMonoidAlgebra.single ![0, 1] 1) c := by
  have h : ¬ (![1, 0] : Fin 2 → ℤ) ≤ ![0, 1] := fun hle => by
    have := hle 0
    simp at this
  have h' : ¬ (![0, 1] : Fin 2 → ℤ) ≤ ![1, 0] := fun hle => by
    have := hle 1
    simp at this
  simpa using not_isHighestTerm_basis_add_basis_of_not_le
    (AddMonoidAlgebra.basis (Fin 2 → ℤ) ℤ) h h' c

end FockGoncharovQuantumSide
