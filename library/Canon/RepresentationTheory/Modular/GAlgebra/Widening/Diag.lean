import Canon.RepresentationTheory.Modular.GAlgebra

namespace DiagWidening

/-- The instance: the diagonal embedding of the multiplicative monoid `ℕ` sends `3` to `(3, 3)`
and is injective.
See more: webb-finite-group-rep-theory, §12.3, unnumbered, p. 234.
Catalogue: rt-con-diagonal-embedding-2. -/
theorem diag_nat :
    MonoidHom.diag ℕ 3 = (3, 3) ∧ Function.Injective (MonoidHom.diag ℕ) :=
  ⟨rfl, fun _ _ h => congrArg Prod.fst h⟩

/-- The instance: the range of the diagonal embedding of `ℕ` is `{(m, n) | m = n}`.
See more: webb-finite-group-rep-theory, §12.3, unnumbered, p. 234.
Catalogue: rt-con-diagonal-embedding-2. -/
theorem mrange_diag_nat :
    (MonoidHom.mrange (MonoidHom.diag ℕ) : Set (ℕ × ℕ)) = {p | p.1 = p.2} := by
  ext p
  refine ⟨?_, fun h => ⟨p.1, Prod.ext rfl h⟩⟩
  rintro ⟨n, rfl⟩
  rfl

/-- The assumption dropped: `ℕ` under multiplication is not a finite group: it is infinite,
and `2` is not a unit.
See more: webb-finite-group-rep-theory, §12.3, unnumbered, p. 234.
Catalogue: rt-con-diagonal-embedding-2. -/
theorem not_finite_nat_and_not_isUnit_two : ¬ Finite ℕ ∧ ¬ IsUnit (2 : ℕ) :=
  ⟨not_finite_iff_infinite.2 inferInstance, by decide⟩

end DiagWidening
