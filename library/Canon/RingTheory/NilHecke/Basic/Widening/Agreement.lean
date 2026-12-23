import Canon.RingTheory.NilHecke.Basic

namespace NilCoxeterAlgebra

/-- The far commutation relation `T i * T j = T j * T i` for `|i - j| > 1` holds in
`NilCoxeterAlgebra R n`, in either order of the indices, as stated in Lauda,
*A categorification of quantum sl(2)*, Definition 3.1, p. 14, relation (3.3) (and in Rouquier,
*2-Kac-Moody algebras*, §3.1.5, p. 20). This is checked against `NilCoxeterAlgebra.Rel`, whose
constructor `comm` lists the pair for `i + 1 < j` only. -/
theorem T_mul_T_comm_of_one_lt_abs_sub (R : Type*) [CommSemiring R] {n : ℕ} (i j : Fin n)
    (h : 1 < |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|) : T R i * T R j = T R j * T R i := by
  rcases lt_abs.mp h with h | h
  · rw [T, T, ← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm j i (by omega))]
  · rw [T, T, ← map_mul, ← map_mul, RingQuot.mkAlgHom_rel R (Rel.comm i j (by omega))]

/-- The generating pairs `NilCoxeterAlgebra.Rel R n` impose, on any `R`-algebra, exactly the
relations of Lauda, *A categorification of quantum sl(2)*, Definition 3.1, p. 14: `u i ^ 2 = 0`,
the braid relation `u i * u (i+1) * u i = u (i+1) * u i * u (i+1)`, and far commutation
`u i * u j = u j * u i` for `|i − j| > 1` (Rouquier, *2-Kac-Moody algebras*, §3.1.5, p. 20,
gives the same three), with Lauda's `u_{i+1}` read as `u i` for `i : Fin n` and `a = n + 1`:
a family `u` of elements of `A` sends every pair of `Rel` to equal elements through
`FreeAlgebra.lift` if and only if it satisfies these three relations, the far one in either
order. So the quotient by `Rel` (`NilCoxeterAlgebra R n`, through `RingQuot.liftAlgHom`) has the
universal property of this presentation. -/
theorem lift_respects_rel_iff (R : Type*) [CommSemiring R] {n : ℕ} {A : Type*} [Semiring A]
    [Algebra R A] (u : Fin n → A) :
    (∀ x y, Rel R n x y → FreeAlgebra.lift R u x = FreeAlgebra.lift R u y) ↔
      ((∀ i, u i ^ 2 = 0) ∧
        (∀ i j : Fin n, (j : ℕ) = i + 1 → u i * u j * u i = u j * u i * u j) ∧
        (∀ i j : Fin n, 1 < |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| → u i * u j = u j * u i)) := by
  constructor
  · intro hrel
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · have := hrel _ _ (Rel.sq i)
      rwa [map_mul, map_zero, FreeAlgebra.lift_ι_apply, ← pow_two] at this
    · have := hrel _ _ (Rel.braid i j hij)
      simpa only [map_mul, FreeAlgebra.lift_ι_apply] using this
    · rcases lt_abs.mp hij with h | h
      · have := hrel _ _ (Rel.comm j i (by omega))
        simp only [map_mul, FreeAlgebra.lift_ι_apply] at this
        exact this.symm
      · have := hrel _ _ (Rel.comm i j (by omega))
        simpa only [map_mul, FreeAlgebra.lift_ι_apply] using this
  · rintro ⟨hsq, hbraid, hfar⟩ x y (⟨i⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩)
    · rw [map_mul, map_zero, FreeAlgebra.lift_ι_apply, ← pow_two, hsq i]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact hfar i j (lt_abs.mpr (Or.inr (by omega)))
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact hbraid i j h

end NilCoxeterAlgebra
