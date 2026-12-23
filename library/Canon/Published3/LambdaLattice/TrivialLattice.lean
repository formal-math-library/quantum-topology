import Canon.LambdaLattice.Basic

/-!
# The trivial λ-lattice

A factor of type II₁ is a subfactor of itself, of index `1`. All its higher relative commutants are
the scalars, and its standard invariant is the λ-lattice in which every algebra is `ℂ`.

## Main definition

* `Published3.TracialLattice.trivialLattice`: the trivial λ-lattice.
-/

namespace Published3.TracialLattice

/-- **The trivial λ-lattice**, of index `1`. All the algebras `A i j` are `ℂ`, the trace and the
conditional expectations are the identity of `ℂ`, each of the Jones projections `e 1, e 2, …` is
`1`, and the modulus is `1`. It is the standard invariant of a factor of type II₁ as a subfactor of
itself.

See more: standard textbooks -/
def trivialLattice : LambdaLattice ℂ where
  alg _ _ := ⊥
  tr := LinearMap.id
  cond _ _ := LinearMap.id
  e j := if j = 0 then 0 else 1
  modulus := 1
  alg_eq_bot _ _ _ := rfl
  alg_mono _ _ _ _ _ _ := le_rfl
  alg_finite _ _ :=
    FiniteDimensional.finiteDimensional_submodule (⊥ : StarSubalgebra ℂ ℂ).toSubmodule
  exists_mem_alg x := ⟨0, StarSubalgebra.mem_bot.2 ⟨x, rfl⟩⟩
  tr_one := rfl
  tr_mul_comm := mul_comm
  tr_star_mul_self_pos x hx :=
    ⟨Complex.normSq x, Complex.normSq_pos.2 hx, Complex.normSq_eq_conj_mul_self.symm⟩
  cond_mem _ _ x := StarSubalgebra.mem_bot.2 ⟨x, rfl⟩
  tr_cond_mul _ _ _ _ _ := rfl
  cond_cond _ _ _ _ _ _ _ _ := rfl
  e_zero := if_pos rfl
  e_mem j _ := StarSubalgebra.mem_bot.2 ⟨_, rfl⟩
  e_isStarProjection j hj := by
    rw [if_neg (by omega)]
    exact ⟨IsIdempotentElem.one, star_one ℂ⟩
  e_mul_comm _ _ _ _ := mul_comm _ _
  modulus_pos := one_pos
  e_mul_e_succ_mul_e j hj := by simp [show j ≠ 0 by omega]
  e_succ_mul_e_mul_e_succ j hj := by simp [show j ≠ 0 by omega]
  e_mul_mul_e i j h x _ := by simp [show j ≠ 0 by omega]
  e_mul_mul_e' i j h _ x _ := by simp [show i ≠ 0 by omega]
  finrank_alg_succ _ _ _ := rfl
  finrank_alg_mul_e i j h := by
    rw [if_neg (by omega), LinearMap.mulRight_one, Submodule.map_id]
    rfl
  cond_e i j h := by simp [show j ≠ 0 by omega]
  cond_e' j k h _ := by simp [show j ≠ 0 by omega]

end Published3.TracialLattice
