import Canon.Published3.LambdaLattice.TrivialLattice
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Subfactor.StandardInvariant.Sanity

/-!
# Tests for the trivial λ-lattice

The values of its data; it satisfies the standard condition; up to isomorphism it is the only
λ-lattice of modulus `1`, and the only one with an algebra `A 0 2` of dimension `1`; it is the
standard invariant of every factor of type II₁ in itself; the λ-lattice of the `2 × 2` matrices is
another one.
-/

namespace Published3.TracialLattice.TrivialLatticeSanity

universe u

variable {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- Every algebra of the trivial λ-lattice is all of `ℂ`. -/
theorem alg_eq_top (i j : ℕ) : trivialLattice.alg i j = ⊤ :=
  top_unique fun x _ => StarSubalgebra.mem_bot.2 ⟨x, rfl⟩

/-- The trace and the conditional expectations are the identity. -/
theorem tr_and_cond (i j : ℕ) (x : ℂ) : trivialLattice.tr x = x ∧ trivialLattice.cond i j x = x :=
  ⟨rfl, rfl⟩

/-- The Jones projections are `1`; there is none of index `0`. -/
theorem jonesProjections (j : ℕ) : trivialLattice.e (j + 1) = 1 ∧ trivialLattice.e 0 = 0 :=
  ⟨rfl, rfl⟩

/-- The index `d²` is `1`. -/
theorem modulus_sq : trivialLattice.modulus ^ 2 = 1 :=
  one_pow 2

/-- The trivial λ-lattice satisfies the standard condition. -/
theorem isStandard : trivialLattice.IsStandard :=
  fun _ _ _ _ _ _ _ x _ y _ => mul_comm x y

/-! ### Uniqueness -/

/-- The λ-lattices of modulus `1` are those isomorphic to the trivial one. -/
theorem isomorphic_iff (L : LambdaLattice 𝔄) :
    L.Isomorphic trivialLattice ↔ L.modulus = 1 :=
  ⟨fun h => h.modulus_eq, fun h => (L.isomorphic_trivial_of_modulus_eq_one h).trans
    (trivialLattice.isomorphic_trivial_of_modulus_eq_one rfl).symm⟩

/-- Inside `ℂ` there is no other λ-lattice. -/
theorem eq_trivialLattice (L : LambdaLattice ℂ) : L = trivialLattice := by
  refine LambdaLattice.eq_of_alg_eq_of_e_eq
    (fun i j => le_antisymm (fun x _ => StarSubalgebra.mem_bot.2 ⟨x, rfl⟩) bot_le) fun j => ?_
  rcases j with _ | j
  · exact L.e_zero
  · exact mul_left_cancel₀ (L.e_ne_zero j.succ_pos)
      ((L.e_isStarProjection _ j.succ_pos).1.eq.trans (mul_one _).symm)

/-- The λ-lattice of the tensor powers of the `2 × 2` matrices, of index `4`, is not trivial. -/
theorem not_isomorphic_tensorLattice :
    ¬(LambdaLattice.tensorLattice 2).Isomorphic trivialLattice := by
  rw [isomorphic_iff]
  exact Nat.cast_ne_one.2 (by norm_num)

/-! ### The subfactor of index one -/

/-- The trivial λ-lattice is the standard invariant of a factor of type II₁ as a subfactor of
itself. -/
theorem isStandardInvariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} (hM : M.IsIIOneFactor) :
    Subfactor.IsStandardInvariant M M trivialLattice.toCommutingSquareLattice := by
  have := Subfactor.StandardInvariantSanity.isStandardInvariant_trivial hM
  rwa [eq_trivialLattice LambdaLattice.trivial] at this

end Published3.TracialLattice.TrivialLatticeSanity
