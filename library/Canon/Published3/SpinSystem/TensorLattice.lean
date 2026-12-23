/-
The λ-lattice of the infinite tensor power of the algebra of matrices.
-/
import Canon.LambdaLattice.Basic
import Canon.Lemmas.Links3.SpinSystem.TensorLattice

/-!
# The tensor λ-lattice

The algebras of the intervals of a chain of sites, each with `n` levels, form the λ-lattice of
higher relative commutants of a subfactor with index `n ^ 2`: the inclusion of a II₁ factor in its
tensor product with the `n × n` matrices.

## Main definition

* `Published3.tensorLattice n`: this λ-lattice.
-/

namespace Published3

open LocalObservables TensorPower

/-- The **tensor λ-lattice**, formed by the higher relative commutants of the inclusion of a factor
`P` of type II₁ in `M_n(ℂ) ⊗ P`.  In the infinite tensor power of the `n × n` matrices the algebra
`A i j` consists of the elements of the tensor factors `i, …, j - 1`, and the Jones projection `e j`
projects onto the maximally entangled vector `n ^ (-1/2) ∑ e_k ⊗ e_k` of the factors `j - 1` and
`j`. The trace is the normalised one and the modulus is `n`.

See more: banica-principles-operator-algebras p.310
See more: banica-principles-operator-algebras p.327
See more: chen-standard-lambda-lattices p.9
Convention: of p.310 the case `B₀ = ℂ`, `B₁ = M_n(ℂ)` with trivial group `G`, as a λ-lattice without the further planar operations; `e j` is `e_{j - 1}` of p.327; the index is `n ^ 2`, and `1 ≤ n`. -/
noncomputable def tensorLattice (n : ℕ) [NeZero n] : LambdaLattice (TensorPower n) where
  alg i j := supportedOn (Finset.Ico i j)
  tr := normalizedTrace
  cond i j := condExp (Finset.Ico i j)
  e
    | 0 => 0
    | j + 1 => jonesProjection j
  modulus := n
  alg_eq_bot i j h := by rw [Finset.Ico_eq_empty_of_le h, supportedOn_empty]
  alg_mono i j k l h h' := supportedOn_mono (Finset.Ico_subset_Ico h h')
  alg_finite i j := inferInstance
  exists_mem_alg x := by
    obtain ⟨X, hX⟩ := exists_mem_supportedOn x
    obtain ⟨n, hn⟩ := X.exists_nat_subset_range
    exact ⟨n, supportedOn_mono (hn.trans_eq (Finset.range_eq_Ico n)) hX⟩
  tr_one := normalizedTrace_one
  tr_mul_comm := normalizedTrace_mul_comm
  tr_star_mul_self_pos x := normalizedTrace_star_mul_self_pos
  cond_mem i j := condExp_mem _
  tr_cond_mul i j x := ((eq_condExp_iff x _).1 rfl).2
  cond_cond i j k l h h' h'' x := by
    rw [condExp_condExp, Finset.Ico_inter_Ico, max_eq_right h, min_eq_left h'']
  e_zero := rfl
  e_mem j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact supportedOn_mono (fun x hx => by simp at hx ⊢; omega) (jonesProjection_mem j)
  e_isStarProjection j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact isStarProjection_jonesProjection j
  e_mul_comm i j h h' := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    exact (commute_jonesProjection (by omega)).eq
  modulus_pos := Nat.cast_pos.2 (NeZero.pos n)
  e_mul_e_succ_mul_e j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using jonesProjection_mul_succ_mul (n := n) j
  e_succ_mul_e_mul_e_succ j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    simpa using jonesProjection_succ_mul_mul (n := n) j
  e_mul_mul_e i j h x hx := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [← Finset.insert_Ico_right_eq_Ico_add_one (by omega)] at hx
    change jonesProjection j * x * jonesProjection j = _ * jonesProjection j
    rw [jonesProjection, entangledProjection_comm (by omega)]
    exact entangledProjection_mul_mem_mul (by simp) (by simp) hx
  e_mul_mul_e' i j h h' x hx := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [← Finset.insert_Ico_add_one_left_eq_Ico (by omega)] at hx
    exact entangledProjection_mul_mem_mul (by simp) (by simp) hx
  finrank_alg_succ i j h := by
    simp [finrank_supportedOn]
  finrank_alg_mul_e i j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [← Finset.insert_Ico_right_eq_Ico_add_one (show i ≤ j + 1 by omega)]
    exact finrank_mul_entangledProjection (by simp; omega) (by simp)
  cond_e i j h := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    simpa [jonesProjection] using condExp_entangledProjection (n := n)
      (X := Finset.Ico i (j + 1)) (x := j) (y := j + 1) (by simp; omega) (by simp)
  cond_e' j k h h' := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := condExp_entangledProjection (n := n) (X := Finset.Ico (j + 1) k) (x := j + 1)
      (y := j) (by simp; omega) (by simp)
    rw [entangledProjection_comm (by omega)] at this
    simpa [jonesProjection] using this

end Published3
