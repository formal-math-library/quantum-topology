/-
Tests of the tensor λ-lattice.
-/
import Canon.Published3.SpinSystem.TensorLattice

/-!
# The tensor λ-lattice, tested

The algebras `A i j` are the higher relative commutants: the elements of `A 0 j` that commute with
`A 0 i`.  They have dimension `n ^ (2 (j - i))`, the lattice satisfies the standard condition, and
the Jones projections have trace `n ^ (-2)`. -/

namespace Published3

namespace TensorLatticeSanity

open LocalObservables TensorPower Module

variable {n : ℕ} [NeZero n]

/-- The dimensions of the algebras. -/
theorem finrank_alg (i j : ℕ) : finrank ℂ ((tensorLattice n).alg i j) = n ^ (2 * (j - i)) :=
  (finrank_supportedOn _).trans (by simp [pow_mul])

/-- The matrix units of the tensor factor `i` lie in the algebra `A i (i + 1)`. -/
theorem matrixUnit_mem (i : ℕ) (k l : Fin n) :
    matrixUnit i k l ∈ (tensorLattice n).alg i (i + 1) :=
  supportedOn_mono (by simp) (⟨_, rfl⟩ : matrixUnit i k l ∈ supportedOn {i})

/-- The standard condition: algebras of intervals that do not overlap commute. -/
theorem isStandard : (tensorLattice n).IsStandard := fun _ _ _ _ h _ _ _ hx _ hy =>
  commute_of_disjoint (Finset.disjoint_left.2 fun t ht ht' => by simp at ht ht'; omega) hx hy

/-- The algebra `A i j` is the relative commutant of `A 0 i` in `A 0 j`. -/
theorem mem_alg_iff {i j : ℕ} (h : i ≤ j) (x : TensorPower n) : x ∈ (tensorLattice n).alg i j ↔
    x ∈ (tensorLattice n).alg 0 j ∧ ∀ y ∈ (tensorLattice n).alg 0 i, y * x = x * y := by
  refine ⟨fun hx => ⟨(tensorLattice n).alg_mono i j 0 j (Nat.zero_le i) le_rfl hx,
    fun y hy => isStandard 0 i i j le_rfl (Nat.zero_le i) h y hy x hx⟩, fun ⟨hx, hc⟩ => ?_⟩
  have key : ∀ s ≤ i, x ∈ supportedOn (Finset.Ico s j) := by
    intro s hs
    induction s with
    | zero => exact hx
    | succ s ih =>
      refine mem_supportedOn_of_commute (x := s) (by simp) ?_ fun k l => hc _ ?_
      · rw [Finset.insert_Ico_add_one_left_eq_Ico (by omega)]
        exact ih (by omega)
      · exact supportedOn_mono (fun t ht => by simp at ht ⊢; omega) (⟨_, rfl⟩ :
          matrixUnit s k l ∈ supportedOn {s})
  exact key i le_rfl

/-- The trace of a Jones projection. -/
theorem tr_jonesProjection (j : ℕ) : (tensorLattice n).tr ((tensorLattice n).e (j + 1)) =
    ((n : ℂ) ^ 2)⁻¹ :=
  normalizedTrace_jonesProjection j

/-- The first Jones projection is the sum of the products `E_{kl} ⊗ E_{kl}` of matrix units in the
first two tensor factors, divided by `n`. -/
theorem e_one : (tensorLattice n).e 1 =
    (n : ℂ)⁻¹ • ∑ k, ∑ l, matrixUnit 0 k l * matrixUnit 1 k l :=
  rfl

/-- Next to the first Jones projection a matrix unit of the second tensor factor is the transposed
one of the first factor. -/
theorem matrixUnit_mul_e_one (k l : Fin n) :
    matrixUnit 1 k l * (tensorLattice n).e 1 = matrixUnit 0 l k * (tensorLattice n).e 1 := by
  rw [matrixUnit_eq, matrixUnit_eq, ← Matrix.transpose_single]
  exact siteHom_mul_entangledProjection zero_ne_one _

end TensorLatticeSanity

end Published3
