import Canon.Published3.LambdaLattice.RowUnion
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.Trivial

/-!
# Tests for the unions of the rows of a λ-lattice

* An element lies in the union of a row exactly when it lies in an algebra of the row.
* The union of row `0` is the whole algebra, and the unions decrease.
* In a standard lattice the union of row `i` commutes with `A 0 i`.
* The Jones projection `e j` lies in the union of row `i` exactly for `i < j`, unless the modulus is
  `1`. So the unions strictly decrease.
* The trivial lattice and the lattice of an infinite tensor power are examples.
-/

namespace Published3.TracialLattice.RowUnionSanity

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- Property. An element lies in the union of a row exactly when it lies in one of its algebras. -/
theorem mem_rowUnion_iff (i : ℕ) (x : 𝔄) : x ∈ rowUnion L i ↔ ∃ j, x ∈ L.alg i j := by
  have h : Directed (· ≤ ·) (L.alg i) := Monotone.directed_le fun j k h =>
    L.alg_mono i j i k le_rfl h
  rw [← SetLike.mem_coe, rowUnion, StarSubalgebra.coe_iSup_of_directed h]
  simp

/-- Property. The union of row `0` is the whole algebra. -/
theorem rowUnion_zero : rowUnion L 0 = ⊤ :=
  eq_top_iff.2 fun x _ => (mem_rowUnion_iff L 0 x).2 (L.exists_mem_alg x)

/-- Property. The unions of the rows decrease. -/
theorem rowUnion_antitone : Antitone (rowUnion L) := fun i j hij x hx => by
  obtain ⟨k, hk⟩ := (mem_rowUnion_iff L j x).1 hx
  exact (mem_rowUnion_iff L i x).2 ⟨k, L.alg_mono j k i k hij le_rfl hk⟩

/-- Property. In a standard λ-lattice the union of row `i` commutes with `A 0 i`. -/
theorem mul_comm_of_mem_rowUnion (h : L.IsStandard) {i : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 i)
    (hy : y ∈ rowUnion L i) : x * y = y * x := by
  obtain ⟨k, hk⟩ := (mem_rowUnion_iff L i y).1 hy
  exact h 0 i i (max i k) le_rfl i.zero_le (le_max_left i k) x hx y
    (L.alg_mono i k i _ le_rfl (le_max_right i k) hk)

/-- Property. Unless the modulus is `1`, the Jones projection `e j` lies in the union of row `i`
exactly for `i < j`. -/
theorem e_mem_rowUnion_iff (h : L.modulus ≠ 1) {i j : ℕ} (hj : 1 ≤ j) :
    L.e j ∈ rowUnion L i ↔ i < j := by
  refine ⟨fun he => ?_, fun hij => (mem_rowUnion_iff L i _).2
    ⟨j + 1, L.alg_mono (j - 1) (j + 1) i (j + 1) (by omega) le_rfl (L.e_mem j hj)⟩⟩
  by_contra hij
  obtain ⟨k, hk⟩ := (mem_rowUnion_iff L i _).1 he
  exact h (L.modulus_eq_one_of_e_mem hj (le_max_left (j + 1) k)
    (L.alg_mono i k j _ (by omega) (le_max_right (j + 1) k) hk))

/-- Example. In the lattice of the infinite tensor power of the `2 × 2` matrices the union of row
`1` is a proper subalgebra: it does not contain `e 1`. -/
theorem rowUnion_one_ne_top : rowUnion (LambdaLattice.tensorLattice 2) 1 ≠ ⊤ := fun h => by
  have h2 : (LambdaLattice.tensorLattice 2).modulus = 2 := rfl
  exact lt_irrefl 1 ((e_mem_rowUnion_iff (LambdaLattice.tensorLattice 2) (by norm_num [h2])
    le_rfl).1 (by rw [h]; exact StarSubalgebra.mem_top))

/-- Example. In the trivial lattice all the unions are the scalars. -/
theorem rowUnion_trivial (i : ℕ) : rowUnion LambdaLattice.trivial i = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    obtain ⟨j, hj⟩ := (mem_rowUnion_iff LambdaLattice.trivial i x).1 hx
    exact hj

end Published3.TracialLattice.RowUnionSanity
