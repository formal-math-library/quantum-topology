/-
Tests for the local algebras of a quantum lattice system.
-/
import Canon.Published.QuantumLattice.LocalAlgebra
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.SiteOperator.Sanity

/-!
# Tests for local algebras

* The members of the local algebra of `S` are the operators `A ⊗ 1`, with `A` on the sites of `S`.
  Inside the algebra of a finite volume they are the included operators of the smaller volume.
* The local algebra of no site is the scalars, that of all sites is everything, and the local
  algebra of an intersection is the intersection of the local algebras.
* Locality: the local algebra of the complement of `S` is the commutant of that of `S`.
* The Pauli operator of a qubit is in the local algebra of this qubit and in no local algebra of
  other qubits.
-/

namespace Published.QuantumLattice

namespace LocalAlgebraSanity

open Quantum Quantum.SiteOperatorTest

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- Characterisation. The members are the operators `A ⊗ 1`, with `A` on the sites of `S`. -/
theorem mem_localAlgebra_iff (S : Finset X)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    O ∈ localAlgebra L (S : Set X) ↔ ∃ A, O = localOpOn S A :=
  support_subset_iff O S

/-- In the algebra of a finite volume `Λ` the local algebra of a smaller volume consists of the
included operators of this smaller volume. -/
theorem mem_localAlgebra_volume_iff {V : Type*} [DecidableEq V] {d : V → ℕ} {Y Λ : Finset V}
    (h : Y ⊆ Λ) (O : Lattice.VolumeOp d Λ) :
    O ∈ localAlgebra (fun x : Λ => Fin (d x)) {x | (x : V) ∈ Y} ↔
      O ∈ Set.range (Lattice.includeOp (d := d) h) := by
  have hY : ({x | (x : V) ∈ Y} : Set Λ) = (({x | (x : V) ∈ Y} : Finset Λ) : Set Λ) := by simp
  rw [hY, mem_localAlgebra_iff]
  constructor
  · rintro ⟨A, rfl⟩
    let e : (∀ x : Y, Fin (d x)) → ∀ i : ({x | (x : V) ∈ Y} : Finset Λ), Fin (d i.1.1) :=
      fun u i => u ⟨i.1.1, (Finset.mem_filter.1 i.2).2⟩
    refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (A.submatrix e e), ?_⟩
    rw [Lattice.includeOp, StarAlgEquiv.symm_apply_apply]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

/-- The local algebra of no site consists of the multiples of the identity. -/
theorem localAlgebra_empty : localAlgebra L ∅ = ⊥ := by
  ext O
  rw [← Finset.coe_empty, mem_localAlgebra_iff, exists_eq_localOpOn_empty_iff,
    StarSubalgebra.mem_bot, Set.mem_range]
  simp only [Algebra.algebraMap_eq_smul_one, eq_comm]

/-- The local algebra of all sites is the whole algebra. -/
theorem localAlgebra_univ : localAlgebra L Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ => Set.subset_univ _

/-- The local algebra of an intersection is the intersection of the local algebras. -/
theorem localAlgebra_inter (S T : Set X) :
    localAlgebra L (S ∩ T) = localAlgebra L S ⊓ localAlgebra L T :=
  SetLike.ext fun _ => Set.subset_inter_iff

/-- A larger set of sites has a larger local algebra. -/
theorem localAlgebra_mono {S T : Set X} (h : S ⊆ T) : localAlgebra L S ≤ localAlgebra L T :=
  fun _ hO => hO.trans h

/-- Locality. The operators of disjoint sets of sites commute. -/
theorem commute_of_disjoint {S T : Set X} (h : Disjoint S T)
    {O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (hO : O ∈ localAlgebra L S) (hO' : O' ∈ localAlgebra L T) : Commute O O' :=
  mul_comm_of_disjoint_support (h.mono hO hO')

/-- Duality. An operator is in the local algebra of the complement of `S` exactly when it commutes
with the local algebra of `S`. -/
theorem mem_localAlgebra_compl_iff (S : Set X)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    O ∈ localAlgebra L Sᶜ ↔ ∀ O' ∈ localAlgebra L S, Commute O O' := by
  refine ⟨fun h O' h' => commute_of_disjoint disjoint_compl_left h h', fun h i hi hiS => ?_⟩
  refine absurd hi (notMem_support_iff.2 ⟨Finset.univ.erase i, by simp, ?_⟩)
  have hmem : i ∈ ({i} : Finset X) := Finset.mem_singleton_self i
  let E (a b : L i) : Matrix (∀ j : ({i} : Finset X), L j) (∀ j : ({i} : Finset X), L j) ℂ :=
    Matrix.of fun u v => if u ⟨i, hmem⟩ = a ∧ v ⟨i, hmem⟩ = b then 1 else 0
  have hE (a b : L i) : localOpOn {i} (E a b) ∈ localAlgebra L S :=
    localAlgebra_mono (by simpa using hiS) ((mem_localAlgebra_iff {i} _).2 ⟨_, rfl⟩)
  have key (a b : L i) (x y : ∀ j, L j) :
      (if y i = b then (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x (Function.update y i a) else 0) =
        if x i = a then (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (Function.update x i b) y
        else 0 := by
    have off {z w : ∀ j, L j} {c : L i} (hz : ∀ j, j ∉ ({i} : Finset X) → z j = w j)
        (hc : z i = c) : z = Function.update w i c := by
      refine Function.eq_update_iff.2 ⟨hc, fun j hj => hz j (by simpa using hj)⟩
    have := congrFun (congrFun
      (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (h _ (hE a b)).eq) x) y
    rw [map_mul, map_mul, toEuclideanCLM_symm_localOpOn, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (Function.update y i a), Finset.sum_eq_single (Function.update x i b)]
      at this
    · have h1 : ∀ j, j ≠ i → Function.update y i a j = y j :=
        fun j hj => Function.update_of_ne hj ..
      have h2 : ∀ j, j ≠ i → x j = Function.update x i b j :=
        fun j hj => (Function.update_of_ne hj ..).symm
      simpa [E, if_pos h1, if_pos h2] using this
    · intro z _ hz
      simp only [Matrix.of_apply, E]
      split_ifs with h1 h2
      · exact absurd (off (fun j hj => (h1 j hj).symm) h2.2) hz
      all_goals simp
    · simp
    · intro z _ hz
      simp only [Matrix.of_apply, E]
      split_ifs with h1 h2
      · exact absurd (off h1 h2.1) hz
      all_goals simp
    · simp
  rw [exists_eq_localOpOn_iff]
  constructor
  · intro x y hxy
    have hne : x i ≠ y i := fun h' => hxy fun j hj => by
      obtain rfl : j = i := by simpa using hj
      exact h'
    simpa [hne] using key (y i) (y i) x y
  · intro x y x' y' hx hy hxy hxy'
    have e1 : Function.update y' i (x i) = y := (Function.eq_update_iff.2
      ⟨(hxy i (by simp)).symm, fun j hj => hy j (by simpa using hj)⟩).symm
    have e2 : Function.update x i (y' i) = x' := (Function.eq_update_iff.2
      ⟨hxy' i (by simp), fun j hj => (hx j (by simpa using hj)).symm⟩).symm
    simpa [e1, e2] using key (x i) (y' i) x y'

/-- Example. The Pauli operator `σˣ` of a qubit is in the local algebra of a set of qubits exactly
when the set contains this qubit. -/
theorem pauliX_mem_localAlgebra_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) (S : Set ι) :
    pauliX e ∈ localAlgebra (fun _ : ι => ZMod 2) S ↔ e ∈ S := by
  rw [← Set.singleton_subset_iff, ← support_pauliX e]
  rfl

/-- Non-example. Of two qubits, the Pauli operator `σˣ` of the first is not in the local algebra of
the second. -/
theorem pauliX_notMem_localAlgebra :
    pauliX (0 : Fin 2) ∉ localAlgebra (fun _ : Fin 2 => ZMod 2) {1} := by
  simp [pauliX_mem_localAlgebra_iff]

/-- Non-example. On two qubits the local algebra of no site is not everything. -/
theorem localAlgebra_empty_ne_top : localAlgebra (fun _ : Fin 2 => ZMod 2) ∅ ≠ ⊤ := by
  intro h
  have : pauliX (0 : Fin 2) ∈ localAlgebra (fun _ : Fin 2 => ZMod 2) ∅ := h ▸ trivial
  simp [pauliX_mem_localAlgebra_iff] at this

end LocalAlgebraSanity

end Published.QuantumLattice
