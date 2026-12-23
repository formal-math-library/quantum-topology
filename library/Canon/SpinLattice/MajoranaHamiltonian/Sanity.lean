import Canon.Lemmas.SpinLattice.Matrices
import Canon.SpinLattice.KitaevHamiltonian.Sanity
import Canon.SpinLattice.MajoranaHamiltonian

/-!
# Tests for the Majorana operators of the honeycomb model

* For Majorana operators the bond operator changes sign when its two sites are exchanged
  (`bondOperator_symm`), has square `1` (`bondOperator_mul_self`) and is Hermitian
  (`bondOperator_isHermitian`); the term `σ̃_j^α σ̃_k^α` of a link is `-i û_jk c_j c_k`
  (`spin_mul_spin`), where `σ̃_j^α = i b_j^α c_j` (`spin`).
* The operators `σ̃_j^α` are Hermitian, have square `1`, commute with the operators `D_l` and
  map the physical subspace to itself; `σ̃_j^x σ̃_j^y σ̃_j^z = i D_j`, so that on the physical
  subspace `σ̃_j^x σ̃_j^y = i σ̃_j^z`, as for the Pauli operators (`spin_mul_spin_mulVec`). The
  operators `D_j` have square `1`.
* The coefficients `Â_jk` are `2 J_α û_jk` for the two orders of a link of the type `α` and
  `0` for the other pairs, and they are antisymmetric (`coefficient_symm`).
* The operator `(i/4) ∑ Â_jk c_j c_k` is the Hamiltonian of the Kitaev honeycomb model with
  `σ̃_j^α` in the place of `σ_j^α` (`operator_eq_ofSpins`); for the two sites of a link it is
  `(i/4) (Â_jk c_j c_k + Â_kj c_k c_j) = i J_α û_jk c_j c_k` (`operator_pair`,
  `operator_pair_eq`).
* For matrices of the Majorana operators of the two sites of a `z`-link (`zB`, `zC`,
  `isMajorana_zB`) the operators `D` are `-(σ^z ⊗ σ^z) ⊗ 1` and `-1 ⊗ (σ^z ⊗ σ^z)`, the physical
  subspace contains the four basis vectors of the states of two spins
  (`single_mem_physicalSubspace`) and is not the whole space
  (`single_notMem_physicalSubspace`), and the operator is `-J_z (1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)`
  (`operator_zB`).
* On the extended Fock space of the spins of any finite set `Λ` of sites the operators
  `b_j^α`, `c_j` are Majorana operators (`fock_isMajorana`), the operator
  `(i/4) ∑ Â_jk c_j c_k` is the Hamiltonian of the model in the operators `σ̃_j^α`
  (`operator_fock_eq_ofSpins`), `D_j` is `-σ^z ⊗ σ^z` on the factor of the spin `j`
  (`gauge_fock`), a basis vector is physical exactly when every spin has one of its two modes
  occupied (`single_mem_physicalSubspace_fock_iff`), and `σ̃_j^z` is `-1 ⊗ σ^z` on the factor
  of `j` (`spin_fock_two`, `spin_fock_two_mulVec_single`).
-/

namespace SpinLattice.majoranaHamiltonian

open Matrix kitaevHamiltonian

/-! ### Majorana operators -/

section Relations

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {b : ι → Fin 3 → Matrix κ κ ℂ}
  {c : ι → Matrix κ κ ℂ}

/-- The operator `σ̃_j^α = i b_j^α c_j` representing the Pauli operator `σ_j^α` of the spin
`j` in terms of its four Majorana operators. -/
def spin (b : ι → Fin 3 → Matrix κ κ ℂ) (c : ι → Matrix κ κ ℂ) (α : Fin 3) (j : ι) :
    Matrix κ κ ℂ :=
  Complex.I • (b j α * c j)

/-- The bond operator changes sign when the two sites are exchanged: `û_kj = -û_jk`. -/
theorem bondOperator_symm (h : IsMajorana b c) (α : Fin 3) {j k : ι} (hjk : j ≠ k) :
    bondOperator b α k j = -bondOperator b α j k := by
  rw [bondOperator, bondOperator, h.2.2.1 k j α α (Or.inl hjk.symm), smul_neg]

/-- The bond operator has square `1`. -/
theorem bondOperator_mul_self (h : IsMajorana b c) (α : Fin 3) {j k : ι} (hjk : j ≠ k) :
    bondOperator b α j k * bondOperator b α j k = 1 := by
  rw [bondOperator, smul_mul_smul_comm, mul_mul_mul_eq_neg_one (h.1 j α).2 (h.1 k α).2
    (h.2.2.1 j k α α (Or.inl hjk)), Complex.I_mul_I]
  simp

/-- The bond operator is Hermitian. -/
theorem bondOperator_isHermitian (h : IsMajorana b c) (α : Fin 3) {j k : ι} (hjk : j ≠ k) :
    (bondOperator b α j k).IsHermitian := by
  rw [IsHermitian, bondOperator, conjTranspose_smul, conjTranspose_mul, (h.1 j α).1.eq,
    (h.1 k α).1.eq, h.2.2.1 k j α α (Or.inl hjk.symm), smul_neg, ← neg_smul]
  congr 1
  simp

/-- Under the substitution the term `σ_j^α σ_k^α` of a link becomes
`σ̃_j^α σ̃_k^α = (i b_j^α c_j) (i b_k^α c_k) = -i û_jk c_j c_k`. -/
theorem spin_mul_spin (h : IsMajorana b c) (α : Fin 3) (j k : ι) :
    spin b c α j * spin b c α k = -Complex.I • bondOperator b α j k * c j * c k := by
  have h1 : c j * b k α = -(b k α * c j) := by rw [h.2.2.2.1 k j α, neg_neg]
  rw [spin, spin, bondOperator, smul_mul_smul_comm, Complex.I_mul_I, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, mul_assoc (b j α), ← mul_assoc (c j), h1]
  simp only [neg_smul, one_smul, mul_neg, neg_mul, neg_neg, mul_assoc]

/-- The operators `σ̃_j^α` have square `1`, as the Pauli operators. -/
theorem spin_mul_self (h : IsMajorana b c) (α : Fin 3) (j : ι) :
    spin b c α j * spin b c α j = 1 := by
  rw [spin, smul_mul_smul_comm, mul_mul_mul_eq_neg_one (h.1 j α).2 (h.2.1 j).2
    (h.2.2.2.1 j j α), Complex.I_mul_I]
  simp

/-- The operators `σ̃_j^α` are Hermitian, as the Pauli operators. -/
theorem spin_isHermitian (h : IsMajorana b c) (α : Fin 3) (j : ι) :
    (spin b c α j).IsHermitian := by
  have h1 : c j * b j α = -(b j α * c j) := by rw [h.2.2.2.1 j j α, neg_neg]
  rw [IsHermitian, spin, conjTranspose_smul, conjTranspose_mul, (h.1 j α).1.eq, (h.2.1 j).1.eq,
    h1, smul_neg, ← neg_smul]
  congr 1
  simp

/-- The operators `D_j` have square `1`. -/
theorem gauge_mul_self (h : IsMajorana b c) (j : ι) : gauge b c j * gauge b c j = 1 :=
  mul_four_mul_self (h.1 j 0).2 (h.1 j 1).2 (h.1 j 2).2 (h.2.1 j).2
    (h.2.2.1 j j 0 1 (Or.inr (by decide))) (h.2.2.1 j j 0 2 (Or.inr (by decide)))
    (h.2.2.2.1 j j 0) (h.2.2.1 j j 1 2 (Or.inr (by decide))) (h.2.2.2.1 j j 1)
    (h.2.2.2.1 j j 2)

/-- The operators `σ̃_j^α` commute with the operators `D_l`: they map the physical subspace to
itself. -/
theorem commute_spin_gauge (h : IsMajorana b c) (α : Fin 3) (j l : ι) :
    Commute (spin b c α j) (gauge b c l) :=
  (commute_mul_gauge h.2.2.1 h.2.2.2.1 h.2.2.2.2 j l α).smul_left _

/-- The operators `σ̃_j^α` map the physical subspace to itself. -/
theorem spin_mulVec_mem (h : IsMajorana b c) (α : Fin 3) (j : ι) {ξ : κ → ℂ}
    (hξ : ξ ∈ physicalSubspace b c) : spin b c α j *ᵥ ξ ∈ physicalSubspace b c := fun l => by
  rw [mulVec_mulVec, ← (commute_spin_gauge h α j l).eq, ← mulVec_mulVec, hξ l]

/-- The product `σ̃_j^x σ̃_j^y σ̃_j^z` is `i D_j`. -/
theorem spin_mul_spin_mul_spin (h : IsMajorana b c) (j : ι) :
    spin b c 0 j * spin b c 1 j * spin b c 2 j = Complex.I • gauge b c j := by
  have h1 : c j * b j 1 = -(b j 1 * c j) := by rw [h.2.2.2.1 j j 1, neg_neg]
  have h2 : b j 0 * c j * (b j 1 * c j) = -(b j 0 * b j 1) := by
    rw [mul_assoc, ← mul_assoc (c j), h1, neg_mul, mul_neg, mul_assoc, (h.2.1 j).2, mul_one]
  rw [spin, spin, spin, smul_mul_smul_comm, h2, smul_mul_smul_comm, gauge, Complex.I_mul_I]
  simp only [neg_mul, one_mul, smul_neg, neg_smul, neg_neg, mul_assoc]

/-- On the physical subspace the operators `σ̃_j^α` satisfy the relation `σˣ σʸ = i σᶻ` of the
Pauli operators. -/
theorem spin_mul_spin_mulVec (h : IsMajorana b c) (j : ι) {ξ : κ → ℂ}
    (hξ : ξ ∈ physicalSubspace b c) :
    (spin b c 0 j * spin b c 1 j) *ᵥ ξ = Complex.I • spin b c 2 j *ᵥ ξ := by
  have h1 : spin b c 0 j * spin b c 1 j =
      Complex.I • (gauge b c j * spin b c 2 j) := by
    rw [← smul_mul_assoc, ← spin_mul_spin_mul_spin h j, mul_assoc, spin_mul_self h 2 j, mul_one]
  rw [h1, smul_mulVec, ← mulVec_mulVec, spin_mulVec_mem h 2 j hξ j]

end Relations

/-! ### The coefficients and the transformed Hamiltonian -/

section Lattice

variable {κ : Type*} [Fintype κ] {Λ : Finset Site} {b : Λ → Fin 3 → Matrix κ κ ℂ}
  {c : Λ → Matrix κ κ ℂ} (J : Fin 3 → ℝ)

/-- For an even site `j` joined to an odd site `k` by a link of the type `α`,
`Â_jk = 2 J_α û_jk`. -/
theorem coefficient_of_isLink {α : Fin 3} {j k : Λ} (hl : IsLink α j k) :
    coefficient J b j k = (2 * J α : ℂ) • bondOperator b α j k := by
  rw [coefficient, Finset.sum_eq_single α, if_pos (Or.inl hl)]
  · intro β _ hβ
    refine if_neg fun h' => ?_
    rcases h' with h' | h'
    · exact hβ (h'.type_unique hl)
    · exact absurd (h'.even.symm.trans hl.odd) (by decide)
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- For an odd site `j` joined to an even site `k` by a link of the type `α`,
`Â_jk = 2 J_α û_jk` as well: the coefficients are taken for both orders of a link. -/
theorem coefficient_of_isLink' {α : Fin 3} {j k : Λ} (hl : IsLink α k j) :
    coefficient J b j k = (2 * J α : ℂ) • bondOperator b α j k := by
  rw [coefficient, Finset.sum_eq_single α, if_pos (Or.inr hl)]
  · intro β _ hβ
    refine if_neg fun h' => ?_
    rcases h' with h' | h'
    · exact absurd (h'.even.symm.trans hl.odd) (by decide)
    · exact hβ (h'.type_unique hl)
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- For two sites which are not joined by a link, `Â_jk = 0`. -/
theorem coefficient_eq_zero {j k : Λ} (h : ∀ α, ¬IsLink α j k ∧ ¬IsLink α k j) :
    coefficient J b j k = 0 :=
  Finset.sum_eq_zero fun α _ => if_neg fun h' => h'.elim (h α).1 (h α).2

/-- The coefficients `Â_jj` are `0`. -/
theorem coefficient_self (j : Λ) : coefficient J b j j = 0 :=
  coefficient_eq_zero J fun _ => ⟨fun h => h.ne rfl, fun h => h.ne rfl⟩

variable [DecidableEq κ]

/-- The coefficients are antisymmetric: `Â_kj = -Â_jk`. -/
theorem coefficient_symm (h : IsMajorana b c) (j k : Λ) :
    coefficient J b k j = -coefficient J b j k := by
  rw [coefficient, coefficient, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hl : IsLink α j k ∨ IsLink α k j
  · have hjk : j ≠ k := fun e => hl.elim (fun h' => h'.ne (congrArg Subtype.val e))
      fun h' => h'.ne (congrArg Subtype.val e.symm)
    rw [if_pos hl, if_pos hl.symm, bondOperator_symm h α hjk, smul_neg]
  · rw [if_neg hl, if_neg fun h' => hl h'.symm, neg_zero]

/-- For Majorana operators the operator `(i/4) ∑ Â_jk c_j c_k` is the Hamiltonian of the Kitaev
honeycomb model of the spins of `Λ` in which every Pauli operator `σ_j^α` is replaced by
`σ̃_j^α = i b_j^α c_j`. -/
theorem operator_eq_ofSpins (h : IsMajorana b c) :
    operator J b c = ofSpins J Λ (spin b c) := by
  have hterm : ∀ (α : Fin 3) (j k : Λ), j ≠ k →
      (2 * J α : ℂ) • bondOperator b α j k * c j * c k =
        (2 * J α * Complex.I : ℂ) • (spin b c α j * spin b c α k) := by
    intro α j k _
    rw [spin_mul_spin h α j k, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_smul]
    congr 1
    linear_combination (2 * J α : ℂ) * Complex.I_mul_I
  have hsymm : ∀ (α : Fin 3) (j k : Λ), j ≠ k →
      spin b c α k * spin b c α j = spin b c α j * spin b c α k := by
    intro α j k hjk
    rw [spin_mul_spin h α k j, spin_mul_spin h α j k, bondOperator_symm h α hjk, smul_neg,
      neg_mul, neg_mul, mul_assoc, h.2.2.2.2 k j hjk.symm, mul_neg, neg_neg, ← mul_assoc]
  have hsplit : ∀ j k : Λ, coefficient J b j k * c j * c k =
      ∑ α, ((if IsLink α j k then (2 * J α * Complex.I : ℂ) •
        (spin b c α j * spin b c α k) else 0) +
        if IsLink α k j then (2 * J α * Complex.I : ℂ) •
          (spin b c α k * spin b c α j) else 0) := by
    intro j k
    rw [coefficient, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h1 : IsLink α j k
    · have h2 : ¬IsLink α k j := fun h2 => absurd (h2.even.symm.trans h1.odd) (by decide)
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero,
        hterm α j k fun e => h1.ne (congrArg Subtype.val e)]
    · by_cases h2 : IsLink α k j
      · have hjk : j ≠ k := fun e => h2.ne (congrArg Subtype.val e.symm)
        rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add, hterm α j k hjk,
          hsymm α k j hjk.symm]
      · rw [if_neg fun h' => h'.elim h1 h2, if_neg h1, if_neg h2, zero_mul, zero_mul, add_zero]
  have hswap : ∀ α : Fin 3, (∑ j : Λ, ∑ k : Λ, if IsLink α k j then
      (2 * J α * Complex.I : ℂ) • (spin b c α k * spin b c α j) else 0) =
      ∑ j : Λ, ∑ k : Λ, if IsLink α j k then
        (2 * J α * Complex.I : ℂ) • (spin b c α j * spin b c α k) else 0 :=
    fun α => Finset.sum_comm
  have hsum : ∀ α : Fin 3, (∑ j : Λ, ∑ k : Λ, if IsLink α j k then
      (2 * J α * Complex.I : ℂ) • (spin b c α j * spin b c α k) else 0) =
      (2 * J α * Complex.I : ℂ) • ∑ j : Λ, ∑ k : Λ,
        if IsLink α j k then spin b c α j * spin b c α k else 0 := by
    intro α
    simp only [Finset.smul_sum, smul_ite, smul_zero]
  simp only [operator, hsplit]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm, ofSpins,
    ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Finset.sum_add_distrib]
  rw [hswap α, hsum α, ← two_smul ℂ, smul_smul, smul_smul, ← neg_smul]
  congr 1
  linear_combination (J α : ℂ) * Complex.I_mul_I

/-- The sum over the two sites of a link. -/
theorem sum_coe_pair {A : Type*} [AddCommMonoid A] {j k : Site} (hjk : j ≠ k)
    (f : ({j, k} : Finset Site) → A) :
    ∑ a, f a = f ⟨j, Finset.mem_insert_self j _⟩ +
      f ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ := by
  have hu : (Finset.univ : Finset ({j, k} : Finset Site)) =
      {⟨j, Finset.mem_insert_self j _⟩,
        ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Finset.mem_insert.1 a.2 with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext (Finset.mem_singleton.1 e))
  rw [hu, Finset.sum_pair fun e => hjk (congrArg Subtype.val e)]

omit [DecidableEq κ] in
/-- For the two sites `j`, `k` of a link the operator is
`(i/4) (Â_jk c_j c_k + Â_kj c_k c_j)`: the link is counted twice. -/
theorem operator_pair {α : Fin 3} {j k : Site} (hl : IsLink α j k)
    (b : ({j, k} : Finset Site) → Fin 3 → Matrix κ κ ℂ)
    (c : ({j, k} : Finset Site) → Matrix κ κ ℂ) :
    operator J b c = (Complex.I / 4) •
      (coefficient J b ⟨j, Finset.mem_insert_self j _⟩
          ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ *
          c ⟨j, Finset.mem_insert_self j _⟩ *
          c ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ +
        coefficient J b ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
          ⟨j, Finset.mem_insert_self j _⟩ *
          c ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ *
          c ⟨j, Finset.mem_insert_self j _⟩) := by
  rw [operator, sum_coe_pair hl.ne, sum_coe_pair hl.ne, sum_coe_pair hl.ne, coefficient_self,
    coefficient_self, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero]

/-- For Majorana operators of the two sites `j`, `k` of a link of the type `α` the operator is
`i J_α û_jk c_j c_k`. -/
theorem operator_pair_eq {α : Fin 3} {j k : Site} (hl : IsLink α j k)
    {b : ({j, k} : Finset Site) → Fin 3 → Matrix κ κ ℂ}
    {c : ({j, k} : Finset Site) → Matrix κ κ ℂ} (h : IsMajorana b c) :
    operator J b c = (Complex.I * J α : ℂ) •
      (bondOperator b α ⟨j, Finset.mem_insert_self j _⟩
          ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ *
        c ⟨j, Finset.mem_insert_self j _⟩ *
        c ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩) := by
  have hjk : (⟨j, Finset.mem_insert_self j _⟩ : ({j, k} : Finset Site)) ≠
      ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ :=
    fun e => hl.ne (congrArg Subtype.val e)
  have h1 : coefficient J b ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
      ⟨j, Finset.mem_insert_self j _⟩ *
      c ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ *
      c ⟨j, Finset.mem_insert_self j _⟩ =
      coefficient J b ⟨j, Finset.mem_insert_self j _⟩
        ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ *
        c ⟨j, Finset.mem_insert_self j _⟩ *
        c ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ := by
    rw [coefficient_symm J h, neg_mul, neg_mul, mul_assoc, h.2.2.2.2 _ _ hjk.symm, mul_neg,
      neg_neg, mul_assoc]
  rw [operator_pair J hl, h1, ← two_smul ℂ, coefficient_of_isLink J (Λ := {j, k})
    (j := ⟨j, _⟩) (k := ⟨k, _⟩) hl, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
  congr 1
  ring

end Lattice

/-! ### The two spins of a link -/

section Example

open Kronecker

/-- The two sites of the `z`-link of the cell `p`. -/
abbrev zSites (p : ℤ × ℤ) : Finset Site :=
  {(p, 0), (p, 1)}

/-- Matrices `b_j^α` for the two sites of a `z`-link, on the tensor product of four planes. -/
def zB (p : ℤ × ℤ) (j : zSites p) (α : Fin 3) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  majoranaB (j : Site).2 α

/-- Matrices `c_j` for the two sites of a `z`-link, on the tensor product of four planes. -/
def zC (p : ℤ × ℤ) (j : zSites p) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  majoranaC (j : Site).2

/-- The matrices of the two sites of a `z`-link are Majorana operators. -/
theorem isMajorana_zB (p : ℤ × ℤ) : IsMajorana (zB p) (zC p) := by
  have hinj : ∀ j k : zSites p, j ≠ k → (j : Site).2 ≠ (k : Site).2 := by
    intro j k hjk e
    have hcell : ∀ a : zSites p, (a : Site).1 = p := fun a => by
      rcases Finset.mem_insert.1 a.2 with e | e
      · rw [e]
      · rw [Finset.mem_singleton.1 e]
    exact hjk (Subtype.ext (Prod.ext ((hcell j).trans (hcell k).symm) e))
  refine ⟨fun j α => ⟨majorana_isHermitian _ _, majorana_sq _ _⟩,
    fun j => ⟨majorana_isHermitian _ _, majorana_sq _ _⟩,
    fun j k α β hne => majorana_anticomm _ _ _ _ (hne.imp (hinj j k)
      fun hαβ e => hαβ (Fin.castSucc_injective _ e)),
    fun j k α => majorana_anticomm _ _ _ _ (Or.inr (Fin.castSucc_lt_last α).ne),
    fun j k hjk => majorana_anticomm _ _ _ _ (Or.inl (hinj j k hjk))⟩

/-- For the matrices of a `z`-link the operator `D` of the even site is `-(σ^z ⊗ σ^z) ⊗ 1`. -/
theorem gauge_zB_even (p : ℤ × ℤ) :
    gauge (zB p) (zC p) ⟨(p, 0), Finset.mem_insert_self _ _⟩ = -(parity ⊗ₖ 1) :=
  majorana_prod_zero

/-- For the matrices of a `z`-link the operator `D` of the odd site is `-1 ⊗ (σ^z ⊗ σ^z)`. -/
theorem gauge_zB_odd (p : ℤ × ℤ) :
    gauge (zB p) (zC p) ⟨(p, 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ =
      -(1 ⊗ₖ parity) :=
  majorana_prod_one

/-- The physical subspace of the matrices of a `z`-link contains the four basis vectors
`((a, a + 1), (b, b + 1))`, one for each state `(a, b)` of two spins 1/2. -/
theorem single_mem_physicalSubspace (p : ℤ × ℤ) (a b : Fin 2) :
    (Pi.single ((a, a + 1), (b, b + 1)) 1 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) ∈
      physicalSubspace (zB p) (zC p) := by
  have hs : ∀ a : Fin 2, (![1, -1] : Fin 2 → ℂ) a * ![1, -1] (a + 1) = -1 := by
    intro a
    fin_cases a <;> simp
  rintro ⟨j, hj⟩
  rcases Finset.mem_insert.1 hj with rfl | hj
  · rw [gauge_zB_even, neg_mulVec, parity_kronecker_one_mulVec_single, hs, Pi.single_neg,
      neg_neg]
  · obtain rfl := Finset.mem_singleton.1 hj
    rw [gauge_zB_odd, neg_mulVec, one_kronecker_parity_mulVec_single, hs, Pi.single_neg,
      neg_neg]

/-- The physical subspace is not the whole extended space: the basis vector `((0, 0), (0, 0))`
is not in it. -/
theorem single_notMem_physicalSubspace (p : ℤ × ℤ) :
    (Pi.single ((0, 0), (0, 0)) 1 : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℂ) ∉
      physicalSubspace (zB p) (zC p) := fun h => by
  have h1 := h ⟨(p, 0), Finset.mem_insert_self _ _⟩
  rw [gauge_zB_even, neg_mulVec, parity_kronecker_one_mulVec_single] at h1
  have h2 := congrFun h1 ((0, 0), (0, 0))
  simp at h2
  norm_num at h2

/-- For the matrices of a `z`-link the operator `(i/4) ∑ Â_jk c_j c_k` is
`-J_z (1 ⊗ σ^z) ⊗ (1 ⊗ σ^z)`. -/
theorem operator_zB (J : Fin 3 → ℝ) (p : ℤ × ℤ) :
    operator J (zB p) (zC p) =
      -((J 2 : ℂ) • ((1 ⊗ₖ pauliMatrix 2) ⊗ₖ (1 ⊗ₖ pauliMatrix 2))) := by
  rw [operator_pair_eq J (isLink_z p) (isMajorana_zB p), bondOperator, smul_mul_assoc,
    smul_mul_assoc, smul_smul]
  change _ • (majoranaB 0 2 * majoranaB 1 2 * majoranaC 0 * majoranaC 1) = _
  rw [majoranaB_mul_majoranaB_mul_majoranaC, ← neg_smul]
  congr 1
  linear_combination (J 2 : ℂ) * Complex.I_mul_I

end Example

/-! ### The extended Fock space -/

section Fock

open Kronecker

variable {Λ : Finset Site}

/-- The Pauli matrices of the module are the matrices `pauliMatrix`. -/
theorem sigma_eq_pauliMatrix : sigma = pauliMatrix :=
  rfl

/-- The operators `b_j^α`, `c_j` of the spins of `Λ` on the extended Fock space are Majorana
operators: each is Hermitian and has square `1`, and two of them with different indices
anticommute. -/
theorem fock_isMajorana (Λ : Finset Site) :
    (∀ j α, (fockB Λ j α).IsHermitian ∧ fockB Λ j α * fockB Λ j α = 1) ∧
      (∀ j, (fockC Λ j).IsHermitian ∧ fockC Λ j * fockC Λ j = 1) ∧
      (∀ j k α β, j ≠ k ∨ α ≠ β → fockB Λ j α * fockB Λ k β = -(fockB Λ k β * fockB Λ j α)) ∧
      (∀ j k α, fockB Λ j α * fockC Λ k = -(fockC Λ k * fockB Λ j α)) ∧
      ∀ j k, j ≠ k → fockC Λ j * fockC Λ k = -(fockC Λ k * fockC Λ j) :=
  isMajorana_fock Λ

/-- On the extended Fock space the operator `(i/4) ∑ Â_jk c_j c_k` is the Hamiltonian of the
Kitaev honeycomb model of the spins of `Λ` in which every Pauli operator `σ_j^α` is replaced by
`σ̃_j^α = i b_j^α c_j`. -/
theorem operator_fock_eq_ofSpins (J : Fin 3 → ℝ) (Λ : Finset Site) :
    operator J (fockB Λ) (fockC Λ) = ofSpins J Λ (spin (fockB Λ) (fockC Λ)) :=
  operator_eq_ofSpins J (isMajorana_fock Λ)

/-- A tensor product of diagonal operators is diagonal. -/
theorem tensorOperator_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → Fin 2 × Fin 2 → ℂ) :
    tensorOperator (fun l => Matrix.diagonal (d l)) = Matrix.diagonal fun x => ∏ l, d l (x l) := by
  ext x y
  simp only [tensorOperator, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

/-- The product of two Majorana operators of the same spin acts on the factor of this
spin only. -/
theorem fockMajorana_mul_fockMajorana (j : Λ) (i i' : Fin 4) :
    fockMajorana Λ j i * fockMajorana Λ j i' =
      tensorOperator fun l => if l = j then siteMajorana i * siteMajorana i' else 1 := by
  rw [fockMajorana, fockMajorana, tensorOperator_mul]
  congr 1
  funext l
  by_cases h1 : siteKey l < siteKey j
  · have hl : l ≠ j := fun e => h1.ne (by rw [e])
    simp only [if_pos h1, if_neg hl]
    exact parity_sq
  · by_cases h2 : l = j
    · simp only [if_neg h1, if_pos h2]
    · simp only [if_neg h1, if_neg h2, Matrix.one_mul]

/-- On the extended Fock space the operator `D_j = b_j^x b_j^y b_j^z c_j` acts by `-σ^z ⊗ σ^z`
on the factor of the spin `j` and by the identity on the other factors. -/
theorem gauge_fock (j : Λ) :
    gauge (fockB Λ) (fockC Λ) j = tensorOperator fun l => if l = j then -siteParity else 1 := by
  rw [gauge, fockB, fockB, fockB, fockC, fockMajorana_mul_fockMajorana, mul_assoc,
    fockMajorana_mul_fockMajorana, tensorOperator_mul]
  congr 1
  funext l
  by_cases h : l = j
  · simp only [if_pos h]
    rw [← mul_assoc]
    exact gamma_prod
  · simp only [if_neg h, Matrix.one_mul]

/-- The signs `1`, `-1` of the two states of a fermionic mode. -/
def modeSign : Fin 2 → ℂ :=
  ![1, -1]

/-- The operator `D_j` multiplies the basis vector `x` of the extended Fock space by minus the
parity of the two modes of the spin `j`. -/
theorem gauge_fock_mulVec_single (j : Λ) (x : Λ → Fin 2 × Fin 2) :
    gauge (fockB Λ) (fockC Λ) j *ᵥ Pi.single x 1 =
      Pi.single x (-(modeSign (x j).1 * modeSign (x j).2)) := by
  have hd : (fun l : Λ => if l = j then -siteParity else (1 : Matrix _ _ ℂ)) =
      fun l => Matrix.diagonal fun a : Fin 2 × Fin 2 =>
        if l = j then -(modeSign a.1 * modeSign a.2) else 1 := by
    funext l
    by_cases h : l = j
    · simp only [if_pos h]
      rw [siteParity, sigma_eq_pauliMatrix, pauliMatrix_two, diagonal_kronecker_diagonal,
        ← diagonal_neg]
      rfl
    · simp only [if_neg h]
      exact diagonal_one.symm
  rw [gauge_fock, hd, tensorOperator_diagonal, diagonal_mulVec_single, mul_one,
    Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- A basis vector `x` of the extended Fock space lies in the physical subspace exactly when
every spin has one of its two modes occupied: the physical subspace is spanned by the states of
`Λ` spins 1/2. -/
theorem single_mem_physicalSubspace_fock_iff (x : Λ → Fin 2 × Fin 2) :
    (Pi.single x 1 : (Λ → Fin 2 × Fin 2) → ℂ) ∈ physicalSubspace (fockB Λ) (fockC Λ) ↔
      ∀ j, (x j).1 ≠ (x j).2 := by
  have hs : ∀ a : Fin 2 × Fin 2, -(modeSign a.1 * modeSign a.2) = 1 ↔ a.1 ≠ a.2 := by
    rintro ⟨a, a'⟩
    fin_cases a <;> fin_cases a' <;> simp [modeSign] <;> norm_num
  refine forall_congr' fun j => ?_
  rw [gauge_fock_mulVec_single, ← hs]
  constructor
  · intro h
    simpa using congrFun h x
  · intro h
    rw [h]

/-- A scalar on the factor of one spin comes out of the tensor product. -/
theorem tensorOperator_ite_smul (a : ℂ) (j : Λ) (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    tensorOperator (fun l : Λ => if l = j then a • B else 1) =
      a • tensorOperator fun l : Λ => if l = j then B else 1 := by
  have h : (fun l : Λ => if l = j then a • B else 1) =
      fun l : Λ => (if l = j then a else 1) • if l = j then B else 1 := by
    funext l
    by_cases hl : l = j
    · simp only [if_pos hl]
    · simp only [if_neg hl, one_smul]
  rw [h, tensorOperator_smul, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- On the extended Fock space the operator `σ̃_j^z = i b_j^z c_j` acts by `-1 ⊗ σ^z` on the
factor of the spin `j` and by the identity on the other factors. -/
theorem spin_fock_two (j : Λ) :
    spin (fockB Λ) (fockC Λ) 2 j =
      tensorOperator fun l => if l = j then -(1 ⊗ₖ sigma 2) else 1 := by
  have h : siteMajorana 2 * siteMajorana 3 = Complex.I • (1 ⊗ₖ sigma 2) :=
    gamma_two_mul_gamma_three
  rw [spin, fockB, fockC]
  change Complex.I • (fockMajorana Λ j 2 * fockMajorana Λ j 3) = _
  rw [fockMajorana_mul_fockMajorana, h, tensorOperator_ite_smul, smul_smul, Complex.I_mul_I,
    ← tensorOperator_ite_smul, neg_one_smul]

/-- The operator `σ̃_j^z` multiplies the basis vector `x` of the extended Fock space by minus
the sign of the second mode of the spin `j`: the two physical states of a spin, `(0, 1)` and
`(1, 0)`, are its states up and down. -/
theorem spin_fock_two_mulVec_single (j : Λ) (x : Λ → Fin 2 × Fin 2) :
    spin (fockB Λ) (fockC Λ) 2 j *ᵥ Pi.single x 1 = Pi.single x (-modeSign (x j).2) := by
  have hd : (fun l : Λ => if l = j then -(1 ⊗ₖ sigma 2) else (1 : Matrix _ _ ℂ)) =
      fun l => Matrix.diagonal fun a : Fin 2 × Fin 2 => if l = j then -modeSign a.2 else 1 := by
    funext l
    by_cases h : l = j
    · simp only [if_pos h]
      rw [sigma_eq_pauliMatrix, pauliMatrix_two, ← diagonal_one, diagonal_kronecker_diagonal,
        ← diagonal_neg]
      congr 1
      funext a
      simp [modeSign]
    · simp only [if_neg h]
      exact diagonal_one.symm
  rw [spin_fock_two, hd, tensorOperator_diagonal, diagonal_mulVec_single, mul_one,
    Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

end Fock

end SpinLattice.majoranaHamiltonian
