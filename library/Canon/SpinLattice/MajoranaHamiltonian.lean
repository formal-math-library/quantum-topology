import Canon.Lemmas.SpinLattice.Gauge
import Canon.Lemmas.SpinLattice.Matrices
import Canon.SpinLattice.KitaevHamiltonian
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bond operators and the Hamiltonian of the Kitaev honeycomb model in Majorana operators

In the Kitaev honeycomb model each spin `j` is represented by four Majorana operators `b_j^x`,
`b_j^y`, `b_j^z`, `c_j` on an extended Fock space: Hermitian operators of square `1`, any two of
which anticommute. The physical subspace consists of the vectors fixed by all the operators
`D_j = b_j^x b_j^y b_j^z c_j`. The bond operator of two linked sites is `û_jk = i b_j^α b_k^α`,
where `α` is the type of the link, and the transformed Hamiltonian, the Hamiltonian of the model
with `σ̃_j^α = i b_j^α c_j` in the place of the Pauli operator `σ_j^α`, is
`H̃ = (i/4) ∑ Â_jk c_j c_k` with `Â_jk = 2 J_α û_jk` for linked sites and `Â_jk = 0` for the
other pairs, acting on the physical subspace. The Hamiltonian itself, as an entry, is
`HoneycombLattice.transformedHamiltonian`; this file gives the operators on the spins of a finite
set of sites.

The extended Fock space of the spins of a finite set `Λ` of sites is the tensor product over
the sites of the Fock spaces `ℂ² ⊗ ℂ²` of two fermionic modes, and the Majorana operators on it
are given by the Jordan–Wigner rule.

## Main definitions

* `SpinLattice.majoranaHamiltonian.IsMajorana b c`: the relations of the Majorana operators.
* `SpinLattice.majoranaHamiltonian.gauge b c j`: the operator `D_j`.
* `SpinLattice.majoranaHamiltonian.physicalSubspace b c`: the physical subspace.
* `SpinLattice.majoranaHamiltonian.bondOperator b α j k`: the bond operator `û_jk`.
* `SpinLattice.majoranaHamiltonian.coefficient J b j k`: the coefficient `Â_jk`.
* `SpinLattice.majoranaHamiltonian.operator J b c`: the operator `(i/4) ∑ Â_jk c_j c_k` on the
  extended space.
* `SpinLattice.majoranaHamiltonian.fockB Λ`, `SpinLattice.majoranaHamiltonian.fockC Λ`: the
  Majorana operators `b_j^α`, `c_j` of the spins of `Λ` on their extended Fock space.

## Main statements

* `SpinLattice.majoranaHamiltonian.isMajorana_fock`: the operators `fockB Λ`, `fockC Λ` satisfy
  the relations of Majorana operators.
-/

namespace SpinLattice

open Matrix kitaevHamiltonian Kronecker

namespace majoranaHamiltonian

variable {ι κ : Type*} [Fintype κ]

/-- The families `b_j^x`, `b_j^y`, `b_j^z`, `c_j` are Majorana operators: each of the operators
is Hermitian and has square `1`, and two operators with different indices anticommute. The
operators are matrices with rows and columns indexed by `κ`. -/
def IsMajorana [DecidableEq κ] (b : ι → Fin 3 → Matrix κ κ ℂ) (c : ι → Matrix κ κ ℂ) : Prop :=
  (∀ j α, (b j α).IsHermitian ∧ b j α * b j α = 1) ∧ (∀ j, (c j).IsHermitian ∧ c j * c j = 1) ∧
    (∀ j k α β, j ≠ k ∨ α ≠ β → b j α * b k β = -(b k β * b j α)) ∧
    (∀ j k α, b j α * c k = -(c k * b j α)) ∧ ∀ j k, j ≠ k → c j * c k = -(c k * c j)

/-- The operator `D_j = b_j^x b_j^y b_j^z c_j` of the spin `j`. -/
def gauge (b : ι → Fin 3 → Matrix κ κ ℂ) (c : ι → Matrix κ κ ℂ) (j : ι) : Matrix κ κ ℂ :=
  b j 0 * b j 1 * b j 2 * c j

/-- The physical subspace of the extended space: the vectors `ξ` with `D_j ξ = ξ` for every
spin `j`. -/
def physicalSubspace (b : ι → Fin 3 → Matrix κ κ ℂ) (c : ι → Matrix κ κ ℂ) :
    Submodule ℂ (κ → ℂ) where
  carrier := {ξ | ∀ j, gauge b c j *ᵥ ξ = ξ}
  add_mem' hξ hη j := by rw [mulVec_add, hξ j, hη j]
  zero_mem' j := mulVec_zero _
  smul_mem' a ξ hξ j := by rw [mulVec_smul, hξ j]

/-- The bond operator `û_jk = i b_j^α b_k^α` of two sites `j`, `k` joined by a link of the
type `α`. -/
def bondOperator (b : ι → Fin 3 → Matrix κ κ ℂ) (α : Fin 3) (j k : ι) : Matrix κ κ ℂ :=
  Complex.I • (b j α * b k α)

variable {Λ : Finset Site}

/-- The coefficient `Â_jk` of two sites `j`, `k` of a finite set `Λ` of sites of the honeycomb
lattice: it is `2 J_α û_jk` if the two sites are joined by a link, `α` being the type of the
link, and `0` if they are not. -/
def coefficient (J : Fin 3 → ℝ) (b : Λ → Fin 3 → Matrix κ κ ℂ) (j k : Λ) : Matrix κ κ ℂ :=
  ∑ α, if IsLink α j k ∨ IsLink α k j then (2 * J α : ℂ) • bondOperator b α j k else 0

/-- The operator `(i/4) ∑ Â_jk c_j c_k` on the extended space, the sum being over the ordered
pairs `(j, k)` of sites of `Λ`, so that every link is counted twice. -/
noncomputable def operator (J : Fin 3 → ℝ) (b : Λ → Fin 3 → Matrix κ κ ℂ)
    (c : Λ → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (Complex.I / 4) • ∑ j : Λ, ∑ k : Λ, coefficient J b j k * c j * c k

variable [DecidableEq κ]

/-- For Majorana operators the operator `(i/4) ∑ Â_jk c_j c_k` commutes with the operators
`D_l`. -/
theorem commute_gauge_operator (J : Fin 3 → ℝ) {b : Λ → Fin 3 → Matrix κ κ ℂ}
    {c : Λ → Matrix κ κ ℂ} (h : IsMajorana b c) (l : Λ) :
    Commute (gauge b c l) (operator J b c) := by
  refine Commute.smul_right (Commute.sum_right _ _ _ fun j _ => Commute.sum_right _ _ _
    fun k _ => ?_) _
  rw [coefficient, Finset.sum_mul, Finset.sum_mul]
  refine Commute.sum_right _ _ _ fun α _ => ?_
  split_ifs
  · rw [bondOperator, smul_smul, smul_mul_assoc, smul_mul_assoc]
    exact ((commute_mul_mul_mul_gauge h.2.2.1 h.2.2.2.1 h.2.2.2.2 j k l α).symm).smul_right _
  · rw [zero_mul, zero_mul]
    exact Commute.zero_right _

/-- For Majorana operators the operator `(i/4) ∑ Â_jk c_j c_k` maps the physical subspace to
itself. -/
theorem operator_mulVec_mem (J : Fin 3 → ℝ) {b : Λ → Fin 3 → Matrix κ κ ℂ}
    {c : Λ → Matrix κ κ ℂ} (h : IsMajorana b c) {ξ : κ → ℂ} (hξ : ξ ∈ physicalSubspace b c) :
    operator J b c *ᵥ ξ ∈ physicalSubspace b c := fun l => by
  rw [mulVec_mulVec, (commute_gauge_operator J h l).eq, ← mulVec_mulVec, hξ l]

/-! ### The extended Fock space -/

/-- The Pauli matrices `σ^x`, `σ^y`, `σ^z`. -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The four Majorana operators `b^x`, `b^y`, `b^z`, `c` of one spin, numbered `0`, `1`, `2`,
`3`, on the Fock space `ℂ² ⊗ ℂ²` of its two fermionic modes: `σ^x ⊗ 1`, `σ^y ⊗ 1`, `σ^z ⊗ σ^x`,
`σ^z ⊗ σ^y`. -/
def siteMajorana : Fin 4 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![sigma 0 ⊗ₖ 1, sigma 1 ⊗ₖ 1, sigma 2 ⊗ₖ sigma 0, sigma 2 ⊗ₖ sigma 1]

/-- The operator `σ^z ⊗ σ^z` on the Fock space `ℂ² ⊗ ℂ²` of one spin, the parity of the number
of fermions: it anticommutes with the four Majorana operators of the spin. -/
def siteParity : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  sigma 2 ⊗ₖ sigma 2

/-- The Majorana operators of one spin are the matrices `gamma`. -/
theorem siteMajorana_eq_gamma : siteMajorana = gamma := rfl

/-- The parity of one spin is the matrix `parity`. -/
theorem siteParity_eq_parity : siteParity = parity := rfl

section Tensor

variable {ι : Type*} [Fintype ι]

/-- The operator `⊗_l A_l` on the tensor product of copies of `ℂ² ⊗ ℂ²` indexed by `ι`, for a
family of operators `A_l` on `ℂ² ⊗ ℂ²`. The basis vectors of the tensor product are indexed by
the functions `ι → Fin 2 × Fin 2`, and the matrix entry of `⊗_l A_l` at `x`, `y` is the product
of the entries of the `A_l` at `x l`, `y l`. -/
def tensorOperator (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (ι → Fin 2 × Fin 2) (ι → Fin 2 × Fin 2) ℂ :=
  Matrix.of fun x y => ∏ l, A l (x l) (y l)

/-- The product of two tensor products of operators is the tensor product of the products. -/
theorem tensorOperator_mul [DecidableEq ι] (A B : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    tensorOperator A * tensorOperator B = tensorOperator fun l => A l * B l := by
  ext x z
  simp only [tensorOperator, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The tensor product of identity operators is the identity. -/
theorem tensorOperator_one [DecidableEq ι] :
    tensorOperator (fun _ : ι => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tensorOperator, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)

/-- The adjoint of a tensor product of operators is the tensor product of the adjoints. -/
theorem tensorOperator_conjTranspose (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (tensorOperator A)ᴴ = tensorOperator fun l => (A l)ᴴ := by
  ext x y
  simp only [tensorOperator, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]

/-- Scalars come out of a tensor product of operators, factor by factor. -/
theorem tensorOperator_smul (s : ι → ℂ) (A : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    tensorOperator (fun l => s l • A l) = (∏ l, s l) • tensorOperator A := by
  ext x y
  simp only [tensorOperator, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]

end Tensor

/-- The place of a site of the honeycomb lattice in the lexicographic order of the sites: by
the first coordinate of its cell, then by the second, then by its sublattice. -/
def siteKey (j : Site) : ℤ ×ₗ ℤ ×ₗ Fin 2 :=
  toLex (j.1.1, toLex (j.1.2, j.2))

/-- Different sites have different places in the lexicographic order. -/
theorem siteKey_injective : Function.Injective siteKey := by
  rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ h
  simp only [siteKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

variable (Λ : Finset Site)

/-- The Majorana operators of the spins of a finite set `Λ` of sites on the extended Fock space,
the tensor product over the sites of `Λ` of the Fock spaces `ℂ² ⊗ ℂ²` of two fermionic modes:
the operator number `i` of the spin `j` (`i = 0, 1, 2, 3` for `b_j^x`, `b_j^y`, `b_j^z`, `c_j`)
acts by the Majorana operator `siteMajorana i` on the factor of `j`, by the parity `σ^z ⊗ σ^z`
on the factors of the sites before `j` in the lexicographic order, and by the identity on the
other factors (the Jordan–Wigner rule). -/
def fockMajorana (j : Λ) (i : Fin 4) : Matrix (Λ → Fin 2 × Fin 2) (Λ → Fin 2 × Fin 2) ℂ :=
  tensorOperator fun l : Λ =>
    if siteKey l < siteKey j then siteParity else if l = j then siteMajorana i else 1

/-- The Majorana operators `b_j^x`, `b_j^y`, `b_j^z` of the spins of `Λ` on the extended Fock
space. -/
def fockB (j : Λ) (α : Fin 3) : Matrix (Λ → Fin 2 × Fin 2) (Λ → Fin 2 × Fin 2) ℂ :=
  fockMajorana Λ j α.castSucc

/-- The Majorana operators `c_j` of the spins of `Λ` on the extended Fock space. -/
def fockC (j : Λ) : Matrix (Λ → Fin 2 × Fin 2) (Λ → Fin 2 × Fin 2) ℂ :=
  fockMajorana Λ j 3

variable {Λ}

/-- The Majorana operators on the extended Fock space are Hermitian. -/
theorem fockMajorana_isHermitian (j : Λ) (i : Fin 4) : (fockMajorana Λ j i).IsHermitian := by
  rw [Matrix.IsHermitian, fockMajorana, tensorOperator_conjTranspose]
  congr 1
  funext l
  split_ifs
  · exact parity_isHermitian
  · exact gamma_isHermitian i
  · exact conjTranspose_one

/-- The Majorana operators on the extended Fock space have square `1`. -/
theorem fockMajorana_mul_self (j : Λ) (i : Fin 4) :
    fockMajorana Λ j i * fockMajorana Λ j i = 1 := by
  rw [fockMajorana, tensorOperator_mul, ← tensorOperator_one]
  congr 1
  funext l
  split_ifs
  · exact parity_sq
  · exact gamma_sq i
  · exact Matrix.one_mul 1

/-- Two Majorana operators on the extended Fock space with different indices anticommute. -/
theorem fockMajorana_anticomm {j k : Λ} {i i' : Fin 4} (h : j ≠ k ∨ i ≠ i') :
    fockMajorana Λ j i * fockMajorana Λ k i' = -(fockMajorana Λ k i' * fockMajorana Λ j i) := by
  have hneg : ∀ a : Λ, (∏ l : Λ, if l = a then (-1 : ℂ) else 1) = -1 := fun a => by
    rw [Finset.prod_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
  have hkey : ∀ {a b : Λ}, siteKey a = siteKey b → a = b :=
    fun e => Subtype.ext (siteKey_injective e)
  have hPγ : ∀ i : Fin 4, siteParity * siteMajorana i = -(siteMajorana i * siteParity) :=
    fun i => by rw [siteMajorana_eq_gamma, siteParity_eq_parity, gamma_parity, neg_neg]
  rw [fockMajorana, fockMajorana, tensorOperator_mul, tensorOperator_mul, ← neg_one_smul ℂ]
  by_cases hjk : j = k
  · subst hjk
    have hi : i ≠ i' := h.resolve_left fun h => h rfl
    rw [← hneg j, ← tensorOperator_smul]
    congr 1
    funext l
    by_cases h1 : siteKey l < siteKey j
    · have hl : l ≠ j := fun e => h1.ne (by rw [e])
      simp only [if_pos h1, if_neg hl, one_smul]
    · by_cases h2 : l = j
      · simp only [if_neg h1, if_pos h2, neg_one_smul]
        exact gamma_anticomm hi
      · simp only [if_neg h1, if_neg h2, one_smul]
  · rcases lt_or_gt_of_ne (fun e => hjk (hkey e) : siteKey j ≠ siteKey k) with hlt | hlt
    · rw [← hneg j, ← tensorOperator_smul]
      congr 1
      funext l
      by_cases h1 : siteKey l < siteKey j
      · have hl : l ≠ j := fun e => h1.ne (by rw [e])
        simp only [if_pos h1, if_pos (h1.trans hlt), if_neg hl, one_smul]
      · by_cases h2 : l = j
        · subst h2
          simp only [if_neg h1, if_pos hlt, if_true, neg_one_smul]
          exact gamma_parity i
        · simp only [if_neg h1, if_neg h2, one_smul, Matrix.one_mul, Matrix.mul_one]
    · rw [← hneg k, ← tensorOperator_smul]
      congr 1
      funext l
      by_cases h1 : siteKey l < siteKey k
      · have hl : l ≠ k := fun e => h1.ne (by rw [e])
        simp only [if_pos h1, if_pos (h1.trans hlt), if_neg hl, one_smul]
      · by_cases h2 : l = k
        · subst h2
          simp only [if_neg h1, if_pos hlt, if_true, neg_one_smul]
          exact hPγ i'
        · simp only [if_neg h1, if_neg h2, one_smul, Matrix.one_mul, Matrix.mul_one]

/-- The operators `b_j^α`, `c_j` on the extended Fock space of the spins of `Λ` are Majorana
operators: Hermitian, of square `1`, and anticommuting for different indices. -/
theorem isMajorana_fock (Λ : Finset Site) : IsMajorana (fockB Λ) (fockC Λ) :=
  ⟨fun j _ => ⟨fockMajorana_isHermitian j _, fockMajorana_mul_self j _⟩,
    fun j => ⟨fockMajorana_isHermitian j _, fockMajorana_mul_self j _⟩,
    fun _ _ _ _ h => fockMajorana_anticomm (h.imp_right fun hαβ e =>
      hαβ (Fin.castSucc_injective _ e)),
    fun _ _ α => fockMajorana_anticomm (Or.inr (Fin.castSucc_lt_last α).ne),
    fun _ _ h => fockMajorana_anticomm (Or.inl h)⟩

end majoranaHamiltonian

end SpinLattice
