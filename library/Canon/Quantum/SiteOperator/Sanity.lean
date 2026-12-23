import Canon.Quantum.SiteOperator
import Canon.Quantum.LocalOperator
import Canon.Quantum.Pauli
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Prod

/-!
# Tests for operators acting on a set of sites and for the support of an operator

The tests identify the operator `A ⊗ Id` with a Kronecker product after splitting a configuration
into its parts on and off the set of sites, compute its action on the basis states, show that
`A ↦ A ⊗ Id` respects products, adjoints and the identity and is injective, so that it carries
Hermitian matrices to Hermitian operators and unitary matrices to unitary operators, and that
operators acting on disjoint sets of sites commute. They characterise the operators of the form
`A ⊗ Id` by their matrix entries and prove the formal properties of these operators: every
operator has this form for the set of all sites, exactly the scalars have it for the empty set,
and the set of sites may be enlarged. The projector onto a basis state of one site acts on that
site and on no set of sites that misses it. For qubits the construction is the one for registers
of qubits, and the Pauli operators `σˣ`, `σʸ` and `σᶻ` on a qubit are the Pauli matrices
tensored with the identity; the exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of two qubits acts on
these two qubits, so that it is `2`-local and the Heisenberg Hamiltonian of a graph is a sum of
operators on the pairs of qubits joined by an edge.

For the support of an operator the tests show that the operators of the form `A ⊗ Id` for two
sets of sites have this form for the intersection of the two sets, so that every operator has
this form for its support, and has it for a set of sites exactly when the set contains the
support. The scalars are the operators with empty support; the support of a product, a sum or a
scalar multiple lies in the union of the supports, the adjoint has the same support, and
operators with disjoint supports commute. The projector onto a basis state of the site `s` has
support `{s}`, the Pauli operator `σˣ` on the qubit `e` has support `{e}`, and an operator on
qubits is `k`-local exactly when its support lies in a set of `k` qubits.
-/

namespace Quantum

namespace SiteOperatorTest

open scoped Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- Two operators with the same matrix in the basis of configurations are equal. -/
theorem eq_of_toEuclideanCLM_symm_eq
    {O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O = (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O') :
    O = O' := by
  simpa using congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) h

/-- The matrix of `localOpOn S A` in the basis of configurations. -/
theorem toEuclideanCLM_symm_localOpOn (S : Finset X)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn S A) =
      Matrix.of fun x y : ∀ x, L x =>
        if ∀ i, i ∉ S → x i = y i then A (fun i => x i) (fun i => y i) else 0 := by
  simp [localOpOn]

/-- After splitting each configuration into its part on `S` and its part off `S`, the matrix of
`localOpOn S A` is the Kronecker product of `A` with the identity matrix. -/
theorem localOpOn_eq_kronecker (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn S A) =
      (A ⊗ₖ (1 : Matrix (∀ i : {x // x ∉ S}, L i) (∀ i : {x // x ∉ S}, L i) ℂ)).submatrix
        (Equiv.piEquivPiSubtypeProd (· ∈ S) L) (Equiv.piEquivPiSubtypeProd (· ∈ S) L) := by
  rw [toEuclideanCLM_symm_localOpOn]
  ext x y
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.piEquivPiSubtypeProd_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · have h2 : (fun i : {x // x ∉ S} => x i) = fun i : {x // x ∉ S} => y i :=
      funext fun i => h i i.2
    rw [if_pos h, if_pos h2, mul_one]
  · have h2 : ¬(fun i : {x // x ∉ S} => x i) = fun i : {x // x ∉ S} => y i :=
      fun h' => h fun i hi => congrFun h' ⟨i, hi⟩
    rw [if_neg h, if_neg h2, mul_zero]

/-- The action of `A ⊗ Id` on a basis state: the configuration `y` is sent to the combination of
the configurations that agree with `y` outside `S`, with the entries of the column of `A` at the
restriction of `y` to `S` as coefficients. -/
theorem localOpOn_single (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
    (y : ∀ x, L x) :
    localOpOn S A (EuclideanSpace.single y 1) =
      ∑ u : ∀ i : S, L i, A u (fun i => y i) •
        EuclideanSpace.single (fun i => if h : i ∈ S then u ⟨i, h⟩ else y i) (1 : ℂ) := by
  ext x
  have h1 : (localOpOn S A (EuclideanSpace.single y 1)).ofLp x =
      if ∀ i, i ∉ S → x i = y i then A (fun i => x i) (fun i => y i) else 0 := by
    rw [localOpOn, Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct]
  rw [h1]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · rw [if_pos hxy, Finset.sum_eq_single fun i : S => x i]
    · rw [if_pos, mul_one]
      funext i
      by_cases hi : i ∈ S
      · rw [dif_pos hi]
      · rw [dif_neg hi, hxy i hi]
    · intro u _ hu
      rw [if_neg, mul_zero]
      intro hx
      refine hu (funext fun i => ?_)
      rw [hx]
      exact (dif_pos (c := (i : X) ∈ S) (t := fun h => u ⟨i, h⟩) (e := fun _ => y i) i.2).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine (Finset.sum_eq_zero fun u _ => ?_).symm
    rw [if_neg, mul_zero]
    intro hx
    refine hxy fun i hi => ?_
    rw [hx]
    exact dif_neg hi

/-- `A ↦ A ⊗ Id` is injective, as soon as every site has a state. -/
theorem localOpOn_injective (S : Finset X) (z : ∀ x, L x) :
    Function.Injective (localOpOn (L := L) S) := by
  intro A B h
  have h2 := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm h
  rw [toEuclideanCLM_symm_localOpOn, toEuclideanCLM_symm_localOpOn] at h2
  ext u v
  have h3 := congrFun (congrFun h2 fun i => if h : i ∈ S then u ⟨i, h⟩ else z i)
    fun i => if h : i ∈ S then v ⟨i, h⟩ else z i
  simp only [Matrix.of_apply] at h3
  have hc : ∀ i, i ∉ S → (if h : i ∈ S then u ⟨i, h⟩ else z i) =
      if h : i ∈ S then v ⟨i, h⟩ else z i := fun i hi => by rw [dif_neg hi, dif_neg hi]
  rw [if_pos hc, if_pos hc] at h3
  have hu : (fun i : S => if h : (i : X) ∈ S then u ⟨i, h⟩ else z i) = u :=
    funext fun i => by rw [dif_pos i.2]
  have hv : (fun i : S => if h : (i : X) ∈ S then v ⟨i, h⟩ else z i) = v :=
    funext fun i => by rw [dif_pos i.2]
  rw [hu, hv] at h3
  exact h3

/-- The identity on the sites of `S`, tensored with the identity, is the identity. -/
theorem localOpOn_one (S : Finset X) :
    localOpOn S (1 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) = 1 := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [localOpOn_eq_kronecker, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, map_one]

/-- `A ↦ A ⊗ Id` respects products. -/
theorem localOpOn_mul (S : Finset X) (A B : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (A * B) = localOpOn S A * localOpOn S B := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [map_mul, localOpOn_eq_kronecker, localOpOn_eq_kronecker, localOpOn_eq_kronecker,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

/-- `A ↦ A ⊗ Id` respects adjoints. -/
theorem star_localOpOn (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    star (localOpOn S A) = localOpOn S (star A) := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [map_star, localOpOn_eq_kronecker, localOpOn_eq_kronecker, Matrix.star_eq_conjTranspose,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- `A ↦ A ⊗ Id` is additive. -/
theorem localOpOn_add (S : Finset X) (A B : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (A + B) = localOpOn S A + localOpOn S B := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [map_add, toEuclideanCLM_symm_localOpOn, toEuclideanCLM_symm_localOpOn,
    toEuclideanCLM_symm_localOpOn]
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply]
  split_ifs
  · rfl
  · rw [add_zero]

/-- `A ↦ A ⊗ Id` commutes with multiplication by scalars. -/
theorem localOpOn_smul (S : Finset X) (c : ℂ) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (c • A) = c • localOpOn S A := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [map_smul, toEuclideanCLM_symm_localOpOn, toEuclideanCLM_symm_localOpOn]
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- `A ⊗ Id` is Hermitian when the matrix `A` is. -/
theorem isSelfAdjoint_localOpOn (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
    (hA : A.IsHermitian) : IsSelfAdjoint (localOpOn S A) := by
  rw [IsSelfAdjoint, star_localOpOn, Matrix.star_eq_conjTranspose, hA.eq]

/-- `A ⊗ Id` is unitary when the matrix `A` is. -/
theorem localOpOn_mem_unitary (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (∀ i : S, L i) ℂ) :
    localOpOn S A ∈ unitary (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) := by
  rw [Unitary.mem_iff, star_localOpOn, ← localOpOn_mul, ← localOpOn_mul,
    Matrix.mem_unitaryGroup_iff'.mp hA, Matrix.mem_unitaryGroup_iff.mp hA, localOpOn_one]
  exact ⟨rfl, rfl⟩

/-- The matrix of the product of an operator on the sites of `S` and an operator on the sites of
a set `T` disjoint from `S`: the entry at `(x, z)` is the product of the entries of the two
matrices at the restrictions of `x` and `z`, when `x` and `z` agree outside `S` and `T`. -/
theorem toEuclideanCLM_symm_localOpOn_mul {S T : Finset X} (h : Disjoint S T)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) (B : Matrix (∀ i : T, L i) (∀ i : T, L i) ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (localOpOn S A * localOpOn T B) =
      Matrix.of fun x z : ∀ x, L x =>
        if ∀ i, i ∉ S → i ∉ T → x i = z i then
          A (fun i => x i) (fun i => z i) * B (fun i => x i) (fun i => z i)
        else 0 := by
  rw [map_mul, toEuclideanCLM_symm_localOpOn, toEuclideanCLM_symm_localOpOn]
  ext x z
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hST : ∀ i, i ∈ S → i ∉ T := fun i hi hT => Finset.disjoint_left.mp h hi hT
  have hyS : ∀ i, i ∈ S → (if i ∈ S then z i else x i) = z i := fun i hi => if_pos hi
  have hyN : ∀ i, i ∉ S → (if i ∈ S then z i else x i) = x i := fun i hi => if_neg hi
  rw [Finset.sum_eq_single fun i => if i ∈ S then z i else x i]
  · rw [if_pos fun i hi => (hyN i hi).symm]
    have hA : (fun i : S => if (i : X) ∈ S then z i else x i) = fun i : S => z i :=
      funext fun i => hyS i i.2
    have hB : (fun i : T => if (i : X) ∈ S then z i else x i) = fun i : T => x i :=
      funext fun i => hyN i fun hi => hST i hi i.2
    rw [hA, hB]
    by_cases hC : ∀ i, i ∉ S → i ∉ T → x i = z i
    · rw [if_pos hC, if_pos]
      intro i hi
      by_cases hiS : i ∈ S
      · exact hyS i hiS
      · exact (hyN i hiS).trans (hC i hiS hi)
    · rw [if_neg hC, if_neg, mul_zero]
      intro hc
      exact hC fun i hiS hiT => (hyN i hiS).symm.trans (hc i hiT)
  · intro y _ hy
    by_cases h1 : ∀ i, i ∉ S → x i = y i
    · by_cases h2 : ∀ i, i ∉ T → y i = z i
      · refine absurd (funext fun i => ?_) hy
        by_cases hi : i ∈ S
        · exact (h2 i (hST i hi)).trans (hyS i hi).symm
        · exact (h1 i hi).symm.trans (hyN i hi).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

/-- Operators that act on disjoint sets of sites commute. -/
theorem localOpOn_mul_comm_of_disjoint {S T : Finset X} (h : Disjoint S T)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) (B : Matrix (∀ i : T, L i) (∀ i : T, L i) ℂ) :
    localOpOn S A * localOpOn T B = localOpOn T B * localOpOn S A := by
  apply eq_of_toEuclideanCLM_symm_eq
  rw [toEuclideanCLM_symm_localOpOn_mul h, toEuclideanCLM_symm_localOpOn_mul h.symm]
  ext x z
  simp only [Matrix.of_apply]
  by_cases hC : ∀ i, i ∉ S → i ∉ T → x i = z i
  · rw [if_pos hC, if_pos fun i hT hS => hC i hS hT, mul_comm]
  · rw [if_neg hC, if_neg fun hc => hC fun i hS hT => hc i hT hS]

/-- An operator has the form `A ⊗ Id` for the set `S` of sites if and only if its matrix vanishes
at the pairs of configurations that differ somewhere outside `S`, and its entry at a pair that
agrees outside `S` depends only on the restrictions of the two configurations to `S`. -/
theorem exists_eq_localOpOn_iff (S : Finset X)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    (∃ A, O = localOpOn S A) ↔
      (∀ x y : ∀ x, L x, ¬(∀ i, i ∉ S → x i = y i) →
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y = 0) ∧
      ∀ x y x' y' : ∀ x, L x, (∀ i ∈ S, x i = x' i) → (∀ i ∈ S, y i = y' i) →
        (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) →
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y =
          (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x' y' := by
  constructor
  · rintro ⟨A, rfl⟩
    rw [toEuclideanCLM_symm_localOpOn]
    refine ⟨fun x y h => by simp [h], fun x y x' y' hx hy h h' => ?_⟩
    simp only [Matrix.of_apply, if_pos h, if_pos h']
    congr 1
    · exact funext fun i => hx i i.2
    · exact funext fun i => hy i i.2
  · rintro ⟨h0, h1⟩
    rcases isEmpty_or_nonempty (∀ x, L x) with hE | hN
    · refine ⟨0, eq_of_toEuclideanCLM_symm_eq ?_⟩
      ext x
      exact (hE.false x).elim
    · obtain ⟨z⟩ := hN
      refine ⟨Matrix.of fun u v => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
        (fun i => if h : i ∈ S then u ⟨i, h⟩ else z i)
        (fun i => if h : i ∈ S then v ⟨i, h⟩ else z i), eq_of_toEuclideanCLM_symm_eq ?_⟩
      rw [toEuclideanCLM_symm_localOpOn]
      ext x y
      simp only [Matrix.of_apply]
      by_cases hxy : ∀ i, i ∉ S → x i = y i
      · rw [if_pos hxy]
        exact h1 x y _ _ (fun i hi => by simp [hi]) (fun i hi => by simp [hi]) hxy
          fun i hi => by simp [hi]
      · rw [if_neg hxy]
        exact h0 x y hxy

/-- An operator that acts only on the sites of `S` acts only on the sites of every larger set:
`A ⊗ Id` for `S` is of the form `B ⊗ Id` for each set `T` of sites that contains `S`. -/
theorem exists_localOpOn_eq_of_subset {S T : Finset X} (hST : S ⊆ T)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) : ∃ B, localOpOn S A = localOpOn T B := by
  obtain ⟨h0, h1⟩ := (exists_eq_localOpOn_iff S (localOpOn S A)).mp ⟨A, rfl⟩
  refine (exists_eq_localOpOn_iff T (localOpOn S A)).mpr
    ⟨fun x y hxy => h0 x y fun hS => hxy fun i hi => hS i fun hiS => hi (hST hiS),
      fun x y x' y' hx hy hxy hxy' => ?_⟩
  by_cases hS : ∀ i, i ∉ S → x i = y i
  · refine h1 x y x' y' (fun i hi => hx i (hST hi)) (fun i hi => hy i (hST hi)) hS fun i hi => ?_
    by_cases hiT : i ∈ T
    · rw [← hx i hiT, ← hy i hiT, hS i hi]
    · exact hxy' i hiT
  · have hS' : ¬∀ i, i ∉ S → x' i = y' i := fun hS' => hS fun i hi => by
      by_cases hiT : i ∈ T
      · rw [hx i hiT, hy i hiT, hS' i hi]
      · exact hxy i hiT
    rw [h0 x y hS, h0 x' y' hS']

/-- Every operator acts on the set of all sites: it is of the form `A ⊗ Id` for that set. -/
theorem exists_eq_localOpOn_univ
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    ∃ A, O = localOpOn Finset.univ A := by
  rw [exists_eq_localOpOn_iff]
  refine ⟨fun x y hxy => absurd (fun i hi => absurd (Finset.mem_univ i) hi) hxy,
    fun x y x' y' hx hy _ _ => ?_⟩
  rw [show x = x' from funext fun i => hx i (Finset.mem_univ i),
    show y = y' from funext fun i => hy i (Finset.mem_univ i)]

/-- An operator is of the form `A ⊗ Id` for the empty set of sites if and only if it is a scalar
multiple of the identity. -/
theorem exists_eq_localOpOn_empty_iff
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    (∃ A, O = localOpOn ∅ A) ↔ ∃ c : ℂ, O = c • 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨A (fun i => absurd i.2 (Finset.notMem_empty _))
      (fun i => absurd i.2 (Finset.notMem_empty _)), ?_⟩
    apply eq_of_toEuclideanCLM_symm_eq
    rw [map_smul, map_one, toEuclideanCLM_symm_localOpOn]
    ext x y
    have hA : ∀ u v : ∀ i : (∅ : Finset X), L i, A u v =
        A (fun i => absurd i.2 (Finset.notMem_empty _))
          (fun i => absurd i.2 (Finset.notMem_empty _)) := fun u v => by
      congr 1 <;> exact funext fun i => absurd i.2 (Finset.notMem_empty _)
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.notMem_empty, not_false_eq_true, forall_const]
    by_cases hxy : x = y
    · rw [if_pos (fun i => congrFun hxy i), if_pos hxy, mul_one]
      exact hA _ _
    · rw [if_neg (fun h => hxy (funext h)), if_neg hxy, mul_zero]
  · rintro ⟨c, rfl⟩
    exact ⟨c • 1, by rw [localOpOn_smul, localOpOn_one]⟩

/-- The projector onto the configurations whose state at the site `s` is `a` acts on the site
`s` alone: it is of the form `A ⊗ Id` for the set `{s}`. -/
theorem exists_diagonal_site_eq_localOpOn (s : X) (a : L s) :
    ∃ A, Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun x : ∀ x, L x => if x s = a then (1 : ℂ) else 0) =
        localOpOn {s} A := by
  rw [exists_eq_localOpOn_iff]
  simp only [StarAlgEquiv.symm_apply_apply, Finset.mem_singleton, forall_eq]
  refine ⟨fun x y hxy => Matrix.diagonal_apply_ne _ fun h => hxy fun i _ => congrFun h i,
    fun x y x' y' hx hy hxy hxy' => ?_⟩
  have key : x = y ↔ x' = y' := by
    constructor
    · intro h
      funext i
      by_cases hi : i = s
      · subst hi
        rw [← hx, ← hy, h]
      · exact hxy' i hi
    · intro h
      funext i
      by_cases hi : i = s
      · subst hi
        rw [hx, hy, h]
      · exact hxy i hi
  by_cases h : x = y
  · have h' := key.mp h
    subst h
    subst h'
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, hx]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ fun h' => h (key.mpr h')]

/-- The projector onto the configurations whose state at the site `s` is `a` is not of the form
`A ⊗ Id` for a set of sites that misses `s`, as soon as the site `s` has a second state and the
other sites have at least one. -/
theorem diagonal_site_ne_localOpOn (s : X) (a b : L s) (hab : a ≠ b) (z : ∀ x, L x)
    (T : Finset X) (hs : s ∉ T) (A : Matrix (∀ i : T, L i) (∀ i : T, L i) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun x : ∀ x, L x => if x s = a then (1 : ℂ) else 0) ≠
        localOpOn T A := by
  intro hA
  obtain ⟨-, h1⟩ := (exists_eq_localOpOn_iff T _).mp ⟨A, hA⟩
  simp only [StarAlgEquiv.symm_apply_apply] at h1
  have hT : ∀ i ∈ T, Function.update z s a i = Function.update z s b i := fun i hi => by
    have his : i ≠ s := fun h => hs (h ▸ hi)
    rw [Function.update_of_ne his, Function.update_of_ne his]
  have h := h1 (Function.update z s a) (Function.update z s a) (Function.update z s b)
    (Function.update z s b) hT hT (fun _ _ => rfl) (fun _ _ => rfl)
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Function.update_self,
    Function.update_self, if_pos rfl, if_neg (Ne.symm hab)] at h
  exact one_ne_zero h

/-- A system with a qubit at the site `0` and a three-state site `1`: the projector onto the
state `0` of the qubit acts on the qubit alone and does not act on the other site alone. -/
theorem localOpOn_qubit_qutrit :
    (∃ A, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun x : ∀ i : Fin 2, Fin ((i : ℕ) + 2) =>
          if x 0 = 0 then (1 : ℂ) else 0) =
        localOpOn (L := fun i : Fin 2 => Fin ((i : ℕ) + 2)) {0} A) ∧
      ∀ A, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun x : ∀ i : Fin 2, Fin ((i : ℕ) + 2) =>
          if x 0 = 0 then (1 : ℂ) else 0) ≠
        localOpOn (L := fun i : Fin 2 => Fin ((i : ℕ) + 2)) {1} A :=
  ⟨exists_diagonal_site_eq_localOpOn (L := fun i : Fin 2 => Fin ((i : ℕ) + 2)) 0 0,
    diagonal_site_ne_localOpOn (L := fun i : Fin 2 => Fin ((i : ℕ) + 2)) 0 0 1
      (by decide) (fun _ => 0) {1} (by decide)⟩

/-- The Pauli operator `σˣ` on the qubit `e` is `σˣ ⊗ Id`: the matrix `σˣ` on the tensor factor
of `e`, tensored with the identity on the other qubits. -/
theorem pauliX_eq_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    pauliX e = localOpOn (L := fun _ : ι => ZMod 2) {e}
      (Matrix.of fun u v : ({e} : Finset ι) → ZMod 2 =>
        if u ⟨e, Finset.mem_singleton_self e⟩ = v ⟨e, Finset.mem_singleton_self e⟩ + 1 then 1
        else 0) := by
  rw [pauliX, localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Finset.mem_singleton]
  by_cases h : x = y + Pi.single e 1
  · subst h
    rw [if_pos rfl, if_pos fun i hi => by simp [Pi.single_eq_of_ne hi], if_pos (by simp)]
  · rw [if_neg h]
    by_cases h2 : ∀ i, ¬i = e → x i = y i
    · rw [if_pos h2, if_neg]
      intro h3
      refine h (funext fun i => ?_)
      by_cases hi : i = e
      · subst hi
        simpa using h3
      · simp [Pi.single_eq_of_ne hi, h2 i hi]
    · rw [if_neg h2]

/-- The Pauli operator `σᶻ` on the qubit `e` is `σᶻ ⊗ Id`: the diagonal matrix `σᶻ` on the
tensor factor of `e`, tensored with the identity on the other qubits. -/
theorem pauliZ_eq_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    pauliZ e = localOpOn (L := fun _ : ι => ZMod 2) {e}
      (Matrix.diagonal fun u : ({e} : Finset ι) → ZMod 2 =>
        if u ⟨e, Finset.mem_singleton_self e⟩ = 0 then 1 else -1) := by
  rw [pauliZ, localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Finset.mem_singleton, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos fun _ _ => rfl, if_pos rfl]
  · rw [if_neg h]
    by_cases h2 : ∀ i, ¬i = e → x i = y i
    · rw [if_pos h2, if_neg]
      intro h3
      refine h (funext fun i => ?_)
      by_cases hi : i = e
      · subst hi
        exact congrFun h3 ⟨i, Finset.mem_singleton_self i⟩
      · exact h2 i hi
    · rw [if_neg h2]

/-- The Pauli operator `σʸ` on the qubit `e` is `σʸ ⊗ Id`: the matrix `σʸ` on the tensor factor
of `e`, tensored with the identity on the other qubits. -/
theorem pauliY_eq_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    pauliY e = localOpOn (L := fun _ : ι => ZMod 2) {e}
      (Matrix.of fun u v : ({e} : Finset ι) → ZMod 2 =>
        if u ⟨e, Finset.mem_singleton_self e⟩ = v ⟨e, Finset.mem_singleton_self e⟩ + 1 then
          (if v ⟨e, Finset.mem_singleton_self e⟩ = 0 then Complex.I else -Complex.I)
        else 0) := by
  rw [pauliY, localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Finset.mem_singleton]
  by_cases h : x = y + Pi.single e 1
  · subst h
    have h1 : ∀ i, ¬i = e → (y + Pi.single e (1 : ZMod 2) : ι → ZMod 2) i = y i := fun i hi => by
      simp [Pi.single_eq_of_ne hi]
    have h2 : (y + Pi.single e (1 : ZMod 2) : ι → ZMod 2) e = y e + 1 := by simp
    rw [if_pos (rfl : (y + Pi.single e (1 : ZMod 2) : ι → ZMod 2) = y + Pi.single e 1), if_pos h1,
      if_pos h2]
  · rw [if_neg h]
    by_cases h2 : ∀ i, ¬i = e → x i = y i
    · rw [if_pos h2, if_neg]
      intro h3
      refine h (funext fun i => ?_)
      by_cases hi : i = e
      · subst hi
        simpa using h3
      · simp [Pi.single_eq_of_ne hi, h2 i hi]
    · rw [if_neg h2]

/-- The Heisenberg exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of two qubits `e` and `f`, the summand
of the Heisenberg Hamiltonian for the edge `⟨e, f⟩`, acts only on the tensor factors of these
two qubits. -/
theorem exists_exchange_eq_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (e f : ι) :
    ∃ A, pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f =
      localOpOn (L := fun _ : ι => ZMod 2) {e, f} A := by
  have he : ({e} : Finset ι) ⊆ {e, f} := by simp
  have hf : ({f} : Finset ι) ⊆ {e, f} := by simp
  obtain ⟨Xe, hXe⟩ : ∃ B, pauliX e = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliX_eq_localOpOn e ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) he _
  obtain ⟨Xf, hXf⟩ : ∃ B, pauliX f = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliX_eq_localOpOn f ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) hf _
  obtain ⟨Ye, hYe⟩ : ∃ B, pauliY e = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliY_eq_localOpOn e ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) he _
  obtain ⟨Yf, hYf⟩ : ∃ B, pauliY f = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliY_eq_localOpOn f ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) hf _
  obtain ⟨Ze, hZe⟩ : ∃ B, pauliZ e = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliZ_eq_localOpOn e ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) he _
  obtain ⟨Zf, hZf⟩ : ∃ B, pauliZ f = localOpOn (L := fun _ : ι => ZMod 2) {e, f} B :=
    pauliZ_eq_localOpOn f ▸ exists_localOpOn_eq_of_subset (L := fun _ : ι => ZMod 2) hf _
  exact ⟨Xe * Xf + Ye * Yf + Ze * Zf, by
    rw [localOpOn_add, localOpOn_add, localOpOn_mul, localOpOn_mul, localOpOn_mul, ← hXe, ← hXf,
      ← hYe, ← hYf, ← hZe, ← hZf]⟩

/-- The exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of two different qubits is `2`-local. -/
theorem isLocal_two_exchange {ι : Type*} [Fintype ι] [DecidableEq ι] {e f : ι} (h : e ≠ f) :
    IsLocal 2 (pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f) := by
  obtain ⟨A, hA⟩ := exists_exchange_eq_localOpOn e f
  exact ⟨{e, f}, Finset.card_pair h, A, hA⟩

/-- The Heisenberg Hamiltonian `J ∑ (σˣ σˣ + σʸ σʸ + σᶻ σᶻ)` of a finite set of edges between
qubits is a sum of operators that each act on the two qubits of an edge. -/
theorem exists_heisenberg_eq_sum_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (J : ℂ)
    (edges : Finset (ι × ι)) :
    ∃ A : ∀ p : ι × ι, Matrix (({p.1, p.2} : Finset ι) → ZMod 2)
        (({p.1, p.2} : Finset ι) → ZMod 2) ℂ,
      J • ∑ p ∈ edges,
          (pauliX p.1 * pauliX p.2 + pauliY p.1 * pauliY p.2 + pauliZ p.1 * pauliZ p.2) =
        ∑ p ∈ edges, localOpOn (L := fun _ : ι => ZMod 2) {p.1, p.2} (A p) := by
  choose A hA using fun p : ι × ι => exists_exchange_eq_localOpOn p.1 p.2
  refine ⟨fun p => J • A p, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [localOpOn_smul, hA]

/-- For a register of qubits, `localOpOn` is the operator `A ⊗ Id` on qubits. -/
theorem localOp_eq_localOpOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S A = localOpOn (L := fun _ : ι => ZMod 2) S A :=
  rfl

/-- An operator that acts only on the sites of `S` and only on the sites of `T` acts only on the
sites of `S ∩ T`. -/
theorem exists_eq_localOpOn_inter {S T : Finset X}
    {O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (hS : ∃ A, O = localOpOn S A) (hT : ∃ B, O = localOpOn T B) :
    ∃ C, O = localOpOn (S ∩ T) C := by
  obtain ⟨hS0, hS1⟩ := (exists_eq_localOpOn_iff S O).mp hS
  obtain ⟨hT0, hT1⟩ := (exists_eq_localOpOn_iff T O).mp hT
  refine (exists_eq_localOpOn_iff (S ∩ T) O).mpr ⟨fun x y hxy => ?_, fun x y x' y' hx hy hxy hxy' => ?_⟩
  · by_cases hxS : ∀ i, i ∉ S → x i = y i
    · by_cases hxT : ∀ i, i ∉ T → x i = y i
      · refine absurd (fun i hi => ?_) hxy
        by_cases hiS : i ∈ S
        · exact hxT i fun hiT => hi (Finset.mem_inter.mpr ⟨hiS, hiT⟩)
        · exact hxS i hiS
      · exact hT0 x y hxT
    · exact hS0 x y hxS
  · have hST : ∀ i, i ∉ S → i ∉ S ∩ T := fun i hi h => hi (Finset.mem_inter.mp h).1
    have hTS : ∀ i, i ∉ T → i ∉ S ∩ T := fun i hi h => hi (Finset.mem_inter.mp h).2
    have hA : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O x y =
        (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O (fun i => if i ∈ S then x i else x' i)
          (fun i => if i ∈ S then y i else y' i) :=
      hS1 x y _ _ (fun i hi => by simp [hi]) (fun i hi => by simp [hi])
        (fun i hi => hxy i (hST i hi)) fun i hi => by simp [hi, hxy' i (hST i hi)]
    rw [hA]
    refine hT1 _ _ x' y' (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      fun i hi => hxy' i (hTS i hi)
    · by_cases hiS : i ∈ S
      · simp [hiS, hx i (Finset.mem_inter.mpr ⟨hiS, hi⟩)]
      · simp [hiS]
    · by_cases hiS : i ∈ S
      · simp [hiS, hy i (Finset.mem_inter.mpr ⟨hiS, hi⟩)]
      · simp [hiS]
    · by_cases hiS : i ∈ S
      · simp [hiS, hxy i (hTS i hi)]
      · simp [hiS, hxy' i (hST i hiS)]

/-- An operator acts only on the sites of its support: the support is a finite set `S` of sites
for which the operator is of the form `A ⊗ Id`. -/
theorem exists_eq_localOpOn_support
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    ∃ S : Finset X, (S : Set X) = support O ∧ ∃ A, O = localOpOn S A := by
  classical
  refine ⟨(Finset.univ.filter fun S : Finset X => ∃ A, O = localOpOn S A).inf id, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_coe, Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, id]
    rfl
  · exact Finset.inf_induction (p := fun S : Finset X => ∃ A, O = localOpOn S A)
      (exists_eq_localOpOn_univ O) (fun S hS T hT => exists_eq_localOpOn_inter hS hT)
      fun S hS => (Finset.mem_filter.mp hS).2

/-- An operator is of the form `A ⊗ Id` for the set `S` of sites, an operator `A` on the tensor
factors in `S` tensored with the identity, if and only if `S` contains its support. -/
theorem support_subset_iff (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))
    (S : Finset X) : support O ⊆ S ↔ ∃ A, O = localOpOn S A := by
  constructor
  · intro h
    obtain ⟨S₀, hS₀, A, rfl⟩ := exists_eq_localOpOn_support O
    exact exists_localOpOn_eq_of_subset (Finset.coe_subset.mp (hS₀ ▸ h)) A
  · exact fun h x hx => hx S h

/-- The support of `A ⊗ Id`, for an operator `A` on the tensor factors in `S`, lies in `S`. -/
theorem support_localOpOn_subset (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    support (localOpOn S A) ⊆ S :=
  (support_subset_iff _ S).mpr ⟨A, rfl⟩

/-- The operators with empty support are the scalar multiples of the identity. -/
theorem support_eq_empty_iff
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support O = ∅ ↔ ∃ c : ℂ, O = c • 1 := by
  rw [← exists_eq_localOpOn_empty_iff, ← support_subset_iff, Finset.coe_empty,
    Set.subset_empty_iff]

/-- The identity has empty support. -/
theorem support_one :
    support (1 : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) = ∅ :=
  (support_eq_empty_iff _).mpr ⟨1, (one_smul ℂ _).symm⟩

/-- Two operators are both of the form `A ⊗ Id` for one finite set of sites, which is the union
of their supports. -/
theorem exists_eq_localOpOn_union_support
    (O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    ∃ S : Finset X, (S : Set X) = support O ∪ support O' ∧
      (∃ A, O = localOpOn S A) ∧ ∃ A', O' = localOpOn S A' := by
  obtain ⟨S, hS, A, rfl⟩ := exists_eq_localOpOn_support O
  obtain ⟨S', hS', A', rfl⟩ := exists_eq_localOpOn_support O'
  refine ⟨S ∪ S', by rw [Finset.coe_union, hS, hS'],
    exists_localOpOn_eq_of_subset Finset.subset_union_left A,
    exists_localOpOn_eq_of_subset Finset.subset_union_right A'⟩

/-- The support of a product lies in the union of the supports of the factors. -/
theorem support_mul_subset
    (O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (O * O') ⊆ support O ∪ support O' := by
  obtain ⟨S, hS, ⟨A, rfl⟩, A', rfl⟩ := exists_eq_localOpOn_union_support O O'
  rw [← hS, ← localOpOn_mul]
  exact support_localOpOn_subset S _

/-- The support of a sum lies in the union of the supports of the summands. -/
theorem support_add_subset
    (O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (O + O') ⊆ support O ∪ support O' := by
  obtain ⟨S, hS, ⟨A, rfl⟩, A', rfl⟩ := exists_eq_localOpOn_union_support O O'
  rw [← hS, ← localOpOn_add]
  exact support_localOpOn_subset S _

/-- The support of a scalar multiple of an operator lies in the support of the operator. -/
theorem support_smul_subset (c : ℂ)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (c • O) ⊆ support O := by
  obtain ⟨S, hS, A, rfl⟩ := exists_eq_localOpOn_support O
  rw [← hS, ← localOpOn_smul]
  exact support_localOpOn_subset S _

/-- The adjoint of an operator has the same support. -/
theorem support_star (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    support (star O) = support O := by
  have key : ∀ O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x),
      support (star O) ⊆ support O := fun O => by
    obtain ⟨S, hS, A, rfl⟩ := exists_eq_localOpOn_support O
    rw [← hS, star_localOpOn]
    exact support_localOpOn_subset S _
  exact Set.Subset.antisymm (key O) (by simpa using key (star O))

/-- Operators with disjoint supports commute. -/
theorem mul_comm_of_disjoint_support
    {O O' : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)}
    (h : Disjoint (support O) (support O')) : O * O' = O' * O := by
  obtain ⟨S, hS, A, rfl⟩ := exists_eq_localOpOn_support O
  obtain ⟨S', hS', A', rfl⟩ := exists_eq_localOpOn_support O'
  rw [← hS, ← hS', Finset.disjoint_coe] at h
  exact localOpOn_mul_comm_of_disjoint h A A'

/-- The projector onto the configurations whose state at the site `s` is `a` has support `{s}`,
as soon as the site `s` has a second state and the other sites have at least one. -/
theorem support_diagonal_site (s : X) (a b : L s) (hab : a ≠ b) (z : ∀ x, L x) :
    support (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun x : ∀ x, L x => if x s = a then (1 : ℂ) else 0)) = {s} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr fun S hS => ?_)
  · rw [← Finset.coe_singleton]
    exact (support_subset_iff _ {s}).mpr (exists_diagonal_site_eq_localOpOn s a)
  · by_contra hs
    obtain ⟨A, hA⟩ := hS
    exact diagonal_site_ne_localOpOn s a b hab z S hs A hA

/-- The support of the Pauli operator `σˣ` on the qubit `e` is `{e}`. -/
theorem support_pauliX {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι) :
    support (L := fun _ : ι => ZMod 2) (pauliX e) = {e} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr fun S hS => ?_)
  · rw [← Finset.coe_singleton]
    exact (support_subset_iff _ {e}).mpr ⟨_, pauliX_eq_localOpOn e⟩
  · by_contra he
    have h0 := ((exists_eq_localOpOn_iff S (pauliX e)).mp hS).1 (Pi.single e 1) 0 fun h => by
      have h1 := h e he
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    rw [pauliX, StarAlgEquiv.symm_apply_apply, Matrix.of_apply, if_pos (zero_add _).symm] at h0
    exact one_ne_zero h0

/-- The exchange term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of two qubits `e` and `f` has its support in
`{e, f}`. -/
theorem support_exchange_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (e f : ι) :
    support (L := fun _ : ι => ZMod 2)
      (pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f) ⊆ {e, f} := by
  have h := (support_subset_iff (L := fun _ : ι => ZMod 2) _ {e, f}).mpr
    (exists_exchange_eq_localOpOn e f)
  rwa [Finset.coe_insert, Finset.coe_singleton] at h

/-- An operator on a register of qubits is `k`-local if and only if its support lies in a set of
`k` qubits. -/
theorem isLocal_iff_support_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal k O ↔ ∃ S : Finset ι, S.card = k ∧ support (L := fun _ : ι => ZMod 2) O ⊆ S :=
  exists_congr fun S => and_congr_right fun _ =>
    (support_subset_iff (L := fun _ : ι => ZMod 2) O S).symm

end SiteOperatorTest

end Quantum
