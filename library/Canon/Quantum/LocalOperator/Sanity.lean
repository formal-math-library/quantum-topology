import Canon.Quantum.LocalOperator
import Canon.Lemmas.Quantum.PauliString
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tests for local operators on a register of qubits

* The tensor form of `localOp S A`: its matrix is the Kronecker product of `A` and an identity
  matrix, under the identification of the bit strings on all the qubits with the pairs of a bit
  string on `S` and a bit string on the complement of `S`.
* Its action on vectors and on basis vectors, with an example on two qubits.
* `localOp S` is an injective homomorphism of star algebras, and operators acting on disjoint sets
  of qubits commute.
* The Pauli operators at a qubit `e` are `localOp {e}` of the Pauli matrices; they are supported
  on `{e}` and on no set that does not contain `e`.
* The operators supported on the empty set are the multiples of the identity, and every operator
  is supported on the set of all qubits.
* Supports under enlarging the set, adjoints, sums, scalar multiples and products.
* An operator is supported on `S` exactly when it commutes with the Pauli operators `σˣ` and `σᶻ`
  at all the qubits outside `S`.
* Diagonal operators: the vertex projections of the Fibonacci code are commuting projections, each
  supported on the edges at its vertex.
* Each term of the Heisenberg Hamiltonian is supported on the two ends of its edge, and the
  controlled-NOT operation is supported on its control and target qubits but not on the target
  alone, although it changes only the target.
* Local operators: an operator is `k`-local exactly when its matrix is a Kronecker product
  `A ⊗ Id` for some set of `k` qubits, and exactly when it commutes with `σˣ` and `σᶻ` at all the
  qubits outside such a set; it changes bits only inside that set. The Pauli operators at a qubit
  are `1`-local and not `0`-local, the `0`-local operators are the multiples of the identity,
  `σˣ σˣ` over two qubits is `2`-local and not `1`-local; on `n` qubits every operator is
  `n`-local and none is `k`-local for `k > n`; up to `n`, being `k`-local means being supported on
  at most `k` qubits, so that locality is monotone in `k` and passes to adjoints, and to sums and
  products with the numbers of qubits added. The terms of the Heisenberg Hamiltonian are
  `2`-local and the vertex projection at a vertex with `k` edges is `k`-local. Of the gates of the
  standard gate set, the Hadamard gate and the `T`-gate at a qubit are `1`-local, and the
  controlled-NOT operation is `2`-local and not `1`-local.
* For fewer than all the qubits, `k`-locality is a proper condition: the product of `σˣ` over all
  the qubits is `k`-local for no `k` less than their number, and a `k`-local operator commutes with
  the Pauli operators at one qubit at least. On a register split into three blocks, the operator
  `Id ⊗ A ⊗ Id` of a matrix `A` on the middle block is local for the number of qubits in that
  block.
-/

namespace Quantum

namespace LocalOperatorTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor form: under the identification of the bit strings on `ι` with the pairs of a bit
string on `S` and a bit string on the complement of `S`, the matrix of `localOp S A` is the
Kronecker product of `A` and the identity matrix. -/
theorem localOp_eq_kronecker (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S A = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.reindex (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm
        (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm
        (Matrix.kronecker A (1 : Matrix ({i // i ∉ S} → ZMod 2) ({i // i ∉ S} → ZMod 2) ℂ))) := by
  rw [localOp]
  congr 1
  ext x y
  have h : ((fun i : {i // i ∉ S} => x i) = fun i : {i // i ∉ S} => y i) ↔
      ∀ i, i ∉ S → x i = y i := by
    rw [funext_iff, Subtype.forall]
  simp only [Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.piEquivPiSubtypeProd_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, h, mul_ite, mul_one, mul_zero]

/-- The action of `localOp S A` on a vector: the value of the image at a bit string `x` is the sum
over the bit strings `u` on `S` of the entry of `A` at the restriction of `x` to `S` and `u`,
times the value of the vector at the bit string obtained from `x` by replacing its bits in `S` by
those of `u`. -/
theorem localOp_apply (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ)
    (ψ : EuclideanSpace ℂ (ι → ZMod 2)) (x : ι → ZMod 2) :
    (localOp S A ψ).ofLp x = ∑ u : S → ZMod 2,
      A (fun i => x i) u * ψ.ofLp (fun i => if h : i ∈ S then u ⟨i, h⟩ else x i) := by
  simp only [localOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm
    (fun p => (if ∀ i, i ∉ S → x i =
        (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm p i
      then A (fun i => x i)
        (fun i => (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm p i)
      else 0) * ψ.ofLp ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm p))
    _ (fun p => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (fun i : {i // i ∉ S} => x i)]
  · have h1 : ∀ i, i ∉ S → x i = (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S)
        fun _ => ZMod 2).symm (u, fun i : {i // i ∉ S} => x i) i := by
      intro i hi
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]
    rw [if_pos h1]
    congr 2
    · funext i
      simp [Equiv.piEquivPiSubtypeProd_symm_apply]
  · intro w _ hw
    rw [if_neg, zero_mul]
    intro h
    apply hw
    funext i
    have := h i i.2
    simpa [Equiv.piEquivPiSubtypeProd_symm_apply, i.2] using this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The action of `localOp S A` on a basis vector: it replaces the bits in `S` of the bit string
`y` by the bits of `u`, with coefficient the entry of `A` at `u` and the restriction of `y`. -/
theorem localOp_apply_single (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ)
    (y : ι → ZMod 2) :
    localOp S A (EuclideanSpace.single y 1) = ∑ u : S → ZMod 2,
      A u (fun i => y i) •
        EuclideanSpace.single (fun i => if h : i ∈ S then u ⟨i, h⟩ else y i) 1 := by
  ext x
  rw [localOp_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, PiLp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (fun i : S => y i), Finset.sum_eq_single (fun i : S => x i)]
  · have h : ((fun i => if h : i ∈ S then y i else x i) = y) ↔
        (x = fun i => if h : i ∈ S then x i else y i) := by
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simpa [hi] using congrFun h i
      · intro h
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simpa [hi] using congrFun h i
    simp only [h]
  · intro u _ hu
    rw [if_neg]
    intro h
    apply hu
    funext i
    have := congrFun h i
    simpa [i.2] using this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    rw [if_neg]
    intro h
    apply hu
    funext i
    have := congrFun h i
    simpa [i.2] using this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- On two qubits, the operator `|0⟩⟨1|` on the first qubit sends `|10⟩` to `|00⟩`: the bit of
the second qubit is kept. -/
theorem localOp_two_qubits :
    localOp ({0} : Finset (Fin 2))
      (Matrix.of fun u v => if u ⟨0, Finset.mem_singleton_self 0⟩ = 0 ∧
        v ⟨0, Finset.mem_singleton_self 0⟩ = 1 then 1 else 0)
      (EuclideanSpace.single ![1, 0] 1) = EuclideanSpace.single ![0, 0] 1 := by
  ext x
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  simp only [localOp, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.of_apply]
  rw [hx]
  rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> rw [h0, h1] <;>
    simp [Fin.forall_fin_two]

/-- On two qubits, the operator `|0⟩⟨1|` on the first qubit annihilates `|01⟩`. -/
theorem localOp_two_qubits_zero :
    localOp ({0} : Finset (Fin 2))
      (Matrix.of fun u v => if u ⟨0, Finset.mem_singleton_self 0⟩ = 0 ∧
        v ⟨0, Finset.mem_singleton_self 0⟩ = 1 then 1 else 0)
      (EuclideanSpace.single ![0, 1] 1) = 0 := by
  ext x
  simp [localOp]

/-- `localOp S` sends the identity matrix to the identity operator. -/
theorem localOp_one (S : Finset ι) : localOp S (1 : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) = 1 := by
  rw [localOp_eq_kronecker, Matrix.kronecker, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv, map_one]

/-- `localOp S` is multiplicative. -/
theorem localOp_mul (S : Finset ι) (A B : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S (A * B) = localOp S A * localOp S B := by
  rw [localOp_eq_kronecker, localOp_eq_kronecker, localOp_eq_kronecker, ← map_mul,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.kronecker, ← Matrix.mul_kronecker_mul, mul_one]

/-- `localOp S` sends the conjugate transpose of a matrix to the adjoint of the operator. -/
theorem localOp_conjTranspose (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S A.conjTranspose = star (localOp S A) := by
  rw [localOp_eq_kronecker, localOp_eq_kronecker, ← map_star, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- `localOp S` is additive. -/
theorem localOp_add (S : Finset ι) (A B : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S (A + B) = localOp S A + localOp S B := by
  rw [localOp_eq_kronecker, localOp_eq_kronecker, localOp_eq_kronecker, ← map_add,
    Matrix.kronecker, Matrix.add_kronecker]
  rfl

/-- `localOp S` commutes with multiplication by scalars. -/
theorem localOp_smul (S : Finset ι) (c : ℂ) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    localOp S (c • A) = c • localOp S A := by
  rw [localOp_eq_kronecker, localOp_eq_kronecker, ← map_smul, Matrix.kronecker,
    Matrix.smul_kronecker]
  rfl

/-- `localOp S` is injective: the operator `A ⊗ Id` determines the matrix `A`. -/
theorem localOp_injective (S : Finset ι) :
    Function.Injective (localOp S : Matrix (S → ZMod 2) (S → ZMod 2) ℂ → _) := by
  intro A B h
  ext u v
  have h1 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single (fun i => if h : i ∈ S then v ⟨i, h⟩ else 0) 1)).ofLp
      (fun i => if h : i ∈ S then u ⟨i, h⟩ else 0)) h
  have hg : ∀ i, i ∉ S →
      (if h : i ∈ S then u ⟨i, h⟩ else 0) = if h : i ∈ S then v ⟨i, h⟩ else 0 :=
    fun i hi => by rw [dif_neg hi, dif_neg hi]
  have hu : ∀ w : S → ZMod 2, (fun i : S => if h : (i : ι) ∈ S then w ⟨i, h⟩ else 0) = w :=
    fun w => funext fun i => dif_pos i.2
  simpa only [localOp, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.of_apply, if_pos hg, hu] using h1

/-- Operators acting on disjoint sets of qubits commute. -/
theorem localOp_mul_comm_of_disjoint (S T : Finset ι) (hST : Disjoint S T)
    (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) (B : Matrix (T → ZMod 2) (T → ZMod 2) ℂ) :
    localOp S A * localOp T B = localOp T B * localOp S A := by
  ext ψ x
  simp only [mul_apply_eq_comp, localOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have h1 : (fun i : T => if h : (i : ι) ∈ S then u ⟨i, h⟩ else x i) = fun i : T => x i :=
    funext fun i => dif_neg (Finset.disjoint_right.mp hST i.2)
  have h2 : (fun i : S => if h : (i : ι) ∈ T then v ⟨i, h⟩ else x i) = fun i : S => x i :=
    funext fun i => dif_neg (Finset.disjoint_left.mp hST i.2)
  have h3 : (fun i => if h : i ∈ T then v ⟨i, h⟩ else if h : i ∈ S then u ⟨i, h⟩ else x i) =
      fun i => if h : i ∈ S then u ⟨i, h⟩ else if h : i ∈ T then v ⟨i, h⟩ else x i := by
    funext i
    by_cases hS : i ∈ S
    · simp [hS, Finset.disjoint_left.mp hST hS]
    · simp [hS]
  rw [h1, h2, h3]
  ring

/-- The Pauli operator `σˣ` at `e` is `σˣ ⊗ Id`: it is `localOp {e}` of the matrix that flips the
only bit of the bit strings on `{e}`. -/
theorem pauliX_eq_localOp (e : ι) :
    pauliX e = localOp {e}
      (Matrix.of fun u v : ({e} : Finset ι) → ZMod 2 => if u = v + 1 then 1 else 0) := by
  rw [pauliX, localOp]
  congr 1
  ext x y
  have key : (x = y + Pi.single e 1) ↔ ((∀ i, i ∉ ({e} : Finset ι) → x i = y i) ∧
      (fun i : ({e} : Finset ι) => x i) = (fun i : ({e} : Finset ι) => y i) + 1) := by
    constructor
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      · have hie : i ≠ e := by simpa using hi
        simp [hie]
      · funext i
        have hie : (i : ι) = e := Finset.mem_singleton.mp i.2
        simp [hie]
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i = e
      · subst hi
        simpa using congrFun h2 ⟨i, Finset.mem_singleton_self i⟩
      · have := h1 i (by simpa using hi)
        simp [this, hi]
  simp only [Matrix.of_apply, key, ite_and]

/-- The Pauli operator `σʸ` at `e` is `σʸ ⊗ Id`. -/
theorem pauliY_eq_localOp (e : ι) :
    pauliY e = localOp {e}
      (Matrix.of fun u v : ({e} : Finset ι) → ZMod 2 =>
        if u = v + 1 then
          (if v ⟨e, Finset.mem_singleton_self e⟩ = 0 then Complex.I else -Complex.I)
        else 0) := by
  rw [pauliY, localOp]
  congr 1
  ext x y
  have key : (x = y + Pi.single e 1) ↔ ((∀ i, i ∉ ({e} : Finset ι) → x i = y i) ∧
      (fun i : ({e} : Finset ι) => x i) = (fun i : ({e} : Finset ι) => y i) + 1) := by
    constructor
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      · have hie : i ≠ e := by simpa using hi
        simp [hie]
      · funext i
        have hie : (i : ι) = e := Finset.mem_singleton.mp i.2
        simp [hie]
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i = e
      · subst hi
        simpa using congrFun h2 ⟨i, Finset.mem_singleton_self i⟩
      · have := h1 i (by simpa using hi)
        simp [this, hi]
  simp only [Matrix.of_apply, key, ite_and]

/-- The Pauli operator `σᶻ` at `e` is `σᶻ ⊗ Id`: it is `localOp {e}` of the diagonal matrix with
entries `1` and `-1` on the bit strings on `{e}`. -/
theorem pauliZ_eq_localOp (e : ι) :
    pauliZ e = localOp {e}
      (Matrix.diagonal fun u : ({e} : Finset ι) → ZMod 2 =>
        if u ⟨e, Finset.mem_singleton_self e⟩ = 0 then 1 else -1) := by
  rw [pauliZ, localOp]
  congr 1
  ext x y
  have key : (x = y) ↔ ((∀ i, i ∉ ({e} : Finset ι) → x i = y i) ∧
      (fun i : ({e} : Finset ι) => x i) = (fun i : ({e} : Finset ι) => y i)) := by
    constructor
    · rintro rfl
      exact ⟨fun i _ => rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i = e
      · subst hi
        exact congrFun h2 ⟨i, Finset.mem_singleton_self i⟩
      · exact h1 i (by simpa using hi)
  simp only [Matrix.of_apply, Matrix.diagonal_apply, key, ite_and]

/-- The Pauli operator `σˣ` at `e` is supported on `{e}`. -/
theorem supportedOn_pauliX (e : ι) : SupportedOn {e} (pauliX e) :=
  ⟨_, pauliX_eq_localOp e⟩

/-- The Pauli operator `σʸ` at `e` is supported on `{e}`. -/
theorem supportedOn_pauliY (e : ι) : SupportedOn {e} (pauliY e) :=
  ⟨_, pauliY_eq_localOp e⟩

/-- The Pauli operator `σᶻ` at `e` is supported on `{e}`. -/
theorem supportedOn_pauliZ (e : ι) : SupportedOn {e} (pauliZ e) :=
  ⟨_, pauliZ_eq_localOp e⟩

/-- The Pauli operator `σˣ` at `e` is not supported on a set of qubits that does not contain
`e`. -/
theorem not_supportedOn_pauliX (S : Finset ι) (e : ι) (he : e ∉ S) :
    ¬ SupportedOn S (pauliX e) := by
  rintro ⟨A, hA⟩
  have h := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single 0 1)).ofLp (Pi.single e 1)) hA
  simp only [pauliX, localOp, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, zero_add, if_true] at h
  rw [if_neg] at h
  · exact one_ne_zero h
  · intro h'
    have := h' e he
    simp at this

/-- The Pauli operator `σᶻ` at `e`, although it is diagonal in the basis of bit strings, is not
supported on a set of qubits that does not contain `e`. -/
theorem not_supportedOn_pauliZ (S : Finset ι) (e : ι) (he : e ∉ S) :
    ¬ SupportedOn S (pauliZ e) := by
  rintro ⟨A, hA⟩
  have h0 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single 0 1)).ofLp 0) hA
  have h1 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
    (O (EuclideanSpace.single (Pi.single e 1) 1)).ofLp (Pi.single e 1)) hA
  simp only [pauliZ, localOp, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, Matrix.diagonal_apply_eq,
    Pi.zero_apply, Pi.single_eq_same, if_true, one_ne_zero, if_false, implies_true] at h0 h1
  have h2 : (fun i : S => (Pi.single e 1 : ι → ZMod 2) i) = fun _ => 0 := by
    funext i
    have hie : (i : ι) ≠ e := fun h => he (h ▸ i.2)
    simp [hie]
  rw [h2, ← h0] at h1
  norm_num at h1

/-- An operator is supported on the empty set of qubits exactly when it is a multiple of the
identity. -/
theorem supportedOn_empty_iff
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn ∅ O ↔ ∃ c : ℂ, O = c • 1 := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨A (fun _ => 0) (fun _ => 0), ?_⟩
    ext ψ x
    have h1 : (fun i : (∅ : Finset ι) => x i) = fun _ => 0 := Subsingleton.elim _ _
    rw [localOp_apply, Fintype.sum_subsingleton _ (fun _ => 0), h1]
    simp
  · rintro ⟨c, rfl⟩
    exact ⟨c • 1, by rw [localOp_smul, localOp_one]⟩

/-- Every operator is supported on the set of all qubits. -/
theorem supportedOn_univ
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn Finset.univ O := by
  refine ⟨Matrix.of fun u v => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
    (fun i => u ⟨i, Finset.mem_univ i⟩) (fun i => v ⟨i, Finset.mem_univ i⟩), ?_⟩
  rw [localOp]
  conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply O]
  congr 1
  ext x y
  simp

/-- An operator supported on a set of qubits is supported on every larger set. -/
theorem supportedOn_mono {S T : Finset ι} (hST : S ⊆ T)
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) : SupportedOn T O := by
  obtain ⟨A, rfl⟩ := h
  refine ⟨Matrix.of fun u v : T → ZMod 2 => if ∀ i : T, (i : ι) ∉ S → u i = v i then
    A (fun i => u ⟨i, hST i.2⟩) (fun i => v ⟨i, hST i.2⟩) else 0, ?_⟩
  rw [localOp, localOp]
  congr 1
  ext x y
  simp only [Matrix.of_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h, if_pos fun i hi => h i fun hS => hi (hST hS),
      if_pos fun (i : T) hi => h i hi]
  · rw [if_neg h]
    by_cases hT : ∀ i, i ∉ T → x i = y i
    · rw [if_pos hT, if_neg]
      intro h'
      apply h
      intro i hi
      by_cases hiT : i ∈ T
      · exact h' ⟨i, hiT⟩ hi
      · exact hT i hiT
    · rw [if_neg hT]

/-- The identity operator is supported on every set of qubits. -/
theorem supportedOn_one (S : Finset ι) :
    SupportedOn S (1 : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :=
  ⟨1, (localOp_one S).symm⟩

/-- The adjoint of an operator supported on `S` is supported on `S`. -/
theorem supportedOn_star {S : Finset ι}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) : SupportedOn S (star O) := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨A.conjTranspose, (localOp_conjTranspose S A).symm⟩

/-- A scalar multiple of an operator supported on `S` is supported on `S`. -/
theorem supportedOn_smul {S : Finset ι} (c : ℂ)
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) : SupportedOn S (c • O) := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨c • A, (localOp_smul S c A).symm⟩

/-- The product of operators supported on `S` and on `T` is supported on `S ∪ T`. -/
theorem supportedOn_mul {S T : Finset ι}
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) (h' : SupportedOn T O') : SupportedOn (S ∪ T) (O * O') := by
  obtain ⟨A, rfl⟩ := supportedOn_mono (T := S ∪ T) Finset.subset_union_left h
  obtain ⟨B, rfl⟩ := supportedOn_mono (T := S ∪ T) Finset.subset_union_right h'
  exact ⟨A * B, (localOp_mul _ A B).symm⟩

/-- The sum of operators supported on `S` and on `T` is supported on `S ∪ T`. -/
theorem supportedOn_add {S T : Finset ι}
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) (h' : SupportedOn T O') : SupportedOn (S ∪ T) (O + O') := by
  obtain ⟨A, rfl⟩ := supportedOn_mono (T := S ∪ T) Finset.subset_union_left h
  obtain ⟨B, rfl⟩ := supportedOn_mono (T := S ∪ T) Finset.subset_union_right h'
  exact ⟨A + B, (localOp_add _ A B).symm⟩

/-- Operators supported on disjoint sets of qubits commute. -/
theorem mul_comm_of_supportedOn_of_disjoint {S T : Finset ι} (hST : Disjoint S T)
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : SupportedOn S O) (h' : SupportedOn T O') : O * O' = O' * O := by
  obtain ⟨A, rfl⟩ := h
  obtain ⟨B, rfl⟩ := h'
  exact localOp_mul_comm_of_disjoint S T hST A B

/-- An operator is supported on `S` exactly when it commutes with the Pauli operators `σˣ` and
`σᶻ` at all the qubits outside `S`. -/
theorem supportedOn_iff_commute (S : Finset ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    SupportedOn S O ↔
      ∀ f, f ∉ S → O * pauliX f = pauliX f * O ∧ O * pauliZ f = pauliZ f * O := by
  constructor
  · intro h f hf
    have hd : Disjoint S {f} := Finset.disjoint_singleton_right.mpr hf
    exact ⟨mul_comm_of_supportedOn_of_disjoint hd h (supportedOn_pauliX f),
      mul_comm_of_supportedOn_of_disjoint hd h (supportedOn_pauliZ f)⟩
  · intro h
    set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O with hM
    have hO : O = Matrix.toEuclideanCLM (𝕜 := ℂ) M := by
      rw [hM]
      exact (StarAlgEquiv.apply_symm_apply _ O).symm
    have hentry : ∀ x y, (O (EuclideanSpace.single y 1)).ofLp x = M x y := by
      intro x y
      rw [hO, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one,
        Matrix.col_apply]
    -- commutation with `σᶻ` outside `S`: the entries vanish when `x` and `y` differ outside `S`
    have h0 : ∀ x y, ¬(∀ i, i ∉ S → x i = y i) → M x y = 0 := by
      intro x y hxy
      obtain ⟨f, hf, hne⟩ : ∃ f, f ∉ S ∧ x f ≠ y f := by
        by_contra hcon
        exact hxy fun i hi => by_contra fun hne => hcon ⟨i, hi, hne⟩
      have h1 := congrArg
        (fun P : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
          (P (EuclideanSpace.single y 1)).ofLp x) (h f hf).2
      simp only [mul_apply_eq_comp, pauliZ_eq_pauliZString, pauliZString_apply,
        pauliZString_apply_single, map_smul, PiLp.smul_apply, smul_eq_mul, hentry,
        single_dotProduct, one_mul] at h1
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (x f) with hx | hx <;> rcases h2 (y f) with hy | hy
      · exact absurd (hx.trans hy.symm) hne
      · rw [hx, hy] at h1
        simp only [if_true, one_ne_zero, if_false, one_mul] at h1
        have h3 : (2 : ℂ) * M x y = 0 := by linear_combination -h1
        simpa using h3
      · rw [hx, hy] at h1
        simp only [if_true, one_ne_zero, if_false, one_mul] at h1
        have h3 : (2 : ℂ) * M x y = 0 := by linear_combination h1
        simpa using h3
      · exact absurd (hx.trans hy.symm) hne
    -- commutation with `σˣ` outside `S`: the entries are invariant under flipping a bit outside `S`
    have h1 : ∀ f, f ∉ S → ∀ x y, M (x + Pi.single f 1) (y + Pi.single f 1) = M x y := by
      intro f hf x y
      have h1 := congrArg
        (fun P : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
          (P (EuclideanSpace.single (y + Pi.single f 1) 1)).ofLp x) (h f hf).1
      simp only [mul_apply_eq_comp, pauliX_eq_pauliXString, pauliXString_apply,
        pauliXString_apply_single, hentry, add_assoc, ZModModule.add_self, add_zero] at h1
      exact h1.symm
    -- hence they are invariant under translation by any pattern vanishing on `S`
    have ht : ∀ F : Finset ι, (∀ i ∈ F, i ∉ S) → ∀ x y,
        M (x + fun i => if i ∈ F then 1 else 0) (y + fun i => if i ∈ F then 1 else 0) = M x y := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _ x y
        have hz : (fun i : ι => if i ∈ (∅ : Finset ι) then (1 : ZMod 2) else 0) = 0 := by
          funext i
          simp
        rw [hz, add_zero, add_zero]
      | insert a F ha ih =>
        intro hF x y
        have hs : (fun i => if i ∈ insert a F then (1 : ZMod 2) else 0) =
            (fun i => if i ∈ F then 1 else 0) + Pi.single a 1 := by
          funext i
          by_cases hi : i = a
          · subst hi
            simp [ha]
          · simp [hi]
        rw [hs, ← add_assoc, ← add_assoc, h1 a (hF a (Finset.mem_insert_self a F)),
          ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
    refine ⟨Matrix.of fun u v => M (fun i => if h : i ∈ S then u ⟨i, h⟩ else 0)
      (fun i => if h : i ∈ S then v ⟨i, h⟩ else 0), ?_⟩
    rw [hO, localOp]
    congr 1
    ext x y
    simp only [Matrix.of_apply]
    by_cases hxy : ∀ i, i ∉ S → x i = y i
    · rw [if_pos hxy]
      have key := ht (Finset.univ.filter fun i => i ∉ S ∧ x i = 1) (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hi.1)
        (fun i => if h : i ∈ S then x i else 0) (fun i => if h : i ∈ S then y i else 0)
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hx : ((fun i => if h : i ∈ S then x i else 0) +
          fun i => if i ∈ Finset.univ.filter (fun i => i ∉ S ∧ x i = 1) then (1 : ZMod 2) else 0) =
          x := by
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · rcases h2 (x i) with h' | h' <;> simp [hi, h']
      have hy : ((fun i => if h : i ∈ S then y i else 0) +
          fun i => if i ∈ Finset.univ.filter (fun i => i ∉ S ∧ x i = 1) then (1 : ZMod 2) else 0) =
          y := by
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · rcases h2 (x i) with h' | h' <;> simp [hi, h', ← hxy i hi]
      rw [hx, hy] at key
      exact key
    · rw [if_neg hxy]
      exact h0 x y hxy

/-! ### Diagonal operators: vertex projections -/

/-- The operator `D ⊗ Id` of a diagonal matrix `D` is diagonal in the basis of bit strings: its
diagonal entry at a bit string `x` is the diagonal entry of `D` at the restriction of `x` to
`S`. -/
theorem localOp_diagonal (S : Finset ι) (d : (S → ZMod 2) → ℂ) :
    localOp S (Matrix.diagonal d) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : ι → ZMod 2 => d fun i => x i) := by
  rw [localOp]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) h
      by_cases hi : i ∈ S
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rfl
    · rfl

/-- The operator `D ⊗ Id` of a diagonal matrix `D` multiplies the basis vector of a bit string `y`
by the diagonal entry of `D` at the restriction of `y` to `S`. -/
theorem localOp_diagonal_apply_single (S : Finset ι) (d : (S → ZMod 2) → ℂ) (y : ι → ZMod 2) :
    localOp S (Matrix.diagonal d) (EuclideanSpace.single y 1) =
      d (fun i => y i) • EuclideanSpace.single y 1 := by
  ext x
  rw [localOp_diagonal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  simp only [PiLp.ofLp_single, PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases h : x = y
  · rw [h]
  · simp [h]

/-- Operators `D ⊗ Id` of diagonal matrices on any two sets of qubits, disjoint or not, commute:
they are all diagonal in the basis of bit strings. -/
theorem localOp_diagonal_mul_comm (S T : Finset ι) (d : (S → ZMod 2) → ℂ)
    (d' : (T → ZMod 2) → ℂ) :
    localOp S (Matrix.diagonal d) * localOp T (Matrix.diagonal d') =
      localOp T (Matrix.diagonal d') * localOp S (Matrix.diagonal d) := by
  rw [localOp_diagonal, localOp_diagonal, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext x
  exact mul_comm _ _

/-- The vertex projection of the Fibonacci code at a vertex whose set of edges is `S`: on the
qubits in `S` it is the diagonal operator that keeps the bit strings whose number of bits `1` is
not `1` and kills the others, so that no ribbon ends at the vertex; it is the identity on the
other qubits. -/
noncomputable def vertexProj (S : Finset ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  localOp S (Matrix.diagonal fun u : S → ZMod 2 =>
    if (Finset.univ.filter fun i => u i = 1).card = 1 then 0 else 1)

/-- The vertex projection depends only on the edges at the vertex: it is supported on them. -/
theorem supportedOn_vertexProj (S : Finset ι) : SupportedOn S (vertexProj S) :=
  ⟨_, rfl⟩

/-- The vertex projection kills the basis vectors of the bit strings with exactly one bit `1` on
the edges at the vertex, and fixes the other basis vectors. -/
theorem vertexProj_apply_single (S : Finset ι) (y : ι → ZMod 2) :
    vertexProj S (EuclideanSpace.single y 1) =
      if (S.filter fun i => y i = 1).card = 1 then 0 else EuclideanSpace.single y 1 := by
  have hcard : (Finset.univ.filter fun i : S => y i = 1).card =
      (S.filter fun i => y i = 1).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.univ_eq_attach,
      Finset.sum_attach S fun i => if y i = 1 then 1 else 0]
  rw [vertexProj, localOp_diagonal_apply_single, hcard]
  split_ifs <;> simp

/-- At a vertex with three edges, the vertex projection fixes `|000⟩` and `|110⟩` and kills
`|100⟩`. -/
theorem vertexProj_three_edges :
    vertexProj (Finset.univ : Finset (Fin 3)) (EuclideanSpace.single ![0, 0, 0] 1) =
        EuclideanSpace.single ![0, 0, 0] 1 ∧
      vertexProj (Finset.univ : Finset (Fin 3)) (EuclideanSpace.single ![1, 1, 0] 1) =
        EuclideanSpace.single ![1, 1, 0] 1 ∧
      vertexProj (Finset.univ : Finset (Fin 3)) (EuclideanSpace.single ![1, 0, 0] 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [vertexProj_apply_single]
  · rw [if_neg (by decide)]
  · rw [if_neg (by decide)]
  · rw [if_pos (by decide)]

/-- The vertex projection is a projection: it is idempotent and self-adjoint. -/
theorem vertexProj_mul_self_and_star (S : Finset ι) :
    vertexProj S * vertexProj S = vertexProj S ∧ star (vertexProj S) = vertexProj S := by
  constructor
  · rw [vertexProj, ← localOp_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext u
    split_ifs <;> simp
  · rw [vertexProj, ← localOp_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    funext u
    rw [Pi.star_apply]
    split_ifs <;> simp

/-- The vertex projections at two vertices commute, also when the vertices share edges. -/
theorem vertexProj_mul_comm (S T : Finset ι) :
    vertexProj S * vertexProj T = vertexProj T * vertexProj S :=
  localOp_diagonal_mul_comm S T _ _

/-! ### Local Hamiltonians and controlled operations -/

/-- A finite sum of operators supported on `S` is supported on `S`. -/
theorem supportedOn_sum {κ : Type*} (s : Finset κ) (S : Finset ι)
    (O : κ → EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2))
    (h : ∀ k ∈ s, SupportedOn S (O k)) : SupportedOn S (∑ k ∈ s, O k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨0, ?_⟩
    rw [← zero_smul ℂ (1 : Matrix (S → ZMod 2) (S → ZMod 2) ℂ), localOp_smul]
    exact (zero_smul ℂ _).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := supportedOn_add (h a (Finset.mem_insert_self a s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    rwa [Finset.union_self] at h1

/-- Each term `σˣ σˣ + σʸ σʸ + σᶻ σᶻ` of the Heisenberg Hamiltonian is supported on the two ends
of its edge: the Hamiltonian is a sum of operators each acting on two qubits. -/
theorem supportedOn_heisenberg_term (e f : ι) :
    SupportedOn {e, f} (pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f) := by
  have hef : ({e} : Finset ι) ∪ {f} = {e, f} := rfl
  have hX := supportedOn_mul (supportedOn_pauliX e) (supportedOn_pauliX f)
  have hY := supportedOn_mul (supportedOn_pauliY e) (supportedOn_pauliY f)
  have hZ := supportedOn_mul (supportedOn_pauliZ e) (supportedOn_pauliZ f)
  rw [hef] at hX hY hZ
  have h := supportedOn_add (supportedOn_add hX hY) hZ
  rwa [Finset.union_self, Finset.union_self] at h

/-- The controlled-NOT operation with control qubit `e` and target qubit `f`:
`(1 + σᶻ_e) / 2 + (1 - σᶻ_e) / 2 * σˣ_f`. -/
noncomputable def cnot (e f : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  (1 / 2 : ℂ) • (1 + pauliZ e) + ((1 / 2 : ℂ) • (1 - pauliZ e)) * pauliX f

/-- The controlled-NOT operation adds the control bit to the target bit of a basis vector: nothing
is done when the control bit is `0`, and the target bit is flipped when it is `1`. Only the target
qubit is ever changed. -/
theorem cnot_apply_single {e f : ι} (h : e ≠ f) (y : ι → ZMod 2) :
    cnot e f (EuclideanSpace.single y 1) = EuclideanSpace.single (y + Pi.single f (y e)) 1 := by
  have hz : ∀ x : ι → ZMod 2, (Pi.single e 1 : ι → ZMod 2) ⬝ᵥ x = x e := fun x =>
    (single_dotProduct x 1 e).trans (one_mul _)
  simp only [cnot, add_apply, smul_apply, sub_apply, mul_apply_eq_comp, one_apply_eq_self,
    pauliX_eq_pauliXString, pauliZ_eq_pauliZString, pauliXString_apply_single,
    pauliZString_apply_single, hz, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (y e) with h0 | h0
  · rw [h0, if_pos rfl, Pi.single_zero, add_zero]
    module
  · rw [h0, if_neg one_ne_zero]
    module

/-- The controlled-NOT operation is supported on its control and target qubits. -/
theorem supportedOn_cnot (e f : ι) : SupportedOn {e, f} (cnot e f) := by
  have hef : ({e} : Finset ι) ∪ {f} = {e, f} := rfl
  have h1 : SupportedOn {e} ((1 / 2 : ℂ) • (1 + pauliZ e)) := by
    have h := supportedOn_smul (1 / 2 : ℂ)
      (supportedOn_add (supportedOn_one {e}) (supportedOn_pauliZ e))
    rwa [Finset.union_self] at h
  have h2 : SupportedOn {e} ((1 / 2 : ℂ) • (1 - pauliZ e)) := by
    have h := supportedOn_smul (1 / 2 : ℂ)
      (supportedOn_add (supportedOn_one {e}) (supportedOn_smul (-1 : ℂ) (supportedOn_pauliZ e)))
    rw [Finset.union_self] at h
    have h3 : (1 : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) +
        (-1 : ℂ) • pauliZ e = 1 - pauliZ e := by
      ext ψ x
      simp [sub_eq_add_neg]
    rwa [h3] at h
  have h := supportedOn_add (supportedOn_mono (T := {e, f}) (by simp) h1)
    (supportedOn_mul h2 (supportedOn_pauliX f))
  rwa [hef, Finset.union_self] at h

/-- The controlled-NOT operation changes only its target qubit, but it is not supported on the
target qubit alone: it depends on the control qubit. -/
theorem not_supportedOn_cnot {e f : ι} (h : e ≠ f) : ¬ SupportedOn {f} (cnot e f) := by
  intro hs
  have hc := ((supportedOn_iff_commute {f} (cnot e f)).mp hs e (by simpa using h)).1
  have h1 := congrArg
    (fun P : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
      (P (EuclideanSpace.single 0 1)).ofLp (Pi.single e 1)) hc
  simp only [mul_apply_eq_comp, pauliX_eq_pauliXString, pauliXString_apply_single,
    cnot_apply_single h, zero_add, Pi.zero_apply, Pi.single_zero, add_zero, Pi.single_eq_same,
    PiLp.ofLp_single, Pi.single_apply] at h1
  rw [if_neg] at h1
  · exact zero_ne_one h1
  · intro h'
    have h2 := congrFun h' f
    simp [Pi.single_eq_of_ne h.symm] at h2

/-! ### The one-qubit gates of the standard gate set -/

/-- The Hadamard gate at the qubit `e`: the operator `(σˣ + σᶻ) / √2`. -/
noncomputable def hadamard (e : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (pauliX e + pauliZ e)

/-- The Hadamard gate at the qubit `e` sends a basis vector with the bit `0` at `e` to the sum,
and one with the bit `1` at `e` to the difference, of the two basis vectors with the other bits
unchanged, divided by `√2`. -/
theorem hadamard_apply_single (e : ι) (y : ι → ZMod 2) :
    hadamard e (EuclideanSpace.single y 1) = ((Real.sqrt 2 : ℂ)⁻¹) •
      (EuclideanSpace.single (y + Pi.single e 1) 1 +
        (if y e = 0 then (1 : ℂ) else -1) • EuclideanSpace.single y 1) := by
  simp only [hadamard, smul_apply, add_apply, pauliX_eq_pauliXString, pauliZ_eq_pauliZString,
    pauliXString_apply_single, pauliZString_apply_single, single_dotProduct, one_mul]

/-- The `T`-gate (the `π/8` gate) at the qubit `e`: the diagonal operator with entries `1` and
`e^{πi/4}` at that qubit, written as `(1 + σᶻ) / 2 + e^{πi/4} (1 - σᶻ) / 2`. -/
noncomputable def tGate (e : ι) :
    EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) :=
  (1 / 2 : ℂ) • (1 + pauliZ e) +
    (Complex.exp (Real.pi * Complex.I / 4) / 2) • (1 + (-1 : ℂ) • pauliZ e)

/-- The `T`-gate at the qubit `e` fixes the basis vectors with the bit `0` at `e` and multiplies
those with the bit `1` at `e` by `e^{πi/4}`. -/
theorem tGate_apply_single (e : ι) (y : ι → ZMod 2) :
    tGate e (EuclideanSpace.single y 1) =
      (if y e = 0 then (1 : ℂ) else Complex.exp (Real.pi * Complex.I / 4)) •
        EuclideanSpace.single y 1 := by
  simp only [tGate, smul_apply, add_apply, one_apply_eq_self, pauliZ_eq_pauliZString,
    pauliZString_apply_single, single_dotProduct, one_mul]
  split_ifs <;> module

/-! ### Local operators -/

/-- The form `Id ⊗ A ⊗ Id`: an operator is `k`-local exactly when, for some set `S` of `k`
qubits, its matrix is the Kronecker product of a matrix `A` indexed by the bit strings on `S` and
the identity matrix indexed by the bit strings on the other qubits, under the identification of
the bit strings on all the qubits with the pairs of a bit string on `S` and one on the complement
of `S`. -/
theorem isLocal_iff_exists_kronecker (k : ℕ)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal k O ↔ ∃ S : Finset ι, S.card = k ∧ ∃ A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ,
      O = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.reindex (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm
          (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) fun _ => ZMod 2).symm
          (Matrix.kronecker A
            (1 : Matrix ({i // i ∉ S} → ZMod 2) ({i // i ∉ S} → ZMod 2) ℂ))) := by
  simp only [IsLocal, SupportedOn, localOp_eq_kronecker]

/-- An operator is `k`-local exactly when, for some set `S` of `k` qubits, it commutes with the
Pauli operators `σˣ` and `σᶻ` at all the qubits outside `S`. -/
theorem isLocal_iff_exists_commute (k : ℕ)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal k O ↔ ∃ S : Finset ι, S.card = k ∧
      ∀ f, f ∉ S → O * pauliX f = pauliX f * O ∧ O * pauliZ f = pauliZ f * O := by
  simp only [IsLocal, supportedOn_iff_commute]

/-- A `k`-local operator changes the bits of a basis vector only inside one set of `k` qubits:
for some set `S` of `k` qubits, the image of every basis vector `|y⟩` is a combination of the
basis vectors `|x⟩` with `x` equal to `y` outside `S`. -/
theorem exists_card_eq_and_forall_eq_of_isLocal {k : ℕ}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} (h : IsLocal k O) :
    ∃ S : Finset ι, S.card = k ∧ ∀ x y : ι → ZMod 2,
      (O (EuclideanSpace.single y 1)).ofLp x ≠ 0 → ∀ i, i ∉ S → x i = y i := by
  obtain ⟨S, hS, A, rfl⟩ := h
  refine ⟨S, hS, fun x y hxy => ?_⟩
  by_contra hne
  apply hxy
  rw [localOp_apply_single]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_eq_zero fun u _ => if_neg fun hu => hne fun i hi => ?_
  rw [hu]
  exact dif_neg hi

/-- The operator `A ⊗ Id`, for a matrix `A` on the bit strings on a set `S` of qubits, is
`k`-local for `k` the number of qubits in `S`. -/
theorem isLocal_card_localOp (S : Finset ι) (A : Matrix (S → ZMod 2) (S → ZMod 2) ℂ) :
    IsLocal S.card (localOp S A) :=
  ⟨S, rfl, A, rfl⟩

/-- The Pauli operator `σˣ` at a qubit is `1`-local. -/
theorem isLocal_one_pauliX (e : ι) : IsLocal 1 (pauliX e) :=
  ⟨{e}, Finset.card_singleton e, supportedOn_pauliX e⟩

/-- The Pauli operator `σʸ` at a qubit is `1`-local. -/
theorem isLocal_one_pauliY (e : ι) : IsLocal 1 (pauliY e) :=
  ⟨{e}, Finset.card_singleton e, supportedOn_pauliY e⟩

/-- The Pauli operator `σᶻ` at a qubit is `1`-local. -/
theorem isLocal_one_pauliZ (e : ι) : IsLocal 1 (pauliZ e) :=
  ⟨{e}, Finset.card_singleton e, supportedOn_pauliZ e⟩

/-- The `0`-local operators are the multiples of the identity. -/
theorem isLocal_zero_iff
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal 0 O ↔ ∃ c : ℂ, O = c • 1 := by
  constructor
  · rintro ⟨S, hS, h⟩
    rw [Finset.card_eq_zero.mp hS] at h
    exact (supportedOn_empty_iff O).mp h
  · exact fun h => ⟨∅, Finset.card_empty, (supportedOn_empty_iff O).mpr h⟩

/-- The Pauli operator `σˣ` at a qubit is not `0`-local. -/
theorem not_isLocal_zero_pauliX (e : ι) : ¬ IsLocal 0 (pauliX e) := by
  rintro ⟨S, hS, h⟩
  rw [Finset.card_eq_zero.mp hS] at h
  exact not_supportedOn_pauliX ∅ e (Finset.notMem_empty e) h

/-- The Pauli operator `σᶻ` at a qubit, although diagonal, is not `0`-local. -/
theorem not_isLocal_zero_pauliZ (e : ι) : ¬ IsLocal 0 (pauliZ e) := by
  rintro ⟨S, hS, h⟩
  rw [Finset.card_eq_zero.mp hS] at h
  exact not_supportedOn_pauliZ ∅ e (Finset.notMem_empty e) h

/-- On a register of `n` qubits every operator is `n`-local. -/
theorem isLocal_card
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal (Fintype.card ι) O :=
  ⟨Finset.univ, Finset.card_univ, supportedOn_univ O⟩

/-- No operator is `k`-local when `k` exceeds the number of qubits. -/
theorem not_isLocal_of_card_lt {k : ℕ} (hk : Fintype.card ι < k)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    ¬ IsLocal k O := by
  rintro ⟨S, rfl, -⟩
  exact absurd (Finset.card_le_univ S) (not_le.mpr hk)

/-- For `k` at most the number of qubits, an operator is `k`-local exactly when it is supported
on a set of at most `k` qubits: an operator on fewer qubits acts on `k` qubits as well. -/
theorem isLocal_iff_exists_card_le {k : ℕ} (hk : k ≤ Fintype.card ι)
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    IsLocal k O ↔ ∃ S : Finset ι, S.card ≤ k ∧ SupportedOn S O := by
  constructor
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS.le, h⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨T, hST, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hS
      (by rwa [Finset.card_univ])
    exact ⟨T, hT, supportedOn_mono hST h⟩

/-- A `k`-local operator is `l`-local for every `l` from `k` up to the number of qubits. -/
theorem isLocal_mono {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ Fintype.card ι)
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsLocal k O) : IsLocal l O := by
  obtain ⟨S, hS, h⟩ := h
  exact (isLocal_iff_exists_card_le hl O).mpr ⟨S, hS.le.trans hkl, h⟩

/-- The adjoint of a `k`-local operator is `k`-local. -/
theorem isLocal_star {k : ℕ}
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsLocal k O) : IsLocal k (star O) := by
  obtain ⟨S, hS, h⟩ := h
  exact ⟨S, hS, supportedOn_star h⟩

/-- The product of a `k`-local and an `l`-local operator is `(k + l)`-local, when `k + l` is at
most the number of qubits. -/
theorem isLocal_mul {k l : ℕ} (hkl : k + l ≤ Fintype.card ι)
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsLocal k O) (h' : IsLocal l O') : IsLocal (k + l) (O * O') := by
  obtain ⟨S, rfl, h⟩ := h
  obtain ⟨T, rfl, h'⟩ := h'
  exact (isLocal_iff_exists_card_le hkl _).mpr
    ⟨S ∪ T, Finset.card_union_le S T, supportedOn_mul h h'⟩

/-- The sum of a `k`-local and an `l`-local operator is `(k + l)`-local, when `k + l` is at most
the number of qubits. -/
theorem isLocal_add {k l : ℕ} (hkl : k + l ≤ Fintype.card ι)
    {O O' : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (h : IsLocal k O) (h' : IsLocal l O') : IsLocal (k + l) (O + O') := by
  obtain ⟨S, rfl, h⟩ := h
  obtain ⟨T, rfl, h'⟩ := h'
  exact (isLocal_iff_exists_card_le hkl _).mpr
    ⟨S ∪ T, Finset.card_union_le S T, supportedOn_add h h'⟩

/-- The product `σˣ σˣ` over two distinct qubits is `2`-local. -/
theorem isLocal_two_pauliX_mul_pauliX {e f : ι} (hef : e ≠ f) :
    IsLocal 2 (pauliX e * pauliX f) :=
  ⟨{e, f}, Finset.card_pair hef, by
    simpa using supportedOn_mul (supportedOn_pauliX e) (supportedOn_pauliX f)⟩

/-- The product `σˣ σˣ` over two distinct qubits is not `1`-local: it is supported on no single
qubit, because it anticommutes with `σᶻ` at each of the two qubits. -/
theorem not_isLocal_one_pauliX_mul_pauliX {e f : ι} (hef : e ≠ f) :
    ¬ IsLocal 1 (pauliX e * pauliX f) := by
  rintro ⟨S, hS, h⟩
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
  have key : ∀ g : ι, (Pi.single e 1 + Pi.single f 1 : ι → ZMod 2) g = 1 →
      g ∉ ({s} : Finset ι) → False := by
    intro g hg hgs
    have hc := ((supportedOn_iff_commute {s} _).mp h g hgs).2
    rw [pauliX_eq_pauliXString, pauliX_eq_pauliXString, pauliXString_mul,
      pauliZ_eq_pauliZString] at hc
    have h0 := (commute_pauliXString_pauliZString_iff _ _).mp hc
    rw [dotProduct_single, mul_one] at h0
    rw [hg] at h0
    exact one_ne_zero h0
  by_cases hes : e = s
  · refine key f (by simp [hef]) ?_
    rw [Finset.mem_singleton, ← hes]
    exact fun h' => hef h'.symm
  · exact key e (by simp [hef]) (by rwa [Finset.mem_singleton])

/-- Each term of the Heisenberg Hamiltonian, over an edge with two distinct ends, is `2`-local:
the Hamiltonian is a sum of `2`-local operators. -/
theorem isLocal_two_heisenberg_term {e f : ι} (hef : e ≠ f) :
    IsLocal 2 (pauliX e * pauliX f + pauliY e * pauliY f + pauliZ e * pauliZ f) :=
  ⟨{e, f}, Finset.card_pair hef, supportedOn_heisenberg_term e f⟩

/-- The Hadamard gate at a qubit is `1`-local. -/
theorem isLocal_one_hadamard (e : ι) : IsLocal 1 (hadamard e) := by
  refine ⟨{e}, Finset.card_singleton e, ?_⟩
  have h := supportedOn_smul ((Real.sqrt 2 : ℂ)⁻¹)
    (supportedOn_add (supportedOn_pauliX e) (supportedOn_pauliZ e))
  rwa [Finset.union_self] at h

/-- The `T`-gate at a qubit is `1`-local. -/
theorem isLocal_one_tGate (e : ι) : IsLocal 1 (tGate e) := by
  refine ⟨{e}, Finset.card_singleton e, ?_⟩
  have h1 := supportedOn_smul (1 / 2 : ℂ)
    (supportedOn_add (supportedOn_one {e}) (supportedOn_pauliZ e))
  have h2 := supportedOn_smul (Complex.exp (Real.pi * Complex.I / 4) / 2)
    (supportedOn_add (supportedOn_one {e}) (supportedOn_smul (-1 : ℂ) (supportedOn_pauliZ e)))
  have h := supportedOn_add h1 h2
  rwa [Finset.union_self, Finset.union_self] at h

/-- The controlled-NOT operation on two distinct qubits is `2`-local. -/
theorem isLocal_two_cnot {e f : ι} (hef : e ≠ f) : IsLocal 2 (cnot e f) :=
  ⟨{e, f}, Finset.card_pair hef, supportedOn_cnot e f⟩

/-- The vertex projection of the Fibonacci code at a vertex with `k` edges is `k`-local. -/
theorem isLocal_card_vertexProj (S : Finset ι) : IsLocal S.card (vertexProj S) :=
  ⟨S, rfl, supportedOn_vertexProj S⟩

/-- The controlled-NOT operation on two distinct qubits is not `1`-local: it does not commute
with `σˣ` at the control qubit, nor with `σᶻ` at the target qubit. -/
theorem not_isLocal_one_cnot {e f : ι} (hef : e ≠ f) : ¬ IsLocal 1 (cnot e f) := by
  rintro ⟨S, hS, h⟩
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hS
  by_cases hs : s = f
  · subst hs
    exact not_supportedOn_cnot hef h
  · have hc := ((supportedOn_iff_commute {s} (cnot e f)).mp h f
      (by rw [Finset.mem_singleton]; exact fun h' => hs h'.symm)).2
    have h1 := congrArg
      (fun P : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2) =>
        (P (EuclideanSpace.single (Pi.single e 1) 1)).ofLp (Pi.single e 1 + Pi.single f 1)) hc
    simp only [mul_apply_eq_comp, pauliZ_eq_pauliZString, pauliZString_apply_single,
      cnot_apply_single hef, map_smul, Pi.single_eq_same, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.single_apply, if_true, smul_eq_mul, mul_one, single_dotProduct, one_mul,
      Pi.add_apply, Pi.single_eq_of_ne hef.symm, zero_add, one_ne_zero, if_false] at h1
    norm_num at h1

/-- The product of `σˣ` over all the qubits is `k`-local for no `k` less than their number. -/
theorem not_isLocal_pauliXString_one {k : ℕ} (hk : k < Fintype.card ι) :
    ¬ IsLocal k (pauliXString (1 : ι → ZMod 2)) := by
  rintro ⟨S, hS, h⟩
  obtain ⟨f, hf⟩ : ∃ f, f ∉ S := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    rw [Finset.eq_univ_of_forall hall, Finset.card_univ] at hS
    exact hk.ne' hS
  have hc := ((supportedOn_iff_commute S _).mp h f hf).2
  rw [pauliZ_eq_pauliZString] at hc
  have h0 := (commute_pauliXString_pauliZString_iff _ _).mp hc
  rw [dotProduct_single, mul_one, Pi.one_apply] at h0
  exact one_ne_zero h0

/-- Being `k`-local for some `k` less than the number of qubits is a proper condition, although
every operator is local for the number of qubits itself: on a register of at least one qubit some
operator is `k`-local for no smaller `k`. -/
theorem exists_forall_lt_not_isLocal :
    ∃ O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2),
      IsLocal (Fintype.card ι) O ∧ ∀ k < Fintype.card ι, ¬ IsLocal k O :=
  ⟨pauliXString 1, isLocal_card _, fun _ hk => not_isLocal_pauliXString_one hk⟩

/-- For `k` less than the number `m` of qubits, a `k`-local operator leaves exactly `m - k > 0`
qubits alone: it commutes with the Pauli operators at each of them. -/
theorem exists_card_compl_of_isLocal {k : ℕ} (hk : k < Fintype.card ι)
    {O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)} (h : IsLocal k O) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card = Fintype.card ι - k ∧
      ∀ f ∈ T, O * pauliX f = pauliX f * O ∧ O * pauliZ f = pauliZ f * O := by
  obtain ⟨S, hS, h⟩ := (isLocal_iff_exists_commute k O).mp h
  refine ⟨Sᶜ, ?_, ?_, fun f hf => h f (Finset.mem_compl.mp hf)⟩
  · rw [← Finset.card_pos, Finset.card_compl, hS]
    omega
  · rw [Finset.card_compl, hS]

/-- The form `Id ⊗ A ⊗ Id`: on a register split into three blocks of qubits `α`, `β` and `γ`, the
operator whose matrix is `A` on the block `β` and the identity on the blocks `α` and `γ` is
`k`-local for `k` the number of qubits in `β`. -/
theorem isLocal_id_tensor_tensor_id {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (A : Matrix (β → ZMod 2) (β → ZMod 2) ℂ) :
    IsLocal (Fintype.card β) (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun x y : α ⊕ β ⊕ γ → ZMod 2 =>
        (1 : Matrix (α → ZMod 2) (α → ZMod 2) ℂ) (fun a => x (.inl a)) (fun a => y (.inl a)) *
          (A (fun b => x (.inr (.inl b))) (fun b => y (.inr (.inl b))) *
            (1 : Matrix (γ → ZMod 2) (γ → ZMod 2) ℂ) (fun c => x (.inr (.inr c)))
              (fun c => y (.inr (.inr c)))))) := by
  let S : Finset (α ⊕ β ⊕ γ) :=
    Finset.univ.map ((Function.Embedding.inl (β := γ)).trans Function.Embedding.inr)
  have hmem : ∀ b : β, (Sum.inr (Sum.inl b) : α ⊕ β ⊕ γ) ∈ S := fun b =>
    Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
  refine ⟨S, Finset.card_map _, Matrix.of fun u v =>
    A (fun b => u ⟨_, hmem b⟩) (fun b => v ⟨_, hmem b⟩), ?_⟩
  rw [localOp]
  congr 1
  ext x y
  have hout : (∀ i, i ∉ S → x i = y i) ↔ (fun a => x (.inl a)) = (fun a => y (.inl a)) ∧
      (fun c => x (.inr (.inr c))) = (fun c => y (.inr (.inr c))) := by
    constructor
    · intro h
      exact ⟨funext fun a => h _ (by simp [S]), funext fun c => h _ (by simp [S])⟩
    · rintro ⟨h₁, h₂⟩ (a | b | c) hi
      · exact congrFun h₁ a
      · exact absurd (hmem b) hi
      · exact congrFun h₂ c
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h, if_pos (hout.mp h).1, if_pos (hout.mp h).2, one_mul, mul_one]
  · rw [if_neg h]
    by_cases h₁ : (fun a => x (.inl a)) = fun a => y (.inl a)
    · rw [if_pos h₁, if_neg fun h₂ => h (hout.mpr ⟨h₁, h₂⟩), mul_zero, mul_zero]
    · rw [if_neg h₁, zero_mul]

end LocalOperatorTest

end Quantum
