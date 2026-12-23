import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open TensorProduct

namespace Matrix

variable {ι k : Type*} [Field k]

/-- The graph of a braiding matrix `(q_ij)`: `i` and `j` are adjacent when `i ≠ j` and
`q_ij q_ji ≠ 1`. The components of `(q_ij)` are its connected components.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-indecomposable-matrix-diagonal-type-braiding. -/
def braidingGraph (q : Matrix ι ι k) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ q i j * q j i ≠ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `(q_ij)` is indecomposable: for all `i ≠ j` there is a chain `i = i_1, …, i_t = j` with
`q_{i_s i_{s+1}} q_{i_{s+1} i_s} ≠ 1`. The empty and the `1 × 1` matrices are indecomposable.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-indecomposable-matrix-diagonal-type-braiding. -/
def IsBraidingIndecomposable (q : Matrix ι ι k) : Prop :=
  ∀ i j, i ≠ j → q.braidingGraph.Reachable i j

/-- The braiding matrices `(q_ij)` and `(q̂_ij)` are twist-equivalent: `q_ii = q̂_ii` and
`q_ij q_ji = q̂_ij q̂_ji` for all `i, j`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 3.8.
Catalogue: rt-def-twist-equivalent-braided-vector-spaces-diagonal-type. -/
def IsTwistEquivalent (q q' : Matrix ι ι k) : Prop :=
  (∀ i, q i i = q' i i) ∧ ∀ i j, q i j * q j i = q' i j * q' j i

/-- `(q_ij)` is of Cartan type with the integer matrix `(a_ij)`: `q_ii ≠ 1`, `a_ii = 2`,
`0 ≤ -a_ij < ord(q_ii)` for `i ≠ j` (no upper bound when `q_ii` has infinite order), and
`q_ij q_ji = q_ii ^ a_ij`. No clause asks that the entries `q_ij` be nonzero: `q` ranges over
`Matrix ι ι k`, so e.g. the `1 × 1` zero matrix with `a = (2)` meets every field.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 4.4.
Catalogue: rt-def-braiding-cartan-type. -/
structure IsCartanTypeWith (q : Matrix ι ι k) (a : Matrix ι ι ℤ) : Prop where
  /-- `q_ii ≠ 1`. -/
  diag_ne_one : ∀ i, q i i ≠ 1
  /-- `a_ii = 2`. -/
  diag : ∀ i, a i i = 2
  /-- `a_ij ≤ 0` for `i ≠ j`. -/
  nonpos : ∀ i j, i ≠ j → a i j ≤ 0
  /-- `-a_ij < ord(q_ii)` for `i ≠ j`, vacuous when `q_ii` has infinite order. -/
  neg_lt_orderOf : ∀ i j, i ≠ j → orderOf (q i i) = 0 ∨ -a i j < orderOf (q i i)
  /-- `q_ij q_ji = q_ii ^ a_ij`. -/
  mul_eq_zpow : ∀ i j, q i j * q j i = q i i ^ a i j

/-- `(q_ij)` is of Cartan type: of Cartan type with some integer matrix `(a_ij)`.
Zero entries of `q` are admitted; the `1 × 1` zero matrix is of Cartan type.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 4.4.
Catalogue: rt-def-braiding-cartan-type. -/
def IsCartanType (q : Matrix ι ι k) : Prop :=
  ∃ a : Matrix ι ι ℤ, q.IsCartanTypeWith a

/-- `(q_ij)` is of finite Cartan type: of Cartan type with a matrix `(a_ij)` of finite type, i.e.
all principal minors of `(a_ij)` are positive. Zero entries of `q` are admitted: the `1 × 1`
zero matrix with `a = (2)` is of finite Cartan type (its principal minors are `1` and `2`).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 4.4.
Catalogue: rt-def-braiding-cartan-type. -/
def IsFiniteCartanType [DecidableEq ι] (q : Matrix ι ι k) : Prop :=
  ∃ a : Matrix ι ι ℤ, q.IsCartanTypeWith a ∧
    ∀ s : Finset ι, 0 < (a.submatrix ((↑) : s → ι) (↑)).det

/-- The braiding matrix of Cartan type `q_ij = q ^ (d_i a_ij)`, for `q ∈ kˣ`, integers `d_i` and
an integer matrix `(a_ij)` (in the source a symmetrizable generalized Cartan matrix).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Example 4.1.
Catalogue: rt-con-braiding-matrix-cartan-type. -/
def cartanBraiding (a : Matrix ι ι ℤ) (d : ι → ℤ) (q : kˣ) : Matrix ι ι kˣ :=
  of fun i j => q ^ (d i * a i j)

@[simp]
theorem cartanBraiding_apply (a : Matrix ι ι ℤ) (d : ι → ℤ) (q : kˣ) (i j : ι) :
    a.cartanBraiding d q i j = q ^ (d i * a i j) :=
  rfl

end Matrix

namespace BraidedVectorSpace

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A diagonal basis of `(V, c)`: a basis `x_i` of `V` and the matrix of the braiding `(q_ij)`,
with `c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-diagonal-type. -/
structure DiagonalBasis (B : BraidedVectorSpace k V) (ι : Type*) where
  /-- The basis `x_i`. -/
  basis : Module.Basis ι k V
  /-- The matrix of the braiding `(q_ij)`. -/
  matrix : Matrix ι ι k
  braiding_tmul : ∀ i j, B.braiding (basis i ⊗ₜ basis j) = matrix i j • (basis j ⊗ₜ basis i)

/-- `(V, c)` is of diagonal type: it has a diagonal basis `x_1, …, x_θ`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-diagonal-type. -/
def IsDiagonalType (B : BraidedVectorSpace k V) : Prop :=
  ∃ θ : ℕ, Nonempty (B.DiagonalBasis (Fin θ))

/-- `(V, c)` and `(W, d)` are twist-equivalent: they have diagonal bases of the same length whose
matrices are twist-equivalent.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 3.8.
Catalogue: rt-def-twist-equivalent-braided-vector-spaces-diagonal-type. -/
def IsTwistEquivalent (B : BraidedVectorSpace k V) (B' : BraidedVectorSpace k W) : Prop :=
  ∃ (θ : ℕ) (D : B.DiagonalBasis (Fin θ)) (D' : B'.DiagonalBasis (Fin θ)),
    D.matrix.IsTwistEquivalent D'.matrix

/-- Group-type data of `(V, c)`: a basis `x_i` of `V` and endomorphisms `g_i` of `V` with
`c(x_i ⊗ x_j) = g_i(x_j) ⊗ x_i` (the `g_i` are then invertible).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-group-type. -/
structure GroupTypeBasis (B : BraidedVectorSpace k V) (ι : Type*) where
  /-- The basis `x_i`. -/
  basis : Module.Basis ι k V
  /-- The endomorphisms `g_i`. -/
  g : ι → Module.End k V
  braiding_tmul : ∀ i j, B.braiding (basis i ⊗ₜ basis j) = g i (basis j) ⊗ₜ basis i

/-- `(V, c)` is of group type: it has group-type data on a basis `x_1, …, x_θ`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-group-type. -/
def IsGroupType (B : BraidedVectorSpace k V) : Prop :=
  ∃ θ : ℕ, Nonempty (B.GroupTypeBasis (Fin θ))

/-- `(V, c)` is of finite group type: it has group-type data whose `g_i` lie in `GL(V)` and
generate a finite subgroup.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-finite-abelian-group-type. -/
def IsFiniteGroupType (B : BraidedVectorSpace k V) : Prop :=
  ∃ (θ : ℕ) (D : B.GroupTypeBasis (Fin θ)) (u : Fin θ → LinearMap.GeneralLinearGroup k V),
    (∀ i, (u i : Module.End k V) = D.g i) ∧ Finite (Subgroup.closure (Set.range u))

/-- `(V, c)` is of abelian group type: it has group-type data whose `g_i` lie in `GL(V)` and
generate an abelian subgroup.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 1.6.
Catalogue: rt-def-braided-vector-space-finite-abelian-group-type. -/
def IsAbelianGroupType (B : BraidedVectorSpace k V) : Prop :=
  ∃ (θ : ℕ) (D : B.GroupTypeBasis (Fin θ)) (u : Fin θ → LinearMap.GeneralLinearGroup k V),
    (∀ i, (u i : Module.End k V) = D.g i) ∧ IsMulCommutative (Subgroup.closure (Set.range u))

/-- The braided vector space with basis `x_i = single i 1`, `i ∈ ι`, and diagonal braiding
`c(x_i ⊗ x_j) = q_ij x_j ⊗ x_i` for a matrix of nonzero scalars `(q_ij)`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Example 4.1.
Catalogue: rt-con-braiding-matrix-cartan-type. -/
noncomputable def diagonal {ι : Type*} (q : Matrix ι ι kˣ) : BraidedVectorSpace k (ι →₀ k) where
  braiding := finsuppTensorFinsupp' k ι ι ≪≫ₗ
    LinearEquiv.ofLinearMap
      (Finsupp.lsum k fun p => ((q p.1 p.2 : kˣ) : k) • Finsupp.lsingle p.swap)
      (Finsupp.lsum k fun p => (((q p.2 p.1)⁻¹ : kˣ) : k) • Finsupp.lsingle p.swap)
      (Finsupp.lhom_ext fun p a => by
        simp only [Units.val_inv_eq_inv_val, LinearMap.coe_comp, Finsupp.coe_lsum,
          LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply, Finsupp.lsingle_apply,
          Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, Finsupp.smul_single,
          smul_eq_mul, Prod.fst_swap, Prod.snd_swap, Prod.swap_swap, ne_eq, Units.ne_zero,
          not_false_eq_true, mul_inv_cancel_left₀, LinearMap.id_coe, id_eq])
      (Finsupp.lhom_ext fun p a => by
        simp only [Units.val_inv_eq_inv_val, LinearMap.coe_comp, Finsupp.coe_lsum,
          LinearMap.coe_smul, Function.comp_apply, Pi.smul_apply, Finsupp.lsingle_apply,
          Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, Finsupp.smul_single,
          smul_eq_mul, Prod.snd_swap, Prod.fst_swap, Prod.swap_swap, ne_eq, Units.ne_zero,
          not_false_eq_true, inv_mul_cancel_left₀, LinearMap.id_coe, id_eq]) ≪≫ₗ
    (finsuppTensorFinsupp' k ι ι).symm
  braid_eq := by
    refine ((Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne).tensorProduct
      Finsupp.basisSingleOne).ext fun p => ?_
    simp only [braidingOneTwo, Units.val_inv_eq_inv_val, braidingTwoThree, mul_assoc,
      Module.Basis.tensorProduct_apply', Finsupp.coe_basisSingleOne, Module.End.mul_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      finsuppTensorFinsupp'_single_tmul_single, Prod.mk.eta, mul_one,
      LinearEquiv.coe_ofLinearMap, Finsupp.coe_lsum, LinearMap.coe_smul, Pi.smul_apply,
      Finsupp.lsingle_apply, Finsupp.single_zero, smul_zero, Finsupp.sum_single_index, map_smul,
      finsuppTensorFinsupp'_symm_single_eq_single_one_tmul, Prod.fst_swap, Prod.snd_swap,
      ← smul_tmul', LinearMap.coe_comp, Function.comp_apply, assoc_tmul, LinearMap.lTensor_tmul,
      Prod.swap_prod_mk, tmul_smul, assoc_symm_tmul, smul_smul, mul_comm, mul_left_comm]

/-- The braided vector space of Cartan type (formula (4.1)): basis `x_i` and braiding
`c(x_i ⊗ x_j) = q ^ (d_i a_ij) x_j ⊗ x_i`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Example 4.1.
Catalogue: rt-con-braiding-matrix-cartan-type. -/
noncomputable def cartanType {ι : Type*} (a : Matrix ι ι ℤ) (d : ι → ℤ) (q : kˣ) :
    BraidedVectorSpace k (ι →₀ k) :=
  diagonal (a.cartanBraiding d q)

end BraidedVectorSpace
