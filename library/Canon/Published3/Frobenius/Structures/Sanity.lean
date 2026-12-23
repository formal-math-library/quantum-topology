import Canon.Lemmas.Frobenius.CentralTensor
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.Links3.Frobenius.GroundRing
import Canon.Published3.Frobenius.Structures
import Canon.RingTheory.Frobenius.Comultiplication

/-!
# Tests of the ground ring and of the matrices as Frobenius algebras

* Ground ring: for `S_l` the closed surface of genus `g` has the value `l ^ (g - 1)`. Every
  Frobenius structure on the ground ring is `S_l` for exactly one unit `l`. The data of `S_l` agree
  with the other descriptions of Frobenius algebras in the library.
* Matrices: the trace is symmetric, `∑ xᵢ yᵢ` is `n` times the identity for the Frobenius element
  `∑ xᵢ ⊗ yᵢ`, and this element is the only one that goes with the trace. The sum of all
  `E i j ⊗ E i j` would not do: it is not central.
* The structure `S_1` of the ground ring is the one with the identity as counit.
-/

namespace Published3.Frobenius.StructuresTests

open scoped TensorProduct

variable {k : Type*} [CommRing k]

/-- A Frobenius structure is determined by its counit. -/
theorem eq_of_counit_eq {A : Type*} [Ring A] [Algebra k A] (F G : Algebra.FrobeniusStructure k A)
    (h : F.counit = G.counit) : F = G := by
  have hF : _root_.Frobenius.IsFrobeniusTriple F.counit F.copairing :=
    ⟨F.isBimoduleCentral, F.lid_rTensor_copairing, F.rid_lTensor_copairing⟩
  have hG : _root_.Frobenius.IsFrobeniusTriple G.counit G.copairing :=
    ⟨G.isBimoduleCentral, G.lid_rTensor_copairing, G.rid_lTensor_copairing⟩
  cases F
  cases G
  exact (Algebra.FrobeniusStructure.mk.injEq ..).mpr ⟨h, hF.unique (h ▸ hG)⟩

section GroundRing

/-- For `S_l` the closed surface of genus `g` has the value `l ^ (g - 1)`: this is the counit of the
`g`-th power of `∑ xᵢ yᵢ`, where `∑ xᵢ ⊗ yᵢ` is the Frobenius element. -/
theorem groundRing_surface (l : kˣ) (g : ℕ) :
    (groundRing l).counit (LinearMap.mul' k k (groundRing l).copairing ^ g) =
      ((l ^ ((g : ℤ) - 1) : kˣ) : k) := by
  simp [groundRing, zpow_sub, mul_comm]

/-- Every Frobenius structure on the ground ring is `S_l` for exactly one unit `l`. -/
theorem existsUnique_eq_groundRing (F : Algebra.FrobeniusStructure k k) :
    ∃! l : kˣ, F = groundRing l := by
  have h (t : k ⊗[k] k) :
      TensorProduct.lid k k (F.counit.rTensor k t) = F.counit 1 * LinearMap.mul' k k t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have : F.counit x = x * F.counit 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.mul'_apply, smul_eq_mul,
        this]
      ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have h₁ : F.counit 1 * LinearMap.mul' k k F.copairing = 1 :=
    (h _).symm.trans F.lid_rTensor_copairing
  refine ⟨⟨_, _, (mul_comm _ _).trans h₁, h₁⟩, eq_of_counit_eq _ _ ?_, fun l hl => ?_⟩
  · ext
    simp [groundRing]
  · refine inv_injective (Units.ext ?_)
    simp [hl, groundRing]

/-- The data of `S_l` form a symmetric Frobenius triple, with the counit of the library. -/
theorem isSymmetricFrobeniusTriple_groundRing (l : kˣ) :
    _root_.Frobenius.IsSymmetricFrobeniusTriple (LinearMap.oneDimFrobeniusCounit l)
      (groundRing l).copairing where
  frobenius := ⟨(groundRing l).isBimoduleCentral, (groundRing l).lid_rTensor_copairing,
    (groundRing l).rid_lTensor_copairing⟩
  symmetric x y := by rw [mul_comm]

end GroundRing

section Matrices

variable (k) (n : Type*) [Fintype n] [DecidableEq n]

/-- For the Frobenius element `∑ xᵢ ⊗ yᵢ` of the matrices, `∑ xᵢ yᵢ` is `n` times the identity. -/
theorem mul'_matrix_copairing :
    LinearMap.mul' k (Matrix n n k) (matrix k n).copairing = Fintype.card n • 1 := by
  simp only [matrix, map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one,
    Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
    _root_.Frobenius.MatrixWitness.sum_single_diag]

/-- The value of the sphere is the size of the matrices, and the counit is symmetric. -/
theorem matrix_counit :
    (matrix k n).counit 1 = Fintype.card n ∧
      ∀ a b : Matrix n n k, (matrix k n).counit (a * b) = (matrix k n).counit (b * a) :=
  ⟨Matrix.trace_one, Matrix.trace_mul_comm⟩

/-- A Frobenius structure on the matrices whose counit is the trace is this one. -/
theorem eq_matrix (F : Algebra.FrobeniusStructure k (Matrix n n k))
    (h : ∀ a, F.counit a = Matrix.trace a) : F = matrix k n :=
  eq_of_counit_eq _ _ (LinearMap.ext h)

/-- The indices must be interchanged: the sum of all `E i j ⊗ E i j` is not central for the `2 × 2`
matrices over a nontrivial ring. -/
theorem not_isBimoduleCentral_sum [Nontrivial k] :
    ¬ Algebra.TensorProduct.IsBimoduleCentral (k := k) (A := Matrix (Fin 2) (Fin 2) k)
      (∑ i, ∑ j, Matrix.single i j (1 : k) ⊗ₜ[k] Matrix.single i j (1 : k)) := by
  intro h
  have := congrArg (_root_.Frobenius.CentralTensor.entryPair k 0 0 1 0) (h (Matrix.single 0 1 1))
  simp [Fin.sum_univ_two, mul_add, add_mul] at this

end Matrices

/-- The structure `S_1` of the ground ring is the one whose counit is the identity. -/
theorem groundRing_one_eq_ground :
    groundRing (1 : kˣ) = Published2.FrobeniusAlgebra.ground k :=
  groundRing_one k

end Published3.Frobenius.StructuresTests
