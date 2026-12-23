import Canon.Published.FreeOrthogonal.InvariantSubspace

/-!
# The irreducible corepresentations of the free orthogonal quantum groups

Let `u` be the matrix of the fundamental corepresentation `U` of the free orthogonal quantum group
`O⁺(F)`.  The `k`-th tensor power of `U` acts on the words of length `k` by the ordered products
`u_{a₁b₁} ⋯ u_{aₖbₖ}`.  It preserves the tensors that all contractions of neighbouring factors with
`t_F = ∑ a, e_a ⊗ F e_a` kill, and its restriction to these tensors is the `k`-th irreducible
corepresentation `U_k`.  The first two are the trivial and the fundamental corepresentation.

## Main definitions

* `irreducibleCorep F k`: the corepresentation `U_k`.
-/

noncomputable section

open Matrix CompactMatrixQuantumGroup

namespace Published.FreeOrthogonal

variable {n : ℕ}

/-- The tensor power of the fundamental matrix restricts to the irreducible subspace. -/
theorem compress_irreducibleFrame (F : GL (Fin n) ℂ) (k : ℕ) :
    FreeOrth.IsCorepMat (freeOrthogonal F) (FreeOrth.compress (irreducibleFrame F.val k)
      (FreeOrth.wordPow (freeOrthogonal F).fund k)) ∧
    irreducibleFrame F.val k ∈ FreeOrth.intertwiners (FreeOrth.compress (irreducibleFrame F.val k)
      (FreeOrth.wordPow (freeOrthogonal F).fund k)) (FreeOrth.wordPow (freeOrthogonal F).fund k) :=
  have h : (freeOrthogonal F).fund * FreeOrthogonal.scalar F (freeOrthogonal F).carrier =
      FreeOrthogonal.scalar F (freeOrthogonal F).carrier * (freeOrthogonal F).fund.map star :=
    (FreeOrthogonal.fundMatrix_spec F).2
  (FreeOrth.IsCorepMat.wordPow k).compress (conjTranspose_mul_irreducibleFrame _ k)
    (mul_conjTranspose_mem_intertwiners F (freeOrthogonal F).fund_mem_unitary h k)

theorem isCorepMat_irreducible (F : GL (Fin n) ℂ) (k : ℕ) :
    FreeOrth.IsCorepMat (freeOrthogonal F) (Matrix.of fun p q => ∑ a, ∑ b,
      (star (irreducibleEmbedding F.val k (EuclideanSpace.single p 1) a) *
        irreducibleEmbedding F.val k (EuclideanSpace.single q 1) b) •
          (List.ofFn fun l => (freeOrthogonal F).fund (a l) (b l)).prod) := by
  have h := (compress_irreducibleFrame F k).1
  rwa [compress_wordPow] at h

/-- The `k`-th irreducible corepresentation `U_k` of the free orthogonal quantum group `O⁺(F)`: the
restriction of the `k`-th tensor power of the fundamental corepresentation to the tensors that all
contractions with `t_F` kill.  For an orthonormal basis `E` of this subspace its matrix has the
entries `∑ a b, conj (E_p(a)) E_q(b) u_{a₁b₁} ⋯ u_{aₖbₖ}`.

See more: bdv-ergodic-coactions-with p.21
Convention: the space of the corepresentation is identified with ℂ^d by an orthonormal basis; another basis gives a unitarily equivalent corepresentation. The definition is given for every invertible F; the source assumes that F F̄ is a real scalar. -/
def irreducibleCorep (F : GL (Fin n) ℂ) (k : ℕ) : UnitaryCorep (freeOrthogonal F) where
  dim := irreducibleDim F.val k
  mat := Matrix.of fun p q => ∑ a, ∑ b,
    (star (irreducibleEmbedding F.val k (EuclideanSpace.single p 1) a) *
      irreducibleEmbedding F.val k (EuclideanSpace.single q 1) b) •
        (List.ofFn fun l => (freeOrthogonal F).fund (a l) (b l)).prod
  mat_mem_unitary := (isCorepMat_irreducible F k).unitary
  comul_mat := (isCorepMat_irreducible F k).comul_apply

/-- The isometry onto the irreducible subspace intertwines the irreducible corepresentation with the
tensor power. -/
theorem irreducibleFrame_mem_intertwiners (F : GL (Fin n) ℂ) (k : ℕ) :
    irreducibleFrame F.val k ∈ FreeOrth.intertwiners (irreducibleCorep F k).mat
      (FreeOrth.wordPow (freeOrthogonal F).fund k) := by
  have h := (compress_irreducibleFrame F k).2
  rwa [compress_wordPow] at h

end Published.FreeOrthogonal
