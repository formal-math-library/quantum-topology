import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SkewSymmetrizableInfiniteIndex

/-- The matrix on `ℕ × ℕ` of the infinite path with doubled arrows: `b_{i,i+1} = 2`,
`b_{i+1,i} = -1`, and `b_ij = 0` otherwise.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
def pathMatrix : Matrix ℕ ℕ ℤ :=
  Matrix.of fun i j => if j = i + 1 then 2 else if i = j + 1 then -1 else 0

/-- Fact (1): `pathMatrix` is skew-symmetrizable, with the symmetrizer `d_i = 2^i`:
`2^i · 2 = -(2^{i+1} · (-1))` on each edge `i, i + 1`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_isSkewSymmetrizable : pathMatrix.IsSkewSymmetrizable := by
  refine ⟨fun i => 2 ^ i, fun i => by positivity, fun i j => ?_⟩
  simp only [pathMatrix, Matrix.of_apply]
  by_cases h1 : j = i + 1
  · subst h1
    have h : ¬ i = i + 1 + 1 := by omega
    simp [h, pow_succ]
  by_cases h2 : i = j + 1
  · subst h2
    simp [h1, pow_succ]
  · simp [h1, h2]

/-- Fact (2): the index set of `pathMatrix` is not finite, the assumption of the source
(an `n × n` integer matrix) that the Lean declaration drops;
together with fact (1).
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.
Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_isSkewSymmetrizable_and_not_finite :
    pathMatrix.IsSkewSymmetrizable ∧ ¬ Finite ℕ :=
  ⟨pathMatrix_isSkewSymmetrizable, not_finite_iff_infinite.mpr inferInstance⟩

/-- The nonzero entries of `pathMatrix` form an infinite set: `b_{n,n+1} = 2` for every `n`.
So no finite index set carries the matrix.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_support_infinite : {p : ℕ × ℕ | pathMatrix p.1 p.2 ≠ 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n, n + 1)) ?_ ?_
  · intro a b h
    exact congrArg Prod.fst h
  · intro n
    simp [pathMatrix]

/-- Non-degenerate: `pathMatrix` is not skew-symmetric (`b_01 = 2`, `b_10 = -1`), so the constant
symmetrizer `d = 1` fails.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_not_skew : ¬ ∀ i j, pathMatrix i j = -pathMatrix j i := by
  intro h
  have h01 := h 0 1
  simp [pathMatrix] at h01

/-- A restriction `B.submatrix f f` of a skew-symmetrizable matrix along any map `f` is
skew-symmetrizable, with the symmetrizer `d ∘ f`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem isSkewSymmetrizable_submatrix {I J : Type*} {B : Matrix I I ℤ}
    (hB : B.IsSkewSymmetrizable) (f : J → I) : (B.submatrix f f).IsSkewSymmetrizable := by
  obtain ⟨d, hd, h⟩ := hB
  exact ⟨d ∘ f, fun j => hd (f j), fun i j => h (f i) (f j)⟩

/-- The printed case back: the `n × n` corner of `pathMatrix`, over the finite index set
`Fin n`, is skew-symmetrizable.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_corner_isSkewSymmetrizable (n : ℕ) :
    (pathMatrix.submatrix (Fin.val : Fin n → ℕ) Fin.val).IsSkewSymmetrizable :=
  isSkewSymmetrizable_submatrix pathMatrix_isSkewSymmetrizable _

/-- The `3 × 3` corner of `pathMatrix` is `[[0, 2, 0], [-1, 0, 2], [0, -1, 0]]`.
See more: Fomin–Zelevinsky, Cluster algebras I, Definition 4.4, pdf p. 15.

Catalogue: qt-def-skew-symmetrizable-matrix. -/
theorem pathMatrix_corner_three :
    pathMatrix.submatrix (Fin.val : Fin 3 → ℕ) Fin.val = !![0, 2, 0; -1, 0, 2; 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end SkewSymmetrizableInfiniteIndex
