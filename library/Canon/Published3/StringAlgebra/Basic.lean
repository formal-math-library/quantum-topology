/-
The string algebras of a finite graph with a base vertex and their embeddings.
-/
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# String algebras

A string on a graph is a pair of paths which start at the same base vertex, have the same number of
steps and end at the same vertex.  The strings of `n` steps are the matrix units of a
finite-dimensional algebra with one matrix block for every end vertex, and a string of `n` steps is
the sum of the strings of `n + 1` steps that prolong both paths by the same edge.

## Main definitions

* `Published3.StringAlgebra a n`: the string algebra of `n` steps from the vertex `a`.
* `Published3.StringAlgebra.embed a n`: its embedding into the string algebra of `n + 1` steps.
-/

namespace Published3

open Quiver

variable {V : Type*} [Quiver V]

namespace StringAlgebra

/-- The paths of `n` steps from `a` to `b`. -/
def StepPath (a : V) (n : ℕ) (b : V) : Type _ :=
  {p : Path a b // p.length = n}

/-- A path of `n + 1` steps is its last edge together with the path of `n` steps before it. -/
def lastStep (a : V) (n : ℕ) (c : V) :
    StepPath a (n + 1) c ≃ Σ e : Σ b : V, b ⟶ c, StepPath a n e.1 where
  toFun
    | ⟨.cons p e, h⟩ => ⟨⟨_, e⟩, p, Nat.succ_injective h⟩
  invFun q := ⟨q.2.1.cons q.1.2, congrArg (· + 1) q.2.2⟩
  left_inv
    | ⟨.cons _ _, _⟩ => rfl
  right_inv _ := rfl

/-- In a finite graph there are finitely many paths of a given length. -/
theorem finite_path [Finite V] [∀ a b : V, Finite (a ⟶ b)] (a : V) (n : ℕ) (b : V) :
    Finite {p : Path a b // p.length = n} := by
  induction n generalizing b with
  | zero =>
    have : Subsingleton {p : Path a b // p.length = 0} := ⟨by
      rintro ⟨_ | _, hp⟩ ⟨_ | _, hq⟩
      · rfl
      all_goals simp at hp hq⟩
    infer_instance
  | succ n ih =>
    have (e : Σ c : V, c ⟶ b) : Finite {p : Path a e.1 // p.length = n} := ih e.1
    refine Finite.of_surjective
      (fun q : Σ e : Σ c : V, c ⟶ b, {p : Path a e.1 // p.length = n} =>
        (⟨q.2.1.cons q.1.2, congrArg (· + 1) q.2.2⟩ : {p : Path a b // p.length = n + 1})) ?_
    rintro ⟨_ | ⟨p, e⟩, h⟩
    · simp at h
    · exact ⟨⟨⟨_, e⟩, p, Nat.succ_injective h⟩, rfl⟩

instance [Finite V] [∀ a b : V, Finite (a ⟶ b)] (a : V) (n : ℕ) (b : V) :
    Finite (StepPath a n b) :=
  finite_path a _ b

noncomputable instance [Finite V] [∀ a b : V, Finite (a ⟶ b)] (a : V) (n : ℕ) (b : V) :
    Fintype (StepPath a n b) :=
  Fintype.ofFinite _

noncomputable instance (a : V) (n : ℕ) (b : V) : DecidableEq (StepPath a n b) :=
  Classical.decEq _

end StringAlgebra

/-- The *string algebra* of `n` steps from the base vertex `a` of a finite graph: it has one matrix
block for every vertex `b`, with rows and columns indexed by the paths of `n` steps from `a` to `b`.
The string `(p, q)` of two such paths is the matrix unit with the entry `1` in the row `p` and the
column `q`, so that `(p, q) * (p', q')` is `(p, q')` if `q = p'` and zero otherwise, and the adjoint
of `(p, q)` is `(q, p)`.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: asaeda-haagerup-exotic-subfactors p.15
Convention: a graph is given by its directed edges; an edge without direction counts once in each direction, and there may be several edges between two vertices. -/
abbrev StringAlgebra (a : V) (n : ℕ) : Type _ :=
  ∀ b : V, Matrix (StringAlgebra.StepPath a n b) (StringAlgebra.StepPath a n b) ℂ

open Classical in
/-- The *embedding of string algebras*, as a homomorphism of star algebras from the one of `n` steps
to the one of `n + 1` steps.  The string `(p, q)` goes to the sum of the strings `(p e, q e)` over
the edges `e` that start where `p` and `q` end.  In terms of matrices, the block of the image at `c`
is block diagonal: when the paths to `c` are sorted by their last edge, the block of an edge from
`b` to `c` is the block at `b` of the given element.

See more: asaeda-haagerup-exotic-subfactors p.15
See more: asaeda-haagerup-exotic-subfactors p.16 -/
noncomputable def StringAlgebra.embed [Finite V] [∀ a b : V, Finite (a ⟶ b)] (a : V) (n : ℕ) :
    StringAlgebra a n →⋆ₐ[ℂ] StringAlgebra a (n + 1) where
  toFun x c := (Matrix.blockDiagonal' fun e : Σ b : V, b ⟶ c => x e.1).submatrix
    (lastStep a n c) (lastStep a n c)
  map_one' := funext fun c => by
    rw [show (fun e : Σ b : V, b ⟶ c => (1 : StringAlgebra a n) e.1) = 1 from rfl,
      Matrix.blockDiagonal'_one, Matrix.submatrix_one_equiv]
    rfl
  map_mul' x y := funext fun c => by
    have := Fintype.ofFinite (Σ b : V, b ⟶ c)
    exact (congrArg (Matrix.submatrix · _ _) (Matrix.blockDiagonal'_mul
      (fun e : Σ b : V, b ⟶ c => x e.1) fun e => y e.1)).trans
        (Matrix.submatrix_mul_equiv _ _ _ (lastStep a n c) _).symm
  map_zero' := funext fun c => by
    rw [show (fun e : Σ b : V, b ⟶ c => (0 : StringAlgebra a n) e.1) = 0 from rfl,
      Matrix.blockDiagonal'_zero, Matrix.submatrix_zero]
    rfl
  map_add' x y := funext fun c => congrArg (Matrix.submatrix · _ _)
    (Matrix.blockDiagonal'_add (fun e : Σ b : V, b ⟶ c => x e.1) fun e => y e.1)
  commutes' z := funext fun c => by
    simp only [Pi.algebraMap_apply, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
      Matrix.blockDiagonal'_diagonal, Algebra.algebraMap_self]
    exact Matrix.submatrix_diagonal_equiv _ _
  map_star' x := funext fun c => congrArg (Matrix.submatrix · _ _)
    (Matrix.blockDiagonal'_conjTranspose fun e : Σ b : V, b ⟶ c => x e.1).symm

end Published3
