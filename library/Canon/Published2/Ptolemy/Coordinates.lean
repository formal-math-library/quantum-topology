/-
Ptolemy coordinates of tuples of cosets.
-/
import Canon.Ptolemy.BoundaryUnipotent
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ptolemy coordinates of a tuple of cosets

Let `N` be the group of upper unitriangular matrices in `SL(n, ℂ)`. A `k`-simplex whose vertices
carry cosets of `N` has one Ptolemy coordinate for each integral point `t = (t₀, …, t_k)` of the
simplex of size `n`: the determinant of the first `t₀` columns of a representative of the first
coset, the first `t₁` columns of a representative of the second one, and so on.

## Main definitions

* `Published2.Ptolemy.Index k n`: the integral points that are not vertices.
* `Published2.Ptolemy.edgePoint α hα i j h`: the integral point `α + eᵢ + eⱼ`.
* `Published2.Ptolemy.minor A t ht`: the determinant of initial columns of matrices.
* `Published2.Ptolemy.coordinate c t ht`: the Ptolemy coordinate of a tuple of cosets.
* `Published2.Ptolemy.IsGeneric c`: all Ptolemy coordinates are nonzero.
* `Published2.Ptolemy.IsLift c ℓ`: logarithms of the Ptolemy coordinates.
-/

open Matrix

namespace Published2.Ptolemy

/-- The integral points of the `k`-simplex of size `n` other than its vertices: the tuples of
`k + 1` natural numbers with sum `n` and no entry equal to `n`.

See more: gtz-complex-volume-sl p.19 -/
abbrev Index (k n : ℕ) : Type :=
  {t : Fin (k + 1) → ℕ // ∑ i, t i = n ∧ ∀ i, t i ≠ n}

/-- The integral point `α + eᵢ + eⱼ` of the `k`-simplex of size `n`, for a tuple `α` of natural
numbers with sum `n - 2` and two different vertices `i` and `j`: the middle of an edge of the
subsimplex of `α`, which is never a vertex.

See more: gtz-complex-volume-sl p.18 -/
def edgePoint {k n : ℕ} (α : Fin (k + 1) → ℕ) (hα : ∑ i, α i + 2 = n) (i j : Fin (k + 1))
    (h : i ≠ j) : Index k n :=
  ⟨fun l => α l + (if l = i then 1 else 0) + (if l = j then 1 else 0), by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega, fun l => by
    have hl : α l ≤ ∑ m, α m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    dsimp only
    split_ifs with hi hj <;> first | exact absurd (hi.symm.trans hj) h | omega⟩

/-- The determinant of the first `t₀` columns of the matrix `A₀`, followed by the first `t₁` columns
of `A₁`, and so on, for natural numbers `t₀, …, t_k` whose sum is the size of the matrices.

See more: gtz-complex-volume-sl p.17
Convention: the source has invertible complex matrices; here the entries lie in any commutative ring. -/
def minor {k n : ℕ} {R : Type*} [CommRing R] (A : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) : R :=
  (Matrix.of fun r j =>
    A (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).1 r
      (Fin.castLE ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
        ht.le) (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).2)).det

/-- The Ptolemy coordinate, at an integral point `t` of the `k`-simplex of size `n`, of a tuple
`(g₀ N, …, g_k N)` of cosets of the upper unitriangular subgroup `N` of `SL(n, ℂ)`: the determinant
of the first `tᵢ` columns of the representatives `gᵢ`.

See more: gtz-complex-volume-sl p.17
Convention: representatives are chosen; the value does not depend on them. -/
noncomputable def coordinate {k n : ℕ}
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) : ℂ :=
  minor (fun i => (c i).out.1) t ht

/-- A tuple of cosets of the upper unitriangular subgroup of `SL(n, ℂ)` is generic if all its
Ptolemy coordinates are nonzero.

See more: gtz-complex-volume-sl p.17 -/
def IsGeneric {k n : ℕ}
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) : Prop :=
  ∀ (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n), coordinate c t ht ≠ 0

/-- The numbers `ℓ` are a lift of the Ptolemy coordinates of a tuple of cosets to logarithms, one
for each integral point that is not a vertex.

See more: gtz-complex-volume-sl p.24 -/
def IsLift {k n : ℕ}
    (c : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)
    (ℓ : Index k n → ℂ) : Prop :=
  ∀ t : Index k n, Complex.exp (ℓ t) = coordinate c t.1 t.2.1

end Published2.Ptolemy
