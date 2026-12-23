/-
The Ptolemy variety of a gluing of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Analysis.Complex.Basic

/-!
# Ptolemy varieties

Each tetrahedron of an ordered gluing is read as the dilated simplex of the points of `ℝ⁴` with
nonnegative coordinates of sum `n`. A Ptolemy assignment gives a nonzero complex number to every
integral point of every such simplex that is not a vertex, the same number to points matched by
a face pairing, and satisfies one quadratic relation for each of the small simplices that the
integral points of sum `n - 2` determine.

## Main definitions

* `Ptolemy.Index n`: the non-vertex integral points of the simplex of size `n`.
* `Ptolemy.SubsimplexIndex n`: the integral points of sum `n - 2`, which index the subsimplices.
* `Ptolemy.SubsimplexIndex.point`: the point `α + eᵢ + eⱼ`.
* `Ptolemy.variety g n`: the Ptolemy variety of the ordered gluing `g`.
-/

universe u

namespace Ptolemy

/-- The integral points of the simplex of size `n` in `ℝ⁴` other than its four vertices: the
tuples of natural numbers with sum `n` and no entry equal to `n`.

See more: gtz-complex-volume-sl p.5 -/
abbrev Index (n : ℕ) : Type :=
  {t : Fin 4 → ℕ // ∑ i, t i = n ∧ ∀ i, t i ≠ n}

/-- The tuples `α` of natural numbers with sum `n - 2`, one for each subsimplex. Their entries
are less than `n`, so they are kept in `Fin n`.

See more: gtz-complex-volume-sl p.5
Convention: for `n < 2` there are none, the condition being written as `(∑ α) + 2 = n`. -/
abbrev SubsimplexIndex (n : ℕ) : Type :=
  {α : Fin 4 → Fin n // ∑ i, (α i : ℕ) + 2 = n}

/-- The integral point `α + eᵢ + eⱼ` for two different vertices `i` and `j`: the middle of an
edge of the subsimplex of `α`. It is never a vertex.

See more: gtz-complex-volume-sl p.5 -/
def SubsimplexIndex.point {n : ℕ} (α : SubsimplexIndex n) (i j : Fin 4) (h : i ≠ j) : Index n :=
  ⟨fun k => (α.1 k : ℕ) + (if k = i then 1 else 0) + (if k = j then 1 else 0), by
    refine ⟨?_, fun k => ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have := α.2
      omega
    · have hk : (α.1 k : ℕ) ≤ ∑ l, (α.1 l : ℕ) :=
        Finset.single_le_sum (f := fun l => (α.1 l : ℕ)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      have := α.2
      dsimp only
      split_ifs with hi hj <;> first | exact absurd (hi.symm.trans hj) h | omega⟩

/-- The Ptolemy variety of an ordered gluing `g` of tetrahedra for the size `n`: the assignments
`c` of a complex number to every tetrahedron and every non-vertex integral point of its simplex
such that no number is zero, points matched by a face pairing receive equal numbers, and
`c₀₃ c₁₂ + c₀₁ c₂₃ = c₀₂ c₁₃` in every subsimplex, where `cᵢⱼ` is the number at `α + eᵢ + eⱼ`.
A point of the face opposite the vertex `a` is one whose coordinate `a` is zero, and the pairing
moves each coordinate along the vertex map.

See more: gtz-complex-volume-sl p.5
Convention: the variety is kept as its set of points; it is defined for ordered gluings, as in the source, and a gluing that is not ordered, outside the source's setting, is given the empty set. -/
def variety {τ : Type u} (g : TetrahedralGluing τ) (n : ℕ) : Set (τ → Index n → ℂ) :=
  {c | g.IsOrdered ∧ (∀ t p, c t p ≠ 0) ∧
    (∀ (f : τ × Fin 4) (p q : Index n), p.1 f.2 = 0 →
      (∀ k, q.1 (g.vertexMap f k) = p.1 k) → c f.1 p = c (g.partner f).1 q) ∧
    ∀ (t : τ) (α : SubsimplexIndex n),
      c t (α.point 0 3 (by decide)) * c t (α.point 1 2 (by decide)) +
          c t (α.point 0 1 (by decide)) * c t (α.point 2 3 (by decide)) =
        c t (α.point 0 2 (by decide)) * c t (α.point 1 3 (by decide))}

end Ptolemy
