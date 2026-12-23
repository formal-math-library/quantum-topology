/-
Tangles with standard end points at integer positions and vertical ends, after Khovanov,
A functor-valued invariant of tangles, §3.1.
-/
import Canon.Tangle.EndWord

open Set

namespace TangleB

/-- An `(m, n)`-tangle in the sense of Khovanov: a tangle in a box of height `1` whose arcs end
exactly at the `2 n` points `(1, 0, 0), …, (2 n, 0, 0)` of the bottom face and the `2 m` points
`(1, 0, 1), …, (2 m, 0, 1)` of the top face, each arc being vertical, that is perpendicular to the
top and bottom faces, on a neighbourhood of both of its end points.  As the end points of the arcs
of a tangle are pairwise distinct, such a tangle has `n + m` arcs; it may have any number of closed
components.  The tangle comes with its parametrisation; the unoriented tangle is its image.

See more: khovanov-functor-valued-tangles p.27
Convention: the ambient space between the planes `z = 0` and `z = 1` is read as a box of height 1; the first index `m` counts pairs of points on the top face and the second index `n` pairs of points on the bottom face.
-/
def IsEvenTangle {a c : ℕ} (m n : ℕ) (T : TangleB a c) : Prop :=
  T.height = 1 ∧
  range T.endPoint =
    (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∪
      (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m) ∧
  ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
    (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0

end TangleB
