/-
Infinite image of the quantum representations of the mapping class group of a closed surface:
statement.
-/
import Canon.QuantumRep.Basic
import Canon.Surface.ClosedOriented
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Infinite image of the quantum representations of closed surfaces

Funar proved that the image of the mapping class group of a closed surface of genus at least two
under the quantum representation is infinite at every level `r ≥ 5` other than `6`; Masbaum
exhibited an explicit element of infinite order.  At the levels `2`, `3`, `4` and `6` the image is
finite (`QuantumRep.finite_range_rep_of_level_two_three_four_six`).

The SU(2) theory at level `r` is the theory at a primitive `4r`-th root of unity `A`; the SO(3)
theory at an odd level `r` is the theory at a primitive `2r`-th root of unity.  The projective
action of a mapping class `φ` is recorded by `QuantumRep.rep`, its conjugation action on
operators, so that two mapping classes have the same image exactly when their actions differ by
a scalar.
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **Infinite image of the quantum representations** (Funar, Masbaum).  Let `S` be a closed
oriented surface of genus `g ≥ 2` and let `r ≥ 5`, `r ≠ 6`.  If `r` is odd, then for every
primitive `2r`-th root of unity `A` the image of the mapping class group of `S` under the SO(3)
quantum representation at `A` is infinite.  For every primitive `4r`-th root of unity `A` the
image of the mapping class group under the SU(2) quantum representation of level `r` is infinite.

Catalogue: qt-thm-newst-004
Convention: the SO(3) theory with odd parameter `r` is the theory at a primitive `2r`-th root of unity `A`, the SU(2) theory of level `r` the one at a primitive `4r`-th root; the image in `PGL(V)` is counted through the conjugation action on operators, as in `QuantumRep.rep`, whose kernel is the scalars.
First proved or stated (we believe): Funar (1999), On the TQFT representations of the mapping class groups; Masbaum (1999), An element of infinite order in TQFT-representations of mapping class groups; Egsgaard, Jørgensen (2014), The homological content of the Jones representations at q = -1 [genus two, level ten, reporting Jørgensen]. -/
theorem infinite_range_rep_of_five_le
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    (r : ℕ) (hr : 5 ≤ r) (hr6 : r ≠ 6) :
    (Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      (Set.range fun φ => rep Sg.orientation (∅ : Set S) A 0 0 φ).Infinite) ∧
    ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      (Set.range fun φ => rep Sg.orientation (∅ : Set S) A 0 0 φ).Infinite :=
  sorry

end QuantumRep
