/-
Isotopy extension for smooth families of links in Euclidean 3-space: statement.
-/
import Canon.Knot.Basic
import Canon.Knot.SmoothAmbient
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Isotopy extension for families of links

A smooth one-parameter family of links in `ℝ³` is induced by an ambient isotopy.
-/

open scoped Manifold ContDiff
open Function Set

namespace Canon.Port

/-- Let `H i : ℝ × ℝ → ℝ³`, `(u, t) ↦ H i u t`, be `n` smooth maps such that, for every `u`
between `a` and `b`, the curves `t ↦ H i u t` are the components, listed in some order `e`, of a
smooth link.  Then a smooth ambient isotopy `ψ` of `ℝ³` satisfies
`ψ 1 (H i a t) = H i b t` for all `i` and `t`: it carries each component at `a` onto the
corresponding one at `b` together with its parametrisation.  The parameter `t` has period `2π`
on the components of a link.

Catalogue: qt-thm-w-port-exists-ambientisotopy-of-family -/
theorem smoothAmbientIsotopic_of_family {n : ℕ}
    (H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i))) (a b : ℝ)
    (hfam : ∀ u ∈ uIcc a b,
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : Equiv.Perm (Fin n)),
        ∀ i t, L (e i) t = H i u t) :
    Knot.SmoothAmbientIsotopic (𝓡 3) (fun p : Fin n × ℝ => H p.1 a p.2)
      (fun p : Fin n × ℝ => H p.1 b p.2) :=
  sorry

end Canon.Port
