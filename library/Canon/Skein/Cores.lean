/-
Core curves of the components of a framed link.
-/
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Core curves of a framed link

A framed link is a union of disjoint bands.  Forgetting the framing, each band leaves a closed
curve, its centre line, and the link is the family of these curves.  A closed curve in `M`
determines a conjugacy class of the fundamental group of `M` up to inversion, which is how links
give trace functions.

## Main definitions

* `Skein.FramedLink.HasCores L c`: the loops `c i`, `i : Fin n`, are the centre lines of the `n`
  components of the framed link `L`.
-/

open scoped Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link `L` has exactly `n` components and the loops `c i : Circle → M`, `i : Fin n`,
are these components with the framing forgotten: `L` is swept out by a family `b` of `n` pairwise
disjoint bands and `c i` runs once around the centre line `s ↦ b i (s, 0)` of the `i`-th band,
`c i (exp (2πis)) = b i (s, 0)`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.8
See more: charles-marche-multicurves p.3
See more: bullock-characters p.3
Convention: the components are listed in some order and each centre line is run in one of its two directions, both as given by a band parametrisation of the link; every order and every choice of directions occurs. -/
def FramedLink.HasCores {n : ℕ} (L : FramedLink I M) (c : Fin n → C(Circle, M)) : Prop :=
  ∃ b : Fin n → ℝ × ℝ → M, IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    ∀ i s, c i (Circle.exp (2 * Real.pi * s)) = b i (s, 0)

end Skein
