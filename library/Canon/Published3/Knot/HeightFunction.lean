/-
Height functions on the ambient manifold, restricted to a link.
-/
import Canon.Knot.Basic
import Canon.Published3.Analysis.MorseOnLine
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LocalExtr

/-!
# Height functions restricted to a link

A knot in `ℝ³` or in the 3-sphere is often studied with a function on the ambient manifold, such as
the third coordinate or the distance from a point, restricted to the knot.

## Main definitions

* `Published3.IsMorseOn h L`: the function `h` restricts to a Morse function on the link `L`.
* `Published3.numMaxima h K`: the number of local maxima of `h` along the knot `K`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The real function `h` on the ambient manifold **restricts to a Morse function** on the link `L`:
along each component it is a smooth function of the parameter without degenerate critical points.

See more: scharlemann-thin-position p.4
See more: schultens-additivity-bridge p.1
Convention: critical values may coincide; only the restriction of `h` to the link has to be smooth. -/
def IsMorseOn {n : ℕ} (h : M → ℝ) (L : Knot.Link I M n) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun t => h (L i t)) ∧ HasNondegenerateCriticalPoints fun t => h (L i t)

/-- The **number of maxima** of the real function `h` on the knot `K`: the number of points of the
knot at which the restriction of `h` to the knot has a local maximum.

See more: schultens-additivity-bridge p.1
See more: scharlemann-thin-position p.4
Convention: the value is `⊤` if there are infinitely many maxima, which does not happen when `h` restricts to a Morse function. -/
noncomputable def numMaxima (h : M → ℝ) (K : Knot.Link I M 1) : ℕ∞ :=
  {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => h (K 0 s)) t}.encard

end Published3
