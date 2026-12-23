import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Ω-spectra

An Ω-spectrum is a sequence of pointed topological spaces in which every space is homotopy
equivalent to the loop space of the next one, by a map that preserves the base points. The loop
space of a pointed space is the space of paths from the base point to itself, with the
compact-open topology, pointed by the constant path; this is Mathlib's `LoopSpace`.

## Main definitions

* `Topology.OmegaSpectrum`: a sequence of pointed topological spaces `S_0, S_1, S_2, …` with
  homotopy equivalences `S_q ≃ Ω S_{q+1}`.
-/

universe u

open scoped Topology.Homotopy ContinuousMap

namespace Topology

/-- An Ω-spectrum: a sequence `S_0, S_1, S_2, …` of pointed topological spaces together with,
for every `q`, a homotopy equivalence between `S_q` and the space `Ω S_{q+1}` of the loops in
`S_{q+1}` that are based at its base point. The space `S_0` is the 0-space of the spectrum.

See more: freed-hopkins-reflection-positivity-invertible-phases p.34
See more: freed-hopkins-reflection-positivity-invertible-phases p.34
Convention: the equivalence is a map of pointed spaces: its map `S_q → Ω S_{q+1}` sends the base point of `S_q` to the constant loop, which is the base point of the loop space. -/
structure OmegaSpectrum where
  /-- The space `S_q`. -/
  space : ℕ → Type u
  /-- The topology of the space `S_q`. -/
  [topologicalSpace : ∀ q, TopologicalSpace (space q)]
  /-- The base point of the space `S_q`. -/
  base : ∀ q, space q
  /-- The homotopy equivalence between `S_q` and the loop space of `S_{q+1}`. -/
  equiv : ∀ q, space q ≃ₕ Ω (space q.succ) (base q.succ)
  /-- The equivalence sends the base point of `S_q` to the constant loop. -/
  equiv_base : ∀ q, equiv q (base q) = Path.refl (base q.succ)

instance OmegaSpectrum.instTopologicalSpaceSpace (X : OmegaSpectrum.{u}) (q : ℕ) :
    TopologicalSpace (X.space q) := X.topologicalSpace q

end Topology
