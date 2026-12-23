import Canon.AlgebraicTopology.LoopSpace.Recognition
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# Ω-spectra of CW complexes

An Ω-spectrum in the sense of the representability of cohomology theories is a sequence of CW
complexes with base points in which every complex comes with a weak homotopy equivalence to the
loop space of the next one that preserves the base points. The loop space of a pointed space is
the space of the paths from the base point to itself, with the topology of a subspace of the
space of all maps from the unit interval with the compact-open topology, pointed by the constant
path; this is Mathlib's `LoopSpace`.

## Main definitions

* `Topology.CWOmegaSpectrum`: a sequence of CW complexes `K_1, K_2, K_3, …` with base points
  and weak homotopy equivalences `K_n → Ω K_{n+1}`.
-/

universe u

open scoped Topology.Homotopy

namespace Topology

/-- An Ω-spectrum of CW complexes: a sequence `K_1, K_2, K_3, …` of CW complexes, each with a
base point, together with, for every `n ≥ 1`, a weak homotopy equivalence from `K_n` to the
loop space `Ω K_{n+1}`, the space of the loops in `K_{n+1}` that begin and end at its base
point; the base point of the loop space is the constant loop.

See more: standard textbooks
Convention: a CW complex is a Hausdorff space `K` with Mathlib's structure `Topology.CWComplex` on the set of all the points of `K`; the maps `K_n → Ω K_{n+1}` are maps of pointed spaces: they send the base point of `K_n` to the constant loop. -/
structure CWOmegaSpectrum where
  /-- The space `K_n`. -/
  space : ℕ+ → Type u
  /-- The topology of the space `K_n`. -/
  [topologicalSpace : ∀ n, TopologicalSpace (space n)]
  /-- The space `K_n` is Hausdorff. -/
  [t2Space : ∀ n, T2Space (space n)]
  /-- The structure of a CW complex on the space `K_n`. -/
  [cwComplex : ∀ n, CWComplex (Set.univ : Set (space n))]
  /-- The base point of the space `K_n`. -/
  base : ∀ n, space n
  /-- The map from `K_n` to the loop space of `K_{n+1}`. -/
  map : ∀ n, C(space n, Ω (space (n + 1)) (base (n + 1)))
  /-- The map from `K_n` to the loop space of `K_{n+1}` sends the base point to the constant
  loop. -/
  map_base : ∀ n, map n (base n) = Path.refl (base (n + 1))
  /-- The map from `K_n` to the loop space of `K_{n+1}` is a weak homotopy equivalence. -/
  isWeakHomotopyEquiv_map : ∀ n, (map n).IsWeakHomotopyEquiv

instance (X : CWOmegaSpectrum.{u}) (n : ℕ+) : TopologicalSpace (X.space n) := X.topologicalSpace n

instance (X : CWOmegaSpectrum.{u}) (n : ℕ+) : T2Space (X.space n) := X.t2Space n

instance (X : CWOmegaSpectrum.{u}) (n : ℕ+) : CWComplex (Set.univ : Set (X.space n)) :=
  X.cwComplex n

end Topology
