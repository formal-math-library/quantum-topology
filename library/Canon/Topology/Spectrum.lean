import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Spectra

A spectrum is a sequence of pointed topological spaces `E_0, E_1, E_2, …` with pointed maps
`s_n : ΣE_n → E_{n+1}` from the reduced suspensions, such that for every `n` the adjoint map
`t_n : E_n → ΩE_{n+1}` is a homeomorphism. The reduced suspension of a pointed space `(X, x₀)` is
the quotient of `X × [0, 1]` that collapses the two ends `X × {0}`, `X × {1}` and the segment
`{x₀} × [0, 1]` to one point; the loop space of a pointed space is the space of paths from the
base point to itself, with the compact-open topology, which is Mathlib's `LoopSpace`.

## Main definitions

* `Topology.ReducedSuspensionSpace`: the reduced suspension of a pointed space.
* `Topology.Spectrum.loopAdjoint`: the map `X → ΩY` that corresponds to a pointed map `ΣX → Y`.
* `Topology.Spectrum`: a sequence of pointed spaces with structure maps from the reduced
  suspensions whose adjoints are homeomorphisms.
-/

universe u v

open scoped Topology.Homotopy unitInterval

namespace Topology

/-- The reduced suspension `ΣX` of the pointed space `(X, x₀)`: the quotient of `X × [0, 1]`, with
the quotient topology, by the relation that identifies with each other all the points that lie
over the base point or at an end of the interval. -/
abbrev ReducedSuspensionSpace (X : Type u) [TopologicalSpace X] (x₀ : X) : Type u :=
  Quot fun p q : X × I => (p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = x₀ ∨ q.2 = 0 ∨ q.2 = 1)

/-- The base point of the reduced suspension: the point to which the ends and the segment over
the base point are collapsed. -/
def ReducedSuspensionSpace.base (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ReducedSuspensionSpace X x₀ :=
  Quot.mk _ (x₀, 0)

namespace Spectrum

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- The map `X → ΩY` that corresponds to a pointed map `s : ΣX → Y` under the adjunction of the
reduced suspension and the loop space: it sends `x` to the loop `θ ↦ s [x, θ]`. -/
def loopAdjoint (s : C(ReducedSuspensionSpace X x₀, Y))
    (hs : s (ReducedSuspensionSpace.base X x₀) = y₀) (x : X) : Ω Y y₀ where
  toFun θ := s (Quot.mk _ (x, θ))
  continuous_toFun := s.continuous.comp (continuous_quot_mk.comp (by fun_prop))
  source' := by
    rw [← hs]
    exact congrArg s (Quot.sound ⟨by simp, by simp⟩)
  target' := by
    rw [← hs]
    exact congrArg s (Quot.sound ⟨by simp, by simp⟩)

end Spectrum

/-- A spectrum `E`: a sequence `E_0, E_1, E_2, …` of pointed topological spaces together with,
for every `n`, a pointed continuous map `s_n : ΣE_n → E_{n+1}` from the reduced suspension of
`E_n`, such that the adjoint `t_n : E_n → ΩE_{n+1}` of `s_n`, which sends `x` to the loop
`θ ↦ s_n [x, θ]`, is a homeomorphism onto the space of loops of `E_{n+1}` at its base point.

See more: hopkins-icm-2002 p.4
See more: lms-equivariant-stable p.7
See more: hopkins-icm-2002 p.4
Convention: the loop space `ΩE_{n+1}` is the space of paths from the base point to itself, a subspace of the space of maps from the unit interval with the compact-open topology; the spaces `E_n` are arbitrary pointed topological spaces. -/
structure Spectrum where
  /-- The space `E_n`. -/
  space : ℕ → Type u
  /-- The topology of the space `E_n`. -/
  [topologicalSpace : ∀ n, TopologicalSpace (space n)]
  /-- The base point of the space `E_n`. -/
  base : ∀ n, space n
  /-- The structure map `s_n : ΣE_n → E_{n+1}`. -/
  structureMap : ∀ n, C(ReducedSuspensionSpace (space n) (base n), space (n + 1))
  /-- The structure map sends the base point of `ΣE_n` to the base point of `E_{n+1}`. -/
  structureMap_base : ∀ n,
    structureMap n (ReducedSuspensionSpace.base (space n) (base n)) = base (n + 1)
  /-- The adjoint `t_n : E_n → ΩE_{n+1}` of the structure map is a homeomorphism. -/
  isHomeomorph_loopAdjoint : ∀ n,
    IsHomeomorph (Spectrum.loopAdjoint (structureMap n) (structureMap_base n))

namespace Spectrum

instance (E : Spectrum.{u}) (n : ℕ) : TopologicalSpace (E.space n) := E.topologicalSpace n

/-- The adjoint structure map `t_n : E_n → ΩE_{n+1}` of a spectrum. -/
def adjoint (E : Spectrum.{u}) (n : ℕ) : E.space n → Ω (E.space (n + 1)) (E.base (n + 1)) :=
  loopAdjoint (E.structureMap n) (E.structureMap_base n)

end Spectrum

end Topology
