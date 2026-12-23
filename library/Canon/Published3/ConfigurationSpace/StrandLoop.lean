/-
Unordered configurations as sets of points, and braids as loops of configurations.
-/
import Canon.Lemmas.Topology.UnorderedConfiguration
import Mathlib.Topology.Path

/-!
# Loops of unordered configurations given by strands

An unordered configuration of points of a space is determined by the set of its points.  A braid in
the space, that is a family of paths which never meet and whose starting points and end points form
the same configuration, is a loop in the space of unordered configurations.

* `Published3.configurationPoints c`: the set of the points of the configuration `c`.
* `Published3.strandLoop c b`: the loop at `c` described by the strands `b`.
-/

open Function Set unitInterval

namespace Published3

variable {ι M : Type*} [TopologicalSpace M]

/-- The set of the points of an unordered configuration: the configuration of an injective family
`w` has the points `w i`.

See more: paris-braid-groups-artin p.9
See more: standard textbooks -/
def configurationPoints (c : UnorderedConfigurationSpace ι M) : Set M :=
  UnorderedConfigurationSpace.descend (fun w => range w.1)
    (fun τ w => τ.surjective.range_comp w.1) c

/-- The loop of unordered configurations described by a braid in `M`: the strands are continuous
paths `b i` in `M` that are at distinct points at every time and whose starting points, and whose
end points, form the configuration `c`.  At the time `t` the loop is at the configuration of the
points `b i t`.

See more: paris-braid-groups-artin p.7
See more: paris-braid-groups-artin p.9
Convention: the strands start at the points of `c` in any order, since renumbering them leaves the loop unchanged. -/
def strandLoop (c : UnorderedConfigurationSpace ι M) (b : ι → C(I, M))
    (hb : ∀ t, Injective fun i => b i t)
    (h₀ : UnorderedConfigurationSpace.mk ⟨fun i => b i 0, hb 0⟩ = c)
    (h₁ : UnorderedConfigurationSpace.mk ⟨fun i => b i 1, hb 1⟩ = c) : Path c c where
  toFun t := UnorderedConfigurationSpace.mk ⟨fun i => b i t, hb t⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp
    (UnorderedConfigurationSpace.continuous_tuple fun i => (b i).continuous)
  source' := h₀
  target' := h₁

end Published3
