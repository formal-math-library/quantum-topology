/-
The weight systems that come from simple Lie superalgebras and their direct sums.
-/
import Canon.LieSuper.DirectSum
import Canon.LieSuper.WeightSystem

/-!
# Weight systems of the simple Lie superalgebras

A metrized Lie superalgebra `g` and a linear functional on the supercentre of `U(g)` give a
function on the chord diagrams. The functions that arise from the simple Lie superalgebras and
their direct sums span a space of weight systems, which does not contain all weight systems.

## Main definition

* `Published2.LieSuper.simpleWeightSystems K n`: the part of this space of degree `n`.
-/

noncomputable section

namespace Published2.LieSuper

open _root_.LieSuper

universe u

/-- The space of the **weight systems that come from simple Lie superalgebras and their direct
sums**, in degree `n`: the functions on the chord diagrams with `n` chords that are linear
combinations of functions `D ↦ ξ (φ_g D)`. Here `g` is a Lie superalgebra of finite dimension that
is simple or a direct sum of simple ones, metrized by a form `B`, the universal weight system of
`(g, B)` is `φ_g`, and `ξ` is a linear functional on the supercentre of `U(g)`.

See more: lieberum-vassiliev-not-from-semisimple p.1
See more: cdm-vassiliev-book p.200
Convention: over any field of characteristic zero; every linear functional on the supercentre is allowed, not only those given by the representations of g. -/
def simpleWeightSystems (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Submodule K ({D : ChordDiagram.OnCircles 1 // D.order = n} → K) :=
  Submodule.span K {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L)
    (_ : FiniteDimensional K L) (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (h : g.IsMetrized B) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[K] K),
    g.IsDirectSumOfSimple ∧ w = fun D => ξ (universalWeightSystem g B h D.1)}

end Published2.LieSuper
