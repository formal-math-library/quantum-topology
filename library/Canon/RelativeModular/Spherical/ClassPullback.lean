/-
The pullback of first cohomology classes along continuous maps.
-/
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

/-!
# Pullback of first cohomology classes

A continuous map `f : X → Y` carries a class on `Y`, a function on loops, to the class on `X`
whose value on a loop is that of its image. Homeomorphisms of triples `(M, L, h)` are those under
which the classes correspond in this way.

## Main definitions

* `FirstCohomologyClass.comap f φ`: the class `f* φ`.
-/

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Type*} [AddCommGroup A]

/-- The pullback `f* φ` of a class `φ ∈ H¹(Y; A)` along a continuous map: on a loop it is the
value of `φ` on the image of the loop.

See more: gpt-modified-6j-symbols p.27
Convention: the page speaks of topological invariants of triples `(M, L, h)`; the classes of homeomorphic triples correspond by this pullback. -/
def FirstCohomologyClass.comap (f : C(X, Y)) (φ : FirstCohomologyClass Y A) :
    FirstCohomologyClass X A where
  toFun γ := φ.toFun (γ.map f.continuous)
  homotopic h := φ.homotopic (h.map f)
  trans γ γ' := by rw [Path.map_trans, φ.trans]
  conj p γ := by
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact φ.conj (p.map f.continuous) (γ.map f.continuous)
