/-
The classes of meridians and longitudes of a link in the first homology of its complement.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Knot.PeripheralPair

/-!
# Peripheral homology classes of a link

A tube of a link in a 3-manifold places a torus around each component.  A closed curve on this torus
winds `p` times round the component and `q` times along it.  This file takes its class in the first
homology of the complement of the link.

## Main definitions

* `Published3.peripheralClass T i p q`: the class of the curve of type `(p, q)` on the torus of the
  `i`-th component.  The class of the meridian is the one of type `(1, 0)`, and the class of the
  longitude that the tube gives is the one of type `(0, 1)`.
-/

open scoped Manifold
open AlgebraicTopology

namespace Published3

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The class in the first homology `H₁(M ∖ L; ℤ)` of the closed curve
`s ↦ T i (2π q s, e^{2π i p s})`, `0 ≤ s ≤ 1`, on the torus that the tube `T` places around the
`i`-th component of the link `L`.  The curve winds `p` times round the component, in the direction
of the meridian, and `q` times along it, in the direction of the longitude.

So `peripheralClass T i 1 0` is the homology class of the meridian of the component, and
`peripheralClass T i 0 1` is that of its longitude, also called its parallel, for the framing that
the tube gives.

See more: turaev-surgery-formula-torsions-sw p.29
See more: turaev-surgery-formula-torsions-sw p.7
Convention: the homology is that of the complement, where the source has the exterior; the meridian turns counterclockwise in the disc of the tube, so its linking number with the component is `+1` when the tube preserves orientation; the longitude is `t ↦ T i (t, 1)`. -/
noncomputable def peripheralClass (T : Knot.Tube L) (i : Fin n) (p q : ℤ) :
    (singularChainComplexB ℤ L.complement).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ L.complement) 1
    (singularChainComplexB.ofSimplex ℤ 1
      ⟨fun x => T.torusLoop i p q (stdSimplexHomeomorphUnitInterval x), by fun_prop⟩)

end Published3
