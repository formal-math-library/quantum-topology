/-
The connected components of a bordism: those of its ends in them, and their genera.
-/
import Canon.Bordism.Ends
import Canon.Surface.Basic

/-!
# The components of a bordism

A bordism `W` from `M` to `N` need not be connected.  Every connected component of an end lies in
one component of `W`, so there are maps `π₀(M) → π₀(W) ← π₀(N)`.  In dimension two the components
of `W` are compact connected oriented surfaces with boundary, each of which has a genus.

## Main definitions

* `Published2.Bordism.inComponent W`, `Published2.Bordism.outComponent W`: the maps from the
  components of the incoming and of the outgoing boundary to the components of the bordism `W`.
* `Published2.Bordism.IsComponentGenus W g`: the function `g` assigns to each component of the
  two-dimensional bordism `W` its genus.
-/

namespace Published2.Bordism

open BordismB

section Ends

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The component of the bordism `W` that contains a given component of its **incoming** boundary
`M`: the map `π₀(M) → π₀(W)` induced by the inclusion of the incoming end.

See more: gmtw-homotopy-type-cobordism p.22 -/
noncomputable def inComponent (W : BordismB M N) :
    ConnectedComponents M.carrier → ConnectedComponents W.carrier :=
  W.inEnd.continuous.connectedComponentsMap

/-- The component of the bordism `W` that contains a given component of its **outgoing** boundary
`N`: the map `π₀(N) → π₀(W)` induced by the inclusion of the outgoing end.

See more: gmtw-homotopy-type-cobordism p.22 -/
noncomputable def outComponent (W : BordismB M N) :
    ConnectedComponents N.carrier → ConnectedComponents W.carrier :=
  W.outEnd.continuous.connectedComponentsMap

end Ends

/-- The function `g` assigns to each connected component of the two-dimensional bordism `W` its
**genus**: for some number `n` of boundary circles the component `c` is a closed connected
orientable surface of genus `g c` with `n` open discs removed, so that sewing discs into the
boundary circles gives a closed surface of genus `g c`.

See more: kock-frobenius-algebras-2d-tqft-notes p.14 -/
def IsComponentGenus {M N : ClosedOrientedManifold 1} (W : BordismB M N)
    (g : ConnectedComponents W.carrier → ℕ) : Prop :=
  ∀ c : ConnectedComponents W.carrier, ∃ n : ℕ,
    Surface.IsOfType ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) (g c) n 0

end Published2.Bordism
