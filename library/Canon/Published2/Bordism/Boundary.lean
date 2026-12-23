/-
The incoming and the outgoing boundary of a bordism.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Unoriented.Ends

/-!
# The incoming and the outgoing boundary of a bordism

A bordism `W` from `M` to `N` comes with inclusions of `M` and of `N` into its boundary.  Their
images are the in-boundary and the out-boundary of `W`.

## Main definitions

* `Published2.Bordism.inBoundary W`, `Published2.Bordism.outBoundary W`: the in-boundary and the
  out-boundary of an oriented bordism.
* `Published2.UnorientedBordism.inBoundary W`, `Published2.UnorientedBordism.outBoundary W`: the
  same for a bordism without orientation.
-/

noncomputable section

namespace Published2

namespace Bordism

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The **in-boundary** of the oriented bordism `W` from `M` to `N`: the part of the boundary of
`W` onto which the inclusion of the incoming end maps `M` diffeomorphically.

See more: kock-frobenius-algebras-2d-tqft-notes p.7
Convention: the in-boundary is the union of all boundary components that are incoming, so it may be empty or disconnected; which components are incoming is part of a bordism, whose collar of `M` preserves orientation with the inward direction first, where the source puts the normal last. -/
def inBoundary (W : BordismB M N) : Set W.carrier :=
  Set.range W.inEnd

/-- The **out-boundary** of the oriented bordism `W` from `M` to `N`: the part of the boundary of
`W` onto which the inclusion of the outgoing end maps `N` diffeomorphically.

See more: kock-frobenius-algebras-2d-tqft-notes p.7
Convention: the out-boundary is the union of all boundary components that are outgoing, so it may be empty or disconnected; which components are outgoing is part of a bordism, whose collar of `N` reverses orientation with the inward direction first, where the source puts the normal last. -/
def outBoundary (W : BordismB M N) : Set W.carrier :=
  Set.range W.outEnd

end Bordism

namespace UnorientedBordism

variable {m : ℕ} {M N : Unoriented.BordismB.ClosedManifold m}

/-- The **incoming boundary** `∂_in W` of a bordism `W` from `M` to `N` without orientation: the
part of the boundary of `W` that is identified with `M`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66 -/
def inBoundary (W : Unoriented.BordismB M N) : Set W.carrier :=
  Set.range W.inEnd

/-- The **outgoing boundary** `∂_out W` of a bordism `W` from `M` to `N` without orientation: the
part of the boundary of `W` that is identified with `N`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66 -/
def outBoundary (W : Unoriented.BordismB M N) : Set W.carrier :=
  Set.range W.outEnd

end UnorientedBordism

end Published2
