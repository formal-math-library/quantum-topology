import Canon.Surface.TrainTrack
import Canon.Surface.BorderedGenus
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.UnitInterval

/-!
# Thickenings of train tracks

A thickening of a train track is a neighbourhood of it which is a compact subsurface that shrinks
onto the track.  The complement of the track in the thickening falls into pieces, one for each
boundary component of the thickening, and each piece carries some of the spikes of the track.

## Main definitions

* `Surface.TrainTrack.Thickening τ`: the thickenings of `τ`.
* `Surface.TrainTrack.Thickening.genus U`: the genus of a thickening.
* `Surface.TrainTrack.Thickening.numEven U`, `Surface.TrainTrack.Thickening.numOdd U`: the numbers
  of pieces with an even and with an odd number of spikes.
-/

open Filter Set Topology TopologicalSpace
open scoped Manifold

universe u

namespace Surface.TrainTrack

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- A function `g` on the open sets around `x` is an end of the set `A` at `x` when it chooses,
compatibly with inclusions, a connected component of `W ∩ A` for every open set `W` around `x`. -/
def IsEnd (A : Set S) {x : S} (g : OpenNhdsOf x → Set S) : Prop :=
  (∀ W : OpenNhdsOf x, ∃ y ∈ (W : Set S) ∩ A, g W = connectedComponentIn ((W : Set S) ∩ A) y) ∧ Monotone g

/-- The spikes of the complement of a track: the ends of the complement at a point of the track
into which no direction crossing the track points.  At a switch these are the regions between
neighbouring branches that leave it in the same direction. -/
def Spike (τ : TrainTrack S) : Type u :=
  {s : Σ x : S, OpenNhdsOf x → Set S // s.1 ∈ τ.carrier ∧ IsEnd τ.carrierᶜ s.2 ∧
    ∀ v, TrackDouble.IsTransverse τ.carrier s.1 v → ∃ W, ¬ TrackDouble.StartsIn (s.1, v) (s.2 W)}

/-- The number of spikes that end inside the set `C`. -/
noncomputable def spikeCount (τ : TrainTrack S) (C : Set S) : ℕ :=
  Nat.card {s : τ.Spike // ∃ W, s.1.2 W ⊆ C}

/-- A **thickening** of the train track `τ` in the surface `S`: a compact set `U` that contains
`τ` in its interior, is a subsurface, that is, looks like a closed half-plane in a chart of `S`
at each point of its frontier, and has a deformation retraction onto `τ`, fixed on `τ`.

Convention: a thickening is compact, which makes each component of `U − τ` an annulus as the source says: the tracks are those with finitely many edges, none running out to a cusp, where strips would appear. The boundary is locally flat, no smoothness is asked.

See more: bonahon-wong-representations-II p.19 -/
structure Thickening (τ : TrainTrack S) where
  /-- The points of the thickening. -/
  carrier : Set S
  isCompact_carrier : IsCompact carrier
  carrier_subset_interior : τ.carrier ⊆ interior carrier
  exists_halfPlane_chart : ∀ x ∈ frontier carrier,
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)),
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ carrier ↔ 0 ≤ e y 1
  exists_deformation : ∃ H : C(unitInterval × carrier, carrier),
    (∀ u, H (0, u) = u) ∧ (∀ u, (H (1, u) : S) ∈ τ.carrier) ∧
      ∀ (t : unitInterval) (u : carrier), (u : S) ∈ τ.carrier → H (t, u) = u

namespace Thickening

variable {τ : TrainTrack S} (U : τ.Thickening)

/-- The pieces of a thickening: the connected components of what is left of it without `τ`. -/
def pieces : Set (Set S) :=
  connectedComponentIn (U.carrier \ τ.carrier) '' (U.carrier \ τ.carrier)

/-- The number `n_even` of pieces of the thickening `U` with an even number of spikes of `τ`,
pieces without spikes included.

Convention: only tracks with compact carrier have a thickening; for the others the pieces would not be annuli with one boundary circle, as the source's definition says they are.

See more: bonahon-wong-representations-II p.19
See more: bonahon-wong-representations-II p.19 -/
noncomputable def numEven : ℕ :=
  {C ∈ U.pieces | Even (τ.spikeCount C)}.ncard

/-- The number `n_odd` of pieces of the thickening `U` with an odd number of spikes of `τ`.

Convention: only tracks with compact carrier have a thickening; for the others the pieces would not be annuli with one boundary circle, as the source's definition says they are.

See more: bonahon-wong-representations-II p.19
See more: bonahon-wong-representations-II p.19 -/
noncomputable def numOdd : ℕ :=
  {C ∈ U.pieces | Odd (τ.spikeCount C)}.ncard

/-- The genus `h` of the thickening `U`: the sum over its connected components of their genera as
compact surfaces with boundary.

Convention: a disconnected thickening has the sum of the genera of its components. The surface `S` is oriented, the source's standing assumption, so components are orientable; outside it a non-orientable component gets the default `0`. Tracks have compact carrier, as for `Thickening`.

See more: bonahon-wong-representations-II p.19
See more: bonahon-wong-representations-II p.1
See more: bonahon-wong-representations-II p.19 -/
noncomputable def genus : ℕ :=
  ∑ᶠ C ∈ connectedComponentIn U.carrier '' U.carrier, borderedGenus ↥(C : Set S)

end Thickening

end Surface.TrainTrack
