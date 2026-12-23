/-
The vectors of the framed links in a 3-manifold.
-/
import Canon.WRT.TQFT

/-!
# The vectors of the framed links in a 3-manifold

In the theory of Blanchet, Habegger, Masbaum and Vogel a compact oriented 3-manifold `M` with
boundary the surface `S`, together with a framed link `L` in `M`, gives a vector `[M, L]` of the
space of `S`.

## Main definition

* `Published2.BHMV.linkVectors p A M`: the vectors `[M, L]` for a fixed `M`.
-/

open BordismB

namespace Published2.BHMV

/-- The vectors that the framed links in a fixed 3-manifold `M` with boundary `S` give in the space
`V_p(S)` of Blanchet, Habegger, Masbaum and Vogel: the set of the vectors `[M, L]`, where `L` runs
through all framed links in the interior of `M`, the empty one among them. The manifold `M` and its
weight do not vary.

See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the set of the source's vectors `Z_r(M, L)` for one `M`, not its span; `M` is an extended bordism to `S` from a surface without points, and carries an integer weight, which fixes the framing anomaly; the index `p` and the unit `A` are those of `WRT.StateSpace`. -/
def linkVectors (p : ℕ) (A : ℂˣ) {E S : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) : Set (WRT.StateSpace p A S) :=
  Set.range (WRT.StateSpace.mk p A M)

end Published2.BHMV
