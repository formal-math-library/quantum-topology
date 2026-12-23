/-
Wedges of Moore spectra of cyclic groups.
-/
import Canon.Published3.StableHomotopy.CyclicMooreSpace
import Canon.Topology.StableSpace

/-!
# Wedges of Moore spectra

A Moore spectrum of a cyclic group is an integral suspension of the Moore space of the group.  A
finite wedge of such spectra is a formal desuspension of a wedge of suspended Moore spaces: after
enough suspensions all the dimensions are natural numbers.

## Main definitions

* `Published3.mooreWedge m N d`: the `d`-fold formal desuspension of the wedge of the spaces
  `Σ^(N a) M(ℤ / m a)`.
* `Published3.IsWedgeOfMooreSpectra E`: the formal suspension `E` is stably homotopy equivalent to
  a finite wedge of Moore spectra of cyclic groups.
-/

universe u

namespace Published3

/-- The *wedge of the Moore spectra* of finitely many cyclic groups: for natural numbers `m a` and
`N a`, `a = 0, …, r - 1`, and an integer `d`, the `d`-fold formal desuspension of the wedge of the
spaces `Σ^(N a) M(ℤ / m a)`, the reduced suspensions of the Moore spaces of the groups `ℤ / m a`.
The summand of `a` is `Σ^(N a - d) M(ℤ / m a)`, with homology in the degree `N a - d + 1` when
`m a ≥ 1`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.63 ; schwede-symmetric-spectra p.284
Convention: for m a = 0 the Moore space is the 2-sphere and the summand is the sphere spectrum of dimension N a - d + 2; the integer d may be negative. -/
noncomputable def mooreWedge {r : ℕ} (m N : Fin r → ℕ) (d : ℤ) : Topology.FormalSuspension.{0} where
  space := PointedTopCat.iWedge fun a =>
    (PointedTopCat.iteratedSuspension (N a)).obj (cyclicMooreSpace (m a))
  degree := -d

/-- The formal suspension `E` of a pointed space is a *finite wedge of Moore spectra of cyclic
groups*, up to stable homotopy equivalence.

See more: lipshitz-sarkar-khovanov-homotopy-type p.63
Convention: a Moore space of a finitely generated group is a wedge of Moore spaces of cyclic groups, so the summands are those of cyclic groups; the wedge of no summand is a point. -/
def IsWedgeOfMooreSpectra (E : Topology.FormalSuspension.{u}) : Prop :=
  ∃ (r : ℕ) (m N : Fin r → ℕ) (d : ℤ), E.StablyEquivalent (mooreWedge m N d)

end Published3
