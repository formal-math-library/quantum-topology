/-
Twisted local systems on a surface, for a split reductive group with a pinning.
-/
import Canon.AlgebraicGeometry.Group.Reductive.TitsLift
import Canon.Surface.SpinStructure
import Canon.Topology.LocalSystem

/-!
# Twisted local systems on a surface

Let `G` be a split reductive group over a field `k` with a pinning, and let `s_G` be the square
of the lift to `G(k)` of the longest element of the Weyl group
(`HopfAlgebra.SplitReductiveGroup.Pinning.IsSG`); it is central and `s_G² = e`.  Let `S` be a
surface and `T'S` the bundle of its nonzero tangent vectors.  The circles in the fibres of
`T'S → S` give, on a connected oriented surface other than the sphere, the two generators of an
infinite cyclic central subgroup of the fundamental group of `T'S`.  A twisted `G`-local system on
`S` is a `G(k)`-local system on `T'S` whose monodromy around these circles is `s_G`.

## Main definitions

* `Surface.TwistedLocalSystem p y I S`: the twisted `G`-local systems on the surface `S`, for
  the pinning `p` of `G` with the opposite one-parameter subgroups `y`.
-/

open scoped Manifold

universe u

namespace Surface

open Manifold HopfAlgebra HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- A **twisted `G`-local system** on the surface `S`, for a split reductive group `G` over the
field `k` with the pinning `p`, whose opposite one-parameter subgroups are `y`: a local system on
the bundle of nonzero tangent vectors of `S`, for the group `G(k)` of `k`-points of `G`, whose
monodromy around the circle in every fibre is `s_G`.  Here `s_G` is the square of the lift of the
longest element of the Weyl group along a reduced word (`p.IsSG y s`), and the monodromy is read
on lifts: for every nonzero tangent vector `v` and every tangent vector `e` at the same point not
proportional to `v`, each lift `Γ` to the total space of the loop `t ↦ cos (2πt) v + sin (2πt) e`,
`t ∈ [0, 1]`, ends at the translate `Γ 0 · s_G` of its starting point.  The class of such a loop
is the source's `σ_S`, which is determined up to sign; both signs occur here, as `e` and `-e`.

The source's pinning, with its one-parameter subgroups `x_i` and `y_i`, is the pair of `p`, which
carries the `x_i`, and the family `y`: `p.IsSG y s` asks that the `y i` be opposite to the `x_i`
(`p.IsOpposite y`), and there is no twisted local system when they are not.  The lifts
`x_i(1) y_i(-1) x_i(1)` of the simple reflections that `IsSG` multiplies are the inverses of the
source's `y_i(1) x_i(-1) y_i(1)`, so the square of the lift of the longest element along a reduced
word is the inverse of the source's along the reversed word; the source records that
`s_G² = e`.  The root datum of `G` is asked to be reduced, as that of a split reductive group is.

See more: fock-goncharov-moduli-local-systems p.40
See more: fock-goncharov-moduli-local-systems p.41
See more: fock-goncharov-moduli-local-systems p.39
See more: fock-goncharov-moduli-local-systems p.40
Convention: `S` is any surface (the source's: connected, oriented, not the sphere); `σ_S` is the fibre circle through each nonzero vector, both ways; the source's pinning is `(p, y)`, `y` its `y_i`, opposite to `p` by `p.IsSG y`, whose lifts of the `s_i`, inverse to the source's, give the same `s_G`. -/
structure TwistedLocalSystem [G.rootDatum.IsReduced] (p : G.Pinning)
    (y : p.base.support → (H →ₐ[k] Polynomial k)) [Fact (Module.finrank ℝ E = 2)]
    (I : ModelWithCorners ℝ E M) (S : Type*) [TopologicalSpace S] [ChartedSpace M S]
    [IsManifold I 1 S] extends
    Topology.LocalSystem (Points k H k) (PuncturedTangentBundle I S) where
  /-- The monodromy around the circle in every fibre is `s_G`: every lift of the loop once
  around such a circle ends at the translate by `s_G` of its starting point. -/
  monodromy_fibreCircle : ∃ s : Points k H k, p.IsSG y s ∧
    ∀ (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
      (h : LinearIndependent ℝ ![v.1.2, e]) (Γ : C(unitInterval, TotalSpace)),
      (∀ t, proj (Γ t) = FundamentalGroup.circleLoop (fibreCircle v e h) t) →
        Γ 1 = MulOpposite.op s • Γ 0

end Surface
