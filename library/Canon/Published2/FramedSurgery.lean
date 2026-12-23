/-
Oriented 3-manifolds related by surgery on framed links, and surgery presentations.
-/
import Canon.Kirby.Surgery
import Canon.Manifold3.OrientedSurgery

/-!
# Surgery on framed links as a relation

Surgery on a framed link in an oriented 3-manifold removes a solid torus around each component and
glues it back so that the framing curve bounds a meridian disc. The result contains the dual link,
the cores of the new solid tori, and surgery on it gives the first manifold back.

* `Published2.FramedSurgery.IsSurgeryEquivalent oM oN`: the oriented 3-manifold `(N, oN)` is
  obtained from `(M, oM)` by surgery on a framed link.
* `Published2.FramedSurgery.HasSurgeryPresentation M o`: the oriented manifold `(M, o)` is obtained
  from the 3-sphere by surgery on a framed link.
-/

open scoped Manifold ContDiff
open Metric

namespace Published2.FramedSurgery

/-- The oriented 3-manifolds `(M, oM)` and `(N, oN)` are *surgery equivalent*: `N` is obtained from
`M` by surgery on a framed link `L` in `M`. The framing is given by a tubular neighbourhood `T` of
`L`; surgery removes its solid tori and glues solid tori back whose meridians are the parallels of
`T`, which is Dehn surgery with the coefficient `0 / 1` on every component.

See more: gompf-scharlemann-thompson-property-2r p.3 ; moussard-alexander-modules-blanchfield p.4
Convention: for oriented smooth 3-manifolds without boundary, of which the closed ones are the source's; the relation is symmetric, as surgery on the dual link leads back; the link may be empty, so oriented diffeomorphic manifolds are related. -/
def IsSurgeryEquivalent {M N : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N) : Prop :=
  ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L),
    Manifold3.IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN

/-- The oriented manifold `(M, o)` *has a surgery presentation*: it is obtained from the 3-sphere by
surgery on a framed link.

See more: cmrss-reshetikhin-turaev-tqfts p.12
Convention: the result of surgery is read as in `Kirby.IsSurgery`, up to a homeomorphism that respects orientations and is smooth off the solid tori; the link may be empty. -/
def HasSurgeryPresentation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) : Prop :=
  ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    Kirby.IsSurgery L M o

end Published2.FramedSurgery
