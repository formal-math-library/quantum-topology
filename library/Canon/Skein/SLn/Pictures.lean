/-
The standard pictures of the relations between n-webs.
-/
import Canon.Skein.SLn.Web
import Canon.Skein.Module
import Canon.Skein.Stated

/-!
# Standard pictures for the relations between `n`-webs

The relations between webs are stated through pieces of webs in `ℝ³` and in the thickened
half-plane `{x₀ ≥ 0} × ℝ`, given here as sets of oriented framed points.  Unless said otherwise
the framing is vertical and upward and, in the pictures of `ℝ³`, the strands run in the direction
of the first coordinate.

In the thickened half-plane the boundary is oriented by decreasing `x₁`.  The end points of the
pictures over the boundary lie at the height `x₁`: the height increases against this orientation,
so they are in negative order, and they are listed from the lowest to the highest.

## Main definitions

* `Skein.WebPicture.crossing`, `parallel`, `twist`, `straight`, `unknot`, `sinkSource`, `braid`:
  the pictures of the interior relations.
* `Skein.WebPicture.vertexNearWall`, `wallStrands`, `capAtWall`, `capNearWall`, `twoAtWall`,
  `crossingAtWall`: the pictures of the relations at a wall.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.WebPicture

/-- A point of the half-plane, from its coordinates (`x ≥ 0`). -/
def halfPoint (x y : ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (!₂[x, y] : EuclideanSpace ℝ (Fin 2))

/-- A curve in `ℝ³` with upward vertical framing. -/
def spaceCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  fun t => ⟨γ t, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))⟩

/-- A curve in the thickened half-plane with upward vertical framing, from its coordinates
`(x₀, x₁)` and its height. -/
def halfCurve (x y h : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  fun t => ⟨(halfPoint (x t) (y t), h t), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩

/-- The set `A` of oriented framed points as it stands for `b = true`, and with the directions
reversed for `b = false`. -/
def oriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (b : Bool) (A : Set (TangentPair J M)) : Set (TangentPair J M) :=
  bif b then A else reverseDirection A

/-- The coordinate of the `i`-th of `n` strands, `(2 i + 1 - n) / n`: increasing in `i`, between
`-1` and `1`, symmetric about `0`. -/
def strandPos (n : ℕ) (i : Fin n) : ℝ :=
  (2 * (i : ℝ) + 1 - n) / n

/-- A function equal to `0` at `0`, to `1` from `1` on, with derivative `1` at `0`: the profile of
the edges that fan out of a vertex. -/
def fan (u : ℝ) : ℝ :=
  1 - (1 - u) * smoothTransition (1 - u)

/-! ### Pictures in `ℝ³` -/

/-- The strand over the graph of a function that is `a` for `x ≤ -1` and `b` for `x ≥ 1`, at the
height `h * hill x`. -/
def strand (a b h : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints
    (spaceCurve fun t => !₂[t, a + (b - a) * smoothTransition ((t + 1) / 2), h * hill t]) univ

/-- A crossing of two strands, for `h = 1` the positive one, for `h = -1` the negative one: the
strand from the side of positive `y` at height `h` and the other at height `-h`. -/
def crossing (h : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  strand (1 / 2) (-1 / 2) h ∪ strand (-1 / 2) (1 / 2) (-h)

/-- Two parallel strands. -/
def parallel : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  strand (1 / 2) (1 / 2) 0 ∪ strand (-1 / 2) (-1 / 2) 0

/-- A strand whose framing makes one full positive, right-handed, turn. -/
def twist : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints (fun t => ⟨!₂[t, 0, 0],
    (!₂[0, -sin (2 * π * smoothTransition ((t + 1) / 2)),
      cos (2 * π * smoothTransition ((t + 1) / 2))] : EuclideanSpace ℝ (Fin 3))⟩) univ

/-- A straight strand. -/
def straight : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  strand 0 0 0

/-- The unit circle of the plane `z = 0`, run through counterclockwise. -/
def unknot : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  framedPoints (spaceCurve fun t => !₂[cos (2 * π * t), sin (2 * π * t), 0]) univ

/-- `n` edges into a sink at `(-1/2, 0, 0)` and `n` edges out of a source at `(1/2, 0, 0)`. -/
def sinkSource (n : ℕ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  (⋃ i : Fin n, framedPoints
    (spaceCurve fun t => !₂[t, strandPos n i * fan (-1 / 2 - t), 0]) (Iic (-1 / 2))) ∪
  ⋃ i : Fin n, framedPoints
    (spaceCurve fun t => !₂[t, strandPos n i * fan (t - 1 / 2), 0]) (Ici (1 / 2))

/-- The two vertices of `Skein.WebPicture.sinkSource`. -/
def sinkSourceVertices : Set (EuclideanSpace ℝ (Fin 3)) :=
  {!₂[-1 / 2, 0, 0], !₂[1 / 2, 0, 0]}

/-- The positive braid with fewest crossings of a permutation `σ`: the `i`-th strand from below
goes to the place `σ i`, and of two strands that cross the one that starts higher passes over. -/
def braid {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  ⋃ i : Fin n, strand (strandPos n i) (strandPos n (σ i)) (((i : ℝ) + 1) / n)

/-! ### Pictures in the thickened half-plane -/

/-- The end point at the height `a` over the boundary point `(0, a)`. -/
def wallPoint (a : ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPoint 0 a, a)

/-- A strand directed away from the wall, from the point over `(0, a)` at the height `h` to the
line `x₁ = b`, which it follows at height `0` for large `x₀`. -/
def wallStrand (a b h : ℝ) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  framedPoints (halfCurve (fun t => t) (fun t => a + (b - a) * smoothTransition (t - 1))
    fun t => h * smoothTransition (5 / 2 - t)) (Ici 0)

/-- `n` edges fanning out of a vertex at `(1, 0)` near the wall, directed away from it if `b`. -/
def vertexNearWall (n : ℕ) (b : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b (⋃ i : Fin n, framedPoints
    (halfCurve (fun t => t) (fun t => strandPos n i * fan (t - 1)) fun _ => 0) (Ici 1))

/-- `n` strands that end on the wall, directed away from it if `b`. -/
def wallStrands (n : ℕ) (b : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b (⋃ i : Fin n, wallStrand (strandPos n i) (strandPos n i) (strandPos n i))

/-- The states of `Skein.WebPicture.wallStrands` given by `s`, in the order of the heights. -/
def wallStates {n m : ℕ} (s : Fin m → Fin n) (k : Fin n) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ i, s i = k ∧ p = wallPoint (strandPos m i)}

/-- A trivial arc with both ends on the wall, from the lower to the higher one if `b`. -/
def capAtWall (b : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b
    (framedPoints (halfCurve (fun t => 1 / 4 - t ^ 2) (fun t => t) fun t => t)
      (Icc (-1 / 2) (1 / 2)))

/-- An arc that comes along the line `x₁ = -1/2`, turns back in front of the wall and leaves
along the line `x₁ = 1/2`, if `b`; the same reversed otherwise. -/
def capNearWall (b : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b (framedPoints
    (halfCurve (fun t => 1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2))
      (fun t => smoothTransition ((t + 1) / 2) - 1 / 2) fun _ => 0) univ)

/-- Two strands that end on the wall, the lower one directed away from the wall if `b`, the
higher one if `b'`. -/
def twoAtWall (b b' : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b (wallStrand (-1 / 2) (-1 / 2) (-1 / 2)) ∪
    oriented b' (wallStrand (1 / 2) (1 / 2) (1 / 2))

/-- Two strands of the same orientation that cross before ending on the wall, the one with the
higher end passing over; both directed away from the wall if `b`. -/
def crossingAtWall (b : Bool) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :=
  oriented b (wallStrand (1 / 2) (-1 / 2) (1 / 2) ∪ wallStrand (-1 / 2) (1 / 2) (-1 / 2))

end Skein.WebPicture
