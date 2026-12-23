/-
The surfaces `Σ_g` made of chains of tori, as closed oriented smooth surfaces, and their mapping
class groups, after Juhász, Defining and classifying TQFTs via surgery, Section 5.
-/
import Canon.Lemmas.Topology.TorusChain.Orient
import Canon.Surface.MappingClassGroup

/-!
# The closed oriented surface of genus `g`

`StandardSurface.ChainSpace g` glues `g` copies of `Circle × Circle` into a row: torus number
`i + 1` is attached to torus number `i` along an annulus around `(-1, 1)` in the former and around
`(1, 1)` in the latter, by an inversion in the angles (`StandardSurface.neckMap`).  For `g = 0` it
glues two discs along an annulus.  Here this space becomes a closed smooth surface with an
orientation, and its mapping class group is defined.

## Main definitions

* `StandardSurface g`: the surface `Σ_g`, a closed oriented smooth `2`-manifold.
* `StandardSurface.mappingClassGroup g`: its mapping class group `M_g`.

In every chart coming from a piece the coordinates are the two angles in turns, and the
orientation is the one of the ordered pair (first angle, second angle).
-/

open scoped Manifold

noncomputable section

/-- The surface `Σ_g`: the connected sum of `g` tori `Circle × Circle` in a row, torus `i` joined
to torus `i + 1` at its point `(1, 1)` and at the point `(-1, 1)` of the latter; for `g = 0`, a
sphere made of two discs.  It is a closed smooth surface.  Its charts are the angles of the tori,
and its orientation is the product orientation of each `Circle × Circle`, in which turning the
first factor counterclockwise and then the second is positive.

See more: juhasz-tqft-via-surgery p.35
See more: juhasz-tqft-via-surgery p.35
Convention: a connected sum is made by gluing two tori along round annuli of radii `1/4` and `1` in angle coordinates about the two points, by the inversion `(a, b) ↦ (-a, b) / (4 (a² + b²))`, preserving product orientations; for `g = 0` the sphere is the gluing of two such discs, oriented likewise. -/
def StandardSurface (g : ℕ) : ClosedOrientedManifold.{0} 2 where
  carrier := StandardSurface.ChainSpace g
  orientation := StandardSurface.TorusChain.Orient.chainOrientation g

namespace StandardSurface

/-- The orientation of `StandardSurface g`, read in charts: at every point the standard
orientation of the plane of the two angles. -/
def TorusChain.chartOrientation (g : ℕ) : Manifold.Orientation (𝓡 2) (ChainSpace g) where
  toFun _ := (LagrangianTorusModel.std2.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
  locally_const x₀ := TorusChain.Orient.eventually_map_std2 x₀

/-- The mapping class group `M_g` of the surface `Σ_g`: its orientation-preserving
diffeomorphisms modulo those that are isotopic to the identity, a group under composition.

See more: juhasz-tqft-via-surgery p.35
See more: juhasz-tqft-via-surgery p.35
Convention: all diffeomorphisms preserve the orientation, the standing assumption of the source; an isotopy is smooth in time and point together and runs through such diffeomorphisms. -/
abbrev mappingClassGroup (g : ℕ) : GrpCat :=
  Surface.Mod (TorusChain.chartOrientation g) ∅

end StandardSurface
