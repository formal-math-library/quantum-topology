import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsCobordism
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Two round pants one inside the other

In one of the holes of the round pants lie the round pants shrunk four times, in the other the
identity cylinder of a sphere as the shell between the radii `1/4` and `1` about the centre. Both
nestings are pictures in space in the plane `y = 0`.

## Main definitions

* `Canon.RoundPants.shrink`, `Canon.RoundPants.shellMap`: the two maps into a hole.
* `Canon.RoundPants.nestLeftPicture`, `Canon.RoundPants.nestRightPicture`: the two nestings.
* `Canon.RoundPants.shellHeight`: the height of the arcs of the shell.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.RoundPants

open Skein (RibbonPicture SpacePicture)
open DecoratedSurface (gradingSphere)

/-- The shrinking of space onto the hole of the centre `(c, 0, 0)`: the large sphere goes to the
unit sphere about it. -/
def shrink (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  planePoint c 0 + (1 / 4 : ℝ) • v

/-- The logarithm of the radius in the shell: of slope `1/16` near both ends, it runs from
`-log 4` to `0`. -/
def shellLog (t : ℝ) : ℝ :=
  (1 - step t) * (t / 16 - Real.log 4) + step t * ((t - 1) / 16)

/-- The radius in the shell at a height of the cylinder. -/
def shellRadius (t : ℝ) : ℝ := Real.exp (shellLog t)

/-- The cylinder over the sphere as the shell of the centre `(c, 0, 0)`. -/
def shellMap (c : ℝ) (p : UnitSphere 2 × Icc (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 3) :=
  planePoint c 0 + shellRadius p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))

variable (k l p : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The pants of `k` and `l` in the left hole of the pants of `k + l` and `p`, and in the right one
the cylinder of `p`. -/
def nestLeftPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (((RibbonPicture.ofGraph (graph k l r)).map (shrink (-2) ∘ domain.val)).union
    ((RibbonPicture.ofGraph (gradingSphere r p).identityCylinder.graph).map
      fun q : (gradingSphere r p).identityCylinder.Carrier ↦ shellMap 2 q)).union
      ((RibbonPicture.ofGraph (graph (k + l) p r)).map domain.val)

/-- The pants of `l` and `p` in the right hole of the pants of `k` and `l + p`, and in the left one
the cylinder of `k`. -/
def nestRightPicture :
    SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) :=
  (((RibbonPicture.ofGraph (gradingSphere r k).identityCylinder.graph).map
      fun q : (gradingSphere r k).identityCylinder.Carrier ↦ shellMap (-2) q).union
    ((RibbonPicture.ofGraph (graph l p r)).map (shrink 2 ∘ domain.val))).union
      ((RibbonPicture.ofGraph (graph k (l + p) r)).map domain.val)

/-- The height over the abscissas of the hole of a shell, counted from its centre. -/
def shellHeight (e : ℝ) : ℝ := 3 / 4 * |e|

end Canon.RoundPants
