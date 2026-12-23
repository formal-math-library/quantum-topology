/-
The picture in the three-sphere of two crossed handles between two balls.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Cohandle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.Model
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# The picture of the S-move

A ball with a drawing on a standard sphere with three holes, followed by the handle of its last
two circles, is carried into a solid torus of the 3-sphere by a map which is radial about the
centre.  The direction of a point is the stereographic image of `bandMap`, so the ball is a cone.
In the shell the centres of the glued holes move to the poles and the first hole follows a given
motion of the band to `(1, 0, 0)`; near the three exits the rays are pressed to products.  The
second ball and handle are carried to the other solid torus in the same way, mirrored.

## Main definitions

* `BordismPresentation.ModularFunctor.hopfShell`: the shell about a ball in the cylinder.
* `BordismPresentation.ModularFunctor.hopfChart`, `hopfColumn`: the slab of the first ball and of
  the ribbons over it, and the column of its arc, in the sphere.
* `BordismPresentation.ModularFunctor.hopfFigure`: the picture.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set CategoryTheory MonoidalCategory RibbonGraphB
open DGGPR.Spanning (columnFigure)
open CGP.UnitBall (flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The point at which the band map vanishes. -/
def bandZero : ℝ :=
  3 - limitOffset

/-- The point at which the band map is infinite. -/
def bandPole : ℝ :=
  3 + limitOffset

/-- The weight of the push in a disc at the distance `c` from its centre. -/
def pullWeight (c : ℝ) : ℝ :=
  max 0 (min 1 ((1 / 2 - c) * 4))

/-- The push of the plane which moves the centres of the glued holes to `bandZero`, `bandPole`
and fixes the points outside their discs. -/
def pullHole (t : ℝ) (z : ℂ) : ℂ :=
  z + ((t * (pullWeight ‖z - 2‖ * (bandZero - 2) + pullWeight ‖z - 4‖ * (bandPole - 4)) : ℝ) : ℂ)

/-- The direction of a point of the plane: the stereographic image of its value under the band
map, with the imaginary axis turned over. -/
def holeDir (z : ℂ) : ℝ × ℝ × ℝ :=
  (Complex.normSq (z - bandZero) + Complex.normSq (z - bandPole))⁻¹ •
    (2 * (conj (z - bandZero) * (z - bandPole)).re, 2 * (conj (z - bandZero) * (z - bandPole)).im,
      Complex.normSq (z - bandZero) - Complex.normSq (z - bandPole))

/-- The direction of the point with given coordinates in the band. -/
def bandDir (y : ℂ) : ℝ × ℝ × ℝ :=
  (Real.cosh (bandWidth * y.re))⁻¹ •
    (Real.cos (2 * Real.pi * y.im), -Real.sin (2 * Real.pi * y.im), Real.sinh (bandWidth * y.re))

/-- The coordinates in the band of a direction. -/
def dirCoord (d : ℝ × ℝ × ℝ) : ℂ :=
  ⟨bandHeight (d.2.2 / √(d.1 ^ 2 + d.2.1 ^ 2)),
    -Complex.arg ⟨d.1, d.2.1⟩ / (2 * Real.pi)⟩

/-- A motion of the band coordinates on directions. -/
def flowDir (Θ : ℝ → ℂ → ℂ) (t : ℝ) (d : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if 0 < d.1 then bandDir (Θ t (dirCoord d)) else d

/-- The factor which takes a direction to the boundary of the cylinder. -/
def exitFactor (d : ℝ × ℝ × ℝ) : ℝ :=
  (max (√(d.1 ^ 2 + d.2.1 ^ 2)) (|d.2.2| / √3))⁻¹

/-- The share of the radial profile of the faces in that of a direction. -/
def faceShare (d : ℝ × ℝ × ℝ) : ℝ :=
  max 0 (2 * (|d.2.2| * exitFactor d / √3) - 1)

/-- The fraction of the way to the boundary at the height `t` of the shell near a face. -/
def faceProfile (t : ℝ) : ℝ :=
  Real.sinh (bandWidth / 2 * (1 - (1 - t) / 64)) / √3

/-- The fraction of the way to the boundary at the height `t` of the shell near the side. -/
def sideProfile (t : ℝ) : ℝ :=
  Real.exp (-((1 - t) / 64))

/-- The distance from the centre at the height `t` of the shell in a direction. -/
def shellRadius (t : ℝ) (d : ℝ × ℝ × ℝ) : ℝ :=
  (1 - smoothStep (1 / 8) (3 / 16) t) * ((1 + t) / 8) + smoothStep (1 / 8) (3 / 16) t *
    ((faceShare d * faceProfile t + (1 - faceShare d) * sideProfile t) * exitFactor d)

/-- The weight of the pressing at the quotient `c`. -/
def pressWeight (c : ℝ) : ℝ :=
  if c ≤ 1 / 4 then 1 else max 0 ((2 * c)⁻¹ - 1)

/-- The factor pressing the radius near the faces. -/
def facePress (p : ℝ × ℝ × ℝ) : ℝ :=
  1 + smoothStep (4 / 5) (9 / 10) (|p.2.2| / √3) * ((|p.2.2| / √3)⁻¹ - 1) *
    pressWeight (√(p.1 ^ 2 + p.2.1 ^ 2) / (|p.2.2| / √3))

/-- The factor pressing the height near the side. -/
def sidePress (p : ℝ × ℝ × ℝ) : ℝ :=
  1 + smoothStep (4 / 5) (9 / 10) (√(p.1 ^ 2 + p.2.1 ^ 2)) *
    ((√(p.1 ^ 2 + p.2.1 ^ 2))⁻¹ - 1) * pressWeight (|p.2.2| / √(p.1 ^ 2 + p.2.1 ^ 2))

/-- The cylinder pressed so that the rays to the middle of the faces and to the middle of the
side become normal to them. -/
def pressMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (facePress p * p.1, facePress p * p.2.1, sidePress p * p.2.2)

/-- The direction of a point of the Riemann sphere after the motions up to the time `t`. -/
def hopfDir (Θ : ℝ → ℂ → ℂ) (t : ℝ) (x : OnePoint ℂ) : ℝ × ℝ × ℝ :=
  flowDir Θ t (x.elim (1, 0, 0) fun z => holeDir (pullHole t z))

/-- The shell about the ball in the cylinder: over the point `x` of the Riemann sphere at the
height `t`. -/
def hopfShell (Θ : ℝ → ℂ → ℂ) (x : OnePoint ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let d := hopfDir Θ (smoothStep (1 / 32) (1 / 16) t) x
  pressMap (shellRadius t d • d)

/-- The point of the plane of the standard sphere over a point of the face. -/
def holePlane (q : ℝ × ℝ) : ℂ :=
  (wordPlacement 3).planeHomeo.symm (faceCoord q)

/-- The slab of the ball, continued by the shell, in the cylinder. -/
def hopfSpace (Θ : ℝ → ℂ → ℂ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.2.2 ≤ 1 then (p.2.2 / 8) • holeDir (holePlane (p.1, p.2.1))
  else hopfShell Θ (holePlane (p.1, p.2.1)) (p.2.2 - 1)

/-- The slab of the first ball in the sphere. -/
def hopfChart (Θ : ℝ → ℂ → ℂ) (p : ℝ × ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  solidPoint (hopfSpace Θ p)

/-- The slab of the second ball in the sphere. -/
def hopfCochart (Θ : ℝ → ℂ → ℂ) (p : ℝ × ℝ × ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv swapTori (hopfChart Θ (flipHeight p))

/-- The point of a face over a point of the band's inner disc. -/
def facePlace (w : ℂ) : ℂ :=
  (2 * √3 / (1 - Complex.normSq w) : ℝ) * conj w

/-- The point over the coordinates `w`, `u` about the arc of the first handle: below the face of
the third hole it runs up from this hole, above it down to the second one. -/
def columnPoint (p : ℂ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  solidPoint ((facePlace (bandMap (bandZero + seamReflection p.1 / 2))).re,
    (facePlace (bandMap (bandZero + seamReflection p.1 / 2))).im,
    Real.sinh (bandWidth / 2 * (1 - (1 - p.2) / 64)))

/-- The column of the arc of the first handle in the sphere. -/
def hopfColumn (p : ℝ × ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  columnPoint (arcPlace (1 / 4) p)

/-- The column of the arc of the second handle in the sphere. -/
def hopfCocolumn (p : ℝ × ℝ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv swapTori (hopfColumn (flipHeight p))

variable {C : Type u}

/-- The vertical ribbon over the place of the hole `k` at the heights in `I`, directed up. -/
def trackFigure (k : ℕ) (I : Set ℝ) (V : C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ r ∈ I, ∃ c > (0 : ℝ), ∃ d > (0 : ℝ), ∃ e : ℝ,
    z = ((1 / 2, (wordPlacement 3).pos k + 1 / 2, r), (0, 0, c), (d, 0, e), V)}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The picture: the drawing `Da` of the first ball with the colours `V`, `X`, `X'` over its holes
and the expression `E` on the arc from the third hole to the second, and the drawing `Db` of the
second with `V`, `Y`, `Y'` and `F`. -/
def hopfFigure (Θ Θ' : ℝ → ℂ → ℂ) {B B' : Boundary C}
    (Da : Diagram (Boundary.empty : Boundary C) B)
    (Db : Diagram B' (Boundary.empty : Boundary C)) (V : C) {X X' Y Y' : C}
    (E : RibbonDiagramB C (.of (X', true)) (.of (X, false)))
    (F : RibbonDiagramB C (.of (Y, false)) (.of (Y', true))) :=
  Figure.image (𝓡 3) (hopfChart Θ) (Da.figure ⊔ (trackFigure 0 (Ioc 1 2) V ∪
      trackFigure 1 (Ioc 1 (5 / 4)) X ∪ trackFigure 2 (Ioc 1 (5 / 4)) X', ∅)) ⊔
    Figure.image (𝓡 3) hopfColumn (columnFigure E) ⊔
  (Figure.image (𝓡 3) (hopfCochart Θ') (Db.figure ⊔ (trackFigure 0 (Ioo (-1) 0) V ∪
      trackFigure 1 (Ico (-(1 / 4)) 0) Y ∪ trackFigure 2 (Ico (-(1 / 4)) 0) Y', ∅)) ⊔
    Figure.image (𝓡 3) hopfCocolumn (columnFigure F))

end BordismPresentation.ModularFunctor

end
