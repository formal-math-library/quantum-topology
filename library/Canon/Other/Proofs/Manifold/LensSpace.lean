import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lens spaces from two solid tori

A lens space is obtained from two solid tori by identifying their boundary tori through an
orientation-reversing map, given on the pairs (longitude, meridian) by an integer matrix
`(a p; b q)` of determinant `-1`. We glue two open solid tori `Circle × ℂ` along the complements
of their cores, so that the result is a smooth manifold with both tori as open submanifolds.
-/

noncomputable section

open Set

namespace Canon

/-- Gluing data of a lens space: an integer matrix `(a p; b q)` of determinant `-1`.


-/
structure LensGluing where
  /-- longitude exponent of the image of the longitude -/
  a : ℤ
  /-- longitude exponent of the image of the meridian -/
  p : ℤ
  /-- meridian exponent of the image of the longitude -/
  b : ℤ
  /-- meridian exponent of the image of the meridian -/
  q : ℤ
  det_eq : a * q - b * p = -1

namespace LensGluing

variable (G : LensGluing)

/-- The angle coordinate of a complex number; it is `1` at `0`. -/
def phase (z : ℂ) : Circle := Circle.exp z.arg

/-- The identification of the complements of the two cores: on the angles it is given by the
matrix, and the distance from the core is inverted. It is used off the core only. -/
def torusChange (x : Circle × ℂ) : Circle × ℂ :=
  (x.1 ^ G.a * phase x.2 ^ G.p, (‖x.2‖⁻¹ : ℝ) * ((x.1 ^ G.b * phase x.2 ^ G.q : Circle) : ℂ))

/-- A point off the core of the first torus is glued to its image in the second. -/
def Glue (u v : (Circle × ℂ) ⊕ (Circle × ℂ)) : Prop :=
  ∃ x : Circle × ℂ, x.2 ≠ 0 ∧ u = .inl x ∧ v = .inr (G.torusChange x)

end LensGluing

/-- The lens space of a gluing matrix: two copies of the open solid torus `Circle × ℂ`, the
complements of whose cores `Circle × {0}` are identified.


-/
def LensSpace (G : LensGluing) : Type := Quot G.Glue
deriving TopologicalSpace

namespace LensSpace

variable {G : LensGluing}

/-- The projection of the two solid tori onto the lens space. -/
def proj (G : LensGluing) (x : (Circle × ℂ) ⊕ (Circle × ℂ)) : LensSpace G :=
  Quot.mk G.Glue x

/-- The inclusion of the first solid torus. -/
def left (G : LensGluing) (x : Circle × ℂ) : LensSpace G := proj G (.inl x)

/-- The inclusion of the second solid torus. -/
def right (G : LensGluing) (x : Circle × ℂ) : LensSpace G := proj G (.inr x)

end LensSpace

end Canon
