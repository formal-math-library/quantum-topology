import Canon.Skein.Teichmuller.Shear

/-!
# The holonomy cocycle of shear coordinates

Ideal triangles of the hyperbolic plane are glued along their sides as the shear coordinates of the
edges prescribe.  In the upper half-plane every triangle is a copy of the one with the vertices `0`,
`∞` and `-1`, and its neighbour across one of the sides is a copy too, moved by a matrix that
depends on the coordinate of the edge and on the two sides that are glued.  These matrices are a
cocycle whose values along the closed paths are the holonomy of the hyperbolic surface.

## Main definitions

* `Published2.ShearCocycle.sideRotation`: the rotation of the triangle that permutes its sides.
* `Published2.ShearCocycle.gluingMatrix side x s s'`: the matrix that moves a triangle to its place
  beside another one.
-/

open scoped MatrixGroups

noncomputable section

namespace Published2.ShearCocycle

/-- The *side rotation* of the ideal triangle with the vertices `0`, `∞` and `-1`: the hyperbolic
rotation `z ↦ -(z + 1) / z` about the centre of the triangle, which moves `0` to `∞`, `∞` to `-1`
and `-1` to `0`.

See more: chekhov-fock-quantum-teichmuller p.6
Convention: the matrix is the negative of the one of the source, so that its cube is `1`. -/
def sideRotation : SL(2, ℝ) :=
  ⟨!![-1, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

/-- The *gluing matrix* of shear coordinates `x` on the edges of an ideal triangulation, which is
given by the edge `side f k` on each of the sides `k = 0, 1, 2` of every face `f`.  The sides are
numbered counterclockwise, so that in the triangle with the vertices `0`, `∞`, `-1` the side `0`
runs from `0` to `∞`.

Let the side `s'` of a face be glued to the side `s` of another one, along an edge with the shear
coordinate `x`.  If the face of `s` is this triangle, then the matrix moves this triangle to the
place of the face of `s'`: first `s'` is turned to the position of the side `0`, then `z ↦ -x/z`
exchanges the ends `0` and `∞` of this side and moves the triangle across it, and at last the side
`0` is turned to the position of `s`.

See more: chekhov-fock-quantum-teichmuller p.6 ; bonahon-wong-quantum-traces p.4
Convention: `x` is the exponential of the shear length; the matrices are in `SL(2, ℝ)`, where the reverse gluing gives the inverse up to sign. -/
def gluingMatrix {F E : Type*} (side : F → Fin 3 → E) (x : E → {x : ℝ // 0 < x}) (s s' : F × Fin 3) :
    SL(2, ℝ) :=
  sideRotation ^ (s.2 : ℕ) * UpperHalfPlane.shearMatrix (x (side s.1 s.2)) *
    (sideRotation ^ (s'.2 : ℕ))⁻¹

end Published2.ShearCocycle
