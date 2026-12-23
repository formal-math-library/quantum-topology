/-
The gluing matrix of the product of a circle and a 2-sphere.
-/
import Canon.Published2.LensSpace.GluingMatrix

/-!
# The gluing of two solid tori to `S¹ × S²`

Two solid tori that are glued along their boundary tori meridian to meridian and longitude to
longitude make up `S¹ × S²`.  This is the lens space `L(0, 1)`.

## Main definitions

* `Published2.LensSpace.circleSphereGluing`: the gluing matrix `(1 0; 0 -1)`.
-/

namespace Published2.LensSpace

/-- The gluing of two solid tori to `S¹ × S²`: the gluing matrix `(1 0; 0 -1)`.  It keeps the
longitude and reverses the meridian, so the point `(l, m)` of the boundary torus of the first solid
torus is glued to the point `(l, m⁻¹)` of that of the second.  The two meridian discs over a point
of the core are glued along their boundary circles to a sphere.  The boundary torus is a Heegaard
surface of genus one of `S¹ × S²`, the lens space `L(0, 1)`.

See more: frohman-gelca-lofaro-a-polynomial p.10
See more: dgg-3-manifolds-3d p.57
Convention: both solid tori are oriented alike, so the identity of the boundary tori of the double, the second torus being a mirror image of the first, is written `(l, m) ↦ (l, m⁻¹)`; the matrix is read as in `GluingMatrix`. -/
def circleSphereGluing : GluingMatrix := ⟨!![1, 0; 0, -1], by simp [Matrix.det_fin_two_of]⟩

end Published2.LensSpace
