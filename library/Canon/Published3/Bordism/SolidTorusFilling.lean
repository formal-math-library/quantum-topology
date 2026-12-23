/-
The solid torus as an oriented manifold whose boundary is the torus.
-/
import Canon.Bordism.Signature
import Canon.Lemmas.Links3.Bordism.SolidTorusCollar
import Canon.Lemmas.Links3.Bordism.SolidTorusModel
import Canon.Published3.Manifold3.SolidTorus

/-!
# The solid torus with boundary the torus

The boundary of the solid torus `S¹ × D²` is the torus.  This file gives the solid torus as a
bounding manifold of the oriented torus `S¹ × S¹`, with a collar.  The first factor of the torus is
the boundary circle of the disc, the meridian, and the second factor is the core direction, the
longitude: with this order the product orientation of the torus is the boundary orientation.

## Main definitions

* `Published3.SolidTorus.collar`: the collar of the boundary torus.
* `Published3.SolidTorus.filling`: the solid torus as a bounding manifold of the torus.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace Published3.SolidTorus

/-- The collar `[0, ∞) × (S¹ × S¹) → S¹ × D²` of the boundary of the solid torus: the point at
height `t` over the point `(u, z)` of the torus is `(z, (1 - arctan t / π) u)`. -/
def collar (p : EuclideanHalfSpace 1 × (Circle × Circle)) : SolidTorus :=
  mk p.2.2 (Published2.ClosedBall.mk
    ((1 - Real.arctan (p.1.1 0) / Real.pi) • Complex.orthonormalBasisOneI.repr (p.2.1 : ℂ))
    (Links.ClosedDisc.norm_collar_le (p.1, p.2.1)))

theorem collar_eq : collar = fun p => ModelChange.equiv _ _ _ (Links.solidTorusCollar p) :=
  funext fun p =>
    congrArg (mk p.2.2) (Subtype.ext (Links.ClosedDisc.val_diffeomorph_outCollar (p.1, p.2.1)).symm)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡∂ 3) ∞ collar := by
  rw [collar_eq]
  exact fun p => (Links.isLocalDiffeomorph_solidTorusCollar p).comp _ _
    ((EuclideanProdOverHalfSpace.diffeomorph solidTorusCoordinates solidTorusCoordinates_inr_zero
      (Circle × Published2.ClosedBall 2) ∞).isLocalDiffeomorph _)

theorem injective_collar : Function.Injective collar := by
  rw [collar_eq]
  exact (ModelChange.equiv _ _ _).injective.comp Links.injective_solidTorusCollar

theorem reverses_collar :
    (halfLine.prod Surface.torusOrientation).Reverses orientation collar := by
  rw [collar_eq]
  exact (ModelChange.reverses_equiv_comp_iff _ _
    (Links.isLocalDiffeomorph_solidTorusCollar.mdifferentiable (by simp))).2
    Links.reverses_solidTorusCollar

theorem boundary_eq : (𝓡∂ 3).boundary SolidTorus = collar '' {p | p.1.1 0 = 0} := by
  rw [collar_eq, EuclideanProdOverHalfSpace.boundary_eq, Links.boundary_circle_prod_closedBall,
    image_image]

/-- The **solid torus** `S¹ × D²` as a compact oriented manifold with a collar whose boundary is the
torus `S¹ × S¹`.

See more: purcell-hyperbolic-knot-theory p.159
Convention: the point `(u, z)` of the torus is the boundary point `(z, u)` of `S¹ × D²`, meridian first, so that the product orientation of the torus is its orientation as a boundary, outward normal first; the charts of the solid torus are read in `[0, ∞) × (ℝ × ℝ)`. -/
def filling : Bounding ((𝓡 1).prod (𝓡 1)) (Circle × Circle) Surface.torusOrientation where
  carrier := Links.OverHalfLine SolidTorus
  orientation := ModelChange.orientation (Links.contMDiffOn_halfSpaceThree 1 _)
    (Links.contMDiffOn_halfSpaceThree_symm 1 _) orientation
  collar p := ModelChange.equiv _ _ _ (collar p)
  isLocalDiffeomorph_collar p := (isLocalDiffeomorph_collar p).comp _ _
    ((Links.OverHalfLine.diffeomorph SolidTorus).isLocalDiffeomorph _)
  injective_collar := (ModelChange.equiv _ _ _).injective.comp injective_collar
  reverses_collar := (ModelChange.reverses_equiv_comp_iff _ _
    (isLocalDiffeomorph_collar.mdifferentiable (by simp))).2 reverses_collar
  boundary_eq := by rw [Links.OverHalfLine.boundary_eq, boundary_eq, image_image]

end Published3.SolidTorus
