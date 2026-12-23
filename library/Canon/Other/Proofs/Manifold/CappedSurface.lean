import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Manifold.DehnFilling
import Canon.Other.Proofs.Manifold.Surface

/-!
# Capping off a surface in a longitudinal filling

A surface whose boundary runs along the core of a tube meets the exterior of the tube in a surface
bounded by the longitude; in the filling along that longitude it is closed up by a meridian disc
of the new solid torus.
-/

noncomputable section

open Set

namespace Canon

variable {N : Type*} [TopologicalSpace N]

/-- The set `Q ⊆ N` is the surface `A ⊆ S³` capped off in the filling of the exterior of the tube
`τ` along its longitude `τ (S¹ × {1})`: `A` is a compact connected orientable surface whose only
boundary circle is the core of the tube, it meets the tube in the collar
`τ (S¹ × [0, 1])`, some maps `j` of the exterior and `h` of a solid torus exhibit `N` as that
filling with the meridian circle glued exactly onto the longitude, and `Q` is the union of the
image under `j` of the rest of `A` and the meridian disc of the solid torus.


-/
def IsCappedOffSurface (τ : SolidTorus → SphereThree) (A : Set SphereThree) (Q : Set N) : Prop :=
  (∃ g, IsSurfaceOfType g 1 A ∧ Subtype.val '' manifoldBoundary 2 A = tubeCore τ) ∧
  ∃ (hτ : IsTubeFamily fun _ : Unit => τ) (j : knotExterior τ → N) (h : Unit → SolidTorus → N),
    IsDehnFillingBy hτ.boundaryTorus (fun _ => Slope.ofRat (0 : ℚ)) j h ∧
    A ∩ range τ = τ '' {p | ∃ r ∈ Icc (0 : ℝ) 1, (p.2 : ℂ) = r} ∧
    h () '' (SolidTorus.boundaryMap '' SolidTorus.meridian) =
      j '' {x | (x : SphereThree) ∈ τ '' (SolidTorus.boundaryMap '' SolidTorus.longitude)} ∧
    Q = j '' {x | (x : SphereThree) ∈ A} ∪ h () '' {p | p.1 = 1}

end Canon

end
