/-
Tests for `Canon.Published2.IntegralHomologySphere.HomeoClass`: the quotient map from the integral
homology 3-spheres to their classes.
-/
import Canon.HomologySphere.HomeoClass.Sanity
import Canon.Published2.IntegralHomologySphere.HomeoClass

/-!
# Tests for the class of an integral homology sphere

* Two homology spheres have the same class exactly when there is an orientation-preserving
  homeomorphism between them, every class is that of a homology sphere, and an invariant factors
  through the map in exactly one way: so the map is the quotient map.
* The 3-sphere has one class, whichever orientation it carries, and the Poincaré homology sphere has
  another one.
-/

namespace Published2.IntegralHomologySphere.ClassSanity

open scoped Manifold ContDiff
open HomologySphere Manifold3

/-- The oriented integral homology 3-spheres. -/
abbrev Sphere : Type 1 :=
  {M : BordismB.ClosedOrientedManifold 3 // IsIntegralHomologySphere (𝓡 3) M.carrier}

/-- The map is the constructor of the set of classes. -/
theorem toHomeoClass_eq_mk (M : Sphere) : toHomeoClass M = HomeoClass.mk M.1 M.2 :=
  rfl

/-- Two homology spheres have the same class exactly when some orientation-preserving homeomorphism
carries one onto the other. -/
theorem toHomeoClass_eq_iff (M N : Sphere) :
    toHomeoClass M = toHomeoClass N ↔
      ∃ f : M.1.carrier ≃ₜ N.1.carrier, M.1.orientation.HomeomorphPreserves N.1.orientation f :=
  HomeoClassSanity.mk_eq_mk_iff M.1 N.1 M.2 N.2

/-- Every class is the class of a homology sphere. -/
theorem toHomeoClass_surjective : Function.Surjective toHomeoClass := fun x => by
  obtain ⟨M, h, rfl⟩ := HomeoClassSanity.exists_mk_eq x
  exact ⟨⟨M, h⟩, rfl⟩

/-- A function of homology spheres which is invariant under orientation-preserving homeomorphisms
factors through the map in exactly one way. -/
theorem existsUnique_comp_toHomeoClass {α : Type*} (F : Sphere → α)
    (hF : ∀ M N : Sphere, ∀ f : M.1.carrier ≃ₜ N.1.carrier,
      M.1.orientation.HomeomorphPreserves N.1.orientation f → F M = F N) :
    ∃! G : HomeoClass → α, G ∘ toHomeoClass = F := by
  obtain ⟨G, hG, hu⟩ := HomeoClassSanity.existsUnique_lift (fun M h => F ⟨M, h⟩)
    fun M N h h' f hf => hF ⟨M, h⟩ ⟨N, h'⟩ f hf
  exact ⟨G, funext fun M => hG M.1 M.2, fun G' h' => hu G' fun M h => congrFun h' ⟨M, h⟩⟩

/-- The 3-sphere with its standard orientation. -/
noncomputable def sphere : Sphere :=
  ⟨HomeoClassSanity.sphere, HomeoClassSanity.isIntegralHomologySphere_sphere⟩

/-- The 3-sphere with the opposite orientation. -/
noncomputable def mirrorSphere : Sphere :=
  ⟨{ carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
     orientation := -Manifold.sphereOrientation 3 },
    HomeoClassSanity.isIntegralHomologySphere_sphere⟩

/-- The Poincaré homology sphere with the orientation `o`. -/
noncomputable def poincareSphere (o : Manifold.Orientation (𝓡 3) PoincareSphere) : Sphere :=
  ⟨{ carrier := PoincareSphere, orientation := o },
    HomeoClassSanity.isIntegralHomologySphere_poincareSphere⟩

/-- The 3-sphere and its mirror image have the same class, since a reflection is an
orientation-reversing homeomorphism of the sphere. -/
theorem toHomeoClass_mirrorSphere : toHomeoClass mirrorSphere = toHomeoClass sphere :=
  HomeoClassSanity.mk_sphere_eq _

/-- The Poincaré homology sphere can be oriented, and with either orientation its class is not the
class of the 3-sphere. -/
theorem toHomeoClass_poincareSphere_ne :
    Nonempty (Manifold.Orientation (𝓡 3) PoincareSphere) ∧
      ∀ o, toHomeoClass (poincareSphere o) ≠ toHomeoClass sphere :=
  HomeoClassSanity.mk_poincareSphere_ne_mk_sphere

end Published2.IntegralHomologySphere.ClassSanity
