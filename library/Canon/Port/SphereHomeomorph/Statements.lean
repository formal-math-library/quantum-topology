/-
Homeomorphisms of the 3-sphere up to isotopy: statement.
-/
import Canon.Surface.ExtendedMappingClassGroup
import Canon.Topology.Isotopy
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The mapping class group of the 3-sphere

Up to isotopy the 3-sphere has at most two self-homeomorphisms, the identity and a reflection.
-/

open Metric

namespace Canon.Port

/-- Let `r` be a reflection of the 3-sphere, the restriction of the reflection of `ℝ⁴` in the
hyperplane orthogonal to a non-zero vector `v`.  Every homeomorphism `h` of the sphere is
isotopic to the identity or becomes so when followed by `r`; equivalently, the group of isotopy
classes of all homeomorphisms of the sphere consists of the class of the identity and the class
of `r` alone.  In particular a homeomorphism that preserves orientation is isotopic to the
identity.

Catalogue: qt-thm-w-port-areisotopic-refl-or-trans-sphereflip -/
theorem isotopic_refl_or_trans_reflection
    (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0)
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hr : ∀ x, (r x : EuclideanSpace ℝ (Fin 4)) =
      (Submodule.span ℝ {v})ᗮ.reflection (x : EuclideanSpace ℝ (Fin 4))) :
    (∀ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (Homeomorph.refl _).IsotopicB h ∨ (Homeomorph.refl _).IsotopicB (h.trans r)) ∧
      (∀ c : Homeomorph.MappingClassGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        c = 1 ∨ c = Homeomorph.MappingClassGroup.mk r) ∧
      ∀ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Sphere.IsOrientationPreserving
          (fun x : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
            (⟨h x, trivial⟩ : (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) →
          (Homeomorph.refl _).IsotopicB h :=
  sorry

end Canon.Port
