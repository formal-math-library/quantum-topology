/-
Homeomorphisms of the 3-sphere up to isotopy: proof.
-/
import Canon.Lemmas.Port.Compare.Isotopy
import Canon.Lemmas.Port.Knot.PeripheralSystem.OrientedSphereHomeomorph
import Canon.Lemmas.Topology.SphereReflectionIsotopy
import Canon.Port.SphereHomeomorph.Statements

/-!
# The mapping class group of the 3-sphere: proof

## Main results

* `Canon.Port.isotopic_refl_or_trans_reflection_proved`
-/

open Metric

namespace Canon.Port

/-- The reflection of the ported lemmas in the third coordinate is a reflection in a hyperplane. -/
theorem sphereFlip_eq_reflection (x : _root_.Port.SphereThree) :
    (_root_.Port.sphereFlip x : EuclideanSpace ℝ (Fin 4)) =
      (ℝ ∙ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))ᗮ.reflection
        (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [LinearIsometryEquiv.reflection_orthogonal_span_singleton_apply]
  ext i
  fin_cases i <;> simp [_root_.Port.sphereFlip, _root_.Port.SphereThree.mk', EuclideanSpace.inner_single_left]
  ring

/-- Up to isotopy the 3-sphere has only the identity and one reflection as homeomorphisms.

Route: after an isotopy a homeomorphism has a smooth germ with non-zero Jacobian, so it is
isotopic to the identity at once or after a coordinate reflection (ported lemmas); two reflections
differ by an isometry joined to the identity, and a reflection reverses orientation. -/
theorem isotopic_refl_or_trans_reflection_proved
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
  Sphere.mappingClass_of_reflection hv (by simp) hr sphereFlip_eq_reflection fun h =>
    (_root_.Port.areIsotopic_refl_or_trans_sphereFlip h).imp (·.isotopicB) (·.isotopicB)

end Canon.Port
