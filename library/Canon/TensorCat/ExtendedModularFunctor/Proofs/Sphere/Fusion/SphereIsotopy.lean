/-
Orientation-preserving homeomorphisms of the sphere are isotopic to the identity.
-/
import Canon.Lemmas.Topology.SphereIsotopyLocalSign
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Chart

/-!
# Isotopies of the sphere

Read on the compactified plane, a homeomorphism of the sphere preserves orientation exactly when
it is isotopic to the identity.  This is the isotopy, as a family of bijections of the sphere.

## Main results

* `BordismPresentation.ModularFunctor.exists_isotopy_of_preserves`.
-/

open scoped Manifold unitInterval
open Function BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- An orientation-preserving homeomorphism of the sphere is the end of an isotopy of the
identity. -/
theorem exists_isotopy_of_preserves
    (h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (hp : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation h) :
    ∃ H : C(I × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier),
      (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = x) ∧ ∀ x, H (1, x) = h x := by
  obtain ⟨F, hF0, hF1, hFb⟩ := Homeomorph.isotopic_iff.1
    ((Surface.BirmanHilden.sphereOrientation_homeomorphPreserves_iff sphereModel.symm h).1 hp).symm
  refine ⟨⟨fun p => sphereModel (F (p.1, sphereModel.symm p.2)), by fun_prop⟩,
    fun s => sphereModel.bijective.comp ((hFb s).bijective.comp sphereModel.symm.bijective),
    fun x => ?_, fun x => ?_⟩
  · exact (congrArg sphereModel (hF0 _)).trans (sphereModel.apply_symm_apply x)
  · show sphereModel (F (1, sphereModel.symm x)) = h x
    rw [hF1]
    show sphereModel (sphereModel.symm (h (sphereModel (sphereModel.symm x)))) = h x
    rw [sphereModel.apply_symm_apply, sphereModel.apply_symm_apply]

end BordismPresentation.ModularFunctor

end
