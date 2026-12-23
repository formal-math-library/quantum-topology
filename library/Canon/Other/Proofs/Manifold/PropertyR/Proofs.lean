import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.CircleReducible
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Proofs of Property R and of the irreducibility of zero surgery
-/

noncomputable section

namespace Canon

/-- Zero surgery on a nontrivial tame knot in the 3-sphere is an irreducible 3-manifold.

Route: not Gabai's sutured manifolds and taut foliations but the graph method of Gordon and
Luecke, specialised to a reducing sphere in zero surgery. The knot is made thin
(`PropertyR.exists_thin_isMinimal_of_not_isIrreducible`), thinness gives a level sphere without
trivial arcs (`PropertyR.SurgerySphere.exists_isMinimal_goodLevel`), and of the two labelled
graphs there one gives torsion by Parry's lemma (`exists_span_not_saturated_of_allTypes`) unless
the other holds a Scharlemann cycle
(`LabelledGraph.Paired.exists_scharlemann_cycle_of_not_uniform`), which gives torsion as well
(`PropertyR.SurgerySphere.isEmpty_cycleDisc`); zero surgery has none. Webs are found by lifting
failing types, in place of the discs of the published argument. -/
theorem isIrreducible_zeroSurgery_proved (K : Set SphereThree) (hK : IsTameKnot K)
    (hnt : ¬ IsUnknotInSphere K) (N : Type) [TopologicalSpace N] (hN : IsZeroSurgery K N) :
    IsIrreducible N :=
  hN.isIrreducible_of_not_isUnknotInSphere hK hnt

/-- Property R: if zero surgery on a tame knot `K` in the 3-sphere is homeomorphic to `S¹ × S²`,
then `K` is the unknot.

Route: from the irreducibility of zero surgery on nontrivial knots
(`isIrreducible_zeroSurgery_proved`, proved by thin position and graphs rather than foliations),
as `S¹ × S²` is not irreducible (`not_isIrreducible_of_homeomorph_circle_prod_sphere`). -/
theorem isUnknotInSphere_of_zeroSurgery_homeomorph_circle_prod_sphere_proved (K : Set SphereThree)
    (hK : IsTameKnot K) (N : Type) [TopologicalSpace N] (hN : IsZeroSurgery K N)
    (hS : Nonempty (N ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsUnknotInSphere K := by
  by_contra hnt
  obtain ⟨e⟩ := hS
  exact not_isIrreducible_of_homeomorph_circle_prod_sphere e
    (isIrreducible_zeroSurgery_proved K hK hnt N hN)

end Canon

end
