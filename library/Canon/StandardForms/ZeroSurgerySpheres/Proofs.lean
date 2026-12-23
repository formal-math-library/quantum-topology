/-
Locally flat spheres in the zero surgery on a knot: proof.
-/
import Canon.StandardForms.ZeroSurgerySpheres.Proofs.Bicollar
import Canon.StandardForms.ZeroSurgerySpheres.Statements
import Canon.Surgery.ZeroSurgery.Proofs.Irreducible

/-!
# Locally flat spheres in zero surgery: proof

## Main results

* `StandardForms.ZeroSurgerySpheres.boundsBall_in_zeroSurgery_and_bicollared_proved`
-/

open Metric Topology
open scoped Manifold

namespace StandardForms.ZeroSurgerySpheres

universe u v

/-- A locally flat sphere in a 3-manifold without boundary has a product neighbourhood, and in
the zero surgery on a non-trivial knot it bounds a ball.

Route: the page quotes Gabai for irreducibility. It is taken from
`Knot.isIrreducible_of_isDehnSurgery_proved`, whose proof departs from Gabai's by using thin
position and the graphs of Gordon and Luecke in place of taut foliations. Irreducibility speaks
of bicollared spheres; a locally flat one has a bicollar by
`exists_isOpenEmbedding_sphere_prod_real`, in which simple connectivity gives the two sides
(`TopManifold.exists_sides_of_simplyConnected`) and Brown's collaring of each side gives the
bicollar (`Canon.isTwoSided_of_sides`), with no use of an orientation. -/
theorem boundsBall_in_zeroSurgery_and_bicollared_proved :
    (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        ¬ K.IsotopicB Knot.unknot.toSphere → ∀ (T : Knot.Tube K), T.IsZeroFramed →
        ∀ (W : Type u) [TopologicalSpace W],
          Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) W →
          ∀ S : Set W, TopManifold.IsProperSubmanifold 3 2 S →
            Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
            Manifold3.BoundsBall S) ∧
      ∀ (X : Type v) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (S : Set X),
        TopManifold.IsProperSubmanifold 3 2 S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X,
          IsOpenEmbedding c ∧ Set.range (fun x => c (x, 0)) = S := by
  refine ⟨fun K hK T hT W _ hW S hS hφ => ?_,
    fun X _ _ _ _ S hS hφ => hφ.elim (exists_isOpenEmbedding_sphere_prod_real hS)⟩
  obtain ⟨φ⟩ := hφ
  obtain ⟨_⟩ := hW.nonempty_chartedSpace
  obtain ⟨_, _⟩ := hW.compactSpace_and_t2Space
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) W
  obtain ⟨c, hc, hcS⟩ := exists_isOpenEmbedding_sphere_prod_real hS φ
  exact hcS ▸ (Knot.isIrreducible_of_isDehnSurgery_proved K hK T hT W hW).1 c hc

end StandardForms.ZeroSurgerySpheres
