/-
The classes of the state are those of the circles of the rim.
-/
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.ConjugacyProblem.Proofs.Double.Boundary
import Canon.Surface.ConjugacyProblem.Proofs.Double.ImageWords
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimCircles

/-!
# The classes of the rim in a marking

The words of the state for the rim are represented, in a marking given by a certificate, by the
circles of the rim in the first copy.

* `iUnion_range_rimCircle_eq_boundary`: the circles make up the boundary.
* `loopRepresents_rimCircle`: the class of a circle of the rim is the value of its word.
-/

open Manifold3 Canon
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped Real

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {z : DoubleCert}

/-- A circle of the rim has no double point. -/
theorem injective_rimCircle (hz : checksCycles c z = true) (j : Fin z.2.2.1.length) :
    Function.Injective (rimCircle hz j) :=
  injective_cycleCircle (isRimCycle_getD hz j)

/-- A certificate of a surface with a rim lists a cycle. -/
theorem length_pos_of_rimPairs (hz : checksCycles c z = true) (h : rimPairs c ≠ []) :
    0 < z.2.2.1.length := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
  simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hz
  obtain ⟨l, hl, -⟩ := hz.2 p hp
  exact List.length_pos_of_mem hl

/-- The circles of the rim make up the boundary. -/
theorem iUnion_range_rimCircle_eq_boundary
    (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))
    (hz : checksCycles c z = true) (h : rimPairs c ≠ []) :
    ⋃ j, Set.range (rimCircle hz j) = TopManifold.boundary 2 (tetrahedraSpace c) := by
  ext x
  rw [← mem_faceSpace_shared_iff hM h, ← iUnion_range_rimCircle hz h]
  simp [Subtype.ext_iff]

variable [PathConnectedSpace (ListedDouble c)]

/-- **The class of a circle of the rim is the value of its word in the state.** -/
theorem loopRepresents_rimCircle (hz : checksCycles c z = true)
    (μ : SurfaceGroup z.1.1 ≃* FundamentalGroup.Concat (ListedDouble c) (basePoint c))
    (hμ : ∀ (l : List EdgeStep) (u : SideLabel), walkEnd c u l = some u →
      μ (surfaceVal z.1.1 (stepsImage c z l)) =
        walkClass c (treeWalk z u) * walkClass c l * (walkClass c (treeWalk z u))⁻¹)
    (e : List (List ℕ) × List (List ℕ) × List (List ℕ)) (j : Fin z.2.2.1.length) :
    LoopRepresents (fun t => sideEmb c false (rimCircle hz j (Circle.exp (2 * π * t))))
      (μ (surfaceVal z.1.1 ((doubleState c z e).2.getD j []))).unop := by
  have hmem : z.2.2.1.getD j [] ∈ z.2.2.1 := by simp [List.getD_eq_getElem?_getD]
  rw [show (doubleState c z e).2.getD j [] = stepsImage c z (cycleSteps (z.2.2.1.getD j [])) by
    simp [doubleState, List.getD_eq_getElem?_getD]]
  obtain ⟨b, hb⟩ := isConj_iff.1 (isConj_cycleSteps hz μ hμ hmem)
  refine (loopRepresents_cycleCircle (isRimCycle_getD hz j)).of_isConj
    (isConj_iff.2 ⟨b.unop⁻¹, ?_⟩)
  rw [← hb, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_inv, inv_inv, mul_assoc]

end NormalSurfaces.Conjugacy
