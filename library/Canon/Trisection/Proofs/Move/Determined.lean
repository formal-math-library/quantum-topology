/-
The numbers of summands of a diagram are determined by its curves.
-/
import Canon.Trisection.Proofs.Loose.Code
import Canon.Trisection.Proofs.Move.Colour
import Canon.Trisection.Proofs.Move.HalvesDiagram
import Canon.Trisection.Proofs.Move.Input
import Canon.Trisection.Proofs.Move.PairNode

/-!
# The parities of the crossings determine the numbers of summands

The parity kernel of the colours `c` and `c + 1` of a diagram has `2 ^ k c` elements, so the
contraction with the sign on this pair of colours is `2 ^ k c / 2 ^ g`.

## Main results

* `HandleCalculus.pairKernel_eq`.
* `HandleCalculus.contraction_signPair_eq`, `HandleCalculus.isBracketInput_signPair`.
-/

open Set Function Metric Topology Module Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- **The parity kernel of a pair of colours has `2 ^ k c` elements.** -/
theorem pairKernel_eq (T : Trisection.Diagram) (c : Fin 3) : pairKernel T c = 2 ^ T.k c := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := T.isTrisectionDiagram c
  have := compactSpace_diagramSurface T
  have := DiagramModels.connectedSpace_surface T
  let S : Canon.ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨a, ha⟩ := exists_cutVertex_colour T c
  obtain ⟨b, hb⟩ := exists_cutVertex_colour T (c + 1)
  have hne : c ≠ c + 1 := by fin_cases c <;> decide
  let B := PieceSplitting.boundary (T.k c)
  let e := (PieceSplitting.frontierHomeomorph (T.k c)).symm
  have hd' := hd.image e
  have hdisc : ∀ {U : Set B.carrier} {γ : Circle → B.carrier} {V : Set B.carrier},
      (∃ D : closedBall (0 : ℂ) 1 → B.carrier, IsEmbedding D ∧ range D ⊆ U ∧
        (∀ z : closedBall (0 : ℂ) 1, D z ∈ V ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u) →
      ∃ D : C(closedBall (0 : ℂ) 1, U),
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : B.carrier) = γ u :=
    fun ⟨D, hD, hDU, _, hDγ⟩ => ⟨⟨fun z => ⟨D z, hDU (mem_range_self z)⟩,
      hD.continuous.subtype_mk _⟩, hDγ⟩
  have hrange : ∀ d i, (Standard.colourCurve T d i).range = range (T.curve d i) := fun d i =>
    Canon.SimpleClosedCurve.range_ofCircle _
  have hrι : range (e ∘ j) = e '' H₁ ∩ e '' H₂ := by
    rw [range_comp, hr, image_inter e.injective]
  have key := parityKernel_eq_of_boundingCircles (F := S) (T := B) a b
    (fun i l => by
      rw [ha, hb]
      exact (isLooseSystem_diagramCurve T).transverse ⟨c, i⟩ ⟨c + 1, l⟩ hne)
    (ι := e ∘ j) (e.isEmbedding.comp hj)
    (Bridge.isHeegaardSplitting_toOther hd'.isHeegaardSplitting)
    hrι
    (fun i => by
      obtain ⟨D, hD⟩ := hdisc (hd'.lower_bounds i)
      exact ⟨_, D, hd'.lower_isEmbedding i, by rw [ha, hrange, ← range_comp]; rfl, hD⟩)
    (fun i => by
      obtain ⟨D, hD⟩ := hdisc (hd'.upper_bounds i)
      exact ⟨_, D, hd'.upper_isEmbedding i, by rw [hb, hrange, ← range_comp]; rfl, hD⟩)
    (isKuperbergInvariant_boundary (T.k c) B.orientation)
    (isKuperbergInvariant_boundary (T.k c) (-B.orientation))
  simp only [ha, hb, hrange] at key
  exact_mod_cast key

/-- The sign characters with the halves of the sum of the group are an input of the value. -/
theorem isBracketInput_signPair (c : Fin 3) :
    IsBracketInput (characterPairing (pairChar c 0)) (characterPairing (pairChar c 1))
      (characterPairing (pairChar c 2)) signIntegral signIntegral signIntegral := by
  have hi : Hopf.IsRightIntegral ℂ signIntegral := fun x => by
    rw [signIntegral, smul_mul_assoc, Hopf.groupSum_mul, smul_comm]
  have he : Coalgebra.counit (R := ℂ) signIntegral = 1 := by
    rw [signIntegral, map_smul, Hopf.counit_groupSum]
    norm_num
  exact isBracketInput_integral
    (isTriplet_characterPairing (isBicharacter_pairChar c 0) (isBicharacter_pairChar c 1)
      (isBicharacter_pairChar c 2)) hi he hi he hi he

/-- The contraction with the sign on a pair of colours is `2 ^ k c / 2 ^ g`. -/
theorem contraction_signPair_eq (T : Trisection.Diagram) {D : Trisection.Code T.genus}
    (hD : Trisection.IsCode T D) (c : Fin 3) :
    D.stateSum (characterPairing (pairChar c 0)) (characterPairing (pairChar c 1))
        (characterPairing (pairChar c 2)) signIntegral signIntegral signIntegral =
      ((2 : ℂ) ^ T.genus)⁻¹ * 2 ^ T.k c := by
  rw [contraction_signPair T hD c, pairKernel_eq]
  norm_num

end HandleCalculus

end
