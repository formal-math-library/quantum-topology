/-
Labelled pins along given marks, with labels of arrows.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreHom
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedAlong

/-!
# Labelled pins along given marks, with labels of arrows

For a name of the marks of new objects, one map of the labelled pins to the cells of the change
of objects keeps pins and labels and reads the maps of the arrows between images of new objects.

## Main results

* `BraidedDualizability.FramedPart.exists_repointedAlongMap_arrows`: the map.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismProgram.Noncompact CobordismLow.DualLink
open CobordismGeneral.Algebras BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) {j : J}
  {o : (Q.obj j) _⦋0⦌ → levelPoint ((A.obj j).cells 1) 0}

/-- The labels of a map of the labelled pins for the arrows between the images of new objects:
they read the map of arrows at one place, over the pins of the arrows, with the two labels. -/
abbrev IsArrowLabels (θ : labelledPins o ⟶ ((repointed A g).obj j).cells 1)
    (q : Fin 2 → (Q.obj j) _⦋0⦌)
    (Λ : ((A.obj j).homSpace (markedEnd g j (q 0)) (markedEnd g j (q 1))).zeroSlice ⟶
      (labelledPins o).obj (op ⦋1⦌)) : Prop :=
  (∀ b, (repointedHom g j q).app (placeIndex n b) ≫
      (cellsLevel ((repointed A g).obj j) (op ⦋1⦌)).app b =
    Λ.app b ≫ (θ.app (op ⦋1⦌)).app b) ∧
  Λ ≫ (labelsToMarks o).app (op ⦋1⦌) =
    pinHom (A.obj j) (markedEnd g j (q 0)) (markedEnd g j (q 1)) ∧
  (∀ b, IsComponentInclusion (Λ.app b)) ∧
  ∀ b (e : (((labelledPins o).obj (op ⦋1⦌)).obj b) _⦋0⦌),
    e ∈ Set.range ((Λ.app b).app (op ⦋0⦌)) ↔ labelsOf e = q

/-- **Labelled pins along marks equal to those of the new objects, with labels of arrows.** -/
theorem exists_repointedAlongMap_arrows (ho : o = objectMark g j) :
    ∃ θ : labelledPins o ⟶ ((repointed A g).obj j).cells 1, (∀ a b : ℕ,
      (∀ y, repointedPin (n := n) (a := a) (b := b) (g := g)
          (((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y) =
        (((labelsToMarks o).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y) ∧
      (∀ y v, repointedObject (n := n) (a := a) (b := b) (g := g)
          (((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) y) v = labelsOf y v) ∧
      ((θ.app (op ⦋a⦌)).app (op ⦋b⦌) ≫ ((repointedι A g).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌)) =
        ((labelsToMarks o).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
          ((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)) ∧
      (∀ v, (θ.app (op ⦋a⦌)).app (op ⦋b⦌) ≫ repointedPinsMap v =
        ((labelsToMarks o).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
          pinsApp (op ⦋a⦌) (op ⦋b⦌) ≫ (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v)) ∧
      (∀ v, (θ.app (op ⦋a⦌)).app (op ⦋b⦌) ≫ repointedObjectMap v =
        ((labelsLeg o).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
          vertexPower.π (op ⦋a⦌) (discrete.obj ((Q.obj j) _⦋0⦌)) v ≫ discreteVertexMap id) ∧
      Function.Surjective (((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌))) ∧
      ∀ q, ∃ Λ, IsArrowLabels g θ q Λ := by
  subst ho
  refine ⟨repointedAlongMap g j, fun a b => ⟨repointedPin_repointedAlongMap g j,
    repointedObject_repointedAlongMap g j, repointedAlongMap_repointedι g j a b,
    repointedAlongMap_repointedPinsMap g j a b, repointedAlongMap_repointedObjectMap g j a b,
    fun z => exists_repointedAlongMap_eq z⟩, fun q => ⟨labelledHom g j q,
      repointedHom_comp_cellsLevel g j q, labelledHom_comp_labelsToMarks g j q,
      isComponentInclusion_labelledHom g j q, fun b e => ⟨?_, mem_range_labelledHom g j q e⟩⟩⟩
  rintro ⟨x, rfl⟩
  exact (congrArg (fun t => t.app (op ⦋0⦌) x) (hoPullback.map_snd _ _ _
    (congrArg (fun t => t.app b) (ends_comp_endsBack (A.obj j)))
    (congrArg (fun t => t.app b) (objPoints_comp_endsBack_labels g j q)))).trans
      (const_app_vertex _ _)

end BraidedDualizability.FramedPart

end
