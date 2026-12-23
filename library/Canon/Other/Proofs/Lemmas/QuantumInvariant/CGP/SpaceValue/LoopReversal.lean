import Canon.Other.Proofs.Lemmas.Knot.Framing.Negation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reversal

/-!
# Reversed components among the loops of a graph

Running some loops backwards with negated framing is, up to isotopy, the same as reversing the
components of the link they come from, since a framing is homotopic to its negative.

## Main results

* `Canon.SpaceRibbonGraph.withLoops_reverseComponents_isIsotopic`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Skein.RibbonExamples (Space framedPoint)

variable {r : ℕ} [r.AtLeastTwo]

/-- Reversing the loops of the chosen colours of a graph with a link added gives, up to isotopy,
the graph with the components of these colours reversed. -/
theorem SpaceRibbonGraph.withLoops_reverseComponents_isIsotopic (G : SpaceRibbonGraph r)
    (L : SpatialFramedLink) (s : UnrolledWeightModule r → Bool)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hG : ∀ e, s (G.1.strandColour e) = false)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents fun i => s (c i)).toFramedLink.image G.1.image) :
    ((G.withLoops L.toFramedLink c hd).reverseLoops s).IsIsotopic
      (G.withLoops (L.reverseComponents fun i => s (c i)).toFramedLink c hd') := by
  set K := L.reverseComponents fun i => s (c i)
  have hom : ∀ i, AreFramingsHomotopic (K.curve i) (K.framing i)
      (fun t => bif s (c i) then -K.framing i t else K.framing i t) := fun i => by
    cases s (c i)
    · exact (K.isFraming i).homotopic_refl
    · exact (K.isFraming i).homotopic_neg (K.smooth i) (K.periodic i) (K.deriv_ne_zero i)
  have hw : ∀ i, IsFraming (K.curve i)
      (fun t => bif s (c i) then -K.framing i t else K.framing i t) := fun i => by
    obtain ⟨F, -, hF, -, h1⟩ := hom i
    exact h1 ▸ hF 1
  have hd'' : Disjoint (⟨K.toLink, _, hw⟩ : SpatialFramedLink).toFramedLink.image G.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A G.1.image) ?_ hd'
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  refine Relation.EqvGen.trans _ _ _
    (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))
    (Relation.EqvGen.symm _ _ (G.withLoops_isIsotopic_of_framings K _ hw hom c hd' hd''))
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i t => ?_, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  show Fin.append _ G.1.loop i t =
    reversedBand (s (Fin.append c G.1.loopColour i)) (Fin.append L.toFramedLink.band G.1.loop i) t
  induction i using Fin.addCases with
  | left i =>
    erw [Fin.append_left, Fin.append_left, Fin.append_left]
    show framedPoint (if s (c i) then L.curve i (-t) else L.curve i t)
        (bif s (c i) then -(if s (c i) then L.framing i (-t) else L.framing i t) else
          if s (c i) then L.framing i (-t) else L.framing i t) = _
    cases s (c i) <;> rfl
  | right i =>
    erw [Fin.append_right, Fin.append_right, Fin.append_right]
    rw [show s (G.1.loopColour i) = false from hG (.inl i)]
    rfl

end Canon

end
