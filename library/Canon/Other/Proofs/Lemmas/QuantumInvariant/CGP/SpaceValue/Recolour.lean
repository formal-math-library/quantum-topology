import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalModules
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourSubstitution
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# One graph for all colours of added loops

Loops with placeholder colours, distinct and different from all colours of a graph, turn into the
loops of any colours by one substitution, which keeps isotopy and drawings. So one drawing serves
all the colours of the loops.

## Main results

* `Canon.SpaceRibbonGraph.exists_placeholders`
* `Canon.SpaceRibbonGraph.substitute_withLoops_isIsotopic`
* `Canon.SpaceRibbonGraph.exists_isDrawing_substitute`
-/

noncomputable section

open CategoryTheory Function Set
open scoped Manifold ContDiff

namespace Canon

/-- The colour of a place of a coupon is the colour of the arc that ends there. -/
lemma EmbeddedRibbonGraph.exists_edgeColour_eq {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (T : EmbeddedRibbonGraph κ Coupon I M) (c : Fin T.numCoupons) {a : TangleEnd κ}
    (ha : a ∈ (T.label c).bottom ++ (T.label c).top) : ∃ i, T.edgeColour i = a.1 := by
  obtain ⟨p, rfl⟩ : ∃ p, (T.label c).portEnd p = a := by
    rcases List.mem_append.1 ha with h | h <;> obtain ⟨j, rfl⟩ := List.get_of_mem h
    exacts [⟨.inl j, rfl⟩, ⟨.inr j, rfl⟩]
  exact ⟨_, (T.attached _ _ c p (T.endpoint.apply_symm_apply (Sum.inl ⟨c, p⟩))).1⟩

namespace SpaceRibbonGraph

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- There are colours as many as wanted, distinct and different from those of the graph. -/
theorem exists_placeholders (G : SpaceRibbonGraph r) (m : ℕ) :
    ∃ c : Fin m → UnrolledWeightModule r, Function.Injective c ∧ ∀ i e, c i ≠ G.1.strandColour e :=
      by
  have : Infinite (UnrolledWeightModule r) :=
    Infinite.of_injective (highestWeightModule r) fun a b h =>
      eq_of_highestWeightModule_iso (eqToIso h)
  have hinf : (range G.1.strandColour)ᶜ.Infinite := (finite_range _).infinite_compl
  refine ⟨fun i => (hinf.natEmbedding _ i : UnrolledWeightModule r),
    fun i j h => Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h)), fun i e h => ?_⟩
  exact (hinf.natEmbedding _ i).2 ⟨e, h.symm⟩

variable (G : SpaceRibbonGraph r) {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {c : Fin L.numComponents → UnrolledWeightModule r} (hc : Function.Injective c)
  (hG : ∀ i e, c i ≠ G.1.strandColour e)

include hG in
/-- The substitution of the placeholders fixes the colours of the graph. -/
lemma extend_strandColour (c' : Fin L.numComponents → UnrolledWeightModule r) (e : G.1.Strand) :
    extend c c' id (G.1.strandColour e) = G.1.strandColour e :=
  extend_apply' _ _ _ fun ⟨i, hi⟩ => hG i e hi

include hG in
/-- The substitution of the placeholders fixes the colours of the places of the coupons. -/
lemma extend_port (c' : Fin L.numComponents → UnrolledWeightModule r) (j : Fin G.1.numCoupons)
    {a : TangleEnd (UnrolledWeightModule r)}
    (ha : a ∈ (G.1.label j).bottom ++ (G.1.label j).top) : extend c c' id a.1 = a.1 := by
  obtain ⟨i, hi⟩ := G.1.exists_edgeColour_eq j ha
  rw [← hi]
  exact G.extend_strandColour hG c' (.inr i)

include hc hG in
/-- **Substituting for the placeholders gives the loops of the given colours.** -/
theorem substitute_withLoops_isIsotopic (hd : Disjoint L.image G.1.image)
    (c' : Fin L.numComponents → UnrolledWeightModule r) :
    ((G.withLoops L c hd).substitute (extend c c' id)
      (substituteBox (extend c c' id))).IsIsotopic (G.withLoops L c' hd) := by
  refine Relation.EqvGen.symm _ _ (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => ?_, fun i => ?_, fun j => ?_,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩))
  · refine Fin.addCases (m := L.numComponents) (n := G.1.numLoops) (fun i => ?_) (fun i => ?_) i
    · show extend c c' id (Fin.append c G.1.loopColour (Fin.castAdd _ i)) =
        Fin.append c' G.1.loopColour (Fin.castAdd _ i)
      rw [Fin.append_left, Fin.append_left, hc.extend_apply]
    · show extend c c' id (Fin.append c G.1.loopColour (Fin.natAdd _ i)) =
        Fin.append c' G.1.loopColour (Fin.natAdd _ i)
      rw [Fin.append_right, Fin.append_right]
      exact G.extend_strandColour hG c' (.inl i)
  · show extend c c' id (Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm i)) =
      Sum.elim (fun i => i.elim0) G.1.edgeColour (finSumFinEquiv.symm i)
    rcases finSumFinEquiv.symm i with i | i
    · exact i.elim0
    · exact G.extend_strandColour hG c' (.inr i)
  · show CouponLabel.mapColours (extend c c' id) (substituteBox (extend c c' id))
        (Sum.elim (fun j => j.elim0) G.1.label (finSumFinEquiv.symm j)) =
      Sum.elim (fun j => j.elim0) G.1.label (finSumFinEquiv.symm j)
    rcases finSumFinEquiv.symm j with j | j
    · exact j.elim0
    · exact CouponLabel.mapColours_substituteBox _ fun a ha => G.extend_port hG c' j ha

include hc hG in
/-- **One drawing for all colours.** A drawing of an isotopic copy of the graph with placeholders
becomes, under the substitution, one for the graph with the given colours. -/
theorem exists_isDrawing_substitute (hd : Disjoint L.image G.1.image) {G' : SpaceRibbonGraph r}
    (hG' : (G.withLoops L c hd).IsIsotopic G')
    {d : ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    (hdraw : Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1) d)
    (c' : Fin L.numComponents → UnrolledWeightModule r) :
    ∃ G'' : SpaceRibbonGraph r, (G.withLoops L c' hd).IsIsotopic G'' ∧
      Skein.IsDrawing (Skein.RibbonPicture.ofGraph G''.1)
        (d.mapColours (extend c c' id) (substituteBox (extend c c' id))) := by
  refine ⟨G'.substitute (extend c c' id) (substituteBox (extend c c' id)),
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (G.substitute_withLoops_isIsotopic hc hG hd c'))
      (hG'.substitute (f := extend c c' id) (g := substituteBox (extend c c' id))), ?_⟩
  rw [Skein.RibbonPicture.ofGraph_substitute]
  exact hdraw.mapColours

end SpaceRibbonGraph

end Canon

end
