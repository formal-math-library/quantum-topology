import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.MiddleLinear
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMapColours

/-!
# The value of a graph at a line of a drawing

Where a line of a drawing with changed colours meets a projective colour, the value of the graph
is the trace of the two halves, evaluated for the composed colours.

## Main results

* `Canon.SpaceRibbonGraph.value_eq_trace`
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule SlicedTangle RenormalizedInvariant ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

private lemma trace_conj {P Q U : UnrolledWeightModule r} (e : P = Q)
    (hP : rightIdealGeneratedBy (idealGenerator r) P)
    (hQ : rightIdealGeneratedBy (idealGenerator r) Q) (f : Q ⟶ U) (g : U ⟶ Q) (a : P ⟶ U)
    (b : U ⟶ P) (ha : a = eqToHom e ≫ f) (hb : b = g ≫ eqToHom e.symm) :
    typicalTrace r Q hQ (f ≫ g) = typicalTrace r P hP (a ≫ b) := by
  subst e ha hb
  simp

/-- A drawing of a closed graph has a line through every colour of a slice. -/
lemma SlicedTangle.exists_line_of_end {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} (d : SlicedTangle κ Coupon [] [])
    {x : Slice κ Coupon} (hx : x ∈ d.slices) {a : TangleEnd κ} (ha : a ∈ x.src ++ x.tgt) :
    ∃ (s : List (TangleEnd κ)) (p q : List (Slice κ Coupon)), IsPath [] p s ∧ IsPath s q [] ∧
      d.slices = p ++ q ∧ a ∈ s := by
  obtain ⟨u, w, e⟩ := List.append_of_mem hx
  obtain ⟨t, hu, hxw⟩ := isPath_append_iff.1 (e ▸ d.isPath : IsPath [] (u ++ x :: w) [])
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨t, u, x :: w, hu, hxw, e, hxw.1 ▸ ha⟩
  · exact ⟨x.tgt, u ++ [x], w, hu.append ⟨hxw.1, rfl⟩, hxw.2, by simp [e], ha⟩

/-- A mapped line with a projective colour stands for a module of the ideal. -/
theorem generated_endsObject_comp {κ : Type*} {σ : κ → UnrolledWeightModule r}
    {s : List (TangleEnd κ)} (hs : ∃ a ∈ s, Projective (σ a.1)) :
    rightIdealGeneratedBy (idealGenerator r) (endsObject
      ((id : _ → UnrolledWeightModule r) ∘ σ) s) := by
  obtain ⟨a, ha, hP⟩ := hs
  rw [← endsObject_map_comp]
  exact (isObjectIdeal_rightIdealGeneratedBy _).endsObject_mem
    ⟨_, List.mem_map_of_mem ha, generated_of_projective (σ a.1)⟩

namespace SpaceRibbonGraph

/-- **The value of a graph is the trace at a line of a drawing with changed colours.** -/
theorem value_eq_trace {G G' : SpaceRibbonGraph r} (hG : G.IsIsotopic G')
    {d : ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    {σ : UnrolledWeightModule r → UnrolledWeightModule r}
    {g : ∀ {a b : List (TangleEnd (UnrolledWeightModule r))},
      CouponColour (UnrolledWeightModule r) a b →
      CouponColour (UnrolledWeightModule r) (a.map (Prod.map σ _root_.id))
        (b.map (Prod.map σ _root_.id))}
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1) (d.mapColours σ g))
    {s : List (TangleEnd (UnrolledWeightModule r))}
    {p q : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hp : IsPath [] p s) (hq : IsPath s q []) (e : d.slices = p ++ q)
    (hs : ∃ a ∈ s, Projective (σ a.1))
    (hS : rightIdealGeneratedBy (idealGenerator r)
      (endsObject ((_root_.id : _ → UnrolledWeightModule r) ∘ σ) s)) :
    G.value = typicalTrace r _ hS
      (evalPath (_root_.id ∘ σ) (pullCoupon _root_.id σ couponColour g) q hq ≫
        evalPath (_root_.id ∘ σ) (pullCoupon _root_.id σ couponColour g) p hp) := by
  obtain ⟨a, ha, hP⟩ := hs
  have hsm : ∃ c ∈ s.map (Prod.map σ _root_.id), rightIdealGeneratedBy (idealGenerator r) c.1 :=
    ⟨_, List.mem_map_of_mem ha, generated_of_projective (σ a.1)⟩
  have hedge : HasEdgeColouredIn (d.mapColours σ g) fun P => Projective P := by
    rcases IsPath.eq_or_exists_tgt hp with rfl | ⟨z, hz, rfl⟩
    · simp at ha
    · refine ⟨_, List.mem_map_of_mem (e ▸ List.mem_append_left q hz), Prod.map σ _root_.id a, ?_,
      hP⟩
      rw [Slice.tgt_mapColours]
      exact List.mem_append_right _ (List.mem_map_of_mem ha)
  obtain ⟨x, hx⟩ := exists_isProjectiveRenormalizedValue _ hedge
  have hval : G.HasValue x := ⟨G', _, hG, hd, hx⟩
  have hvalue : G.value = x := hval.value_eq
  have hq' : IsPath (s.map (Prod.map σ _root_.id)) (q.map (Slice.mapColours σ g)) [] :=
    hq.mapColours σ g
  have hp' : IsPath [] (p.map (Slice.mapColours σ g)) (s.map (Prod.map σ _root_.id)) :=
    hp.mapColours σ g
  refine hvalue.trans ((isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue hx)
    ⟨_, _, _, hp', hq', (isObjectIdeal_rightIdealGeneratedBy _).endsObject_mem hsm,
      (congrArg (List.map (Slice.mapColours σ g)) e).trans List.map_append, hsm, rfl⟩).trans ?_)
  refine trace_conj (endsObject_map_comp _ σ s).symm hS _ _ _ _ _ ?_ ?_
  · exact (evalPath_mapColours _ σ couponColour g hq).trans
      (congrArg (CategoryStruct.comp _) ((congrArg (CategoryStruct.comp _) (eqToHom_refl _ _)).trans
        (Category.comp_id _)))
  · exact (evalPath_mapColours _ σ couponColour g hp).trans
      ((congrArg (fun f => CategoryStruct.comp f _) (eqToHom_refl _ _)).trans (Category.id_comp _))

end SpaceRibbonGraph

end Canon

end
