import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderConwayIdentity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledLinkInvariant
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LoopLink
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo

/-!
# The invariant at `r = 2` of a closed manifold by the Alexander–Conway function

A framed link is isotopic to a drawing of a numbered diagram, and values of isotopic drawn graphs
are equal. So the renormalised value of a depicted link at typical colours is that of a numbered
diagram, which the Alexander–Conway function gives.

## Main results

* `Canon.SurgeryRibbonDiagram.Depicts.exists_isAlexanderConwayFunction`
* `Canon.ColouredTriple.IsRenormalizedTwo.exists_closedFormula`
-/

noncomputable section

open CategoryTheory Set Complex
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule

/-- A typical renormalised value is a projective one. -/
theorem UnrolledWeightModule.IsTypicalRenormalizedValue.isProjectiveRenormalizedValue {r : ℕ}
    [r.AtLeastTwo] {K : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {x : ℂ}
    (h : IsTypicalRenormalizedValue r K x) : IsProjectiveRenormalizedValue r K x := by
  obtain ⟨α, hα, V, ⟨e⟩, T, c, hT, hc, rfl⟩ := h
  refine ⟨projectiveTrace r, isModifiedTrace_projectiveTrace,
    fun β hβ h => projectiveTrace_highestWeightModule hβ h, V, projective_of_iso_typical hα e, T,
    hT, ?_⟩
  rw [hc, map_smul, smul_eq_mul, mul_comm]
  exact congrArg (c * ·) (typicalTrace_of_iso hα e _).symm

/-- A graph with no loop, arc or coupon covers nothing. -/
theorem EmbeddedRibbonGraph.image_eq_empty_of_pieces {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : T.numLoops = 0 ∧ T.numEdges = 0 ∧ T.numCoupons = 0) : T.image = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hp
  rcases hp with ⟨e | e, -⟩ | ⟨c, -⟩
  exacts [(Fin.cast h.1 e).elim0, (Fin.cast h.2.1 e).elim0, (Fin.cast h.2.2 c).elim0]

private def noBox {κ : Type*} (f : κ → UnrolledWeightModule 2) {s t : List (TangleEnd κ)}
    (box : SlicedTangle.NoCoupon κ s t) :
    CouponColour (UnrolledWeightModule 2) (s.map (Prod.map f _root_.id))
      (t.map (Prod.map f _root_.id)) :=
  nomatch box

private theorem mapColours_eq_colourStrands {κ : Type*} (f : κ → UnrolledWeightModule 2)
    (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) :
    (d.mapColours f (noBox f) : ClosedRibbonGraphDiagram (UnrolledWeightModule 2)) =
        d.colourStrands f := by
  refine SlicedTangle.ext (List.map_congr_left fun x _ => ?_)
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => rfl

namespace SurgeryRibbonDiagram.Depicts

variable {D : SurgeryRibbonDiagram 2} {L : SpatialFramedLink}
  {num : Fin L.numComponents ≃ Fin D.numSurgery}
  {T : EmbeddedRibbonGraph (UnrolledWeightModule 2) (CouponColour (UnrolledWeightModule 2))
    (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- **The value of a depicted link with an empty graph** at colours `V (a + 1)`, none of the `a`
an even integer, by an Alexander–Conway function of the link. -/
theorem exists_isAlexanderConwayFunction (h : D.Depicts L num T)
    (hT : T.numLoops = 0 ∧ T.numEdges = 0 ∧ T.numCoupons = 0) (hn : L.numComponents ≠ 0) :
    ∃ f : (Fin L.numComponents → ℂ) → ℂ, L.toLink.IsAlexanderConwayFunction f ∧
      (∀ v, f (-v) = (-1) ^ L.numComponents * f v) ∧
      ∀ a : Fin L.numComponents → ℂ, (∀ i, ∀ j : ℤ, a i ≠ 2 * j) → ∀ x : ℂ,
        IsProjectiveRenormalizedValue 2
            (D.colour fun j => highestWeightModule 2 (a (num.symm j) + 1)) x →
        x = -2 * I * f (fun j => π * I / 2 * (1 - (a j + 1))) *
          exp (π * I / 2 * ∑ i, ∑ j,
            ((a i + 1) * (a j + 1) - 1) / 2 * (L.linkingMatrix i j : ℂ)) := by
  obtain ⟨f, hf, -, hval⟩ := exists_isAlexanderConwayFunction_renormalizedValue L hn
  refine ⟨f, hf, hf.apply_neg, fun a ha x hx => ?_⟩
  have hα : ∀ i, ∀ m : ℤ, a i + 1 ≠ 2 * m + 1 := fun i m e => ha i m (add_right_cancel e)
  obtain ⟨G, d, hiso, hd, hnum⟩ := L.exists_isIsotopic_isDrawing_isNumberedDiagram
  obtain ⟨y, hy⟩ := exists_isTypicalRenormalizedValue_two (φ := L.framing) (hφ := L.isFraming) hn
    hnum hα
  obtain rfl : x = y := by
    let c : Fin L.numComponents → UnrolledWeightModule 2 :=
      fun i => highestWeightModule 2 (a i + 1)
    have hdisj : Disjoint L.toFramedLink.image T.image := by
      rw [T.image_eq_empty_of_pieces hT]
      exact disjoint_empty _
    refine (h.hasValue_withLoops c hx hdisj).unique
      ⟨G.substitute c (noBox c), d.colourStrands c, ?_, ?_, hy.isProjectiveRenormalizedValue⟩
    · refine .trans _ _ _ (.symm _ _ (.rel _ _
        (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_))) hiso.substitute
      refine ⟨finCongr (show L.numComponents = L.numComponents + T.numLoops by rw [hT.1]; rfl),
        finCongr (show 0 = 0 + T.numEdges by rw [hT.2.1]),
        finCongr (show 0 = 0 + T.numCoupons by rw [hT.2.2]), fun i => ?_, fun i => i.elim0,
        fun i => i.elim0, fun i t => ?_, fun i => i.elim0, fun i => i.elim0⟩
      · exact Fin.append_left c T.loopColour i
      · exact congrFun (Fin.append_left L.toFramedLink.band T.loop i) t
    · rw [Skein.RibbonPicture.ofGraph_substitute, ← mapColours_eq_colourStrands]
      exact hd.mapColours
  exact (hval d hnum _ hα x).1 hy

end SurgeryRibbonDiagram.Depicts

namespace ColouredTriple

variable {N : ClosedOrientedManifold 3}
  {c : singularHomology 1 N.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {D : SurgeryRibbonDiagram 2} {g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {L : SpatialFramedLink} {z : ℂ}

/-- **The closed formula for the invariant at `r = 2`**: a value of a closed manifold with a class
is, on a presenting link with lifts `a` of the values of the class on the meridians, the
normalisation of the value that an Alexander–Conway function of the link gives. -/
theorem IsRenormalizedTwo.exists_closedFormula (h : (ofClosed N c).IsRenormalizedTwo D g L z) :
    ∃ (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → N.carrier) (σ : Fin L.numComponents → ℝ × ℂ → N.carrier)
      (a : Fin L.numComponents → ℂ) (f : (Fin L.numComponents → ℂ) → ℂ),
      L.toLink.HasTubeFramings τ L.framingNumber ∧
      L.toLink.IsSurgeryGluing N.orientation τ ψ σ ∧
      L.IsMeridianLift ψ c a ∧ (∀ i, ∀ j : ℤ, a i ≠ 2 * j) ∧
      L.toLink.IsAlexanderConwayFunction f ∧
      z = 1 / 2 * I ^ ((L.sigmaNeg : ℤ) - L.sigmaPos) *
        (∏ j, modifiedDim 2 (a j + 1) / 2) *
        (-2 * I * f (fun j => π * I / 2 * (1 - (a j + 1))) *
          exp (π * I / 2 * ∑ i, ∑ j,
            ((a i + 1) * (a j + 1) - 1) / 2 * (L.linkingMatrix i j : ℂ))) := by
  obtain ⟨-, ⟨num, T, τ, ψ, σ, hdep, hτ, hglue, hcar, hdeg⟩, hcond, a₀, x, ha₀, hx, hz⟩ := h
  obtain ⟨hne, hg⟩ := hcond.resolve_right fun hP => by
    obtain ⟨-, e | e, -⟩ := hP <;> exact e.elim0
  obtain ⟨eL, eE, eC, -⟩ := hcar
  have hT : T.numLoops = 0 ∧ T.numEdges = 0 ∧ T.numCoupons = 0 :=
    ⟨Fin.equiv_iff_eq.1 ⟨eL⟩, Fin.equiv_iff_eq.1 ⟨eE⟩, Fin.equiv_iff_eq.1 ⟨eC⟩⟩
  have hn : L.numComponents ≠ 0 := Fin.equiv_iff_eq.1 ⟨num⟩ ▸ hne
  have ha : ∀ i, ∀ j : ℤ, a₀ (num i) ≠ 2 * j := fun i j e => hg (num i) (by
    rw [← ha₀, e, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨j, by simp [mul_comm]⟩)
  obtain ⟨f, hf, -, hval⟩ := hdep.exists_isAlexanderConwayFunction hT hn
  refine ⟨τ, ψ, σ, a₀ ∘ num, f, hτ, hglue, fun i γ γ' hγ hγ' => ?_, ha, hf, ?_⟩
  · -- the graph is empty, so the meridian misses it
    have himg : L.toLink.image ∪ T.image = L.toLink.image := by
      rw [T.image_eq_empty_of_pieces hT, union_empty]
    have hgr : (ofClosed (r := 2) N c).graph.image = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
      simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hp
      rcases hp with ⟨e | e, -⟩ | ⟨c, -⟩
      exacts [e.elim0, e.elim0, c.elim0]
    let v : C(↥(ofClosed (r := 2) N c).graph.imageᶜ, N.carrier) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let γ'' : C(Circle, ↥(ofClosed (r := 2) N c).graph.imageᶜ) :=
      ⟨fun w => ⟨γ' w, hgr.symm ▸ notMem_empty _⟩,
        γ'.continuous.subtype_mk fun w => hgr.symm ▸ notMem_empty (γ' w)⟩
    show QuotientAddGroup.mk (a₀ (num i)) = _
    rw [ha₀]
    have hd := hdeg i
    rw [himg] at hd
    rw [hd γ γ'' hγ hγ']
    show c (singularHomologyMap 1 v (loopHomologyClass γ'')) = _
    rw [singularHomologyMap_loopHomologyClass]
    rfl
  · rw [hz, hval _ ha x (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx)]
    congr 2
    exact (Fintype.prod_equiv num _ _ fun _ => rfl).symm

end ColouredTriple

end Canon
