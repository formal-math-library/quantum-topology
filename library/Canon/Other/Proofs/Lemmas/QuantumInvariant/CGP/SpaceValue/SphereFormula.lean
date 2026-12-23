import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComparisonFormula
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Position
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Steps

/-!
# The surgery formula on the sphere

Every surgery of the sphere onto itself is reached from the empty link by steps along which two
surgeries compare, and on the empty link the formula is the invariance of values under
diffeomorphisms of the sphere.

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_of_numComponents_eq_zero`
* `Canon.SphereSurgery.hasFormula_of_compares_steps`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- Adding loops of a link without components changes nothing up to isotopy. -/
lemma isIsotopic_withLoops_of_numComponents_eq_zero (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.numComponents = 0)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image) :
    G.IsIsotopic (G.withLoops L c hd) := by
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  refine ⟨(finCongr (show G.1.numLoops = L.numComponents + G.1.numLoops by rw [hL, zero_add])),
    (finCongr (Nat.zero_add _)).symm, (finCongr (Nat.zero_add _)).symm,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append c G.1.loopColour _ = _
    refine (congrArg _ (Fin.ext ?_)).trans (Fin.append_right c G.1.loopColour i)
    show (i : ℕ) = L.numComponents + i
    omega
  · show Sum.elim _ G.1.edgeColour (finSumFinEquiv.symm _) = _
    exact (EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)
  · show Sum.elim _ G.1.label (finSumFinEquiv.symm _) = _
    exact (EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)
  · show Fin.append L.band G.1.loop _ t = _
    refine congrFun ((congrArg _ (Fin.ext ?_)).trans (Fin.append_right L.band G.1.loop i)) t
    show (i : ℕ) = L.numComponents + i
    omega
  · show Sum.elim _ G.1.edge (finSumFinEquiv.symm _) t = _
    exact congrFun ((EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)) t
  · show Sum.elim _ G.1.coupon (finSumFinEquiv.symm _) p = _
    exact congrFun ((EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ _).trans
      (EmbeddedRibbonGraph.append_zero_add _ _ i)) p

/-- Without loops the value is that of the graph. -/
lemma valueWithLoops_of_numComponents_eq_zero (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.numComponents = 0)
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L Ω = G.value := by
  classical
  have hE : IsEmpty (Fin L.numComponents) := by rw [hL]; infer_instance
  have hd : Disjoint L.image G.1.image := by simp [FramedLink.image, FramedLink.support]
  rw [valueWithLoops, dif_pos hd, Fintype.piFinset_of_isEmpty, Fintype.sum_unique,
    Finset.prod_of_isEmpty, one_mul]
  exact (value_eq_value_of_isIsotopic
    (G.isIsotopic_withLoops_of_numComponents_eq_zero L hL _ hd)).symm

end SpaceRibbonGraph

namespace SphereSurgery

/-- The surgery formula on the empty link. -/
lemma hasFormula_of_numComponents_eq_zero (P : SphereSurgery) (h : P.link.numComponents = 0) :
    P.HasFormula r := by
  intro G G' θ g Ω _ hR _ _ _
  obtain ⟨D, hD, hDe⟩ := P.isGluedBy.exists_diffeomorph_of_numComponents_eq_zero h
  have hc : EmbeddedRibbonGraph.IsCarriedBy (D ∘ toSphereThree) G.1 G'.inSphere :=
    hDe ▸ hR.carried
  have hiso := SpaceRibbonGraph.isIsotopic_of_isCarriedBy_sphere D hD
    (hc.map_source contMDiff_toSphereThree toSphereThree_injective
      mfderiv_toSphereThree_injective fun x _ => D.mdifferentiable (by simp) _)
  have hp : P.link.sigmaPos = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  have hn : P.link.sigmaNeg = 0 := Nat.le_zero.1 ((sigPos_le_finrank _).trans (by simp [h]))
  refine (SpaceRibbonGraph.valueWithLoops_of_numComponents_eq_zero G _ h _).trans ?_
  rw [SpaceRibbonGraph.value_eq_value_of_isIsotopic hiso, hp, hn]
  simp

/-- The formula holds for every surgery of the sphere if surgeries joined by a step compare. -/
theorem hasFormula_of_compares_steps (hsub : SpaceRibbonGraph.HasLoopPhases r)
    (hmotion : ∀ {A B : SphereSurgery}, A.link.IsIsotopyStep A.glue B.link B.glue →
      A.Compares B r 1 ∧ B.Compares A r 1 ∧ A.normalisation r = B.normalisation r)
    (hcircle : ∀ {A B : SphereSurgery}, A.link.IsUnitCircleStep A.glue B.link B.glue →
      ∃ c : ℂ, c ≠ 0 ∧ A.Compares B r c ∧ B.Compares A r c⁻¹ ∧
        c * B.normalisation r = A.normalisation r)
    (P : SphereSurgery) : P.HasFormula r := by
  refine induction_on_steps (fun P h => P.hasFormula_of_numComponents_eq_zero h) ?_ ?_ P
  · intro A B h hB
    by_cases h0 : A.link.numComponents = 0
    · exact A.hasFormula_of_numComponents_eq_zero h0
    obtain ⟨hAB, -, hn⟩ := hmotion h
    exact HasFormula.of_compares hsub hAB h0 (by rw [one_mul, hn]) hB
  · intro A B h
    obtain ⟨c, hc0, hAB, hBA, hn⟩ := hcircle h
    refine ⟨fun hA => ?_, fun hB => ?_⟩
    · by_cases h0 : B.link.numComponents = 0
      · exact B.hasFormula_of_numComponents_eq_zero h0
      exact HasFormula.of_compares hsub hBA h0 (by rw [← hn, inv_mul_cancel_left₀ hc0]) hA
    · obtain ⟨e, ε, -⟩ := h
      exact HasFormula.of_compares hsub hAB (fun h0 => by
        have := Fintype.card_congr e
        simp [h0] at this) hn hB

end SphereSurgery

end Canon

end
