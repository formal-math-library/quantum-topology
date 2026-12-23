import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.DiffeomorphicTriples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DualStep
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EmptyPresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.IsotopyComparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Meridians
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.PresentationRead
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistComparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwoPresentations

/-!
# The surgery formula of the invariant of compatible triples

The formula holds for every surgery of the sphere, so two readings of a triple have one normalised
value and a triple has at most one value of the invariant.

## Main results

* `Canon.SphereSurgery.hasFormula`
* `Canon.ColouredTriple.normalizedValue_eq_of_isReadBy`
* `Canon.ColouredTriple.IsCGPInvariant.unique`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The degree of a Kirby colour is not integral. -/
lemma UnrolledWeightModule.ne_intCast_of_isKirbyColour {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {Ω : UnrolledWeightModule r →₀ ℂ} (h : IsKirbyColour r g Ω) (m : ℤ) :
    g ≠ QuotientAddGroup.mk (m : ℂ) := by
  obtain ⟨α, hα, rfl, -⟩ := h
  intro e
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 e)
  refine hα (m - 2 * k) ?_
  rw [zsmul_eq_mul] at hk
  push_cast
  linear_combination hk

/-- A loop of integral degree beside a graph with a projective strand is seen by a phase. -/
theorem SpaceRibbonGraph.hasLoopPhases (hr : ¬ 4 ∣ r) : SpaceRibbonGraph.HasLoopPhases r := by
  intro R hR θ hθ U hU hd i₀ γ hγ z hz
  refine SpaceRibbonGraph.value_withLoops_sub_eq hd
    (fun V a h => R.sum_mul_value_withLoops_eq_zero U.toFramedLink hd hR hU V a h) ?_ ?_
  · simpa using R.value_withLoops_lineModule hR θ hθ U hU hd i₀ γ hγ z hz hr 0 (by simp)
  · rw [R.value_withLoops_lineModule hR θ hθ U hU hd i₀ γ hγ z hz hr 2 (even_two.mul_left _),
      show ((-1 : ℂ) ^ ((2 : ℤ) * ((r : ℤ) - 1))) = 1 from
      Even.neg_one_zpow (even_two.mul_right _), one_mul]
    congr 2
    push_cast
    ring

/-- The surgery formula holds for every surgery of the sphere. -/
theorem SphereSurgery.hasFormula (hr : ¬ 4 ∣ r) (P : SphereSurgery) : P.HasFormula r :=
  SphereSurgery.hasFormula_of_compares_steps (SpaceRibbonGraph.hasLoopPhases hr)
    (fun h => SphereSurgery.compares_of_isIsotopyStep h)
    (fun h => SphereSurgery.exists_compares_of_isUnitCircleStep hr h) P

namespace ColouredTriple

/-- Two readings of a compatible triple with Kirby colours have one normalised value. -/
theorem normalizedValue_eq_of_isReadBy (hr : ¬ 4 ∣ r) {X : ColouredTriple r} (hX : X.IsCompatible)
    {L L' : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → X.manifold.carrier} {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier}
    {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → X.manifold.carrier}
    {σ' : Fin L'.numComponents → ℝ × ℂ → X.manifold.carrier} {G G' : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g' : Fin L'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (hτ' : L'.toLink.HasTubeFramings τ' L'.framingNumber)
    (hg' : L'.toLink.IsSurgeryGluing X.manifold.orientation τ' ψ' σ') (hR' : X.IsReadBy L' ψ' G' g')
    (hgen : ∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ))
    (hgen' : ∀ i (m : ℤ), g' i ≠ QuotientAddGroup.mk (m : ℂ))
    (hP : L.numComponents = 0 → G.HasProjectiveStrand)
    (hP' : L'.numComponents = 0 → G'.HasProjectiveStrand)
    {Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    {Ω' : Fin L'.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) (hΩ' : ∀ i, IsKirbyColour r (g' i) (Ω' i)) :
    L.normalizedValue r (G.valueWithLoops L.toFramedLink Ω) =
      L'.normalizedValue r (G'.valueWithLoops L'.toFramedLink Ω') := by
  have hF := SphereSurgery.hasFormula hr
  by_cases h0 : L.numComponents = 0
  · exact (normalizedValue_eq_value_of_empty hF hr hX hτ hg hR hτ hg hR h0 (hP h0) hgen Ω hΩ).trans
      (normalizedValue_eq_value_of_empty hF hr hX hτ hg hR hτ' hg' hR' h0 (hP h0) hgen' Ω' hΩ').symm
  by_cases h0' : L'.numComponents = 0
  · exact (normalizedValue_eq_value_of_empty hF hr hX hτ' hg' hR' hτ hg hR h0' (hP' h0') hgen Ω
      hΩ).trans (normalizedValue_eq_value_of_empty hF hr hX hτ' hg' hR' hτ' hg' hR' h0' (hP' h0')
        hgen' Ω' hΩ').symm
  refine normalizedValue_valueWithLoops_eq hr hX hτ hg hR hτ' hg' hR' h0' Ω hΩ Ω' hΩ'
    fun ψ₁ τ₁ σ₁ P e hτ₁ hpos hg₁ hR₁ hcurve hfr hcoreK hcore' hext hdP hcP b hb K eK hK hd hdK =>
      sum_value_eq_of_dualSurgery
        (SpaceRibbonGraph.hasLoopPhases hr) hF hX hτ₁ hpos hg₁ hR₁ hg' hR' P e hcurve
        hfr hcoreK hcore' hext hdP hcP h0 h0' hgen b hb Ω' hΩ' K eK hK hd hdK

/-- A triple has one value of the invariant. -/
theorem IsCGPInvariant.unique {X : ColouredTriple r} {x x' : ℂ}
    (h : X.IsCGPInvariant x) (h' : X.IsCGPInvariant x') : x = x' := by
  obtain ⟨hX, hr, D, g, L, Ω, y, hP, hC, hy, rfl⟩ := h
  obtain ⟨-, -, D', g', L', Ω', y', hP', hC', hy', rfl⟩ := h'
  obtain ⟨num, G, τ, ψ, σ, hτ, hg, hR, hproj, hval⟩ := SurgeryRibbonDiagram.exists_read hP
  obtain ⟨num', G', τ', ψ', σ', hτ', hg', hR', hproj', hval'⟩ :=
    SurgeryRibbonDiagram.exists_read hP'
  rw [← hval Ω y hy, ← hval' Ω' y' hy']
  refine normalizedValue_eq_of_isReadBy hr hX hτ hg hR hτ' hg' hR'
    (fun i => ne_intCast_of_isKirbyColour (hy.1 (num i)))
    (fun i => ne_intCast_of_isKirbyColour (hy'.1 (num' i))) (fun h0 => ?_) (fun h0 => ?_)
    (fun i => hy.1 _) fun i => hy'.1 _
  · rcases hC.2 with ⟨hne, -⟩ | ⟨-, hE⟩
    exacts [absurd (Fin.equiv_iff_eq.1 ⟨num.symm⟩ ▸ h0) hne, hproj hE]
  · rcases hC'.2 with ⟨hne, -⟩ | ⟨-, hE⟩
    exacts [absurd (Fin.equiv_iff_eq.1 ⟨num'.symm⟩ ▸ h0) hne, hproj' hE]

end ColouredTriple

end Canon

end
