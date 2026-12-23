import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryFormula
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# Proof of the surgery formula for the invariant of compatible triples
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open UnrolledWeightModule

/-- The normalising constants, the existence of a value and its uniqueness on a diffeomorphism
class, for `r` not divisible by `4`.

Route: `N` is Theorem 4.7 of Costantino–Geer–Patureau for the weight modules. The value `F'` of a
coloured closed graph and its invariance: `SpaceRibbonGraph.exists_hasValue`,
`SpaceRibbonGraph.HasValue.unique`, from `isModifiedTrace_projectiveTrace`. Lemma
5.10, the two constants and the blow-up: `deltaPlus_ne_zero`, `deltaMinus_ne_zero`,
`sum_encircled_of_isKirbyColour`, `SpaceRibbonGraph.valueWithLoops_blowUp`. Independence of the
lifts of the degrees: `SpaceRibbonGraph.valueWithLoops_eq_of_isKirbyColour`.
Departures: the calculus for links with graphs (Theorems 5.1, 5.2), the handle slides of Lemma
5.9 and the admissible detour through Theorem 4.10 are not used. Every surgery of the sphere onto
itself is reduced to the empty link by isotopies and full twists about unit circles
(`SphereSurgery.induction_on_steps`), a step preserving the formula after an auxiliary knot has
made the degrees generic and its colour has tended to two integral ones
(`SphereSurgery.hasFormula`, `SpaceRibbonGraph.hasLoopPhases`). Two presentations of one triple
are compared across their dual surgery of the sphere, whose new cores are then deleted
(`ColouredTriple.exists_dualSurgery`, `ColouredTriple.sum_value_eq_of_dualSurgery`,
`SpaceRibbonGraph.valueWithLoops_deletion`, `ColouredTriple.normalizedValue_eq_of_isReadBy`); a
diffeomorphism carries a presentation to one (`SurgeryRibbonDiagram.Presents.of_isDiffeomorphic`).
-/
theorem cgpInvariant_surgery_formula_proved (r : ℕ) [r.AtLeastTwo] (hr : ¬ 4 ∣ r) :
    (deltaPlus r ≠ 0 ∧ deltaMinus r ≠ 0 ∧
      ∀ (a : ℂ), (∀ n : ℤ, a ≠ n) → ∀ Ω : UnrolledWeightModule r →₀ ℂ,
        IsKirbyColour r (QuotientAddGroup.mk (a + r - 1)) Ω →
          encircledPlus Ω (highestWeightModule r a) =
              deltaPlus r • 𝟙 (highestWeightModule r a) ∧
            encircledMinus Ω (highestWeightModule r a) =
              deltaMinus r • 𝟙 (highestWeightModule r a)) ∧
    (∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsCompatible →
      ∀ (D : SurgeryRibbonDiagram r) (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (L : SpatialFramedLink), D.Presents X g L → D.IsComputable X g →
        ∀ Ω : Fin D.numSurgery → UnrolledWeightModule r →₀ ℂ,
          (∀ i, IsKirbyColour r (g i) (Ω i)) → ∃ y : ℂ,
            D.IsKirbyColouredValue g Ω y ∧
              X.IsCGPInvariant (y / (deltaPlus r ^ L.sigmaPos * deltaMinus r ^ L.sigmaNeg))) ∧
    (∀ X : ColouredTriple r, ConnectedSpace X.manifold.carrier →
      ∀ x x' : ℂ, X.IsCGPInvariant x → X.IsCGPInvariant x' → x = x') ∧
    ∀ X X' : ColouredTriple r, ConnectedSpace X.manifold.carrier → X.IsDiffeomorphic X' →
      ∀ x x' : ℂ, X.IsCGPInvariant x → X'.IsCGPInvariant x' → x = x' :=
  ⟨⟨deltaPlus_ne_zero hr, deltaMinus_ne_zero hr, fun a ha Ω hΩ =>
      sum_encircled_of_isKirbyColour a ha Ω hΩ⟩,
    fun X _ hX D g L hP hC Ω hΩ => exists_isCGPInvariant_of_presents hr X hX D g L hP hC Ω hΩ,
    fun _ _ _ _ h h' => h.unique h',
    fun _ _ _ hd _ _ h h' => (h.of_isDiffeomorphic hd h'.1).unique h'⟩

end Canon

end
