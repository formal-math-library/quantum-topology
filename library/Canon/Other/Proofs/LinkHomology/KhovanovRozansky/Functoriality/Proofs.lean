import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Existence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.ColumnStepMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Functoriality
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Windows
import Canon.Other.Proofs.Knot.Cobordism.Composition
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# Proof that Khovanov–Rozansky homology is a functor up to non-zero factors
-/

namespace Canon.LinkHomology.KhovanovRozansky

open LinkDiagram

/-- Khovanov–Rozansky `sl(n)` homology is a functor on oriented links and cobordisms up to
non-zero rational factors.

Route: the maps of Reidemeister moves and Morse steps are `exists_isStepMap`. That the maps
between the complexes of two tangles are one line, which the published proof gets from the
invertibility of tangles without closed components, is `HasGenerator` with
`HasGenerator.moveEquiv`, `HasGenerator.stripStep`, `hasGenerator_descendingArcs` and, for a
saddle, `hasGenerator_of_saddle`; locality in a disc is read through cuts of diagrams
(`OuterPicture.Grouping.IsRegrouped.exists_carriesMap`). Departure: neither the list of movie
moves of Carter and Saito nor a computation for a single clip is used. A map of a cobordism is
read as a value on small columns (`isLawful_columnRule`, `isStableValue_stepClass`,
`LinkCobordism.IsFine.columnsAbsorb_columnRule`); isotopic cobordisms are joined by fine surfaces
that change in one window at a time (`LinkCobordism.exists_fine_chain`), and such a step keeps
the value (`LinkCobordism.eq_of_windowStep_columnRule`). -/
theorem khovanovRozanskyHomology_functorial_proved (n : ℕ) (hn : 0 < n) :
    (∀ L : Link, ∃ D : LinkDiagram, D.Represents L) ∧
    (∀ (L : Link) (D D' : LinkDiagram) (V : D.Drawing L) (V' : D'.Drawing L)
      (e : D.Relabelling D'), V.IsMatched V' e.crossing e.circle →
      (∃ ρ, IsStepMap n (.relabel e) ρ ∧ ∀ i j, Function.Bijective (ρ i j j)) ∧
      ∀ ρ ρ', IsStepMap n (.relabel e) ρ → IsStepMap n (.relabel e) ρ' →
        ∃ a : ℚ, a ≠ 0 ∧ ρ' = a • ρ) ∧
    (∀ (L₀ L₁ : Link) (S : LinkCobordism L₀ L₁),
      (∀ J : S.Representation, ∃ ψ, IsMovieMap n J.movie ψ) ∧
      ∀ (D₀ D₁ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁),
        (∃ φ, IsCobordismMap n S V₀ V₁ φ) ∧
        ∀ φ, IsCobordismMap n S V₀ V₁ φ →
          φ.degree = (1 - (n : ℤ)) * eulerCharacteristic S.carrier ∧
          ∀ φ', IsCobordismMap n S V₀ V₁ φ' → ∃ a : ℚ, a ≠ 0 ∧ φ' = a • φ) ∧
    (∀ (L : Link) (S : LinkCobordism L L), S.IsCylinder →
      ∀ (D : LinkDiagram) (V : D.Drawing L) (φ : GradedMap n D D),
        IsCobordismMap n S V V φ → ∃ a : ℚ, a ≠ 0 ∧ φ = a • GradedMap.id n D) ∧
    ∀ (L₀ L₁ L₂ : Link) (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂)
      (T : LinkCobordism L₀ L₂), S.IsComposite S' T →
      ∀ (D₀ D₁ D₂ : LinkDiagram) (V₀ : D₀.Drawing L₀) (V₁ : D₁.Drawing L₁) (V₂ : D₂.Drawing L₂)
        (φ : GradedMap n D₀ D₁) (φ' : GradedMap n D₁ D₂) (χ : GradedMap n D₀ D₂),
        IsCobordismMap n S V₀ V₁ φ → IsCobordismMap n S' V₁ V₂ φ' →
          IsCobordismMap n T V₀ V₂ χ →
          ∃ a : ℚ, a ≠ 0 ∧ χ = a • GradedMap.comp φ φ' :=
  functorial_of_local (columnRule n) (isLawful_columnRule hn)
    (fun _ _ _ _ _ _ _ _ _ _ _ step _ _ _ _ _ => exists_isStepMap hn step)
    (fun _ _ _ hG => hG.hasSmallValues_columnRule hn)
    (fun _ _ _ hG => hG.columnsAbsorb_columnRule hn)
    (LinkCobordism.eq_of_windowStep_columnRule hn)
    (fun _ _ T _ _ _ _ _ _ V V' step χ hab hsub hL hL' hstep hχ =>
      isStableValue_stepClass hn T V V' step χ hab hsub hL hL' hstep hχ)

end Canon.LinkHomology.KhovanovRozansky
