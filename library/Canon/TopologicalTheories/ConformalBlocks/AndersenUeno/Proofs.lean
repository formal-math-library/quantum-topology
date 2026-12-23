/-
The proof that the skein and the vacua modular functors of sl(N) at level K are isomorphic.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.Level
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Separates
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.Laws
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.SymmetricGlueing.ScaledHandles
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Statements
import Canon.TopologicalTheories.ConformalBlocks.Proofs.VacuaModularFunctor
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Isomorphism
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.VacuaExchange

/-!
# The skein and the vacua modular functor are isomorphic

Both functors have the same pants and the same half turns of boxes, so they agree in genus zero
up to scalars of the labels in the glueing isomorphisms, and genus zero decides a modular functor
whose loops separate the labels.  When both have symmetric glueing, the scalars are equal at dual
labels, and scaling the spaces takes them back.

## Main results

* `FarTopology.ConformalBlocks.exists_isomorphism_skein_vacua_proved`
-/

namespace FarTopology.ConformalBlocks

/-- **The skein and the vacua modular functors of `sl(N)` at level `K` are isomorphic** (Andersen
and Ueno).

Route: the category is modular, as Blanchet proves, by
`QuantisationTheory.SkeinFunctor.isModular_levelTwist`, so the skein functor exists by Turaev's
construction, `FarTopology.ConformalBlocks.exists_isSkeinModularFunctor_level`, with handles for its
glueings (`FarTopology.ConformalBlocks.Skein.handleLaws`), and the vacua functor of an earlier paper
by `FarTopology.ConformalBlocks.exists_isVacuaModularFunctor_proved`.  On spheres of boxes both have
the dimensions of paths of alcove diagrams, the twists `exp (2 π i Δ)` and the two eigenvalues of
the half turn of two boxes (`FarTopology.ConformalBlocks.SkeinInputs.hasBoxInputs`,
`FarTopology.ConformalBlocks.VacuaInputs.hasBoxInputs`,
`FarTopology.ConformalBlocks.IsVacuaModularFunctor.quadratic_halfTurn`), which give intertwiners
of these spheres (`FarTopology.ConformalBlocks.AlcoveBox.nonempty_boxData`,
`FarTopology.ConformalBlocks.hasBlockFrames`) and so the source's Theorem 6.10, a comparison in
genus zero, with a rescaled vacua functor
(`FarTopology.ConformalBlocks.SkeinVacua.exists_isComparisonOn_zero`).  Loops separate the labels
of the skein functor
(`FarTopology.ConformalBlocks.Separation.separatesLabels_of_isSkeinModularFunctor`), so genus zero
decides, Theorem 7.1, from another paper of Andersen and Ueno
(`FarTopology.ConformalBlocks.exists_isComparisonOn_of_rankZero`,
`FarTopology.ConformalBlocks.SkeinVacua.nonempty_loopFrame`), and the comparison is the
isomorphism (`FarTopology.ConformalBlocks.SkeinVacua.isomorphismOfComparison`).  Exchanging the
points of a glueing multiplies the components of a vacua functor by scalars
(`FurtherNotions.exists_hasExchangeScalars`), so a rescaling of each functor has symmetric glueing, and
rescalings stay in their constructions
(`FarTopology.ConformalBlocks.IsVacuaModularFunctor.rescale`,
`FarTopology.ConformalBlocks.IsTuraevModularFunctor.rescale`).  Between functors with symmetric
glueing the scalars of the comparison are equal at dual labels, and scalars on the spaces remove
them (`FurtherNotions.nonempty_isomorphism_of_rescale`).  Departures: the normalisation of the glueings
is absorbed by scalars of the labels on the side of the vacua functor; in genus zero the
representations on boxes are identified by their path spaces and the quadratic relation rather than
through Kanie's and Wenzl's models. -/
theorem exists_isomorphism_skein_vacua_proved {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    (∃ V : BordismB.ModularFunctor (LevelLabel hN K),
      IsSkeinModularFunctor hN K V ∧ FurtherNotions.HasSymmetricGlueing V) ∧
    (∃ W : BordismB.ModularFunctor (LevelLabel hN K),
      IsVacuaModularFunctor W ∧ FurtherNotions.HasSymmetricGlueing W) ∧
    (∀ V W : BordismB.ModularFunctor (LevelLabel hN K),
      IsSkeinModularFunctor hN K V → FurtherNotions.HasSymmetricGlueing V →
        IsVacuaModularFunctor W → FurtherNotions.HasSymmetricGlueing W →
          Nonempty (BordismB.ModularFunctor.Isomorphism V W)) ∧
    ∀ V : BordismB.ModularFunctor (LevelLabel hN K), IsSkeinModularFunctor hN K V →
      ∃ W : BordismB.ModularFunctor (LevelLabel hN K), IsVacuaModularFunctor W ∧
        Nonempty (BordismB.ModularFunctor.Isomorphism V W) := by
  have key {V W : BordismB.ModularFunctor (LevelLabel hN K)} (hV : IsSkeinModularFunctor hN K V)
      (hW : IsVacuaModularFunctor W) : ∃ a : LevelLabel hN K → ℂˣ,
        Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale a W)) :=
    SkeinVacua.exists_isomorphism_of_separatesLabels hK hV hW
      (Separation.separatesLabels_of_isSkeinModularFunctor hK hV)
  obtain ⟨W, hW⟩ := exists_isVacuaModularFunctor_proved hN hK
  refine ⟨?_, ?_, fun V W hV hVs hW hWs => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV⟩ := exists_isSkeinModularFunctor_level hN hK
    obtain ⟨a, ⟨e⟩⟩ := key hV hW
    obtain ⟨r, -, hr, h⟩ := FurtherNotions.exists_hasExchangeScalars (hW.rescale a)
    obtain ⟨b, hb⟩ := (h.of_isomorphism e).exists_hasSymmetricGlueing_rescale hr
    exact ⟨_, IsTuraevModularFunctor.rescale
      (QuantisationTheory.SkeinFunctor.isModular_levelTwist hN hK) hV b, hb⟩
  · obtain ⟨r, -, hr, h⟩ := FurtherNotions.exists_hasExchangeScalars hW
    obtain ⟨a, ha⟩ := h.exists_hasSymmetricGlueing_rescale hr
    exact ⟨_, hW.rescale a, ha⟩
  · obtain ⟨a, ⟨e⟩⟩ := key hV hW
    exact FurtherNotions.nonempty_isomorphism_of_rescale hVs hWs e
  · obtain ⟨a, e⟩ := key hV hW
    exact ⟨_, hW.rescale a, e⟩

end FarTopology.ConformalBlocks
