/-
Invariance of sutured Floer homology: proof.
-/
import Canon.Lemmas.StatementNotions.SuturedFloer.Proofs.Carried
import Canon.Lemmas.StatementNotions.SuturedFloer.Proofs.ModTwo
import Canon.Lemmas.StatementNotions.SuturedFloer.Proofs.Transfer
import Canon.Sutured.Floer.Proofs.InvarianceClauses
import Canon.Sutured.Floer.Statements

/-!
# Invariance of sutured Floer homology: proof

* `Sutured.isSFH_invariance_proved`: sutured Floer homology is independent of all choices.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Sutured

open FarFloer.Sutured StatementNotions.SuturedFloer
open FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The proof of `Sutured.isSFH_invariance`.

Route: admissible diagrams exist by `Sutured.SuturedManifold.IsBalanced.exists_admissibleDiagram`;
the connection by moves, an earlier proposition that the published proof uses, is
`FarFloer.Sutured.exists_admissibleMoves_of_isAdmissible`; data exist by
`Sutured.BalancedDiagram.nonempty_surfaceFloerData`.  Over the integers, one group is that of
suitable systems on all admissible diagrams (`StatementNotions.SuturedFloer.exists_groups_forall`):
the moves keep the groups (`FurtherTheory.SuturedGraded.HasGroupIn.transfer`), for which the
published proof cites Ozsváth and Szabó.  Over the field with two elements the moves keep the group
(`FarFloer.Sutured.exists_groupModTwo_forall`), as the signed counts reduce to the counts modulo two
(`FarFloer.Sutured.hasReductionModTwo_balanced`), and all systems have it along one path
(`StatementNotions.SuturedFloer.exists_groupModTwo_systems`).  Departure for the transfer:
the published proof carries a system along each move on the diagrams themselves; here it is first
written as a system of closed capped surfaces that link no further generators
(`FurtherTheory.SuturedGraded.exists_linkedCappings`), together with all systems that differ from it
by characters (`FurtherNotions.SuturedTransfer.exists_hasTwistedGroupsIn`).  The moves, for which the
published proof cites Ozsváth and Szabó, keep the groups of these: isotopies
(`FurtherNotions.SuturedTransfer.carriesTwistedGroups_of_isIsotopy`), handleslides
(`FurtherNotions.SuturedTransfer.carriesTwistedGroups_of_isHandleslide`), stabilisations
(`FurtherNotions.SuturedTransfer.keepsTwistedGroups_of_split`) and diffeomorphisms
(`FurtherNotions.SuturedTransfer.carriesTwistedGroups_of_areDiffeomorphic`).  So these groups
(`FurtherNotions.SuturedTransfer.HasTwistedGroupsIn.transfer`) belong, on every admissible diagram, to
one system and those with the same differences from it
(`FurtherNotions.SuturedTransfer.HasTwistedGroupsIn.exists_orientations`); this is the carried system
(`StatementNotions.SuturedFloer.exists_carried`). -/
theorem isSFH_invariance_proved (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible ∧ (Nonempty M → Nonempty D.Surface)) ∧
    (∀ D D' : BalancedDiagram γ, D.IsAdmissible → D'.IsAdmissible →
      ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen BalancedDiagram.IsAdmissibleMove D D'' ∧
        D''.AreDiffeomorphic D') ∧
    (∀ (D : BalancedDiagram γ) [Nonempty D.Surface],
      Nonempty (SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)) ∧
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        Nonempty T.Orientations) ∧
    (∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper), ∃ or : T.Orientations,
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or Set.univ ≃+ A)) ∧
    (∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
      (ConnectedSpace D₀.Surface ∨
        ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) →
      ∀ (T₀ : SurfaceFloerData (Set.range ∘ D₀.lower) (Set.range ∘ D₀.upper))
        (or₀ : T₀.Orientations),
      ∃ (or : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
          (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)), T.Orientations)
        (A : ModuleCat.{0} ℤ), or D₀ T₀ = or₀ ∧
        ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
          ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
            T.HoldsForGenericPath fun J => Nonempty (T.homology J (or D T) Set.univ ≃+ A)) ∧
    ∃ A : ModuleCat.{0} ℤ, ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper),
        T.HoldsForGenericPath fun J => ∀ or : T.Orientations,
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ A) :=
  ⟨hγ.exists_admissibleDiagram.imp fun D hD => ⟨hD.1, fun _ => D.nonempty_surface hγ⟩,
    exists_admissibleMoves_of_isAdmissible,
    fun D _ => ⟨D.nonempty_surfaceFloerData, fun T => T.nonempty_orientations⟩,
    have ⟨A, _, h⟩ := exists_groups_forall hγ
    ⟨A, fun D _ hD T =>
      have ⟨or, hor⟩ := h D hD T
      ⟨or, hor.2.mono fun _ hJ => hJ.1⟩⟩,
    fun _ _ h₀ hlink T₀ or₀ =>
      have ⟨carried, hc, h⟩ := exists_carried hγ h₀ (hlink.imp_right .inl) T₀ or₀
      have ⟨A, _, hA⟩ := h 1
      ⟨carried, A, hc, fun D _ hD T =>
        (hA D hD T _ (isDifference_refl _)).2.mono fun _ hJ => hJ.1⟩,
    exists_groupModTwo_systems hγ⟩

end Sutured

end
