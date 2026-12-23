/-
Genus zero decides a comparison: the leaves of the induction on the rank wired in.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.DescentFrames
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.ThirdCurve
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.TorusJoin
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.TwistExistence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Components
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutDisjoint
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DoubleCut
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Induction

/-!
# Genus zero decides

A comparison of two modular functors on the surfaces of rank zero gives one on all surfaces: the
double cuts, the chains of cuts, the third curve, the ranks along cuts, the extension by
components and the step across a crossing on a torus, from its loop frames, are those of the
library.

## Main results

* `FarTopology.ConformalBlocks.exists_isComparisonOn_of_rankZero`: genus zero decides.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- **Genus zero decides**: given the loop frames of the crossings on tori. -/
theorem exists_isComparisonOn_of_rankZero (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    (hsep : SeparatesLabels V)
    (hloop : ∀ {S : MarkedSurface}, ConnectedSpace S.surface.carrier → HasRankLE 1 S →
      ∀ A B : SurfaceCut S, HasRankLE 0 A.source → HasRankLE 0 B.source →
        CrossesOnce A.curve B.curve → ∀ (r : S.points)
          {p q : ((standardSphere 3).union (standardSphere 3)).points}
          {c : Module.RaySpace (TangentSpace (𝓡 2)
              (p : ((standardSphere 3).union (standardSphere 3)).surface.carrier)) →
            Module.RaySpace (TangentSpace (𝓡 2)
              (q : ((standardSphere 3).union (standardSphere 3)).surface.carrier))}
          (G : ((standardSphere 3).union (standardSphere 3)).Glueing p q c (standardSphere 4)),
          Set.range G.seam = {x | x.1 1 = x.1 2} →
          (∀ j : Fin 4, (∃ x, G.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔
            j = 0 ∨ j = 3) →
          Nonempty (LoopFrame A B r G))
    (I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A) (hI : IsComparisonOn V W (HasRankLE 0) I) :
    ∃ J : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A,
      IsComparisonOn V W (fun _ => True) J := by
  exact exists_isComparisonOn_all (fun D D' h => exists_doubleCut D D' h)
    (fun hY Q D₀ D₁ h₀ h₁ => surfaceCut_induction Q D₀ D₁ h₀ h₁)
    (fun hY D D' h h1 => exists_disjoint_of_crossesOnce D D' h h1)
    (fun hY h0 => exists_surfaceCut h0)
    (fun hY h0 D => exists_surfaceCut_disjoint h0 D)
    (fun D hD h => hasRankLE_source D h) hasRankLE_of_glueing hasRankLE_iff
    (fun I' hI' _ hc hS => glueTransport_eq_on_torus hsep
      (fun hc hY => nonempty_descentFrame hc hY)
      (fun hc hY A B _ hB h => @exists_twistFrame _ hc hY A B hB h) hloop I' hI' hc hS)
    (Comparison.exists_isComparisonOn_of_connected hV hW)
    Comparison.eq_of_eq_on_connected_of_hasRankLE exists_hasRankLE (fun hS hT => hS.union hT) I hI

end FarTopology.ConformalBlocks

end
