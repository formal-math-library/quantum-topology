/-
The skein and the vacua modular functors are isomorphic, from the leaves of the comparison.
-/
import Canon.Bordism.ModularFunctor.Isomorphism
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZero.Main
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.GenusZeroDecides
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.Rescale

/-!
# From the leaves to the isomorphism

A comparison of two modular functors on all surfaces is an isomorphism.  Data of the spheres of
boxes fix a comparison in genus zero with a rescaled functor, the loop frames carry it to every
genus, and a rescaled vacua functor is a vacua functor.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.isomorphismOfComparison`: the isomorphism of a comparison.
* `FarTopology.ConformalBlocks.SkeinVacua.exists_isomorphism_of_boxData`: from the spheres of boxes.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V W : BordismB.ModularFunctor Λ}

/-- **A comparison on all surfaces is an isomorphism** of modular functors. -/
def isomorphismOfComparison {I : ∀ A : Labeled Λ, V.obj A →ₗ[ℂ] W.obj A}
    (hI : IsComparisonOn V W (fun _ => True) I) : BordismB.ModularFunctor.Isomorphism V W where
  natIso := NatIso.ofComponents
    (fun A => (LinearEquiv.ofBijective (I A) (hI.bijective A trivial)).toFGModuleCatIso)
    (fun {A B} f => FGModuleCat.hom_ext (LinearMap.ext (hI.natural A B f trivial trivial)))
  unionIso_app X Y := hI.union X Y trivial trivial
  glueIso_app {S S' p q c} G l x μ := by
    show W.glueIso G l (I (Labeled.mk S' l) x) μ = I _ (V.glueIso G l x μ)
    rw [hI.glue G l trivial trivial, glueIso_glueTransport_apply]

/-- A rescaled functor keeps the exchange of the surfaces of a union. -/
theorem hasSymmetricUnion_rescale (hW : HasSymmetricUnion W) (a : Λ → ℂˣ) :
    HasSymmetricUnion (rescale a W) :=
  hW

/-- **The data of the spheres of boxes decide**: when loops separate the labels and crossings on
tori have loop frames, `V` is isomorphic to a rescaling of `W`. -/
theorem exists_isomorphism_of_boxData (hV : HasSymmetricUnion V) (hW : HasSymmetricUnion W)
    (hsep : SeparatesLabels V) {β : Λ} (hβ : β ≠ LabelSet.one) (D : BoxData V W β)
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
          Nonempty (LoopFrame A B r G)) :
    ∃ a : Λ → ℂˣ, Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale a W)) := by
  obtain ⟨a, I, hI⟩ := exists_isComparisonOn_zero hV hW D hβ
  obtain ⟨J, hJ⟩ := exists_isComparisonOn_of_rankZero hV (hasSymmetricUnion_rescale hW a) hsep
    hloop I hI
  exact ⟨a, ⟨isomorphismOfComparison hJ⟩⟩

end FarTopology.ConformalBlocks.SkeinVacua

end
