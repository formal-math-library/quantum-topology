/-
Clauses of the invariance theorem of sutured Floer homology.
-/
import Canon.Bridge.Proofs.Sutured.InvarianceAssembly
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.Reduction
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FurtherNotions.SuturedCoefficients
import Canon.Sutured.Floer.Proofs.BalancedPathIndependence
import Canon.Sutured.Floer.Proofs.DetectionAssembly
import Canon.Sutured.Floer.Proofs.MoveMaps

/-!
# Invariance of sutured Floer homology: clauses without systems of orientations

For a balanced sutured manifold: admissible diagrams exist, any two of them are connected by
admissible moves and a diffeomorphism, and the homology over the field with two elements depends on
neither the diagram, the data, the system nor the generic path.

## Main results

* `FarFloer.Sutured.exists_isAdmissible_of_isBalanced`: admissible diagrams exist.
* `FarFloer.Sutured.exists_admissibleMoves_of_isAdmissible`: diagrams are connected by moves.
* `FarFloer.Sutured.exists_groupModTwo_forall`: invariance over two elements.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A balanced sutured manifold has an admissible balanced diagram. -/
theorem exists_isAdmissible_of_isBalanced (hγ : γ.IsBalanced) :
    ∃ D : BalancedDiagram γ, D.IsAdmissible :=
  let ⟨D, hD, _⟩ := hγ.exists_admissibleDiagram
  ⟨D, hD⟩

/-- The signed counts reduce to the counts modulo two, with differential of square zero. -/
theorem hasReductionModTwo_balanced (γ : SuturedManifold o) : HasReductionModTwo γ :=
  Signs.hasReductionModTwo_of_hasTamedWeights (Based.hasTamedWeights γ)

/-- Single admissible moves give linked partners. -/
theorem hasMoveInvariance_balanced (γ : SuturedManifold o) : HasMoveInvariance γ :=
  hasMoveInvariance_of_triangles Signs.hasTamedTriangleSystems Based.hasHatSignedEnds

/-- Two admissible diagrams are connected by admissible moves and a diffeomorphism. -/
theorem exists_admissibleMoves_of_isAdmissible (D D' : BalancedDiagram γ) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) :
    ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen BalancedDiagram.IsAdmissibleMove D D'' ∧
      D''.AreDiffeomorphic D' :=
  Moves.exists_admissibleMoves D D' hD hD'

/-- **Invariance over the field with two elements**: all admissible diagrams, data, systems and
generic paths have one group. -/
theorem exists_groupModTwo_forall (hγ : γ.IsBalanced) : ∃ G : ModuleCat.{0} ℤ,
    ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        T.HoldsForGenericPath fun J =>
          Nonempty (FurtherNotions.suturedFloerHomology (ZMod 2) J or ≃+ G) := by
  obtain ⟨D, hD, hne⟩ := hγ.exists_admissibleDiagram
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨ModuleCat.of ℤ ℤ, fun E _ =>
      hM.elim (E.inclusion (Classical.arbitrary _))⟩
  have := hne hM
  obtain ⟨G, hG⟩ := Based.exists_homologyModTwo_group hD
  refine ⟨ModuleCat.of ℤ G, fun E _ hE T or => ?_⟩
  have h : HasGroupModTwo G E := ((hasMoveInvariance_balanced γ).isKeptByMoves_hasGroupModTwo hγ
    (hasReductionModTwo_balanced γ) G).holds hD (fun T => hG T) hE
  refine ((h T).and (hasReductionModTwo_balanced γ E hE T or)).mono fun J ⟨⟨e⟩, hJ, _⟩ => ?_
  obtain ⟨a⟩ := FurtherNotions.nonempty_suturedFloerHomology_equiv_homologyModTwo J or hJ
  exact ⟨(a.trans e).toAddEquiv⟩

end FarFloer.Sutured

end
