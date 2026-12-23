/-
Finiteness of the skein module at `A = -1` of a closed irreducible manifold without closed
π₁-injective surfaces of positive genus.
-/
import Canon.Bridge.Proofs.Skein.InwardSurjection
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Manifold3.Small.Proofs
import Canon.Manifold3.Small.Proofs.Transfer
import Canon.StandardForms.ClosedSmall.Proofs.Genus

/-!
# Closed manifolds without closed π₁-injective surfaces

A positive-dimensional component of the character variety gives an action on a tree without fixed
vertex, and the reduced surface of that action is π₁-injective.  In a closed manifold each of its
components is closed; it is a sphere bounding no ball or has positive genus.

## Main results

* `StandardForms.ClosedSmall.exists_surface_of_subvarietyDim`: the surface of a curve of
  characters.
* `StandardForms.ClosedSmall.finite_skeinModule_of_forall_surface`: the finiteness.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.ClosedSmall

open Canon.CharacterVariety

/-- A component of positive dimension in the character variety of a closed orientable 3-manifold
gives a connected two-sided π₁-injective closed surface that is a sphere bounding no ball or has
positive genus. -/
theorem exists_surface_of_subvarietyDim {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (hor : Canon.IsOrientableManifold 3 M) (hbd : (𝓡∂ 3).boundary M = ∅) (x₀ : M)
    (P : Ideal (coordinateRing (FundamentalGroup M x₀)))
    (hP : P ∈ componentIdeals (FundamentalGroup M x₀))
    (hd : 1 ≤ subvarietyDim (FundamentalGroup M x₀) P) :
    ∃ S : Set M, TopManifold.IsProperSubmanifold 3 2 S ∧ IsCompact S ∧ IsConnected S ∧
      Manifold3.IsTwoSided S ∧ Manifold3.IsPi1Injective S ∧
      ((Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧ ¬ Manifold3.BoundsBall S) ∨
        ∃ g, 1 ≤ g ∧ Surface.IsOfType S g 0 0) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) x₀
  obtain ⟨Q, hQ, y, hy, hn⟩ := exists_idealPoint_isNontrivialAction ⟨P, hP, hd⟩
  have := hy.toIsSmoothModelPoint.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible y
  let ρ := tautologicalRepresentation Q
  let act : MulAction (FundamentalGroup M x₀) (Canon.BassSerreTree.Vertex y) :=
    MulAction.compHom _ ρ
  obtain ⟨S, hS, ⟨z, hz⟩, hinj, -, hred⟩ := Canon.exists_reduced_surface_without_boundaryDisc
    (Canon.BassSerreTree.graph_isTree hπ)
    (fun g _ _ h => Canon.BassSerreTree.adj_smul (ρ g) h)
    (fun g x y h hxy _ => Canon.BassSerreTree.not_adj_smul hπ (ρ g) x
      ((show ρ g • x = y from hxy).symm ▸ h))
    hn
  have hC := hS.component z
  refine ⟨connectedComponentIn S z, hC.isProperlyEmbeddedSurface.isProperSubmanifold,
    hC.1.isCompact, ⟨⟨z, mem_connectedComponentIn hz⟩, isPreconnected_connectedComponentIn⟩,
    hC.isTwoSided.toManifold3, hinj.connectedComponentIn z, ?_⟩
  by_cases hs : Nonempty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · exact Or.inl ⟨hs, fun hb => (hred z hz).1 hs hb.toOther⟩
  · exact Or.inr (exists_one_le_isOfType_component hS hor hbd hz hs)

/-- The skein module at `A = -1` of a closed irreducible oriented 3-manifold without closed
two-sided π₁-injective surface of positive genus is finite-dimensional.  The manifold need not be
connected. -/
theorem finite_skeinModule_of_forall_surface {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (hbd : (𝓡∂ 3).boundary M = ∅) (hirr : Manifold3.IsIrreducible M)
    (hno : ∀ S : Set M, TopManifold.IsProperSubmanifold 3 2 S → IsCompact S → IsConnected S →
      Manifold3.IsTwoSided S → Manifold3.IsPi1Injective S →
      ∀ g, 1 ≤ g → ¬ Surface.IsOfType S g 0 0) :
    Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) := by
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := Manifold3.exists_carrier_halfSpace o
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  let e := Φ.toHomeomorph
  have hNbd : (𝓡∂ 3).boundary N = ∅ := by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.image_boundary e,
      TopManifold.boundary_eq_modelBoundary, hbd, image_empty]
  have hor : Canon.IsOrientableManifold 3 N :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o'⟩
  have := Canon.SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt (by simp) o'.toOther
    fun x₀ P hP hd => by
      obtain ⟨S, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
        exists_surface_of_subvarietyDim hor hNbd x₀ P hP hd
      have h4' := (Manifold3.isTwoSided_image_homeomorph_iff e.symm).2 h₄
      rcases h₆ with ⟨⟨f⟩, hb⟩ | ⟨g, hg, hS⟩
      · exact hb ((Manifold3.Transport.boundsBall_image_iff e.symm).1
          (hirr.boundsBall_of_isTwoSided h4' ((e.symm.image S).symm.trans f)))
      · exact hno _ ((TopManifold.isProperSubmanifold_image_homeomorph e.symm).2 h₁)
          (e.symm.isCompact_image.2 h₂) (e.symm.isConnected_image.2 h₃) h4' (h₅.image e.symm)
          g hg (hS.of_homeomorph (e.symm.image S))
  obtain ⟨F, hF⟩ := Skein.OtherBridge.exists_surjective_of_inward o' ℂ (-1)
  have := Module.Finite.of_surjective F hF
  exact Module.Finite.equiv (Skein.SkeinModule.mapEquiv (R := ℂ) (A := -1) Φ hΦ).symm

end StandardForms.ClosedSmall
