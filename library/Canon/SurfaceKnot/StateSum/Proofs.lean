/-
Proof of the invariance of the quandle 3-cocycle state sum of surface-knots.
-/
import Canon.SurfaceKnot.StateSum.Statements
import Canon.Lemmas.SurfaceKnot.GenericReparam

/-!
# The quandle 3-cocycle invariant of surface-knots: proof

The diagrams of two ambient isotopic surface-knots are compared along a family in general
position.  A Roseman move comes with such an isotopy, so no classification of moves is needed.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace SurfaceKnot

universe u v w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- Without colours to choose from, the state sum only sees whether the surface is empty. -/
theorem stateSum_of_isEmpty {X : Type u} [Quandle X] [IsEmpty X] {G : Type v} [CommGroup G]
    (θ : X → X → X → G) (K : SurfaceKnot M) :
    K.stateSum θ = ∑ᶠ _C : M → X, MonoidAlgebra.single 1 1 := by
  have : ∀ C : M → X, ∀ a : M, False := fun C a => isEmptyElim (C a)
  let E : K.Colouring X ≃ (M → X) :=
    { toFun := fun C => C.colour
      invFun := fun c => ⟨c, fun a => (this c a).elim, fun a => (this c a).elim,
        fun a => (this c a).elim⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine finsum_eq_of_bijective E E.bijective fun C => ?_
  have : IsEmpty K.TriplePoint := ⟨fun τ => this C.colour τ.bottom⟩
  rw [finprod_of_isEmpty]

/-- The isotopy underlying a move or an ambient isotopy preserves the state sum. -/
theorem stateSum_eq_of_isotopy {X : Type u} [Quandle X] [Finite X] {G : Type v} [CommGroup G]
    {θ : X → X → X → G} (hθ : Quandle.IsThreeCocycle θ)
    {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    {K : SurfaceKnot M} {K' : SurfaceKnot N}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)}
    (hψ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl (𝓡 4) _ ∞) {g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N}
    (hg : K.orientation.Preserves K'.orientation g) (h1 : ψ 1 ∘ K.toFun = K'.toFun ∘ g)
    (hK : K.HasGenericProjection) (hK' : K'.HasGenericProjection) :
    K.stateSum θ = K'.stateSum θ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [stateSum_of_isEmpty, stateSum_of_isEmpty]
    exact finsum_eq_of_bijective _ (Equiv.arrowCongr g.toEquiv (Equiv.refl X)).bijective
      fun _ => rfl
  · exact stateSum_eq_of_moving hψ hθ h0 hg h1 hK hK'

/-- **Roseman-move invariance of the quandle `3`-cocycle state sum.**

Route: by the source, a cocycle gives a value that Roseman's moves keep; for the moves and their
completeness it cites Roseman and the book of Carter and Saito. Departure: no list of moves is used.
`Family.exists_generic` puts an isotopy in general position, and along it
`Family.Ambient.stateSum_eq` follows the state sum. There the colourings correspond
(`Family.Ambient.colouringEquiv`), new triple points come in pairs of opposite signs
(`Family.exists_signedCount`), those near a branch point have weight `1`
(`Family.IsGenericAt.eventually_tripleWeight_eq_one`), and a quadruple point is the identity of a
cocycle for all normals at once (`Quandle.quadruplePoint_prod_eq`). `stateSum_eq_of_moving` compares
the ends with the diagrams; a move carries an isotopy. -/
theorem stateSum_invariant_proved {X : Type u} [Quandle X] [Finite X] {G : Type v} [CommGroup G]
    (θ : X → X → X → G) (hθ : Quandle.IsThreeCocycle θ)
    {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {N : Type w} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]
    (K : SurfaceKnot M) (K' : SurfaceKnot N) :
    (K.HasGenericProjection → Finite (K.Colouring X) ∧ Finite K.TriplePoint) ∧
      (∀ T : RosemanMoveType, IsRosemanMove T K K' →
        K.HasGenericProjection ∧ K'.HasGenericProjection ∧ K.stateSum θ = K'.stateSum θ) ∧
      (K.AmbientIsotopic K' → K.HasGenericProjection → K'.HasGenericProjection →
        K.stateSum θ = K'.stateSum θ) := by
  refine ⟨K.finite_colouring_triplePoint, fun T hT => ?_, fun hiso hK hK' => ?_⟩
  · obtain ⟨ψ, hψ, h0, ⟨g, hg, h1⟩, hgen, -⟩ := hT
    have e0 : K.moved (ψ 0) = K := by rw [h0]; cases K; rfl
    have hK : K.HasGenericProjection := e0 ▸ hgen 0 (left_mem_Icc.2 zero_le_one) (by norm_num)
    have hK1 := hgen 1 (right_mem_Icc.2 zero_le_one) (by norm_num)
    have hK' := hasGenericProjection_of_comp (K := K.moved (ψ 1)) hg h1 hK1
    exact ⟨hK, hK', stateSum_eq_of_isotopy hθ hψ h0 hg h1 hK hK'⟩
  · obtain ⟨g, hg, -, -, ψ, hψ, h0, h1⟩ := hiso
    refine stateSum_eq_of_isotopy hθ ?_ h0 hg h1 hK hK'
    rw [← contMDiff_iff_contDiff]
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end SurfaceKnot
