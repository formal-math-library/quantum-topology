/-
The state sum of a modular category among the state sums of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Assembly
import Canon.Lemmas.FurtherTheory.ShadowStateSum.Contraction
import Canon.Lemmas.FurtherTheory.ShadowStateSum.LinkStates
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Proofs.RegionEuler

/-!
# Comparison of the state sums of a shadow

For gleams that a 4-manifold induces, the state sum of a modular category over a triangulated
shadow is one of the sums over colourings that triangulations, frames and line fields give.

## Main results

* `FurtherTheory.vertexEdgeFactor_congr`: the contraction sees the colours of triangles only.
* `FurtherTheory.isShadowStateSum_shadowStateSum`
-/

noncomputable section

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat Set Geometry Geometry.SimplicialComplex

universe w v u

namespace FurtherTheory

/-- The contraction sees the colours of the triangles only. -/
theorem vertexEdgeFactor_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {T : SimplicialComplex ℝ E} {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {V : ι → C} {r : ι → k}
    {θ : 𝟭 C ≅ 𝟭 C} (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space)
    (ε : T.RegionOrientation) (F : T.GermFrame) {col col' : Finset E → ι}
    (h : ∀ t ∈ T.faces, t.card = 3 → col' t = col t) :
    vertexEdgeFactor k θ V r ε F col = vertexEdgeFactor k θ V r ε F col' := by
  have hm : Canon.ShadowRow.IsGermMap id ε F ε F :=
    { injective := Function.injective_id
      isOrderedFace := fun _ hv => hv
      sign := fun _ _ => rfl
      branches_eq := fun w _ => (image_id _).symm
      side_eq := fun _ _ _ _ => rfl
      isFirst_iff := fun _ _ _ => Iff.rfl
      pair_eq := fun _ _ _ => rfl
      quad_eq := fun _ _ _ => rfl }
  have hval := fun w x => Canon.ShadowRow.valence_eq_two_or_four hT hX (w := w) (x := x)
  refine Canon.ShadowRow.vertexEdgeFactor_eq_of_germMap hm (fun t ht h3 => ?_)
    (fun e => ⟨e, rfl⟩) ?_ hT hT hval hval
  · rw [Finset.image_id, h t ht h3]
  · rintro (w | w)
    exacts [⟨.inl w, rfl⟩, ⟨.inr w, rfl⟩]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {C : Type u}
  [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The state sum of a modular category over a triangulated shadow, for the gleams that the
4-manifold induces, is one of the state sums of the shadow. -/
theorem isShadowStateSum_shadowStateSum [IsFusion k C] (hC : IsModular k θ) {r : SimpleClass C → k}
    (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out) (hr' : ∀ a, r (SimpleClass.dual k a) = r a)
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) (hX : IsFlatSimpleSubpolyhedron T.space W.space)
    (ε : T.RegionOrientation) (F : T.GermFrame) {g : Regions T.space → ℤ}
    (hg : ∀ Y, ∃ L : RegionLineField oW T.space Y.1, (g Y : ℝ) = 2 * L.gleam) :
    IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW T.space (shadowStateSum hC r ε F g) := by
  have hF : IsFusion k C := hC.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨region, hregion⟩ := exists_regionMap hT hX.1
  choose L hL using hg
  refine ⟨isColourFamily_out k hF, hC.1.2, hr, fun i j ⟨e⟩ => ?_, hX, T, ε, F, L, g, region, hT,
    rfl, hregion, hL, ?_⟩
  · rw [← hr' i, SimpleClass.dual_eq_of_exactPairing_out k i j ⟨exactPairingCongrRight e⟩]
  · rw [shadowStateSum_of_closed hC hr hr' ε F g _ hT hX.1, SimplicialComplex.shadowStateSum]
    refine finsum_congr fun φ => ?_
    rw [contraction_eq, vertexEdgeFactor_congr hT hX.1 ε F (col' := φ ∘ region) fun t ht h3 => ?_]
    · simp only [eulerChar_surface_eq_regionEuler W oW hW hT hX]
    · have hc : t.centroid ℝ id = (3 : ℝ)⁻¹ • ∑ y ∈ t, y := by
        rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
          (t.sum_centroidWeights_eq_one_of_nonempty ℝ (T.nonempty_of_mem_faces ht))]
        simp [Finset.smul_sum, h3]
      have hd : t.centroid ℝ id ∈ discPoints T.space := hc ▸ centroid_mem_discPoints hT hX.1 ht h3
      rw [faceColour, dif_pos hd]
      exact congrArg φ (Subtype.ext ((hregion t ht h3).trans (congrArg _ hc.symm)))

end FurtherTheory
