/-
The proof of Turaev's shadow formula.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGeometry
import Canon.Bridge.Proofs.ShadowStateSum.Value.Glue
import Canon.Lemmas.FurtherNotions.SymbolWeight.Weight
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Proofs.Comparison
import Canon.Topology.PiecewiseLinear.Shadow.StateSum.Statements

/-!
# Proof of the shadow state sum formula

The normalised state sum of a shadow is the weighted sum of a row of blocks in which the smoothed
boundary is pictured with framings adding up with the half turns of the crossings to the gleams,
and the signature of the manifold is that of the gleams.

## Main results

* `Geometry.SimplicialComplex.isInvariant_shadowStateSum_proved`: the formula.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open scoped Manifold

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Turaev's shadow formula**, proved.

Route: the citation recalls the formula with a pointer to Turaev's book.  Departures: the book
relates shadows by moves, under which the state sum does not change by the identities of 6j-symbols,
and evaluates coloured link diagrams by colourings of their regions.  Neither is used here, nor a
shadow of a link: the boundary is cut into blocks instead, and Kirby's theorem serves only for the
uniqueness of the invariant.  Orientable shadows and Euler characteristics are
`exists_shadow_regionOrientation` and `eulerChar_eq_of_polyhedronCollapses`
(`isInvariant_shadowStateSum_of`), gleams come from `exists_regionLineField`, and the state sum of
a triangulated shadow is one of its sums over colourings
(`FurtherTheory.isShadowStateSum_shadowStateSum`); the reductions to finite dimension and
connected manifolds are `Canon.ShadowRow.isInvariant_of_finiteDimensional` and
`Canon.ShadowRow.isInvariant_of_connected`; the smoothed boundary is cut into blocks
(`Canon.ShadowRow.exists_rowPictures`), whose surgery value is the invariant
(`Canon.ShadowRow.isInvariant_rowData`, with `ShadowSignature.signature_eq_of_gleams` for the
signature) and whose sum is the state sum
(`Canon.ShadowRow.exists_basis_rowSum_eq_shadowStateSum`); independence of the shadow is the
uniqueness of the invariant (`Export.exists_forall_isInvariant_iff`); where no circle permutes its
sheets, the contraction round it is a dimension
(`StatementNotions.ShadowCircles.shadowStateSum_eq_finsum_shadowWeight`), and without multiplicities
the weights are products of 6j-symbols (`FurtherNotions.SymbolWeight.isSymbolWeight_iff`). -/
theorem isInvariant_shadowStateSum_proved (θ : 𝟭 C ≅ 𝟭 C) [IsFusion k C] (hC : IsModular k θ)
    (hSimple : ∀ X : C, Simple X → IsSimpleObject k X) (D : k)
    (hD : D ^ 2 = ∑ᶠ a : SimpleClass C, a.quantumDim k θ ^ 2) (r : SimpleClass C → k)
    (hr : ∀ a, r a ^ 2 = twistScalar k θ a.out) (hr' : ∀ a, r (SimpleClass.dual k a) = r a) :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
      (W : SimplicialComplex ℝ E) (oW : W.Orientation 4),
      W.IsCombinatorialManifoldWithBoundary 4 →
        ((∃ X, IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) →
          ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧
            IsFlatSimpleSubpolyhedron T.space W.space ∧ PolyhedronCollapses W.space T.space ∧
              Nonempty T.RegionOrientation) ∧
        (∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
          (_ : IsManifold (𝓡 3) (⊤ : ℕ∞) M) (o : Manifold.Orientation (𝓡 3) M)
          (h : (W.boundary 4).space ≃ₜ M), oW.IsBoundarySmoothing h o) ∧
        ∀ T : SimplicialComplex ℝ E, T.faces.Finite → Nonempty T.RegionOrientation →
          IsFlatSimpleSubpolyhedron T.space W.space → PolyhedronCollapses W.space T.space →
            T.eulerChar = W.eulerChar ∧ Nonempty T.GermFrame ∧
            ∃ g : {Y : Set E // ∃ x ∈ discPoints T.space, Y = regionAt T.space x} → ℤ,
              ∀ Y, ∃ L : RegionLineField oW T.space Y.1, (g Y : ℝ) = 2 * L.gleam) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) (⊤ : ℕ∞) M] (o : Manifold.Orientation (𝓡 3) M), ∃ τ : k,
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
        (W : SimplicialComplex ℝ E) (oW : W.Orientation 4) (h : (W.boundary 4).space ≃ₜ M)
        (T : SimplicialComplex ℝ E) (ε : T.RegionOrientation) (F : T.GermFrame)
        (g : {Y : Set E // ∃ x ∈ discPoints T.space, Y = regionAt T.space x} → ℤ),
        W.IsCombinatorialManifoldWithBoundary 4 → oW.IsBoundarySmoothing h o → T.faces.Finite →
          IsFlatSimpleSubpolyhedron T.space W.space → PolyhedronCollapses W.space T.space →
            (∀ Y, ∃ L : RegionLineField oW T.space Y.1, (g Y : ℝ) = 2 * L.gleam) →
              ReshetikhinTuraev.IsInvariant k θ D M o τ ∧
                τ = gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) *
                  FurtherTheory.shadowStateSum hC r ε F g ∧
                ∀ _ : StatementNotions.KeepsSheets T, (FurtherTheory.shadowStateSum hC r ε F g =
                  ∑ᶠ φ : {Y : Set E // ∃ x ∈ discPoints T.space, Y = regionAt T.space x} →
                    SimpleClass C, StatementNotions.shadowWeight hC r ε F g φ) ∧
                  ∀ (_ : FurtherNotions.IsMultiplicityFree k C) (z : k)
                    (φ : {Y : Set E // ∃ x ∈ discPoints T.space, Y = regionAt T.space x} →
                      SimpleClass C), FurtherNotions.IsSymbolWeight hC r ε F g φ z ↔
                        z = StatementNotions.shadowWeight hC r ε F g φ := by
  replace hD : D ^ 2 = premodularDim k θ := hD.trans <|
    (finsum_congr fun a => by rw [SimpleClass.quantumDim, if_pos hC]).trans (if_pos hC.1).symm
  obtain ⟨h1, h2⟩ := isInvariant_shadowStateSum_of k θ hC hSimple D hD r hr hr'
    fun {_} _ _ _ W oW hW X hX hcol M _ _ _ o h z hs hz =>
      Canon.ShadowRow.isInvariant_shadowStateSum_of_pictures hC hSimple hD
        (fun {_} _ _ _ _ W oW hW hc X hX hcol T ε hT hTX L g hg M _ _ _ o h hs =>
          Canon.ShadowRow.exists_rowPictures W oW hW hc X hX hcol T ε hT hTX L g hg M o h hs)
        W oW hW X hX hcol M o h z hs hz
  refine ⟨fun {E} _ _ _ W oW hW => ⟨fun hX => ?_, oW.exists_isBoundarySmoothing hW,
    fun T hT ⟨ε⟩ hX hWX => ?_⟩, fun M _ _ _ o => ?_⟩
  · obtain ⟨_, T, hX, hWX, hT, rfl, hε⟩ := (h1 W oW hW).1 hX
    exact ⟨T, hT, hX, hWX, hε⟩
  · refine ⟨((h1 W oW hW).2 T.space T hX hWX hT rfl ⟨ε⟩).1, nonempty_germFrame hT hX.1, ?_⟩
    have hL : ∀ Y : Regions T.space, Nonempty (RegionLineField oW T.space Y.1) := by
      rintro ⟨_, x, hx, rfl⟩
      exact exists_regionLineField W oW hW hX hx
    choose g hg using fun Y => (hL Y).some.exists_isHalfTurnCount
    exact ⟨g, fun Y => ⟨(hL Y).some, hg Y⟩⟩
  · by_cases hz : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : DecidableEq E) (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
      (h : (W.boundary 4).space ≃ₜ M) (X : Set E) (z : k),
      W.IsCombinatorialManifoldWithBoundary 4 ∧ oW.IsBoundarySmoothing h o ∧
        IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X ∧
          IsShadowStateSum k θ (SimpleClass.out (C := C)) r oW X z
    · obtain ⟨E, _, _, _, W, oW, h, X, z, hW, hs, hX, hWX, hz⟩ := hz
      refine ⟨gaussSum k θ (-1) ^ oW.signature * D ^ (-oW.signature - W.eulerChar) * z,
        fun W' oW' h' T' ε' F' g' hW' hs' hT' hX' hWX' hg' => ?_⟩
      have hz' := FurtherTheory.isShadowStateSum_shadowStateSum hC hr hr' W' oW' hW' hT' hX' ε' F'
        hg'
      have e := h2 W oW X W' oW' T'.space M o h h' z _ hW hW' hX hWX hX' hWX' hs hs' hz hz'
      exact ⟨e ▸ ((h1 W' oW' hW').2 T'.space T' hX' hWX' hT' rfl ⟨ε'⟩).2.2.2 M o h' _ hs' hz', e,
        fun hs => ⟨StatementNotions.ShadowCircles.shadowStateSum_eq_finsum_shadowWeight hT' hX'.1 hC
          hSimple hr hr' ε' g' F' hs, fun hm z φ => FurtherNotions.SymbolWeight.isSymbolWeight_iff hC
            hSimple hr hr' ε' F' g' φ hs hm hT' hX'.1 z⟩⟩
    · exact ⟨0, fun {E} _ _ _ W oW h T ε F g hW hs hT hX hWX hg => (hz ⟨E, _, _, _, W, oW, h,
        T.space, _, hW, hs, hX, hWX, FurtherTheory.isShadowStateSum_shadowStateSum hC hr hr' W oW hW
          hT hX ε F hg⟩).elim⟩

end Geometry.SimplicialComplex

end
