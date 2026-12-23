/-
Turaev's shadow formula for the Reshetikhin–Turaev invariant.
-/
import Canon.FurtherNotions.SymbolWeight
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.GaussSum
import Canon.TensorCat.LabelQuantumDim
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.IntersectionForm

/-!
# Turaev's shadow state sum formula

The Reshetikhin–Turaev invariant of the boundary of a 4-manifold is the normalised state sum on
any of its shadows with orientable regions.

## Main statements

* `Geometry.SimplicialComplex.isInvariant_shadowStateSum`: the formula.
-/

namespace Geometry.SimplicialComplex

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat
open scoped Manifold

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Turaev's shadow formula.**  Let `C` be a modular category over `k` with twist `θ`, `D` a
square root of the sum of the squares of the quantum dimensions, `Δ = ∑ v⁻¹ dim²`, and `r` square
roots of the twists `v`, the same for dual classes.

(1) Let `W` be a compact oriented PL 4-manifold.  If it has a shadow, then it has one with all
regions orientable.  Its boundary has oriented smoothings.  A finite complex `T` that triangulates a
shadow with orientable regions has the Euler characteristic of `W`, its germs have frames, and its
regions have gleams, half the integers `g`, induced by `W`.

(2) For an oriented 3-manifold `M` there is one scalar `τ` such that, for every such `W` whose
smoothed boundary is `M` and every such `T`, with any orientation `ε` of its regions and any frame
`F`, `τ` is the Reshetikhin–Turaev invariant of `M` and `τ = Δ ^ σ W * D ^ (-σ W - χ W) * |T, g|`.
So the right-hand side depends only on the oriented boundary.  If no circle edge of `T` permutes its
sheets, `|T, g|` is the sum over the colourings of their weights: the symbols at the vertices are
contracted along the arcs, and each circle edge counts by the dimension of its multiplicity space.
If `C` is multiplicity-free too, the symbols are scalars, once vectors are chosen that pair to `1`
along the edges (symmetric ones need not exist), and the weight of a colouring is their product with
the weights of the regions, or `0` if some edge is not admissible.

Catalogue: qt-thm-w-turaev-s-shadow-state-sum-formula-for-the-reshet
Convention: a circle edge that permutes its sheets gives the trace of the monodromy, as the dimension is false there (the sum would depend on `r`); PL boundaries are smoothed, uniquely up to diffeomorphism; simple objects have `End = k`; representatives: those chosen in the classes, dual for a reversed region.
First proved or stated (we believe): Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem isInvariant_shadowStateSum (θ : 𝟭 C ≅ 𝟭 C) [IsFusion k C] (hC : IsModular k θ)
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
                        z = StatementNotions.shadowWeight hC r ε F g φ := sorry

end Geometry.SimplicialComplex
