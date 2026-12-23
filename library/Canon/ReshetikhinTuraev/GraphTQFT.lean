/-
The Reshetikhin–Turaev field theory on surfaces and bordisms with coloured ribbon graphs.
-/
import Canon.CGP.RenormalizedGraph
import Canon.CGP.SurgeryPresentation
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.ReshetikhinTuraev.Invariant
import Canon.RibbonDiagram.Basic
import Canon.TensorCat.GaussSum
import Canon.DGGPR.GraphFunctor
import Canon.ReshetikhinTuraev.UniversalConstruction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The Reshetikhin–Turaev graph field theory

A modular category gives a number to every closed oriented 3-manifold with a coloured ribbon
graph, and the universal construction makes of these numbers a symmetric monoidal functor on
decorated surfaces and decorated cobordisms, without any admissibility condition.

## Main definitions

* `ReshetikhinTuraev.IsGraphInvariant k θ D T n z`: `z` is the invariant of a connected closed
  manifold with the graph `T` and the weight `n`.
* `ReshetikhinTuraev.IsGraphTQFT k θ D obj map μ u`: these data are the graph field theory.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace ReshetikhinTuraev

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The factor `Δ^σ D^(-σ-m-1)` in front of the surgery formula on a framed link with `m`
components whose linking matrix has signature `σ`, with `Δ = ∑_i θ_i⁻¹ (dim V_i)²`. -/
def surgeryFactor (θ : 𝟭 C ≅ 𝟭 C) (D : k) (σ : ℤ) (m : ℕ) : k :=
  TensorCat.gaussSum k θ (-1) ^ σ * D ^ (-σ - (m : ℤ) - 1)

/-- The factor `δ^n = (D / Δ)^n` of a closed cobordism of weight `n`, with
`Δ = ∑_i θ_i⁻¹ (dim V_i)²`. -/
def anomalyFactor (θ : 𝟭 C ≅ 𝟭 C) (D : k) (n : ℤ) : k :=
  (D / TensorCat.gaussSum k θ (-1)) ^ n

/-- The scalar `z` is the invariant
`τ(M, T, n) = δ^(n-σ) D^(-m-1) ∑_λ (∏_j dim V_(λ j)) F(L_λ ∪ T)`, with the anomaly `δ = D / Δ`, of
the connected closed oriented manifold `M` with the ribbon graph `T` and the weight `n`, for the
modular category with twist `θ` and the square root `D` of its dimension; without graph and with
weight `0` it is `τ(M)`.  Here a framed link `L` with `m`
components and linking matrix of signature `σ` is a surgery presentation of `(M, T)`, its
components are coloured by the representatives of the classes of simple objects, `F` is the
Reshetikhin–Turaev functor on an expression that presents `L_λ ∪ T` and
`Δ = ∑_i θ_i⁻¹ (dim V_i)²`.

See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: a relation over all presentations, uniqueness not built in; colouring by the Kirby object is expanded over the simple objects; no value unless the category is modular with scalar endomorphisms of simple objects and `D² = dim C`; a crossing of sign `+` is the braiding; `δ = D / Δ`. -/
def IsGraphInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) (T : RibbonGraphB.InManifold C o)
    (n : ℤ) (z : k) : Prop :=
  (TensorCat.IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
    D ^ 2 = TensorCat.premodularDim k θ ∧
    ∃ (_ : Fintype (TensorCat.SimpleClass C)) (m : ℕ)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (Tb : Knot.Tube L)
      (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin m → Fin Λ.graph.ribbons) (F : (Fin m → TensorCat.SimpleClass C) → k),
      CGP.IsSurgeryPresentation Tb φ Λ κ T ∧
      (∀ col : Fin m → TensorCat.SimpleClass C, ∃ Λ' G,
        Λ.IsRecolouring κ (fun j => (col j).out) Λ' ∧ Λ'.IsPresentedBy G ∧
          RibbonDiagramB.eval θ G = F col • 𝟙 (𝟙_ C)) ∧
      z = anomalyFactor k θ D n * (surgeryFactor k θ D ((L.linkingMatrix fun j =>
            (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
          ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F col)

end ReshetikhinTuraev

namespace ReshetikhinTuraev

variable (k : Type v) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The data `obj`, `map`, `μ`, `u` are the Reshetikhin–Turaev graph field theory of the modular
category with twist `θ` and the square root `D` of its dimension: a symmetric monoidal functor
on all decorated cobordisms, which is the universal construction on its own numbers of closed
cobordisms, these being `τ(M, T, n)` on the connected ones.

See more: cmrss-reshetikhin-turaev-tqfts p.12
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: disconnected closed cobordisms get their numbers from monoidality; the universal construction is described up to isomorphism; the anomaly is `D / Δ`. -/
def IsGraphTQFT (θ : 𝟭 C ≅ 𝟭 C) (D : k) (obj : DecoratedSurface C → ModuleCat.{v} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) : Prop :=
  IsGraphFunctor obj map μ u ∧
    IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u ∧
    ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), ConnectedSpace X.toBordismB.carrier →
      ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
        (∃ z, IsGraphInvariant k θ D T X.weight z) ∧
          ∀ z, IsGraphInvariant k θ D T X.weight z →
            u.hom ≫ map X ≫ u.inv = z • 𝟙 (𝟙_ (ModuleCat.{v} k))

end ReshetikhinTuraev

end
