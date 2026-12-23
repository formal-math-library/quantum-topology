import Canon.Bridge.Proofs.ReshetikhinTuraev.Components
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic

/-!
# The Reshetikhin–Turaev invariant as the multiplicative value of the other part of the library

## Main results

* `ReshetikhinTuraev.isInvariant_iff_eq_of_otherValue`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe w v u

namespace ReshetikhinTuraev

/-- The multiplicative value of a closed oriented manifold in the other part of the library is its only
Reshetikhin–Turaev invariant. -/
theorem isInvariant_iff_eq_of_otherValue {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
    [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → IsSimpleObject k X)
    {D : k} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) {x : k}
    (hx : Canon.IsMultiplicativeReshetikhinTuraevValue k C D
      { carrier := Manifold.OverEuclidean 3 M
        orientation := (Manifold.OverEuclidean.orientation 3 o).toOther } x) (z : k) :
    IsInvariant k (TensorCat.otherTwist C) D M o z ↔ z = x := by
  classical
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  rw [← isInvariant_overEuclidean_iff o z,
    isInvariant_iff_multiplicativeValue hx.1 (TensorCat.isModular_of_otherModular k) hsplit
      { carrier := Manifold.OverEuclidean 3 M
        orientation := Manifold.OverEuclidean.orientation 3 o }]
  exact ⟨fun hz => Canon.IsMultiplicativeReshetikhinTuraevValue.unique
      (fun _ _ _ _ h hy hy' =>
        Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy') hz hx,
    fun hz => hz ▸ hx⟩

end ReshetikhinTuraev
