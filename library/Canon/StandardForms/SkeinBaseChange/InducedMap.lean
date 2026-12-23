import Canon.StandardForms.SkeinBaseChange.Recolour
import Canon.Skein.Module.RibbonCoefficients
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The map of skein modules induced by a functor and an extension of scalars

Let `K` be an algebra over `k`, let `V` be a `k`-linear ribbon category, `W` a `K`-linear one and
`Φ : V ⥤ W` a monoidal functor.  The natural map of skein modules sends `1 ⊗ [T]` to the class of
the graph `T` recoloured by `Φ`.  As the classes of graphs span, at most one `K`-linear map does
this; that one exists is a theorem for each functor.

## Main definitions

* `StandardForms.SkeinBaseChange.IsInducedMap`: a linear map is the natural map induced by `Φ`.
-/

open CategoryTheory MonoidalCategory TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {k : Type*} [CommRing k] {K : Type*} [CommRing K] [Algebra k K]
  {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
  {W : Type*} [Category W] [MonoidalCategory W] [RightRigidCategory W] [BraidedCategory W]
  [Preadditive W] [Linear K W] [MonoidalPreadditive W] [MonoidalLinear K W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- The linear map `φ : K ⊗_k Sk_V(M) → Sk_W(M)` is the **natural map induced by the monoidal
functor** `Φ : V ⥤ W`: for every ribbon graph `T` of `M` and every graph `T'` which is `T`
recoloured by `Φ`, it sends `1 ⊗ [T]` to `[T']`.

See more: gjs-finiteness-skein-modules p.33
Convention: the page leaves the map implicit; it is determined on classes of graphs, which span, so it is unique; twists are arguments, and no compatibility of Φ with them is asked. -/
def IsInducedMap (Φ : V ⥤ W) [Φ.Monoidal] (θ : 𝟭 V ≅ 𝟭 V) (θ' : 𝟭 W ≅ 𝟭 W)
    (φ : K ⊗[k] RibbonSkein.skeinModule k θ o →ₗ[K] RibbonSkein.skeinModule K θ' o) : Prop :=
  ∀ (T : RibbonGraphB.InManifold V o) (T' : RibbonGraphB.InManifold W o),
    IsRecolouring Φ T T' →
      φ (1 ⊗ₜ RibbonSkein.skeinModule.mk k θ T) = RibbonSkein.skeinModule.mk K θ' T'

end StandardForms.SkeinBaseChange

end
