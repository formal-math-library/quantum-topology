/-
The homomorphisms of topologically free modules over an h-adic algebra.
-/
import Canon.Hadic.Module
import Canon.Lemmas.FormalHom.SeriesAdic

/-!
# Homomorphisms of topologically free modules

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`.  The homomorphisms between two
topologically free modules `V[[h]]` and `W[[h]]` over `A` are the `k⟦X⟧`-linear maps that commute
with the action of `A`.  They form a module over `k⟦X⟧`, and they are the morphisms of the category
of topologically free modules.

## Main definition

* `Published3.moduleHoms M N`: the `k⟦X⟧`-module of the homomorphisms from `M` to `N`.
-/

universe u v

namespace Published3

open PowerSeries Hadic FormalHom

/-- The homomorphisms from `V[[h]]` to `W[[h]]`, for two topologically free modules over the algebra
`A` over `k⟦X⟧`: the `k⟦X⟧`-linear maps `f : V[[h]] → W[[h]]` with `f (a v) = a f(v)` for all `a` in
`A` and all formal series `v`.  They form a submodule of the `k⟦X⟧`-module of all linear maps.

See more: etingof-kazhdan-quantization-lie-bialgebras p.7
See more: etingof-kazhdan-quantization-lie-bialgebras p.21 -/
noncomputable def moduleHoms {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
    (M N : TopologicallyFreeModule k A) : Submodule k⟦X⟧ (Series M.V →ₗ[k⟦X⟧] Series N.V) where
  carrier := {f | ∀ (a : A) (v : Series M.V),
    f (Series.endAlgEquiv (M.ρ a) v) = Series.endAlgEquiv (N.ρ a) (f v)}
  add_mem' hf hg a v := by simp only [LinearMap.add_apply, hf a v, hg a v, map_add]
  zero_mem' a v := by simp only [LinearMap.zero_apply, map_zero]
  smul_mem' c f hf a v := by simp only [LinearMap.smul_apply, hf a v, map_smul]

end Published3
