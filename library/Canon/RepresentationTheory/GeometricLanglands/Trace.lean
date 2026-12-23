import Canon.CategoryTheory.Bicategory.Shadow
import Canon.CategoryTheory.Monoidal.Hochschild
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe u w₁ v₁ u₁

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Bicategory.Shadow

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type u} [CommRing k]

/-- The Θ-series trace functional `Θ(M_{F,Σ}) : Z(M_{F,Σ}) → k`.
For a shadow `S` valued in `k`-modules, a Θ 1-morphism `θ : z ⟶ u` with right adjoint `θR`, an
endomorphism `f = Z(F)` of `z = Z(Σ)` with invariance isomorphism `e : f ≫ θ ≅ θ`, and an
identification `ε` of the trace of `𝟙 u` with `k`: the map on traces `Tr(z, f) → Tr(u, 𝟙 u)`
induced by `θ` and the 2-cell `f ≫ θ ⟶ θ ≫ 𝟙 u` (unit of the adjunction, `e`, cyclicity,
counit), followed by `ε`, as a `k`-linear functional on the trace `Z(M_{F,Σ}) = Tr(z, f)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §D.7.4, unnumbered.
Catalogue: rt-con-trace-series-functional-mapping-torus. -/
def thetaSeriesTrace (S : Shadow B (ModuleCat.{u} k)) {z u : B}
    (ε : (S.obj u).obj (𝟙 u) ≅ 𝟙_ (ModuleCat.{u} k)) {θ : z ⟶ u} {θR : u ⟶ z} (adj : θ ⊣ θR)
    {f : z ⟶ z} (e : f ≫ θ ≅ θ) : (S.obj z).obj f →ₗ[k] k :=
  (S.trMap adj (e.hom ≫ (Bicategory.rightUnitor θ).inv) ≫ ε.hom).hom

end CategoryTheory.Bicategory.Shadow
