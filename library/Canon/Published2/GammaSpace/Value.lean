/-
The values of a Γ-space at simplicial finite pointed sets.
-/
import Canon.CobordismProgram.DeloopingSpectrum

/-!
# Values of Γ-spaces at simplicial finite pointed sets

A Γ-space `A` has a value `A(K)` at every simplicial finite pointed set `K`, such as the simplicial
spheres `S^n`.

## Main definitions

* `Published2.GammaSpace.value`: the simplicial set `A(K)`, the diagonal of `[k] ↦ A(K_k)`.
* `Published2.GammaSpace.sphere n`: the simplicial sphere `S^n`.
-/

universe u

open CategoryTheory HigherCat Opposite

namespace Published2.GammaSpace

/-- The **value** `A(K)` of a Γ-space `A` at a simplicial finite pointed set `K`, as a functor of
`A` and `K`: the diagonal of the bisimplicial set `[k] ↦ A(K_k)`.  So a `k`-simplex of `A(K)` is a
`k`-simplex of the simplicial set `A(K_k)`.

See more: schwede-symmetric-spectra p.152
Convention: a simplicial finite pointed set is a functor from the opposite of the simplex category to Segal's category `Γ`; the value of `A` at `⟨0⟩` need not be a point. -/
def value : (SegalGamma ⥤ SSet.{u}) ⥤ (SimplexCategoryᵒᵖ ⥤ SegalGamma) ⥤ SSet.{u} where
  obj A :=
    { obj := fun K => K.prod' (𝟭 _) ⋙ Functor.uncurry.obj A
      map := fun φ => Functor.whiskerRight (NatTrans.prod' φ (𝟙 _)) _
      map_id := fun K => by
        ext k x
        exact ConcreteCategory.congr_hom ((Functor.uncurry.obj A).map_id (K.obj k, k)) x
      map_comp := fun φ ψ => by
        ext k x
        exact ConcreteCategory.congr_hom ((congrArg (Functor.uncurry.obj A).map
          (Prod.ext rfl (Category.comp_id (𝟙 k)).symm)).trans ((Functor.uncurry.obj A).map_comp
            ((φ.app k, 𝟙 k) : (_, k) ⟶ (_, k)) ((ψ.app k, 𝟙 k) : (_, k) ⟶ (_, k)))) x }
  map g := { app := fun K => Functor.whiskerLeft _ (Functor.uncurry.map g) }

/-- The **simplicial sphere** `S^n` as a simplicial finite pointed set: the `n`-th smash power of
the circle `Δ[1]/∂Δ[1]`.

See more: schwede-symmetric-spectra p.35
Convention: the smash powers are formed from the left, `S^(n+1) = S^n ∧ S^1`, and `S^0` is the constant `⟨1⟩`. -/
def sphere (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SegalGamma :=
  CobordismProgram.sphereIndex n

end Published2.GammaSpace
