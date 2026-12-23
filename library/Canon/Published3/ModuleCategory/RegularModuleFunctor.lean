/-
Module functors from a monoidal category to a right module category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Module functors from the regular right module category

A homomorphism of right modules from a ring to a module over it is the multiplication with the image
of the unit. In the same way a module functor from a monoidal category to a right module category
over it is the action on its value at the unit object, up to an isomorphism.

## Main definition

* `Published3.regularModuleFunctorIso F`: the isomorphism of module functors from `F` to the functor
  `d ↦ F (𝟙_ D) ⊙ᵣ d`.
-/

universe v₁ v₂ u₁ u₂

namespace Published3

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction D M]

/-- A **module functor `F` from the regular right module category** `D` to a right module category
`M` is isomorphic to the functor `d ↦ F (𝟙_ D) ⊙ᵣ d`: the isomorphism goes from `F d` through
`F (𝟙_ D ⊗ d)`, by the unit constraint of `D` and the structure isomorphism of `F`. It is an
isomorphism of module functors, that is, it respects the structure isomorphisms.

See more: egno-tensor-categories p.54
Convention: `M` is any right module category over `D`; the source takes `M = D` and writes `L` for the left multiplication. -/
def regularModuleFunctorIso (F : D ⥤ M) [F.RightLinear D] :
    {e : F ≅ actionLeft D (F.obj (𝟙_ D)) // ∀ c d : D, μᵣ F c d ≫ e.hom.app (c ⊗ d) =
      e.hom.app c ⊵ᵣ d ≫ (αᵣ (F.obj (𝟙_ D)) c d).inv} :=
  ⟨NatIso.ofComponents
    (fun d => F.mapIso (λ_ d).symm ≪≫ (Functor.RightLinear.μᵣIso F (𝟙_ D) d).symm)
    fun {d d'} f => by
      have h : F.map (𝟙_ D ◁ f) ≫ δᵣ F (𝟙_ D) d' = δᵣ F (𝟙_ D) d ≫ F.obj (𝟙_ D) ⊴ᵣ f :=
        δᵣ_naturality_right F (𝟙_ D) f
      change F.map f ≫ F.map (λ_ d').inv ≫ δᵣ F (𝟙_ D) d' =
        (F.map (λ_ d).inv ≫ δᵣ F (𝟙_ D) d) ≫ F.obj (𝟙_ D) ⊴ᵣ f
      rw [Category.assoc, ← h, ← F.map_comp_assoc, ← F.map_comp_assoc, leftUnitor_inv_naturality],
  fun c d => by
    have h1 : F.map ((λ_ c).inv ▷ d) ≫ δᵣ F (𝟙_ D ⊗ c) d = δᵣ F c d ≫ F.map (λ_ c).inv ⊵ᵣ d :=
      δᵣ_naturality_left F (λ_ c).inv d
    have h2 : δᵣ F (𝟙_ D) (c ⊗ d) ≫ (αᵣ (F.obj (𝟙_ D)) c d).hom =
        F.map (α_ (𝟙_ D) c d).inv ≫ δᵣ F (𝟙_ D ⊗ c) d ≫ δᵣ F (𝟙_ D) c ⊵ᵣ d :=
      δᵣ_associativity F (𝟙_ D) c d
    change μᵣ F c d ≫ F.map (λ_ (c ⊗ d)).inv ≫ δᵣ F (𝟙_ D) (c ⊗ d) =
      (F.map (λ_ c).inv ≫ δᵣ F (𝟙_ D) c) ⊵ᵣ d ≫ (αᵣ (F.obj (𝟙_ D)) c d).inv
    rw [← cancel_mono (αᵣ (F.obj (𝟙_ D)) c d).hom, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, h2, comp_actionHomLeft, leftUnitor_tensor_inv,
      ← F.map_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, reassoc_of% h1]
    exact Functor.RightLinear.μᵣ_comp_δᵣ_assoc F c d _⟩

end Published3
