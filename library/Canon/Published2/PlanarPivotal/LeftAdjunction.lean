/-
The chosen adjoint of a 1-morphism as its left adjoint.
-/
import Canon.CategoryTheory.Bicategory.Pivotal

/-!
# The left adjunction in a planar pivotal 2-category

In a planar pivotal 2-category the chosen right adjoint `f*` of a 1-morphism `f` is its left
adjoint as well, because `f** = f`.

## Main definitions

* `Published2.PlanarPivotal.leftAdj P f`: the adjunction `f* ⊣ f`.
-/

namespace Published2.PlanarPivotal

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B)

private theorem left_triangle {a b : B} {f : b ⟶ a} {g h : a ⟶ b} (A : f ⊣ g) (e : g = h) :
    leftZigzag (A.unit ≫ eqToHom (congrArg (f ≫ ·) e))
      (eqToHom (congrArg (· ≫ f) e.symm) ≫ A.counit) = (λ_ f).hom ≫ (ρ_ f).inv := by
  subst e
  simp

private theorem right_triangle {a b : B} {f : b ⟶ a} {g h : a ⟶ b} (A : f ⊣ g) (e : g = h) :
    rightZigzag (A.unit ≫ eqToHom (congrArg (f ≫ ·) e))
      (eqToHom (congrArg (· ≫ f) e.symm) ≫ A.counit) = (ρ_ h).hom ≫ (λ_ h).inv := by
  subst e
  simp

/-- The adjunction `f* ⊣ f` of a 1-morphism `f : a ⟶ b` of a planar pivotal 2-category, where
`f* : b ⟶ a` is the chosen right adjoint of `f`: it is the chosen adjunction `f* ⊣ f**` of `f*`,
read along the equality `f** = f`. Its unit and counit are 2-morphisms `𝟙 b ⟶ f* ≫ f` and
`f ≫ f* ⟶ 𝟙 a`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.48 -/
def leftAdj {a b : B} (f : a ⟶ b) : P.dual f ⊣ f where
  unit := (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))
  counit := eqToHom (congrArg (· ≫ P.dual f) (P.dual_dual f).symm) ≫ (P.adj (P.dual f)).counit
  left_triangle := left_triangle (P.adj (P.dual f)) (P.dual_dual f)
  right_triangle := right_triangle (P.adj (P.dual f)) (P.dual_dual f)

end Published2.PlanarPivotal
