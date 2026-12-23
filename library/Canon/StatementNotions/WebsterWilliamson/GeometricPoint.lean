import Canon.StatementNotions.WebsterWilliamson.LisseEtale

/-!
# Geometric points of a quotient stack

Over the algebraic closure of the base field, we describe a geometric point of a quotient stack by
choosing a scheme smooth over the stack together with a point of that scheme.

## Main definitions

* `WebsterWilliamson.QuotientStack.GeometricPoint Q E`: the category of geometric points, in which
  the morphisms are the étale maps.
-/

open CategoryTheory

namespace WebsterWilliamson

namespace QuotientStack

variable {K : Type} [Field K]

variable (Q : QuotientStack K) (E : Type)
  [Field E] [Algebra K E] [Algebra.IsSeparable K E]

/-- Pairs of a smooth affine scheme over the quotient stack and an `E`-valued point of it. -/
def GeometricPoint : Type 1 :=
  (V : LisseEtale Q E) × {pt : V.ring →ₐ[K] E // pt.comp V.structureMap = AlgHom.id K E}

variable {Q E}

namespace GeometricPoint

section

variable (p : GeometricPoint Q E)

/-- The smooth scheme on which the geometric point lies. -/
def scheme : LisseEtale Q E :=
  p.1

/-- Evaluation of functions on the scheme at the chosen point. -/
def value : p.scheme.ring →ₐ[K] E :=
  p.2.1

theorem value_comp_structureMap : p.value.comp p.scheme.structureMap = AlgHom.id K E :=
  p.2.property

end

/-- Geometric points form a category: a morphism is an étale map between the underlying schemes
which carries the point of the source to the point of the target. -/
instance :
    Category (GeometricPoint Q E) where
  Hom p q := {f : p.scheme ⟶ q.scheme // LisseEtale.IsEtale f ∧ p.value.comp f.algHom = q.value}
  id p := ⟨𝟙 p.scheme, .id, AlgHom.comp_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.1.comp g.2.1, by
    rw [LisseEtale.algHom_comp, ← AlgHom.comp_assoc, f.2.2, g.2.2]⟩
  id_comp := fun _ ↦
    Subtype.ext <| Category.id_comp _
  comp_id := fun _ ↦
    Subtype.ext <| Category.comp_id _
  assoc := fun _ _ _ ↦
    Subtype.ext <| Category.assoc _ _ _

/-- The functor that discards the point and retains only its scheme. -/
def forget :
    GeometricPoint Q E ⥤ LisseEtale Q E where
  obj p := p.scheme
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

end GeometricPoint

end QuotientStack

end WebsterWilliamson
