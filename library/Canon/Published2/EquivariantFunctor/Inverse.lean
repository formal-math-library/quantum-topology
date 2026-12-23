/-
The inverse of an equivariant equivalence.
-/
import Canon.Published2.EquivariantFunctor.InverseIso
import Canon.Published2.EquivariantFunctor.Structure

/-!
# The inverse of an equivariant equivalence

## Main definitions

* `Published2.EquivariantFunctor.inverse`: the inverse of an equivariant equivalence.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- The inverse of an equivalence between two categories with actions of `G` that is a
`G`-equivariant functor, as a `G`-equivariant functor: its isomorphisms are built from the unit
and the counit of the equivalence and from the given isomorphisms.

See more: standard textbooks -/
protected def inverse (e : C ≌ D) (s : ∀ g, T.F g ⋙ e.functor ≅ e.functor ⋙ T'.F g)
    (hs : IsEquivariant T T' e.functor s) : EquivariantFunctor T' T where
  functor := e.inverse
  iso := inverseIso e s
  isEquivariant g k Y := by
    apply e.functor.map_injective
    have h₁ := (s g).inv.naturality ((inverseIso e s k).hom.app Y)
    have h₂ := e.counitIso.hom.naturality ((T'.γ g k).hom.app Y)
    have h₃ := (T'.γ g k).hom.naturality (e.counitIso.inv.app Y)
    have h₄ := hs g k (e.inverse.obj Y)
    simp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj,
      map_inverseIso_hom_app] at h₁ h₂ h₃
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, map_inverseIso_hom_app,
      map_inverseIso_hom_app, reassoc_of% h₂,
      ← cancel_mono ((s (g * k)).hom.app (e.inverse.obj Y))]
    simp only [Category.assoc, h₄]
    rw [← reassoc_of% h₁, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Functor.comp_obj,
      Category.comp_id, h₃]

end Published2.EquivariantFunctor
