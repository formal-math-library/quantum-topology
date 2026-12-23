/-
The isomorphisms of the inverse of an equivariant equivalence.
-/
import Canon.TensorCat.CategoryGroupAction

/-!
# The isomorphisms of the inverse of an equivariant equivalence

## Main definitions

* `Published2.EquivariantFunctor.inverseIso e s g`: the isomorphism from `T'_g` followed by the
  inverse of `e` to the inverse of `e` followed by `T_g`.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- Let `e` be an equivalence between two categories with actions of `G`, and let `s g` be an
isomorphism from `T_g` followed by `e` to `e` followed by `T'_g`. This is the isomorphism from
`T'_g` followed by the inverse `e⁻¹` to `e⁻¹` followed by `T_g`. At an object `Y` it is the
composite `e⁻¹ T'_g Y ≅ e⁻¹ T'_g e e⁻¹ Y ≅ e⁻¹ e T_g e⁻¹ Y ≅ T_g e⁻¹ Y` of the inverse of the
counit, the inverse of `s g` and the inverse of the unit.

See more: standard textbooks -/
def inverseIso (e : C ≌ D) (s : ∀ g, T.F g ⋙ e.functor ≅ e.functor ⋙ T'.F g) (g : G) :
    T'.F g ⋙ e.inverse ≅ e.inverse ⋙ T.F g :=
  NatIso.ofComponents (fun Y => e.inverse.mapIso ((T'.F g).mapIso (e.counitIso.app Y).symm ≪≫
      ((s g).app (e.inverse.obj Y)).symm) ≪≫ (e.unitIso.app ((T.F g).obj (e.inverse.obj Y))).symm)
    (fun {Y Y'} f => by
      have h₁ := (s g).inv.naturality (e.inverse.map f)
      have h₂ := e.counitIso.inv.naturality f
      have h₃ := e.unitIso.inv.naturality ((T.F g).map (e.inverse.map f))
      simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
      simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, Iso.trans_hom,
        Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
      rw [← h₃, ← e.inverse.map_comp_assoc, ← e.inverse.map_comp_assoc, Category.assoc, ← h₁,
        ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₂])

/-- The image under the equivalence of the isomorphism of its inverse, with the unit eliminated. -/
theorem map_inverseIso_hom_app (e : C ≌ D)
    (s : ∀ g, T.F g ⋙ e.functor ≅ e.functor ⋙ T'.F g) (g : G) (Y : D) :
    e.functor.map ((inverseIso e s g).hom.app Y) = e.counitIso.hom.app ((T'.F g).obj Y) ≫
      (T'.F g).map (e.counitIso.inv.app Y) ≫ (s g).inv.app (e.inverse.obj Y) := by
  simp [inverseIso]

end Published2.EquivariantFunctor
