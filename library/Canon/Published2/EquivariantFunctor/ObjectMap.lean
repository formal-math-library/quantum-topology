/-
The images of equivariant objects under equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Structure
import Canon.TensorCat.EquivariantObject

/-!
# The images of equivariant objects

## Main definitions

* `Published2.EquivariantFunctor.mapObj F X`: the image of the equivariant object `X` under the
  equivariant functor `F`.
-/

namespace Published2.EquivariantFunctor

open CategoryTheory TensorCat

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}

/-- The image of an equivariant object `(X, u)` under a `G`-equivariant functor `F`: the object
`F X` with the isomorphism from `T'_g (F X)` to `F X` that is the inverse of that of `F` for `g`,
from `T'_g (F X)` to `F (T_g X)`, followed by `F (u_g)`.

See more: dgno-braided-fusion-i p.34 -/
def mapObj (F : EquivariantFunctor T T') (X : EquivariantObject T) : EquivariantObject T' where
  obj := F.functor.obj X.obj
  u g := ((F.iso g).app X.obj).symm ≪≫ F.functor.mapIso (X.u g)
  comm g h := by
    have h₁ : (T'.γ g h).hom.app (F.functor.obj X.obj) ≫ (F.iso (g * h)).inv.app X.obj =
        (T'.F g).map ((F.iso h).inv.app X.obj) ≫ (F.iso g).inv.app ((T.F h).obj X.obj) ≫
          F.functor.map ((T.γ g h).hom.app X.obj) := by
      rw [← cancel_mono ((F.iso (g * h)).hom.app X.obj)]
      simp only [Category.assoc, F.isEquivariant g h X.obj]
      rw [Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc,
        Iso.inv_hom_id_app]
      simp
    have h₂ := (F.iso g).inv.naturality (X.u h).hom
    simp only [Functor.comp_map, Functor.comp_obj] at h₂
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    rw [reassoc_of% h₂, ← Functor.map_comp, ← X.comm g h, Functor.map_comp, reassoc_of% h₁]

end Published2.EquivariantFunctor
