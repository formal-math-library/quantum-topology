/-
The identity functor and the composite of two equivariant functors.
-/
import Canon.Published2.EquivariantFunctor.Structure

/-!
# Composition of equivariant functors

## Main definitions

* `Published2.EquivariantFunctor.id`, `Published2.EquivariantFunctor.comp`: the identity functor
  and the composite of two equivariant functors.
-/

namespace Published2

open CategoryTheory TensorCat

universe w v v' v'' u u' u''

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

namespace EquivariantFunctor

variable {T : CategoryGroupAction G C} {T' : CategoryGroupAction G D}
  {T'' : CategoryGroupAction G E}

variable (T) in
/-- The identity functor of a category with an action of `G`, as a `G`-equivariant functor: its
isomorphisms are identities at every object.

See more: dgno-braided-fusion-i p.34 -/
protected def id : EquivariantFunctor T T where
  functor := 𝟭 C
  iso g := NatIso.ofComponents fun X => Iso.refl ((T.F g).obj X)
  isEquivariant g h X := by simp

/-- The composite of two `G`-equivariant functors. Its isomorphism for `g` at an object `X` is the
image under the second functor of that of the first functor at `X`, followed by that of the second
functor at the image of `X`.

See more: egno-tensor-categories p.151 -/
protected def comp (F : EquivariantFunctor T T') (F' : EquivariantFunctor T' T'') :
    EquivariantFunctor T T'' where
  functor := F.functor ⋙ F'.functor
  iso g := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (F.iso g) F'.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.functor (F'.iso g) ≪≫
      (Functor.associator _ _ _).symm
  isEquivariant g h X := by
    have h₁ := F.isEquivariant g h X
    have h₂ := F'.isEquivariant g h (F.functor.obj X)
    have h₃ := (F'.iso g).hom.naturality ((F.iso h).hom.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
      Functor.comp_map, Functor.comp_obj, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h₃, ← h₂, ← F'.functor.map_comp_assoc, h₁]
    simp only [Functor.map_comp, Category.assoc]

end EquivariantFunctor

end Published2
