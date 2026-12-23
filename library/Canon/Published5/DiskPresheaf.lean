/-
The presheaf of spaces on disjoint unions of planes that a surface gives.
-/
import Canon.FactorizationHomology.SurfaceDisks

/-!
# The presheaf of embedded disks of a surface

A surface `M` gives the spaces of embeddings in `M` of the finite disjoint unions of planes, on
which the embeddings of these disjoint unions in each other act.

## Main definitions

* `Published5.Disks s`: the category of the finite disjoint unions of planes.
* `Published5.diskPresheaf s`: the functor that sends a surface `M` to this presheaf of spaces.
-/

universe u

open CategoryTheory FactorizationHomology

namespace Published5

/-- The finite disjoint unions of planes, with their standard framings (`s` is `true`) or
orientations (`s` is `false`). -/
def Disks (s : Bool) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := Surface.{u} s) (Surface.IsDiskUnion false)

namespace Disks

/-- The category of the disjoint unions of planes: all the embeddings between them, as surfaces. -/
noncomputable instance (s : Bool) : Category.{u} (Disks.{u} s) :=
  ObjectProperty.FullSubcategory.category _

/-- The inclusion of the disjoint unions of planes in the category of surfaces. -/
noncomputable def inclusion (s : Bool) : Disks.{u} s ⥤ Surface.{u} s :=
  ObjectProperty.ι _

end Disks

/-- The *restricted Yoneda functor* `M ↦ E_M` of the surfaces with a framing (`s` is `true`) or an
orientation (`s` is `false`).

The presheaf of spaces `E_M` lives on the finite disjoint unions `D` of planes.  Its value at `D` is
the space of embeddings of `D` in `M`, with the compact-open topology, and an embedding `D ⟶ D'`
acts by precomposition.  An embedding of `M` in `N` gives a map from `E_M` to `E_N` by composition.
An embedding of oriented surfaces preserves the orientations; an embedding of framed surfaces comes
with a homotopy from the framing that is pulled back along it to that of its source.

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.5
Convention: this is the case n = 2, where B is BSO(2) (oriented surfaces) or a point (framed surfaces); smooth surfaces, which may have corners, and smooth embeddings stand for the topological manifolds of the source; a presheaf on the topological category of disks is a functor to topological spaces, whose action is continuous on the spaces of embeddings. -/
noncomputable def diskPresheaf (s : Bool) : Surface.{u} s ⥤ (Disks.{u} s)ᵒᵖ ⥤ TopCat.{u} where
  obj M :=
    { obj := fun D => TopCat.of ((Disks.inclusion s).obj D.unop ⟶ M)
      map := fun i => TopCat.ofHom ⟨fun f => (Disks.inclusion s).map i.unop ≫ f,
        (Surface.continuous_comp s _ _ _).comp (continuous_const.prodMk continuous_id)⟩
      map_id := fun D => by ext f; exact Category.id_comp f
      map_comp := fun i j => by ext f; exact Category.assoc _ _ f }
  map g :=
    { app := fun D => TopCat.ofHom ⟨fun f => f ≫ g,
        (Surface.continuous_comp s _ _ _).comp (continuous_id.prodMk continuous_const)⟩
      naturality := fun D D' i => by ext f; exact Category.assoc _ f g }
  map_id M := by ext D f; exact Category.comp_id f
  map_comp g h := by ext D f; exact (Category.assoc f g h).symm

end Published5
