/-
Circles act on the cobordisms with one interval by disjoint union.
-/
import Canon.BarNatan.Cob3
import Canon.Topology.Knot.Khovanov.TangleOneOne.IntervalCobordism
import Canon.Lemmas.BarNatan.RenamingCoherence
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# `M1` as a module category over `M`

The category `M` of circles and surfaces is `BarNatan.Cob3 0`. It is monoidal under disjoint
union and acts on `M1` by disjoint union.

## Main definitions

* `BarNatan.Cob3.monoidalCategory`: the monoidal category `M`.
* `Khovanov.IntervalCob.disjointUnionAction`: its action on `M1`.
-/

open CategoryTheory MonoidalCategory

namespace BarNatan

/-- A renaming of the circles as an isomorphism of `Cob3 0`. -/
def Cob3.isoOfRename {X Y : Cob3 0} (a : (Cob3.smoothing X).Iso (Cob3.smoothing Y)) : X ≅ Y where
  hom := Cob3.homMk (Cobordism.ofIso a)
  inv := Cob3.homMk (Cobordism.ofIso a.symm)
  hom_inv_id := Cobordism.ofIso_comp_ofIso_symm a
  inv_hom_id := Cobordism.ofIso_symm_comp_ofIso a

/-- The operations of the disjoint union on `Cob3 0`. -/
@[instance_reducible]
def Cob3.monoidalStruct : MonoidalCategoryStruct (Cob3 0) where
  tensorObj X Y := Cob3.of ((Cob3.smoothing X).union (Cob3.smoothing Y))
  whiskerLeft X _ _ f :=
    Cob3.homMk ((Cobordism.id (Cob3.smoothing X)).disjointUnion (Cob3.cob f))
  whiskerRight f Y :=
    Cob3.homMk ((Cob3.cob f).disjointUnion (Cobordism.id (Cob3.smoothing Y)))
  tensorHom f g := Cob3.homMk ((Cob3.cob f).disjointUnion (Cob3.cob g))
  tensorUnit := Cob3.of (Smoothing.circles 0)
  associator X Y Z := Cob3.isoOfRename
    (Smoothing.unionAssoc (Cob3.smoothing X) (Cob3.smoothing Y) (Cob3.smoothing Z))
  leftUnitor X := Cob3.isoOfRename (Smoothing.emptyUnion (Cob3.smoothing X))
  rightUnitor X := Cob3.isoOfRename (Smoothing.unionEmpty (Cob3.smoothing X))

/-- The category `M` of closed one-manifolds and oriented surfaces between them is monoidal under
disjoint union, with the empty manifold as unit and the canonical identifications of disjoint
unions as constraints.

See more: kock-frobenius-algebras-2d-tqft-notes p.11 ; kock-frobenius-algebras-2d-tqft-notes p.13
Convention: the case `n = 2` of the source, the one that acts on `M1`; a closed one-manifold is recorded as the finite set of its circles and a class of surfaces, by the classification of surfaces, as a `BarNatan.Cobordism`; the orientations of the circles are those induced by the surface and are not recorded. -/
instance Cob3.monoidalCategory : MonoidalCategory (Cob3 0) :=
  letI := Cob3.monoidalStruct
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Cobordism.disjointUnion_id _ _)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      Cobordism.disjointUnion_comp (Cob3.cob f₁) (Cob3.cob f₂) (Cob3.cob g₁) (Cob3.cob g₂))
    (associator_naturality := fun _ _ _ => Cobordism.disjointUnion_assoc_natural _ _ _)
    (leftUnitor_naturality := fun _ => Cobordism.emptyUnion_natural _)
    (rightUnitor_naturality := fun _ => Cobordism.unionEmpty_natural _)
    (pentagon := fun _ _ _ _ => Cobordism.unionAssoc_pentagon _ _ _ _)
    (triangle := fun _ _ => Cobordism.union_triangle _ _)

end BarNatan

namespace Khovanov.IntervalCob

open BarNatan

/-- **`M1` as a module category over `M`**: the pair of an object `a` of `M` and an object `α` of
`M1` goes to `a ⊔ α`, whose interval is that of `α` with the same ends, and a pair of surfaces to
their disjoint union; the two structural isomorphisms are the canonical identifications of
disjoint unions.

See more: egno-tensor-categories p.148 -/
instance disjointUnionAction : MonoidalLeftAction (Cob3 0) IntervalCob where
  actionObj a α := ⟨(Cob3.smoothing a).union α.smoothing⟩
  actionHomLeft f α := homMk ((Cob3.cob f).disjointUnion (Cobordism.id α.smoothing))
  actionHomRight a _ _ g :=
    homMk ((Cobordism.id (Cob3.smoothing a)).disjointUnion (surface g))
  actionHom f g := homMk ((Cob3.cob f).disjointUnion (surface g))
  actionAssocIso a b α :=
    isoOfRename (Smoothing.unionAssoc (Cob3.smoothing a) (Cob3.smoothing b) α.smoothing)
  actionUnitIso α := isoOfRename (Smoothing.emptyUnion α.smoothing)
  actionHom_def f g := hom_ext <| by
    refine Eq.trans ?_ (Cobordism.disjointUnion_comp _ _ _ _).symm
    rw [Cobordism.comp_id, Cobordism.id_comp]
    rfl
  actionHomRight_id _ _ := hom_ext (Cobordism.disjointUnion_id _ _)
  id_actionHomLeft _ _ := hom_ext (Cobordism.disjointUnion_id _ _)
  actionHom_comp f₁ f₂ g₁ g₂ := hom_ext (Cobordism.disjointUnion_comp _ _ _ _).symm
  actionAssocIso_hom_naturality f g h := hom_ext (Cobordism.disjointUnion_assoc_natural _ _ _)
  actionUnitIso_hom_naturality f := hom_ext (Cobordism.emptyUnion_natural _).symm
  whiskerLeft_actionHomLeft a {b b'} f α := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hom_ext (Cobordism.disjointUnion_assoc_natural _ _ _)
  whiskerRight_actionHomLeft {a a'} b f α := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    refine hom_ext ((Cobordism.disjointUnion_assoc_natural _ _ _).trans ?_)
    rw [Cobordism.disjointUnion_id]
    rfl
  associator_actionHom a b c α := hom_ext (Cobordism.unionAssoc_pentagon _ _ _ _)
  leftUnitor_actionHom a α := hom_ext (Cobordism.emptyUnion_assoc _ _).symm
  rightUnitor_actionHom a α := hom_ext (Cobordism.union_triangle _ _).symm

end Khovanov.IntervalCob
