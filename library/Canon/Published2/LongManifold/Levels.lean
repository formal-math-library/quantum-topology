import Canon.Published2.LongManifold.Cuts
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The simplicial space of long manifolds with cuts

The smooth families of long manifolds with `p + 1` cuts form a simplicial set in the parameter, and
with the selections of cuts these simplicial sets form a simplicial space. It is the nerve of the
sheaf of posets of long manifolds with a regular value. The families that are products near their
cuts form a simplicial subspace; between the first and the last cut they are the chains of morphisms
of the cobordism category.

## Main definitions

* `Published2.LongManifold.longCutsLevel F E d p`: the simplicial set of long manifolds with `p + 1`
  cuts.
* `Published2.LongManifold.longCuts F E d`: the simplicial space that these form.
* `Published2.LongManifold.straightCutsLevel F E d p`, `Published2.LongManifold.straightCuts F E d`:
  the same for the families that are products near their cuts.
-/

namespace Published2.LongManifold

open Bundle CategoryTheory

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The **simplicial set of long manifolds with `p + 1` cuts**: its `l`-simplices are the smooth
families over the extended simplex of dimension `l`, and its operators are the pullbacks along the
maps of extended simplices.

See more: gmtw-homotopy-type-cobordism p.8
See more: gmtw-homotopy-type-cobordism p.16
Convention: the simplicial set of the sheaf at the extended simplices, of which the source's representing space is the realisation. -/
def longCutsLevel (d p : ℕ) : SSet.{0} where
  obj L := LongCuts F E d p L.unop.len
  map f := TypeCat.ofHom fun W => W.spatial f.unop.toOrderHom
  map_id L := by
    ext W : 3
    exact W.spatial_id
  map_comp f g := by
    ext W : 3
    exact W.spatial_comp g.unop.toOrderHom f.unop.toOrderHom

/-- The **simplicial space of long manifolds with cuts**: its `p`-th space is the simplicial set of
families with `p + 1` cuts, and its simplicial operators select cuts. It is the nerve of the sheaf
of posets of long manifolds with a regular value.

See more: gmtw-homotopy-type-cobordism p.16
Convention: spaces are simplicial sets. -/
def longCuts (d : ℕ) : SimplicialObject SSet.{0} where
  obj P := longCutsLevel F E d P.unop.len
  map g :=
    { app := fun _ => TypeCat.ofHom fun W => W.reindex g.unop.toOrderHom
      naturality := fun _ _ _ => rfl }

/-- The **simplicial set of straight long manifolds with `p + 1` cuts**, the simplicial subset of
the families that are products near each of their cuts.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 3)
See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.16 -/
def straightCutsLevel (d p : ℕ) : (longCutsLevel F E d p).Subcomplex where
  obj _ := {W | W.IsStraight}
  map f _ hW := LongCuts.IsStraight.spatial hW f.unop.toOrderHom

/-- The **simplicial space of straight long manifolds with cuts**: its `p`-th space is the
simplicial set of straight families with `p + 1` cuts, and its simplicial operators select cuts. It
is the nerve of the sheaf of posets of long manifolds with a value near which they are products.

See more: standard notion (S. Galatius, O. Randal-Williams, Monoids of moduli spaces of manifolds, Section 3)
See more: gmtw-homotopy-type-cobordism p.11
See more: gmtw-homotopy-type-cobordism p.16
Convention: spaces are simplicial sets. -/
def straightCuts (d : ℕ) : SimplicialObject SSet.{0} where
  obj P := straightCutsLevel F E d P.unop.len
  map g :=
    { app := fun _ => TypeCat.ofHom fun W => ⟨W.1.reindex g.unop.toOrderHom, W.2.reindex _⟩
      naturality := fun _ _ _ => rfl }

end Published2.LongManifold
