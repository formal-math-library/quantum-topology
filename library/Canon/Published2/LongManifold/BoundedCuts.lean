import Canon.HigherCat.NUple
import Canon.Published2.LongManifold.Cuts

/-!
# The simplicial space of long manifolds with cuts in one Euclidean space

For a fixed `N` the smooth families of long manifolds with `p + 1` cuts that lie in `ℝ^N × ℝ` form
a simplicial set in the parameter. With the selections of cuts these simplicial sets are a
simplicial space, the nerve of the sheaf of posets of manifolds in `ℝ^N × ℝ` with a regular value.

## Main definitions

* `Published2.LongManifold.BoundedCuts F E d N p l`: the families with `p + 1` cuts in `ℝ^N × ℝ`
  over the extended simplex of dimension `l`.
* `Published2.LongManifold.boundedCutsLevel F E d N p`: the simplicial set that they form.
* `Published2.LongManifold.boundedCuts F E d N`: the simplicial space that these form.
-/

namespace Published2.LongManifold

open Bundle CategoryTheory HigherBord

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A smooth family over the extended simplex of dimension `l` of **long manifolds in `ℝ^N × ℝ`
with `p + 1` cuts**: a family of long manifolds with cuts in `ℝ^∞ × ℝ` all of whose points have
only `N` coordinates beside the time.

See more: gmtw-homotopy-type-cobordism p.14
See more: gmtw-homotopy-type-cobordism p.16
Convention: N is d - 1 + n in the source. -/
@[ext]
structure BoundedCuts (d N p l : ℕ) extends LongCuts F E d p l where
  /-- The coordinates in `ℝ^∞` from the `N`-th on vanish. -/
  coordinate_eq_zero : ∀ z ∈ graph, ∀ i, N ≤ i → z.1.1.1 i = 0

/-- The **simplicial set of long manifolds in `ℝ^N × ℝ` with `p + 1` cuts**: its `l`-simplices are
the smooth families over the extended simplex of dimension `l`, and its operators are the pullbacks
along the maps of extended simplices.

See more: gmtw-homotopy-type-cobordism p.8
See more: gmtw-homotopy-type-cobordism p.16
Convention: the simplicial set of the sheaf at the extended simplices, of which the source's representing space is the realisation. -/
def boundedCutsLevel (d N p : ℕ) : SSet.{0} where
  obj L := BoundedCuts F E d N p L.unop.len
  map f := TypeCat.ofHom fun W =>
    { W.spatial f.unop.toOrderHom with
      coordinate_eq_zero := fun z hz => W.coordinate_eq_zero (GraphInf.map f.unop.toOrderHom z) hz }
  map_id L := by
    ext W : 3
    exact BoundedCuts.ext (congrArg LongCuts.graph W.spatial_id) (congrArg LongCuts.cut W.spatial_id)
  map_comp f g := by
    ext W : 3
    have h := W.spatial_comp g.unop.toOrderHom f.unop.toOrderHom
    exact BoundedCuts.ext (congrArg LongCuts.graph h) (congrArg LongCuts.cut h)

/-- The **simplicial space of long manifolds in `ℝ^N × ℝ` with cuts**: its `p`-th space is the
simplicial set of families with `p + 1` cuts, and its simplicial operators select cuts. It is the
nerve of the sheaf of posets of manifolds in `ℝ^N × ℝ` with a regular value.

See more: gmtw-homotopy-type-cobordism p.14
See more: gmtw-homotopy-type-cobordism p.16
Convention: spaces are simplicial sets. -/
def boundedCuts (d N : ℕ) : HigherCat.NUpleSimplicialSpace.{0} 1 where
  obj P := boundedCutsLevel F E d N (P.unop 0).len
  map g :=
    { app := fun _ => TypeCat.ofHom fun W =>
        { W.reindex (g.unop 0).toOrderHom with coordinate_eq_zero := W.coordinate_eq_zero }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Published2.LongManifold
