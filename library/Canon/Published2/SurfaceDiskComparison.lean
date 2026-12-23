/-
The comparison of the partially ordered set of disjoint unions of disks in an oriented surface with
the ∞-category of disks over the surface.
-/
import Canon.Lemmas.Links2.SurfaceDiskComparison

/-!
# From the disks in an oriented surface to the disks over it

The disjoint unions of disks in an oriented surface `M` form a partially ordered set `Disj(M)`.  In
the ∞-category of disks over `M` a disjoint union of disks is embedded in `M`, and the embeddings
may be moved by isotopies.  Every member of `Disj(M)` is an object of this ∞-category through its
inclusion.

## Main definition

* `Published2.SurfaceDiskComparison.comparison M`: the map from the nerve of `Disj(M)` to the
  ∞-category of disks over `M`.
-/

universe u

open CategoryTheory SSet FactorizationHomology InfinityCat

namespace Published2.SurfaceDiskComparison

attribute [local instance] uliftCategory

/-- The **comparison functor** `N(Disj(M)) → Disk_{2/M}` for an oriented surface `M`, from the nerve
of the partially ordered set `Disj(M)` of the open subsets of `M` that are finite disjoint unions of
disks to the ∞-category of oriented disks over `M`.  It sends the open subset `U`, with the
orientation of `M`, to the inclusion of `U` in `M`, and a chain `U₀ ⊆ ⋯ ⊆ U_m` to the simplex given
by the inclusions in each other and in `M`, in which all isotopies are constant.

See more: ayala-francis-tanaka-stratified p.24
See more: lurie-ha p.974
Convention: the manifolds of p.974 are topological, here `M` is an oriented smooth surface, which may have a boundary; a member `U` of `Disj(M)` is itself the surface over `M`, so that no parametrisation of its disks is chosen. -/
noncomputable def comparison (M : Surface.{u} false) :
    nerve (ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) ⟶
      (fullSlice ((Disk2Op.{u} false false).preimage (underlying (Mfld2Op.{u} false).2).ι)
        (yonedaEquiv.symm (Mfld2Op.vertex M)) : SSet.{u + 1}) :=
  Subcomplex.lift (toSlice M) (by
    rintro m _ ⟨σ, rfl⟩
    change (toSlice M ≫ altSliceOver.forget _ ≫ Subcomplex.ι _).app m σ ∈
      (Disk2Op false false).obj m
    rw [← Category.assoc, toSlice_forget]
    exact fun v i => DiskOpens.isDiskUnion_restrict (σ.obj (v.toOrderHom 0)).down.2)

end Published2.SurfaceDiskComparison
