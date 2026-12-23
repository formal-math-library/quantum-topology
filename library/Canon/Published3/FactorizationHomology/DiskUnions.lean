/-
Finite disjoint unions of Euclidean spaces and the ∞-categories that they form.
-/
import Canon.FactorizationHomology.Basic

/-!
# Disk unions

The spaces homeomorphic to a disjoint union of finitely many copies of `ℝ^n` are the objects of the
∞-category of `n`-disks, a full subcategory of the ∞-category of `n`-manifolds and embeddings.
Factorization homology of a manifold `M` is a colimit over the disk unions embedded in `M`.

## Main definitions

* `Published3.IsDiskUnion n X`: the space `X` is a disjoint union of finitely many copies of `ℝ^n`.
* `Published3.diskUnions n`: the ∞-category of disk unions and embeddings.
* `Published3.diskInclusion n`: its inclusion in the ∞-category of manifolds and embeddings.
* `Published3.diskUnionsOver n M`: the ∞-category of disk unions embedded in the manifold `M`.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FactorizationHomology

namespace Published3

/-- The topological space `X` is a **disk union** of dimension `n`: it is homeomorphic to a disjoint
union of finitely many copies of the Euclidean space `ℝ^n`.  The empty space is one.

See more: ayala-francis-factorization-homology p.12 -/
def IsDiskUnion (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ m : ℕ, Nonempty (X ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))

variable (n : ℕ)

/-- The **∞-category of `n`-disks**: the disk unions of dimension `n` and the spaces of all
embeddings between them, a full subcategory of the ∞-category of finitary `n`-manifolds and
embeddings.

See more: ayala-francis-factorization-homology p.9
Convention: the topological category is taken as an ∞-category by the homotopy coherent nerve; the disjoint union, which makes it symmetric monoidal, is forgotten. -/
noncomputable def diskUnions : (underlying (MfldOp.proj.{u} n) : SSet.{u+1}).Subcomplex :=
  (DiskOp n).preimage (underlying (MfldOp.proj n)).ι

/-- The **inclusion of disks in manifolds**: the functor from the ∞-category of disk unions to the
∞-category of finitary `n`-manifolds and embeddings.

See more: ayala-francis-factorization-homology p.14
Convention: finitary manifolds, those with a finite good cover; the disjoint union is forgotten. -/
noncomputable def diskInclusion :
    (diskUnions.{u} n : SSet.{u+1}) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u+1}) :=
  (diskUnions n).ι

/-- The **∞-category of disks over the manifold `M`**: the full subcategory of the slice over `M` of
the ∞-category of finitary `n`-manifolds and embeddings whose objects are the embeddings of disk
unions in `M`.

See more: ayala-francis-factorization-homology p.9
Convention: no tangential structure; the slice is the fat slice, which is equivalent to the other one. -/
noncomputable def diskUnionsOver (M : Mfld.{u} n) :
    (altSliceOver (SSet.yonedaEquiv.symm (IsFactorizationHomology.mfldVertex n M))).Subcomplex :=
  IsFactorizationHomology.diskOver n M

end Published3
