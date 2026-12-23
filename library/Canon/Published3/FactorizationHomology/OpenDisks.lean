import Canon.Lemmas.FurtherTheory.GluedHomology.GoodCover
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Published2.DiskOpens

/-!
# Open disks in a manifold

The factorization homology of a manifold `M` is a colimit over the ∞-category `Disk_{n/M}` of the
disks over `M`, the embeddings in `M` of disjoint unions of finitely many copies of `ℝ^n`.  The
diagram is the projection to the ∞-category of disks, followed by a disk algebra.

The open subsets of `M` that are disjoint unions of finitely many copies of `ℝ^n` form a partially
ordered set `Disj(M)`, `Published2.DiskOpens.diskUnions n M`.  Its nerve is a rigid version of
`Disk_{n/M}`, in which the disks may move.

## Main definitions

* `Published3.diskUnionsOver.toDisks M`: the projection from the disks over `M` to the disks.
* `Published3.openDisks.toDiskUnionsOver M`: the functor from the nerve of `Disj(M)` to the disks
  over `M`.
-/

universe u

open CategoryTheory FactorizationHomology InfinityCat MonoidalCategory SSet Simplicial

noncomputable section

namespace Published3

variable {n : ℕ}

/-- The projection from the disks over the manifold `M` to the disks, which forgets the embeddings
in `M`.  For a disk algebra `A` the factorization homology of `M` is the colimit of this projection
followed by `A`.

See more: ayala-francis-factorization-homology p.9 ; ayala-francis-factorization-homology p.14 -/
def diskUnionsOver.toDisks (M : Mfld.{u} n) :
    (diskUnionsOver n M : SSet.{u + 1}) ⟶ (diskUnions n : SSet.{u + 1}) :=
  (diskUnions n).fromPreimage (altSliceOver.forget _)

namespace openDisks

/-- The elements of `Disj(M)`, in the universe of all finitary manifolds. -/
def Index (M : Mfld.{u} n) : Type (u + 1) :=
  ULift.{u + 1} (Published2.DiskOpens.diskUnions n M)

/-- The category of the partially ordered set `Disj(M)`: there is one morphism from `U` to `V` when
`U ⊆ V`, and none otherwise. -/
instance Index.instCategory (M : Mfld.{u} n) : Category.{u} (Index M) where
  Hom U V := ULift.{u} (PLift (U.down.1 ≤ V.down.1))
  id _ := ⟨⟨le_rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩

/-- The open disks of `M` and their inclusions, as a diagram of manifolds. -/
def diagram (M : Mfld.{u} n) : Index M ⥤ Mfld.{u} n where
  obj U := ⟨TopCat.of U.down.1, U.down.2.elim fun _ ⟨e⟩ =>
    FurtherTheory.GluedHomology.isFinitaryManifold_of_homeomorph_fin_prod e⟩
  map f := ⟨⟨Set.inclusion f.down.down, by fun_prop⟩, .inclusion f.down.down⟩

/-- The inclusions of the open disks in `M`. -/
def cocone (M : Mfld.{u} n) : Limits.Cocone (diagram M) where
  pt := M
  ι := { app := fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, .subtypeVal⟩ }

/-- The inclusions of the open disks in `M`, as a cocone in the ∞-category of manifolds. -/
def nerveCocone (M : Mfld.{u} n) :
    nerve (Index M) ⊗ Δ[1] ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) :=
  InfinityCat.nerveCocone (cocone M) ≫
    Subcomplex.lift (MfldOp.ofNerve n) (range_le_fibre _ _ _ (MfldOp.ofNerve_comp_proj n))

/-- The inclusions of the open disks end at `M`. -/
theorem ι₁_nerveCocone (M : Mfld.{u} n) :
    ι₁ ≫ nerveCocone M = const (IsFactorizationHomology.mfldVertex n M) :=
  (ι₁_nerveCocone_assoc _ _).trans (const_comp _ _)

/-- The open disks are disks. -/
theorem range_liftCocone_le (M : Mfld.{u} n) :
    Subcomplex.range (altSliceOver.liftCocone _ (ι₁_nerveCocone M)) ≤ diskUnionsOver n M := by
  rintro d _ ⟨σ, rfl⟩
  have h : (altSliceOver.liftCocone _ (ι₁_nerveCocone M) ≫ altSliceOver.forget _).app d σ ∈
      (diskUnions n).obj d := by
    rw [altSliceOver.liftCocone_forget]
    exact fun v _ => (σ.obj (v.toOrderHom 0)).down.2
  exact h

/-- The functor from the nerve of the partially ordered set `Disj(M)` to the ∞-category of disks
over `M` that sends an open subset `U` to its inclusion in `M`, and `U ⊆ V` to the inclusion of `U`
in `V`.

See more: lurie-ha p.974
Convention: `M` is a finitary manifold; all spaces homeomorphic to disjoint unions of copies of `ℝ^n` are disks, so that no parametrisation of an open disk has to be chosen. -/
def toDiskUnionsOver (M : Mfld.{u} n) : nerve (Index M) ⟶ (diskUnionsOver n M : SSet.{u + 1}) :=
  Subcomplex.lift (altSliceOver.liftCocone _ (ι₁_nerveCocone M)) (range_liftCocone_le M)

end openDisks

end Published3
