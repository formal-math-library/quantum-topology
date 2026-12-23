import Canon.Published3.FactorizationHomology.DiskUnions.Sanity
import Canon.Published3.FactorizationHomology.OpenDisks

/-!
# Tests for the open disks in a manifold

* The projection from the disks over `M` to the disks forgets the embeddings, and factorization
  homology is the colimit of the projection followed by the disk algebra.
* The functor to the disks over `M`: its values at `U` and at `U ⊆ V`; every disk over `M` has
  morphisms to and from its image, over a homeomorphism and its inverse.
-/

namespace Published3.OpenDisksSanity

universe u

open CategoryTheory FactorizationHomology InfinityCat IsFactorizationHomology MonoidalCategory
open FurtherTheory.GluedHomology Opposite Simplicial SSet TopologicalSpace Topology
open openDisks (Index toDiskUnionsOver)

noncomputable section

variable {n : ℕ}

/-! ### The projection -/

/-- The projection sends an embedding of a disk union in `M` to its source. -/
theorem toDisks_app_diskVertex {D M : Mfld.{u} n} (φ : D ⟶ M)
    (hD : MfldOp.pt D ∈ (DiskOp.{u} n).obj (op ⦋0⦌)) :
    ((diskUnionsOver.toDisks M).app (op ⦋0⦌) (diskVertex φ hD)).1 = mfldVertex n D :=
  forget_app_sliceVertex φ

/-- The square of the disks over `M`, the slice over `M`, the disks and the manifolds commutes. -/
theorem toDisks_comp_diskInclusion (M : Mfld.{u} n) :
    diskUnionsOver.toDisks M ≫ diskInclusion n = (diskUnionsOver n M).ι ≫ altSliceOver.forget _ :=
  rfl

/-- Factorization homology is a colimit of the projection to the disks followed by the disk
algebra. -/
theorem isFactorizationHomology_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] (A : (AlgDisk.{u} n q).obj _⦋0⦌) (M : Mfld.{u} n)
    (F : MfldOp.{u} n ⟶ V) :
    IsFactorizationHomology n q A M F ↔
      ∃ (h : (diskUnionsOver n M : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
        (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        ι₀ ≫ h ≫ (underlying q).ι =
            diskUnionsOver.toDisks M ≫ (DiskOp n).fromPreimage _ ≫ AlgDisk.toHom n q A ∧
          x.1 = F.app _ (MfldOp.pt M) ∧ IsColimitCocone h x :=
  Iff.rfl

/-! ### The functor to the disks over the manifold -/

variable (M : Mfld.{u} n)

/-- There is a morphism from `U` to `V` in the category of `Disj(M)` exactly when `U ⊆ V`, and at
most one. -/
theorem nonempty_hom_iff (U V : Index M) :
    (Nonempty (U ⟶ V) ↔ U.down.1 ≤ V.down.1) ∧ Subsingleton (U ⟶ V) :=
  ⟨⟨fun ⟨f⟩ => f.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩, ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩⟩

/-- The diagram sends `U ⊆ V` to the inclusion of `U` in `V`, and its cocone consists of the
inclusions in `M`. -/
theorem diagram_map_apply {U V : Index M} (f : U ⟶ V) (x : U.down.1) :
    (((openDisks.diagram M).map f).1 x).1 = x.1 ∧ ((openDisks.cocone M).ι.app U).1 x = x.1 :=
  ⟨rfl, rfl⟩

/-- The functor sends an open subset to its inclusion in `M`. -/
theorem toDiskUnionsOver_app (U : Index M) :
    ((toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U)).1 =
      sliceVertex ((openDisks.cocone M).ι.app U) := by
  obtain ⟨h, hv⟩ := altSliceOver.exists_eq_coneVertex _
    ((toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U)).1
  refine hv.trans (altSliceOver.coneVertex_congr ?_ _ _)
  have e := congrArg (fun φ => φ.app (op ⦋1⦌)
    (((nerve (Index M)).σ 0 (nerveEquiv.symm U), yonedaEquiv (𝟙 Δ[1])) :
      (nerve (Index M) ⊗ Δ[1]) _⦋1⦌))
    (altSliceOver.liftCocone_cocone _ (openDisks.ι₁_nerveCocone M))
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg (fun z => (altSliceOver.cocone _).app (op ⦋1⦌)
      (z, yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))))
      (NatTrans.naturality_apply (altSliceOver.liftCocone _ (openDisks.ι₁_nerveCocone M))
        (SimplexCategory.σ 0).op _).symm
  · exact congrArg ((MfldOp.ofNerveUnderlying n).app (op ⦋1⦌))
      ((component_eq_app_σ (nerveCocone (openDisks.cocone M)) (nerveEquiv.symm U)).symm.trans
        (component_nerveHomotopy (openDisks.cocone M).ι U))

/-- Followed by the projection, the functor is the nerve of the diagram of the open disks and their
inclusions. -/
theorem toDiskUnionsOver_comp_toDisks :
    toDiskUnionsOver M ≫ diskUnionsOver.toDisks M ≫ diskInclusion n =
      nerveMap (openDisks.diagram M) ≫ MfldOp.ofNerveUnderlying n :=
  (altSliceOver.liftCocone_forget _ (openDisks.ι₁_nerveCocone M)).trans (ι₀_nerveCocone_assoc _ _)

/-- The source of the disk over `M` that an open subset gives is this open subset. -/
theorem toDisks_app_toDiskUnionsOver_app (U : Index M) :
    ((diskUnionsOver.toDisks M).app (op ⦋0⦌)
      ((toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U))).1 =
        mfldVertex n ((openDisks.diagram M).obj U) :=
  (congrArg _ (toDiskUnionsOver_app M U)).trans (forget_app_sliceVertex _)

/-- Every disk over `M` is equivalent to an open subset: there are morphisms from it to the value of
the functor at its image and back. -/
theorem exists_edges (s : (diskUnionsOver n M : SSet.{u + 1}) _⦋0⦌) :
    ∃ U : Index M, Nonempty (Edge s ((toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U))) ∧
      Nonempty (Edge ((toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U)) s) := by
  obtain ⟨D, f, hD, rfl⟩ := exists_eq_diskVertex s
  have hf : IsOpenEmbedding f.1 := (allManifolds n).isOpenEmbedding_of_injective
    (allManifolds_of_isFinitaryManifold _ D.2) (allManifolds_of_isFinitaryManifold _ M.2)
    f.1.continuous f.2.injective
  let U : Index M := ⟨⟨⟨Set.range f.1, hf.isOpen_range⟩, ((pt_mem_diskOp_iff D).1 hD).imp
    fun _ ⟨e⟩ => ⟨hf.isEmbedding.toHomeomorph.symm.trans e⟩⟩⟩
  let φ : D ≃ₜ (openDisks.diagram M).obj U := hf.isEmbedding.toHomeomorph
  let h : D ⟶ (openDisks.diagram M).obj U := ⟨φ, φ.isEmbedding⟩
  let h' : (openDisks.diagram M).obj U ⟶ D := ⟨φ.symm, φ.symm.isEmbedding⟩
  let g : (openDisks.diagram M).obj U ⟶ M := (openDisks.cocone M).ι.app U
  have hg := (pt_mem_diskOp_iff ((openDisks.diagram M).obj U)).2 U.down.2
  have hU : (toDiskUnionsOver M).app (op ⦋0⦌) (nerveEquiv.symm U) = diskVertex g hg :=
    Subtype.ext (toDiskUnionsOver_app M U)
  have h₂ : h' ≫ f = g :=
    Subtype.ext (ContinuousMap.ext fun x => congrArg Subtype.val (φ.apply_symm_apply x))
  obtain ⟨a, -⟩ := exists_edge_diskVertex h g hD hg
  obtain ⟨b, -⟩ := exists_edge_diskVertex h' f hg hD
  rw [h₂] at b
  refine ⟨U, ?_⟩
  rw [hU]
  exact ⟨⟨a⟩, ⟨b⟩⟩

end

end Published3.OpenDisksSanity
