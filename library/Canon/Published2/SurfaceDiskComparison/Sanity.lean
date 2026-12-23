/-
Tests of the comparison functor of disks in an oriented surface.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.Links2.DiskOpens
import Canon.Published2.SurfaceDiskComparison

/-!
# Tests of the comparison functor of disks in an oriented surface

* its value at a member `U` of `Disj(M)` is the inclusion of `U` in `M`;
* followed by the functor that forgets the embedding in `M`, it is the nerve of `U ↦ U`;
* for the plane itself the whole plane is a member of `Disj(M)`, and its value is an isomorphism.
-/

namespace Published2.SurfaceDiskComparison.Sanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FactorizationHomology InfinityCat

attribute [local instance] uliftCategory

variable (M : Surface.{u} false)

/-- Without the embeddings in `M`, a chain of disjoint unions of disks goes to this chain of
surfaces. -/
theorem comparison_forget :
    comparison M ≫ Subcomplex.ι _ ≫ altSliceOver.forget _ = nerveMap (disks M) ≫ ofNerve :=
  toSlice_forget M

/-- The cocone of the comparison functor is that of the inclusions in `M`. -/
private theorem cocone_toSlice :
    (toSlice M ▷ Δ[1]) ≫ altSliceOver.cocone (Mfld2Op.vertex M) = cylinder M := by
  have h := altSliceOver.whiskerRight_comp_cocone (toSlice M)
  have h' := congrArg ((lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1]) ≫ ·)
    (h.trans (altSliceOver.lift_eval _ _ _ _))
  simpa only [← comp_whiskerRight_assoc, lift_fst, lift_fst_assoc, MonoidalCategory.id_whiskerRight,
    Category.id_comp] using h'

/-- The object over `M` given by `U` is the inclusion of `U` in `M`. -/
theorem comparison_obj (U : ULift.{u + 1} (DiskOpens.smoothDiskUnions M.corners 2 M)) :
    yonedaEquiv (lift (SSet.const ((comparison M).app (op ⦋0⦌) (nerveEquiv.symm U)).1) (𝟙 Δ[1]) ≫
        altSliceOver.cocone (Mfld2Op.vertex M)) =
      ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ (M.ofRestrict U.down.1)) := by
  have h : lift (SSet.const ((comparison M).app (op ⦋0⦌) (nerveEquiv.symm U)).1) (𝟙 Δ[1]) =
      lift (SSet.const (nerveEquiv.symm U)) (𝟙 Δ[1]) ≫ (toSlice M ▷ Δ[1]) := by
    rw [lift_whiskerRight]
    exact congrArg (lift · (𝟙 _)) (const_comp _ _).symm
  rw [h, Category.assoc, cocone_toSlice, cylinder, ← Category.assoc, SSet.yonedaEquiv_comp]
  exact congrArg _ (component_nerveHomotopy _ U)

/-- The plane is a disjoint union of disks in itself, and the object over the plane that it gives is
an isomorphism. -/
theorem exists_iso_plane : ∃ (U : ULift.{u + 1} (DiskOpens.smoothDiskUnions
      (Surface.plane.{u} false).corners 2 (Surface.plane.{u} false)))
    (e : (disks _).obj U ≅ Surface.plane.{u} false), U.down.1 = ⊤ ∧
      yonedaEquiv (lift (SSet.const ((comparison _).app (op ⦋0⦌) (nerveEquiv.symm U)).1) (𝟙 Δ[1]) ≫
        altSliceOver.cocone (Mfld2Op.vertex _)) =
      ofNerve.app (op ⦋1⦌) (ComposableArrows.mk₁ e.hom) := by
  let M : Surface.{u} false := Surface.plane false
  have hM : (⊤ : TopologicalSpace.Opens M) ∈ DiskOpens.smoothDiskUnions M.corners 2 M := by
    let e := planeDiffeomorph.{u}.symm
    exact DiskOpens.mem_smoothDiskUnions_iff_exists_isLocalDiffeomorph.2
      ⟨1, fun _ => e, fun _ => e.isLocalDiffeomorph, fun _ => e.injective,
        fun i j h => absurd (Subsingleton.elim i j) h, by
          rw [Set.iUnion_const]
          exact e.surjective.range_eq⟩
  have hr : Set.univ ⊆ Set.range (Surface.Hom.toContinuousMap (M.ofRestrict ⊤)) := fun x _ =>
    ⟨⟨x, trivial⟩, M.toContinuousMap_ofRestrict ⊤ _⟩
  obtain ⟨j, hj⟩ := Surface.exists_comp_eq_of_range_subset (M.ofRestrict ⊤) (𝟙 M)
    ((Set.subset_univ _).trans hr)
  have := Surface.mono_of_hom (M.ofRestrict ⊤)
  let e : M.restrict ⊤ ≅ M :=
    ⟨M.ofRestrict ⊤, j, (cancel_mono (M.ofRestrict ⊤)).1 (by simp [hj]), hj⟩
  exact ⟨⟨⊤, hM⟩, e, rfl, comparison_obj M ⟨⊤, hM⟩⟩

end Published2.SurfaceDiskComparison.Sanity
