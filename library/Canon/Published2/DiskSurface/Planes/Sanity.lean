/-
Tests for the disjoint unions of planes.
-/
import Canon.Published2.DiskSurface.Planes
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.FactorizationHomology.PlanePoints
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover

/-!
# Tests for the disjoint unions of planes

* The embeddings of the disjoint union of `n` planes in a surface are the families of `n` embeddings
  of the plane with disjoint images.
* It has `n` components.
* Every finite disjoint union of disks is isomorphic to exactly one of these surfaces.
-/

noncomputable section

namespace Published2.DiskSurface.PlanesSanity

open CategoryTheory FactorizationHomology InfinityCat

universe u

variable {s : Bool} {n : ℕ}

/-- **An embedding of `n` planes** in a surface is a family of `n` embeddings of the plane with
disjoint images: the surface is the disjoint union of `n` copies of the plane in the category of
surfaces. -/
theorem isDisjointUnion : IsDisjointUnion (Surface.forget.{u} s) (fun _ => Surface.plane s)
    (planes s n).toSurface fun i : Fin n => inclusion i (Surface.plane s) :=
  Surface.isDisjointUnion_of_cover _ (disjoint_inclusion _) <| Set.eq_univ_of_forall fun p =>
    Set.mem_iUnion.2 ⟨p.1, (range_inclusion p.1 (Surface.plane s)).ge rfl⟩

/-- **The number of planes** is the number of components. -/
theorem card_components : Nat.card (ConnectedComponents (planes.{u} s n).toSurface) = n := by
  let f : C((planes.{u} s n).toSurface, Fin n) :=
    ⟨Sigma.fst, continuous_sigma fun _ => continuous_const⟩
  have h : Function.Bijective f.continuous.connectedComponentsLift := by
    refine ⟨fun a b => ?_, fun i => ⟨ConnectedComponents.mk (⟨i, ModelDisk.ofPlane 0⟩ :
      Σ _ : Fin n, Surface.plane.{u} s), rfl⟩⟩
    obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨⟨j, y⟩, rfl⟩ := ConnectedComponents.surjective_coe b
    rintro (rfl : i = j)
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    exact (isPreconnected_range (continuous_sigmaMk (σ := fun _ : Fin n => Surface.plane.{u} s)
      (i := i))).subset_connectedComponent ⟨y, rfl⟩ ⟨x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective _ h), Nat.card_fin]

/-- The disjoint union of a family is unique up to isomorphism. -/
theorem nonempty_iso {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type u}
    {ι : Type} {M : ι → C} {S T : C} {f : ∀ i, M i ⟶ S} {g : ∀ i, M i ⟶ T}
    (hS : IsDisjointUnion U M S f) (hT : IsDisjointUnion U M T g) : Nonempty (S ≅ T) := by
  obtain ⟨a, ha⟩ := hS.2.2.2.2 _ _ hT.1 hT.2.1
  obtain ⟨b, hb⟩ := hT.2.2.2.2 _ _ hS.1 hS.2.1
  exact ⟨⟨a, b, hS.hom_ext fun i => by rw [reassoc_of% ha, hb, Category.comp_id],
    hT.hom_ext fun i => by rw [reassoc_of% hb, ha, Category.comp_id]⟩⟩

/-- Isomorphic surfaces have the same number of components. -/
theorem card_components_congr {M N : Surface.{u} s} (e : M ≅ N) :
    Nat.card (ConnectedComponents M) = Nat.card (ConnectedComponents N) := by
  have h : ∀ {M N : Surface.{u} s} (e : M ≅ N) (c : ConnectedComponents M),
      (Surface.Hom.toContinuousMap e.inv).continuous.connectedComponentsMap
        ((Surface.Hom.toContinuousMap e.hom).continuous.connectedComponentsMap c) = c :=
      fun {M N} e c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine congrArg ConnectedComponents.mk ?_
    have h1 := congrArg (fun f => Surface.Hom.toContinuousMap f x) e.hom_inv_id
    rwa [Surface.Hom.toContinuousMap_comp, Surface.Hom.toContinuousMap_id] at h1
  exact Nat.card_congr ⟨_, _, h e, h e.symm⟩

/-- **Every disjoint union of disks** is isomorphic to the disjoint union of `n` planes, for exactly
one number `n`. -/
theorem existsUnique_iso (D : DiskSurface.{u} s false) :
    ∃! n, Nonempty (D.toSurface ≅ (planes s n).toSurface) := by
  obtain ⟨k, σ, φ, hσ, -, hd, hc⟩ := D.property
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  obtain ⟨e₀⟩ := nonempty_iso (Surface.isDisjointUnion_of_cover φ hd hc) (isDisjointUnion (n := k))
  refine ⟨k, ⟨e₀⟩, fun n ⟨e⟩ => ?_⟩
  rw [← card_components (s := s) (n := n), card_components_congr (e.symm ≪≫ e₀), card_components]

end Published2.DiskSurface.PlanesSanity

end
