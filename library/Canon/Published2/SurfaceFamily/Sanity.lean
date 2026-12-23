import Canon.FactorizationHomology.SurfaceDisks.Sanity
import Canon.FactorizationHomology.SurfaceOperad.Sanity
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Published2.SurfaceFamily

/-!
# Tests for finite families of surfaces
-/

namespace Published2.SurfaceFamilySanity

universe u

open CategoryTheory FactorizationHomology InfinityCat Simplicial TopologicalSpace Opposite

variable {s b : Bool}

/-- The ∞-category of surfaces under disjoint union is the coherent nerve of the category of finite
families of surfaces. -/
theorem simplicialNerve_surfaceFamily : SimplicialNerve (SurfaceFamily.{u} s) = (Mfld2Op.{u} s).1 :=
  rfl

/-- The family of the surfaces `M i`. -/
abbrev family {n : ℕ} (M : Fin n → Surface.{u} s) : SurfaceFamily.{u} s :=
  ⟨n, M⟩

/-- The inclusions of open subsets of a surface are a morphism from their family to the surface
exactly when the open subsets are pairwise disjoint. -/
theorem exists_hom_ofRestrict_iff (M : Surface.{u} s) {n : ℕ} (W : Fin n → Opens M) :
    (∃ f : family (fun i => M.restrict (W i)) ⟶ family fun _ : Fin 1 => M,
      ∀ i, f.1 i = Sum.inr ⟨0, M.ofRestrict (W i)⟩) ↔
        Pairwise (Function.onFun Disjoint fun i => (W i : Set M)) := by
  rw [← Surface.isHom_ofRestrict_iff]
  exact ⟨fun ⟨f, hf⟩ => funext hf ▸ f.2, fun h => ⟨⟨_, h⟩, fun _ => rfl⟩⟩

/-- Surfaces that go to the same surface have disjoint images. So a morphism from a family to a
single surface that is not empty has at most one section. -/
theorem section_unique {M : Surface.{u} false} [Nonempty M] {X : SurfaceFamily.{u} false}
    (f : X ⟶ ⟨1, fun _ => M⟩) {i j : ⟨1, fun _ => M⟩ ⟶ X} (hi : i ≫ f = 𝟙 _)
    (hj : j ≫ f = 𝟙 _) : i = j := by
  have key (i : ⟨1, fun _ => M⟩ ⟶ X) (hi : i ≫ f = 𝟙 _) : ∃ (a : Fin X.1) (g : M ⟶ X.2 a)
      (h : X.2 a ⟶ M), i.1 0 = Sum.inr ⟨a, g⟩ ∧ f.1 a = Sum.inr ⟨0, h⟩ ∧ g ≫ h = 𝟙 M :=
    (OperadicNerve.Fam.compComponent_eq_inr_iff (i.1 0) f.1 0 (𝟙 M)).1
      (congrArg (fun F => F.1 0) hi)
  obtain ⟨a, g, h, hg, hh, hgh⟩ := key i hi
  obtain ⟨b, g', h', hg', hh', hgh'⟩ := key j hj
  have hx {a : Fin X.1} {g : M ⟶ X.2 a} {h : X.2 a ⟶ M} (hgh : g ≫ h = 𝟙 M) (x : M) :
      (Surface.forget false).map h ((Surface.forget false).map g x) = x :=
    ((Surface.forget false).map_comp_apply g h x).symm.trans <|
      (congrArg (fun k => (Surface.forget false).map k x) hgh).trans
        ((Surface.forget false).map_id_apply M x)
  obtain rfl : a = b := by
    by_contra hab
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact Set.disjoint_left.1 (f.2.2 a b 0 h h' hab hh hh') ⟨_, hx hgh x⟩ ⟨_, hx hgh' x⟩
  obtain rfl : h = h' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hh.symm.trans hh'))).2
  obtain rfl : g = g' := Subtype.ext <| ContinuousMap.ext fun x =>
    f.2.1 a 0 h hh ((hx hgh x).trans (hx hgh' x).symm)
  exact Subtype.ext (funext fun k => Subsingleton.elim 0 k ▸ hg.trans hg'.symm)

/-- The families of disjoint unions of disks are families of objects of the category of disks. -/
def diskFamilyEquiv : DiskFamily.{u} s b ≃ Σ k : ℕ, (Fin k → DiskSurface.{u} s b) where
  toFun X := ⟨X.toFamily.1, fun i => ⟨X.toFamily.2 i, X.property i⟩⟩
  invFun Y := ⟨⟨Y.1, fun i => (Y.2 i).toSurface⟩, fun i => (Y.2 i).property⟩

/-- The families of disjoint unions of disks are the vertices of the ∞-category of disks. -/
theorem exists_toFamily_eq_iff (X : SurfaceFamily.{u} s) :
    (∃ Y : DiskFamily.{u} s b, Y.toFamily = X) ↔
      (OperadicNerve.vertex X : (Mfld2Op.{u} s).1 _⦋0⦌) ∈ (Disk2Op s b).obj (op ⦋0⦌) :=
  Iff.trans ⟨fun ⟨Y, hY⟩ => hY ▸ Y.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩
    (vertex_mem_disk2Op_iff X).symm

/-- The inclusion of the families of disjoint unions of disks in the families of surfaces. -/
noncomputable def inclusion (s b : Bool) :
    EnrichedFunctor SSet.{u} (DiskFamily.{u} s b) (SurfaceFamily.{u} s) where
  obj X := X.toFamily
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    ext n x
    rfl

/-- The ∞-category of disks is the coherent nerve of the category of finite families of disjoint
unions of disks. -/
theorem exists_iso_disk2Op :
    ∃ e : SimplicialNerve (DiskFamily.{u} s b) ≅ (Disk2Op.{u} s b : SSet.{u + 1}),
      e.hom ≫ (Disk2Op.{u} s b).ι = CoherentNerve.mapOfEnriched (inclusion s b) := by
  have h :
      SSet.Subcomplex.range (CoherentNerve.mapOfEnriched (inclusion s b)) ≤ Disk2Op.{u} s b := by
    rintro m - ⟨σ, rfl⟩
    exact fun v => (((SimplicialNerve (DiskFamily.{u} s b)).map v.op σ).obj ⟨⟨0⟩⟩).property
  exact ⟨{ hom := SSet.Subcomplex.lift _ h
           inv :=
            { app m := ↾fun τ =>
                { obj i := ⟨τ.1.obj i, τ.2 (SimplexCategory.const ⦋0⦌ m.unop i.as.down)⟩
                  map i j := τ.1.map i j
                  map_id i := τ.1.map_id i
                  map_comp i j k := τ.1.map_comp i j k } } }, rfl⟩

/-- Two embeddings of disjoint unions of oriented disks are joined by a path in the space of
embeddings exactly when they are isotopic. -/
theorem joined_iff {M N : DiskSurface.{u} false b} (f g : M ⟶ N) :
    Joined (eHomEquiv TopCat.{u} f PUnit.unit) (eHomEquiv TopCat.{u} g PUnit.unit) ↔
      ∃ H : C(unitInterval × M.toSurface, N.toSurface),
        (∀ t, ∃ e : M ⟶ N, ∀ x, Surface.Hom.toContinuousMap e.hom x = H (t, x)) ∧
          (∀ x, H (0, x) = Surface.Hom.toContinuousMap f.hom x) ∧
            ∀ x, H (1, x) = Surface.Hom.toContinuousMap g.hom x := by
  constructor
  · rintro ⟨γ⟩
    let c : C(unitInterval, C(M.toSurface, N.toSurface)) :=
      ⟨_, (Surface.continuous_toContinuousMap M.toSurface N.toSurface).comp γ.continuous⟩
    exact ⟨c.uncurry, fun t => ⟨⟨γ t⟩, fun _ => rfl⟩,
      fun x => congrArg (fun e => Surface.Hom.toContinuousMap e x) γ.source,
      fun x => congrArg (fun e => Surface.Hom.toContinuousMap e x) γ.target⟩
  · rintro ⟨H, he, h₀, h₁⟩
    choose e he using he
    refine ⟨⟨fun t => (e t).hom, (Surface.isInducing_toContinuousMap _ _).continuous_iff.2 ?_⟩,
      Subtype.ext (ContinuousMap.ext fun x => (he 0 x).trans (h₀ x)),
      Subtype.ext (ContinuousMap.ext fun x => (he 1 x).trans (h₁ x))⟩
    exact H.curry.continuous.congr fun t => ContinuousMap.ext fun x => (he t x).symm

/-- The plane, as a disjoint union of one disk. -/
noncomputable def plane (s b : Bool) : DiskSurface.{u} s b :=
  ⟨Surface.plane s, Surface.isDiskUnion_plane b⟩

/-- A disjoint union of planes is homeomorphic to finitely many copies of `ℝ²`. -/
theorem exists_homeomorph (M : DiskSurface.{u} s false) :
    ∃ k : ℕ, Nonempty (M.toSurface ≃ₜ Fin k × EuclideanSpace ℝ (Fin 2)) :=
  M.property.exists_homeomorph_plain

/-- No disjoint union of disks with a point is compact. -/
theorem not_compactSpace (M : DiskSurface.{u} s b) [Nonempty M.toSurface] :
    ¬ CompactSpace M.toSurface :=
  fun _ => Surface.not_isDiskUnion_of_compactSpace b M.toSurface M.property

/-- The half-plane is not a disjoint union of planes. -/
theorem halfPlane_ne (M : DiskSurface.{u} s false) : M.toSurface ≠ Surface.disk s {1} :=
  fun h => Surface.not_isDiskUnion_plain_halfPlane s (h ▸ M.property)

/-- The half-plane is not a member of a family of disjoint unions of planes. -/
theorem halfPlane_ne_member (X : DiskFamily.{u} s false) (i : Fin X.toFamily.1) :
    X.toFamily.2 i ≠ Surface.disk s {1} :=
  fun h => Surface.not_isDiskUnion_plain_halfPlane s (h ▸ X.property i)

end Published2.SurfaceFamilySanity
