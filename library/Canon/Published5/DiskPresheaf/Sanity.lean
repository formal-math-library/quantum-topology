import Canon.FactorizationHomology.SurfaceDisks.Sanity
import Canon.Lemmas.FactorizationHomology.InteriorPlanes
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.DisjointCover
import Canon.Published5.DiskPresheaf

/-!
# Tests for the presheaf of embedded disks

The values of the presheaf at disjoint unions of planes, and the configurations of points that they
cover; the continuity of the action and of the evaluation; representability, for the disjoint unions
of planes and not for the torus.
-/

namespace Published5

namespace DiskPresheafSanity

universe u

open CategoryTheory FactorizationHomology Opposite Set Topology

variable {s : Bool}

/-- The plane, as a disjoint union of one plane. -/
noncomputable def plane (s : Bool) : Disks.{u} s :=
  ObjectProperty.FullSubcategory.mk (Surface.plane s) (Surface.isDiskUnion_plane false)

open Simplicial in
/-- Property. The disjoint unions of planes are the surfaces that are objects of the symmetric
monoidal ∞-category of disks without boundary. -/
theorem pt_mem_disk2Op_iff (M : Surface.{u} s) :
    Mfld2Op.pt M ∈ (Disk2Op s false).obj (op ⦋0⦌) ↔
      ∃ D : Disks.{u} s, (Disks.inclusion s).obj D = M :=
  (FactorizationHomology.pt_mem_disk2Op_iff M).trans
    ⟨fun h => ⟨ObjectProperty.FullSubcategory.mk M h, rfl⟩, fun ⟨D, h⟩ => h ▸ D.property⟩

/-- Property. The action of the embeddings is continuous in both variables: `E_M` is a presheaf on
the topological category of disjoint unions of planes. -/
theorem continuous_map (M : Surface.{u} s) {T : Type*} [TopologicalSpace T] {D D' : Disks.{u} s}
    {i : T → (D ⟶ D')} (hi : Continuous fun t => (Disks.inclusion s).map (i t)) :
    Continuous fun p : T × ((diskPresheaf s).obj M).obj (op D') =>
      ((diskPresheaf s).obj M).map (i p.1).op p.2 :=
  (Surface.continuous_comp s _ _ M).comp (hi.prodMap continuous_id)

/-- Property. The image in `M` of a point of `D` depends continuously on the embedding of `D` and on
the point. -/
theorem continuous_evaluation (M : Surface.{u} s) (D : Disks.{u} s) :
    Continuous fun p : ((diskPresheaf s).obj M).obj (op D) × (Disks.inclusion s).obj D =>
      Surface.Hom.toContinuousMap (p.1 : (Disks.inclusion s).obj D ⟶ M) p.2 := by
  have h : ∀ {s : Bool} (D M : Surface.{u} s),
      Continuous fun f : D ⟶ M => Surface.Hom.toContinuousMap f
    | true, _, _ => Surface.FramedEmbedding.continuous_toContinuousMap _ _
    | false, _, _ => continuous_subtype_val
  exact continuous_eval.comp ((h _ M).prodMap continuous_id)

/-- Property. The presheaf of a disjoint union of planes is the one that it represents. -/
theorem nonempty_iso_yoneda (D : Disks.{u} s) :
    Nonempty ((diskPresheaf s).obj ((Disks.inclusion s).obj D) ⋙ forget TopCat ≅ yoneda.obj D) :=
  ⟨NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun f => ObjectProperty.homMk f
      invFun := fun f => (Disks.inclusion s).map f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl⟩

/-- Value. The presheaf at a disjoint union of `k` planes: the points of `E_M` are the `k`-tuples of
embeddings of the plane in `M` with disjoint images, and they form a subspace of the space of all
`k`-tuples of embeddings.  For `k = 0` there is one point. -/
theorem exists_copies (s : Bool) (k : ℕ) :
    ∃ (D : Disks.{u} s) (inc : Fin k → (plane s ⟶ D)), ∀ M : Surface.{u} s,
      IsEmbedding (fun (f : ((diskPresheaf s).obj M).obj (op D)) (i : Fin k) =>
        ((diskPresheaf s).obj M).map (inc i).op f) ∧
      ∀ g : Fin k → (Surface.plane.{u} s ⟶ M),
        (∃ f : ((diskPresheaf s).obj M).obj (op D),
          ∀ i, ((diskPresheaf s).obj M).map (inc i).op f = g i) ↔
        Pairwise fun i j => Disjoint (range (Surface.Hom.toContinuousMap (g i)))
          (range (Surface.Hom.toContinuousMap (g j))) := by
  obtain ⟨D, inc, hD, hS⟩ := InfinityCat.exists_isDisjointUnion (U := Surface.forget.{u} s)
    (Surface.continuous_comp.{u} s) (Surface.IsDiskUnion false) (Surface.exists_empty s false)
    Surface.exists_sum_of_isDiskUnion (Fin k) (fun _ => Surface.plane s)
    fun _ => Surface.isDiskUnion_plane false
  have hd {M : Surface.{u} s} (f : D ⟶ M) : Pairwise fun i j =>
      Disjoint (range ((Surface.forget s).map (inc i ≫ f)))
        (range ((Surface.forget s).map (inc j ≫ f))) := fun i j hij => by
    change Disjoint (range ((Surface.forget s).map (inc i ≫ f))) _
    rw [InfinityCat.range_map_comp', InfinityCat.range_map_comp']
    exact disjoint_image_of_injective (Surface.Hom.injective f) (hS.2.1 hij)
  refine ⟨ObjectProperty.FullSubcategory.mk D hD, fun i => ObjectProperty.homMk (inc i), fun M =>
    ⟨hS.2.2.2.1 M, fun g => ⟨?_, hS.2.2.2.2 M g fun i => Surface.Hom.injective (g i)⟩⟩⟩
  rintro ⟨f, hf⟩
  obtain rfl := funext hf
  exact hd f

/-- Value. Every disjoint union of planes has an embedding in the plane. -/
theorem nonempty_plane (D : Disks.{u} s) :
    Nonempty (((diskPresheaf s).obj (Surface.plane.{u} s)).obj (op D)) := by
  obtain ⟨D, k, σ, φ, hσ, -, hd, hc⟩ := D
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  have hS := Surface.isDisjointUnion_of_cover φ hd hc
  let x (i : Fin k) : Surface.plane.{u} s := ModelDisk.ofPlane (EuclideanSpace.single 0 (i : ℝ))
  have hx : Function.Injective x := fun i j h => by
    have h1 : (EuclideanSpace.single 0 (i : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (EuclideanSpace.single 0 (j : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 :=
        congrArg (fun z => ModelDisk.toPlane z 0) h
    simpa [Fin.ext_iff] using h1
  obtain ⟨U, hU, hUd⟩ := (finite_range x).t2_separation
  choose g hg using fun i =>
    Surface.exists_hom_plane_range_subset s (hU (x i)).2 ⟨x i, (hU (x i)).1⟩
  obtain ⟨f, -⟩ := hS.2.2.2.2 (Surface.plane s) g (fun i => Surface.Hom.injective (g i))
    fun i j hij => (hUd ⟨i, rfl⟩ ⟨j, rfl⟩ (hx.ne hij)).mono (hg i) (hg j)
  exact ⟨f⟩

/-- Value. Finitely many different interior points of an oriented surface `M` are the centres of
the planes of a point of `E_M`. -/
theorem exists_centres {M : Surface.{u} false} {k : ℕ} {x : Fin k → M} (hx : Function.Injective x)
    (hM : ∀ i, ¬ M.corners.IsBoundaryPoint (x i)) :
    ∃ (D : Disks.{u} false) (inc : Fin k → (plane false ⟶ D))
      (f : ((diskPresheaf false).obj M).obj (op D)), ∀ i, Surface.Hom.toContinuousMap
        (((diskPresheaf false).obj M).map (inc i).op f : Surface.plane.{u} false ⟶ M)
          (ModelDisk.ofPlane 0) = x i := by
  classical
  obtain ⟨D, inc, hD⟩ := exists_copies.{u} false k
  obtain ⟨g, hg, hd⟩ := M.exists_hom_planes_origin (Finset.univ.image x) (by simpa using hM)
  have hmem (i : Fin k) : x i ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  obtain ⟨f, hf⟩ := ((hD M).2 fun i => g ⟨x i, hmem i⟩).2 fun i j hij =>
    hd fun h => hij (hx (congrArg Subtype.val h))
  exact ⟨D, inc, f, fun i => (congrArg (fun h => Surface.Hom.toContinuousMap h _) (hf i)).trans
    (hg ⟨x i, hmem i⟩)⟩

/-- Property. An embedding of an oriented surface without boundary is determined by the map of
presheaves that it gives. -/
theorem map_injective {M N : Surface.{u} false} [BoundarylessManifold M.corners M] :
    Function.Injective fun f : M ⟶ N => (diskPresheaf false).map f := by
  intro f f' h
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  obtain ⟨g, y, rfl⟩ := Surface.exists_hom_plane_mem_range x
  have h1 : g ≫ f = g ≫ f' := congrArg (fun a => a.app (op (plane false)) g) h
  exact congrArg (fun a => Surface.Hom.toContinuousMap a y) h1

/-- Non-example. The presheaf of the torus is not represented by a disjoint union of planes. -/
theorem isEmpty_torus_iso_yoneda (D : Disks.{0} false) :
    IsEmpty ((diskPresheaf false).obj (Surface.torus false) ⋙ forget TopCat ≅ yoneda.obj D) := by
  refine ⟨fun e => ?_⟩
  let f : (Disks.inclusion false).obj D ⟶ Surface.torus false := e.inv.app (op D) (𝟙 D)
  have hf (g : Surface.plane.{0} false ⟶ Surface.torus false) :
      ∃ k : Surface.plane.{0} false ⟶ (Disks.inclusion false).obj D, k ≫ f = g := by
    let k : plane false ⟶ D := e.hom.app (op (plane false)) g
    have h1 : e.inv.app (op (plane false)) k = g :=
      ConcreteCategory.congr_hom (e.hom_inv_id_app (op (plane false))) g
    have h2 : e.inv.app (op (plane false)) (k ≫ 𝟙 D) = (Disks.inclusion false).map k ≫ f :=
      ConcreteCategory.congr_hom (e.inv.naturality k.op) (𝟙 D)
    exact ⟨(Disks.inclusion false).map k,
      h2.symm.trans ((congrArg (e.inv.app _) (Category.comp_id k)).trans h1)⟩
  have hsurj : Function.Surjective (Surface.Hom.toContinuousMap f) := fun x => by
    obtain ⟨g, hg, -⟩ := Surface.exists_hom_plane_origin
      (Surface.not_isBoundaryPoint_torus false x) isOpen_univ (mem_univ x)
    obtain ⟨k, rfl⟩ := hf g
    exact ⟨_, by rw [← hg, Surface.Hom.toContinuousMap_comp]; rfl⟩
  have hT := Surface.compactSpace_torus false
  have hc : CompactSpace ((Disks.inclusion false).obj D) :=
    ((Surface.Hom.isOpenEmbedding f).toHomeomorphOfSurjective hsurj).symm.compactSpace
  obtain ⟨x, -⟩ := hsurj (cast (Surface.coe_torus false).symm 0)
  have hn : Nonempty ((Disks.inclusion false).obj D) := ⟨x⟩
  exact Surface.not_isDiskUnion_of_compactSpace false ((Disks.inclusion false).obj D) D.property

end DiskPresheafSanity

end Published5
