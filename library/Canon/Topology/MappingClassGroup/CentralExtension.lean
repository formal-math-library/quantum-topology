import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.CategoryTheory.Quotient
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open CategoryTheory Set Topology unitInterval
open scoped Manifold

universe u v w u₁ u₂ v₁ v₂

noncomputable section

structure DiscOrientation (X : Type u) [TopologicalSpace X] where
  discs : Set C(I × I, X)
  isEmbedding : ∀ φ ∈ discs, IsEmbedding φ
  isotopy_mem : ∀ H : C(I × (I × I), X), (∀ t, IsEmbedding (H.curry t)) →
    H.curry 0 ∈ discs → H.curry 1 ∈ discs
  covers : ∀ x : X, ∃ φ ∈ discs, Joined x (φ (0, 0))
  swap_notMem : ∀ φ ∈ discs, φ.comp ⟨Prod.swap, continuous_swap⟩ ∉ discs

structure LabeledSurface (C : Type v) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  orientation : DiscOrientation carrier
  label : ConnectedComponents ((𝓡∂ 2).boundary carrier) → C
  point : ConnectedComponents ((𝓡∂ 2).boundary carrier) → (𝓡∂ 2).boundary carrier
  mk_point : ∀ i, ConnectedComponents.mk (point i) = i

attribute [instance] LabeledSurface.topologicalSpace LabeledSurface.chartedSpace
  LabeledSurface.compactSpace LabeledSurface.t2Space

namespace LabeledSurface

variable {C : Type v}

instance : CoeSort (LabeledSurface.{u} C) (Type u) := ⟨carrier⟩

def points (S : LabeledSurface.{u} C) : Set S := range fun i => (S.point i : S)

@[ext]
structure Hom (S S' : LabeledSurface.{u} C) where
  toHomeomorph : S ≃ₜ S'
  comp_mem : ∀ φ ∈ S.orientation.discs, (toHomeomorph : C(S, S')).comp φ ∈ S'.orientation.discs
  mem_boundary : ∀ x, toHomeomorph x ∈ (𝓡∂ 2).boundary S' ↔ x ∈ (𝓡∂ 2).boundary S
  label_mk : ∀ x (hx : x ∈ (𝓡∂ 2).boundary S),
    S'.label (.mk ⟨toHomeomorph x, (mem_boundary x).2 hx⟩) = S.label (.mk ⟨x, hx⟩)
  image_points : toHomeomorph '' S.points = S'.points

instance : Category.{u} (LabeledSurface.{u} C) where
  Hom := Hom
  id S := ⟨.refl S, fun _ h => h, fun _ => Iff.rfl, fun _ _ => rfl, image_id _⟩
  comp f g := ⟨f.toHomeomorph.trans g.toHomeomorph, fun φ h => g.comp_mem _ (f.comp_mem φ h),
    fun x => (g.mem_boundary _).trans (f.mem_boundary x),
    fun x hx => (g.label_mk _ _).trans (f.label_mk x hx), by
      rw [← g.image_points, ← f.image_points, ← image_comp]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Isotopic : HomRel (LabeledSurface.{u} C) := fun ⦃S S'⦄ f g =>
  ∃ H : ContinuousMap.HomotopyRel (f.toHomeomorph : C(S, S')) g.toHomeomorph S.points,
    ∀ t, IsHomeomorph fun x => H (t, x)

end LabeledSurface

abbrev Surf (C : Type v) : Type (max (u + 1) v) :=
  CategoryTheory.Quotient (LabeledSurface.Isotopic.{u} (C := C))

namespace LabeledSurface

variable {C : Type v}

abbrev toSurf : LabeledSurface.{u} C ⥤ Surf.{u} C := CategoryTheory.Quotient.functor _

abbrev MappingClassGroup (S : LabeledSurface.{u} C) : Type u := Aut (toSurf.obj S)

def MappingClassGroup.mk (S : LabeledSurface.{u} C) : Aut S →* MappingClassGroup S :=
  toSurf.mapAut S

def holes : Surf.{u} C ⥤ Type u :=
  CategoryTheory.Quotient.lift _
    { obj S := S.points
      map f := TypeCat.ofHom fun x => ⟨f.toHomeomorph x, f.image_points ▸ mem_image_of_mem _ x.2⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
    fun _ _ _ _ ⟨H, _⟩ => congrArg TypeCat.ofHom (funext fun x => Subtype.ext (H.fst_eq_snd x.2))

def MappingClassGroup.holePerm (S : LabeledSurface.{u} C) :
    MappingClassGroup S →* Equiv.Perm S.points :=
  (Aut.mulEquivPerm (α := holes.obj (toSurf.obj S))).toMonoidHom.comp (holes.mapAut _)

def unlabel (S : LabeledSurface.{u} C) : LabeledSurface.{u} PUnit.{1} :=
  { S with label := fun _ => PUnit.unit }

abbrev ExtendedMappingClassGroup (S : LabeledSurface.{u} C) : Type u :=
  MappingClassGroup S.unlabel

def MappingClassGroup.toExtended (S : LabeledSurface.{u} C) :
    MappingClassGroup S →* ExtendedMappingClassGroup S :=
  (CategoryTheory.Quotient.lift _ ((show LabeledSurface.{u} C ⥤ LabeledSurface.{u} PUnit.{1} from
    { obj := unlabel
      map f := Hom.mk f.toHomeomorph f.comp_mem f.mem_boundary (fun _ _ => rfl) f.image_points
      map_id _ := rfl
      map_comp _ _ := rfl }) ⋙ toSurf)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ h).mapAut (toSurf.obj S)

def ExtendedMappingClassGroup.proj (S : LabeledSurface.{u} C) :
    ExtendedMappingClassGroup S →* Equiv.Perm S.points :=
  MappingClassGroup.holePerm S.unlabel

end LabeledSurface

namespace Homeomorph

def torusS : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp only [neg_neg, Prod.mk.eta]
  right_inv p := by simp only [neg_neg, Prod.mk.eta]

def torusT : UnitAddCircle × UnitAddCircle ≃ₜ UnitAddCircle × UnitAddCircle where
  toFun p := (p.1 + p.2, p.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv p := by simp only [add_sub_cancel_right, Prod.mk.eta]
  right_inv p := by simp only [sub_add_cancel, Prod.mk.eta]

end Homeomorph

namespace OrientedNets

def stdDisc : C(I × I, UnitAddCircle × UnitAddCircle) :=
  ⟨fun p => ((((p.1 : ℝ) / 2 : ℝ) : UnitAddCircle), (((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle)), by
    fun_prop⟩

end OrientedNets

namespace CategoryTheory.Functor

variable {E : Type u₁} {N : Type u₂} [Category.{v₁} E] [Category.{v₂} N]

structure CentralExtension (j : E ⥤ N) where
  center : ∀ X : E, Aut X
  center_comm : ∀ {X Y : E} (f : X ⟶ Y), (center X).hom ≫ f = f ≫ (center Y).hom
  map_center : ∀ X, j.map (center X).hom = 𝟙 _
  bijective_obj : Function.Bijective j.obj
  map_surjective : ∀ {X Y : E}, Function.Surjective (j.map : (X ⟶ Y) → _)
  exists_zpow : ∀ {X Y : E} (f g : X ⟶ Y), j.map f = j.map g →
    ∃ n : ℤ, g = (center X ^ n).hom ≫ f
  zpow_comp : ∀ {X Y : E} (f : X ⟶ Y) (n : ℤ), (center X ^ n).hom ≫ f = f → n = 0

def CentralExtension.liftObj {j : E ⥤ N} (c : j.CentralExtension) (Y : N) : E :=
  Function.surjInv c.bijective_obj.2 Y

@[simp] lemma CentralExtension.obj_liftObj {j : E ⥤ N} (c : j.CentralExtension) (Y : N) :
    j.obj (c.liftObj Y) = Y :=
  Function.surjInv_eq _ Y

end CategoryTheory.Functor
