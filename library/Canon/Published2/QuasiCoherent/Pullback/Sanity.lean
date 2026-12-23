/-
Tests for the pullback of quasi-coherent sheaves.
-/
import Canon.CharacterStack.QCoh.Sanity
import Canon.Published2.QuasiCoherent.Pullback

/-!
# Tests for `Published2.QuasiCoherent.pullback`

* The structure sheaf is pulled back to the structure sheaf.
* Pullback along an identity and along a composite.
* Along `Spec B → Spec A` the module of global sections is tensored with `B`.
-/

namespace Published2.QuasiCoherent.PullbackSanity

universe u v w v' w' v'' w''

open CategoryTheory BasedCategory

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}
  {𝒴 : BasedCategory.{v', w'} (CommAlgCat.{u} k)} {𝒵 : BasedCategory.{v'', w''} (CommAlgCat.{u} k)}

/-- An isomorphism of quasi-coherent sheaves from isomorphisms of the modules at all points. -/
def isoMk {F G : 𝒳.QCoh} (e : ∀ x, F.module x ≃ₗ[𝒳.p.obj x] G.module x)
    (h : ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (m : F.module x), e y (F.map φ m) = G.map φ (e x m)) :
    F ≅ G where
  hom := ⟨fun x => (e x).toLinearMap, h⟩
  inv := ⟨fun x => (e x).symm.toLinearMap, fun {x y} φ m => by
    refine (e y).symm_apply_eq.2 ?_
    have h1 := h φ ((e x).symm m)
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1.symm⟩
  hom_inv_id := Subtype.ext (funext fun x => LinearMap.ext (e x).symm_apply_apply)
  inv_hom_id := Subtype.ext (funext fun x => LinearMap.ext (e x).apply_symm_apply)

/-- The pullback of the structure sheaf is the structure sheaf. -/
theorem nonempty_pullback_structureSheaf_iso (j : BasedFunctor 𝒳 𝒴) :
    Nonempty ((pullback j).obj (QCoh.structureSheaf 𝒴) ≅ QCoh.structureSheaf 𝒳) :=
  ⟨(isoMk (fun x => { (algebraEquiv j x).toAddEquiv with
      map_smul' := fun r s => map_mul (algebraEquiv j x) r s }) fun φ r =>
    algebraEquiv_map j φ r).symm⟩

/-- Pullback along the identity changes nothing. -/
theorem nonempty_pullback_id_iso (F : 𝒳.QCoh) :
    Nonempty ((pullback (BasedFunctor.id 𝒳)).obj F ≅ F) :=
  ⟨isoMk (fun _ => { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }) fun _ _ => rfl⟩

/-- Pullback along a composite is pullback in two steps. -/
theorem nonempty_pullback_comp_iso (i : BasedFunctor 𝒳 𝒴) (j : BasedFunctor 𝒴 𝒵) (F : 𝒵.QCoh) :
    Nonempty ((pullback (i.comp j)).obj F ≅ (pullback i).obj ((pullback j).obj F)) :=
  ⟨isoMk (fun x => { AddEquiv.refl _ with
    map_smul' := fun r m => congrArg (· • (show F.module (j.obj (i.obj x)) from m))
      (congrArg (fun f => f.hom r) (eqToHom_trans (i.w_obj x).symm (j.w_obj (i.obj x)).symm).symm) })
    fun _ _ => rfl⟩

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The map `Spec B → Spec A` of an algebra map `f : A → B`, on categories of points. -/
def specMap (f : A →ₐ[k] B) : BasedFunctor (QCoh.affine (k := k) B) (QCoh.affine (k := k) A) where
  toFunctor := Under.map (CommAlgCat.ofHom f)
  w := rfl

/-- **Affine schemes.**  Along the map `Spec B → Spec A` of an algebra map `f : A → B` the module of
global sections is pulled back to its extension of scalars along `f`. -/
theorem nonempty_globalSections_pullback_iso (f : A →ₐ[k] B) (F : (QCoh.affine (k := k) A).QCoh) :
    Nonempty ((QCoh.globalSections B).obj ((pullback (specMap f)).obj F) ≅
      (ModuleCat.extendScalars f.toRingHom).obj ((QCoh.globalSections A).obj F)) := by
  let x : (QCoh.affine (k := k) A).obj := (specMap f).obj (QCoh.universalPoint B)
  have h := QCoh.isIso_extendScalars F (QCoh.fromUniversal A x)
  let N : ModuleCat.{u} ((QCoh.affine (k := k) A).p.obj x) :=
    (QCoh.globalSections B).obj ((pullback (specMap f)).obj F)
  let e : N ≃ₗ[(QCoh.affine (k := k) A).p.obj x] F.module x :=
    { AddEquiv.refl (F.module x) with map_smul' := fun _ _ => rfl }
  exact ⟨e.toModuleIso ≪≫ (@asIso _ _ _ _ _ h).symm⟩

end Published2.QuasiCoherent.PullbackSanity
