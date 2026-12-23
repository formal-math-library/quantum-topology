import Canon.CobordismGeneral.Values.Proofs.Targets.FixFirst
import Canon.TangleGeneral.Values.Proofs.Plane
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Cubes over planes

A diagram in two directions is spread along the cube of the earlier directions: a simplex of the
result at a multi-index is a map of each earlier entry to `⦋1⦌` together with a simplex at the last
two entries.  The maps out of such a cube are the maps into the plane of the target, and the plane
of a Segal target which is complete in its last direction is a plane.

## Main definitions

* `TangleGeneral.Values.spread q n`: a diagram spread along a first direction.
* `TangleGeneral.Values.cube j`, `cubeMaps j`: cubes over planes, and their maps.

## Main results

* `TangleGeneral.Values.cubeMaps_precomp`, `cubeMaps_postcomp`: naturality.
* `TangleGeneral.Values.isPlane_plane`: the plane of a target is a plane.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {n : ℕ}

/-- A multi-index without its first entry. -/
abbrev tailPart (n : ℕ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ :=
  (CategoryTheory.Pi.comap (fun _ : Fin (n + 1) ↦ SimplexCategory) Fin.succ).op

/-- The maps of the first entry to `q`, as discrete spaces. -/
abbrev headPart (q : SimplexCategory) (n : ℕ) : Local.Diagram (n + 1) :=
  (Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) 0).op ⋙ yoneda.obj q ⋙
    Functor.const SimplexCategoryᵒᵖ

/-- A diagram spread along `q` in a new first direction. -/
abbrev spread (q : SimplexCategory) (n : ℕ) : Local.Diagram n ⥤ Local.Diagram (n + 1) :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (tailPart n) ⋙ tensorLeft (headPart q n)

/-- The map to a multi-index given by a map of its first entry to `q`. -/
def headMapOf {q : SimplexCategory} (d : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (f : d.unop 0 ⟶ q) : (consIndex q n).op.obj ((tailPart n).obj d) ⟶ d :=
  Quiver.Hom.op (Fin.cases f fun j ↦ 𝟙 (d.unop j.succ) :
    d.unop ⟶ (consIndex q n).obj ((tailPart n).obj d).unop)

/-- The maps given by first entries commute with maps of multi-indices. -/
theorem headMapOf_naturality {q : SimplexCategory} {d d' : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (a : d ⟶ d') (f : d.unop 0 ⟶ q) :
    (consIndex q n).op.map ((tailPart n).map a) ≫ headMapOf d' (a.unop 0 ≫ f) =
      headMapOf d f ≫ a := by
  refine Quiver.Hom.unop_inj (funext fun j ↦ ?_)
  induction j using Fin.cases with
  | zero =>
    change (a.unop 0 ≫ f) ≫ 𝟙 q = a.unop 0 ≫ f
    exact Category.comp_id _
  | succ j =>
    change 𝟙 (d'.unop j.succ) ≫ a.unop j.succ = a.unop j.succ ≫ 𝟙 (d.unop j.succ)
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The map given by the identity of `q` is the identity. -/
theorem headMapOf_self (q : SimplexCategory) (x : (Fin n → SimplexCategory)ᵒᵖ) :
    headMapOf ((consIndex q n).op.obj x) (𝟙 q) = 𝟙 ((consIndex q n).op.obj x) :=
  Quiver.Hom.unop_inj (funext fun j ↦ by induction j using Fin.cases <;> rfl)

/-- Spreading along `q` is left adjoint to fixing the first index at `q`. -/
def spreadAdjunction (q : SimplexCategory) (n : ℕ) :
    spread q n ⊣ (Functor.whiskeringLeft _ _ SSet.{0}).obj (consIndex q n).op where
  unit :=
    { app := fun W ↦
        { app := fun x ↦
            ({ app := fun l ↦ ↾fun w : (W.obj x).obj l ↦
                  (show ((headPart q n).obj ((consIndex q n).op.obj x)).obj l ×
                    (W.obj x).obj l from (𝟙 q, w))
               naturality := fun _ _ _ ↦ rfl } :
              W.obj x ⟶ ((spread q n).obj W).obj ((consIndex q n).op.obj x))
          naturality := fun x y f ↦ by
            ext l w
            refine Prod.ext ?_ rfl
            change (𝟙 q : q ⟶ q) = 𝟙 q ≫ 𝟙 q
            exact (Category.comp_id (𝟙 q)).symm }
      naturality := fun _ _ _ ↦ rfl }
  counit :=
    { app := fun A ↦
        { app := fun d ↦
            { app := fun l ↦ ↾fun z ↦ (A.map (headMapOf d z.1)).app l z.2
              naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
                NatTrans.naturality_apply (A.map (headMapOf d z.1)) g z.2 }
          naturality := fun d d' a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            change (A.map (headMapOf d' (a.unop 0 ≫ z.1))).app l
                ((A.map ((consIndex q n).op.map ((tailPart n).map a))).app l z.2) =
              (A.map a).app l ((A.map (headMapOf d z.1)).app l z.2)
            rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← A.map_comp, ← A.map_comp]
            exact congrArg (fun t ↦ (A.map t).app l z.2) (headMapOf_naturality a z.1) }
      naturality := fun A B φ ↦ by
        ext d l z
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality (headMapOf d z.1)) l) z.2).symm }
  left_triangle_components W := by
    ext d l z
    refine Prod.ext ?_ ?_
    · exact Category.comp_id z.1
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id _) l) z.2
  right_triangle_components A := by
    ext x l w
    change (A.map (headMapOf ((consIndex q n).op.obj x) (𝟙 q))).app l w = w
    exact (congrArg (fun t ↦ (A.map t).app l w) (headMapOf_self q x)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) w)

instance (q : SimplexCategory) {W W' : Local.Diagram n} (i : W ⟶ W') [Mono i] :
    Mono ((spread q n).map i) := by
  have : ∀ d, Mono (((spread q n).map i).app d) := fun d ↦ by
    have : ∀ l, Mono ((((spread q n).map i).app d).app l) := fun l ↦
      (mono_iff_injective _).2 fun z z' e ↦ Prod.ext (congrArg Prod.fst e :)
        ((mono_iff_injective _).1 (inferInstanceAs (Mono ((i.app ((tailPart n).obj d)).app l)))
          (congrArg Prod.snd e :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Fixing the first index keeps injective fibrancy. -/
theorem isInjectivelyFibrant_consIndex {A : Local.Diagram (n + 1)}
    (hA : Canon.IsInjectivelyFibrant A) (q : SimplexCategory) :
    Canon.IsInjectivelyFibrant ((consIndex q n).op ⋙ A) := fun P Q i hi hw u ↦ by
  obtain ⟨v, hv⟩ := hA ((spread q n).map i) inferInstance
    (fun d ↦ (hw ((tailPart n).obj d)).whiskerLeft ((headPart q n).obj d))
    (((spreadAdjunction q n).homEquiv P A).symm u)
  exact ⟨(spreadAdjunction q n).homEquiv Q A v,
    ((spreadAdjunction q n).homEquiv P A).symm.injective
      (((spreadAdjunction q n).homEquiv_naturality_left_symm _ _).trans
        ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans hv))⟩

/-- Spreading commutes with a space of parameters. -/
def spreadTensor (q : SimplexCategory) (W : Local.Diagram n) (K : SSet.{0}) :
    (spread q n).obj W ⋙ tensorRight K ≅ (spread q n).obj (W ⋙ tensorRight K) :=
  NatIso.ofComponents (fun d ↦ α_ ((headPart q n).obj d) (W.obj ((tailPart n).obj d)) K)
    fun _ ↦ rfl

variable (q : SimplexCategory) {W W' : Local.Diagram n} {A B : Local.Diagram (n + 1)}

/-- Maps out of a spread diagram are maps into the diagram with first index fixed. -/
def spreadMaps (W : Local.Diagram n) (A : Local.Diagram (n + 1)) :
    mapSpace ((spread q n).obj W) A ≅ mapSpace W ((consIndex q n).op ⋙ A) :=
  NatIso.ofComponents (fun l ↦ (Equiv.trans
    (spreadTensor q W (SSet.stdSimplex.obj l.unop)).homFromEquiv
    ((spreadAdjunction q n).homEquiv _ A)).toIso) fun _ ↦ rfl

/-- The identification is natural in the diagram mapped out of. -/
theorem spreadMaps_precomp (α : W ⟶ W') (A : Local.Diagram (n + 1)) :
    (spreadMaps q W' A).hom ≫ mapSpace.precomp α ((consIndex q n).op ⋙ A) =
      mapSpace.precomp ((spread q n).map α) A ≫ (spreadMaps q W A).hom :=
  rfl

/-- The identification is natural in the diagram mapped into. -/
theorem spreadMaps_postcomp (W : Local.Diagram n) (p : A ⟶ B) :
    mapSpace.postcomp ((spread q n).obj W) p ≫ (spreadMaps q W B).hom =
      (spreadMaps q W A).hom ≫
        mapSpace.postcomp W (Functor.whiskerLeft (consIndex q n).op p) :=
  rfl

/-- Diagrams in two directions spread along the cube of the earlier directions. -/
abbrev cube : (j : ℕ) → Local.Diagram 2 ⥤ Local.Diagram (j + 2)
  | 0 => 𝟭 _
  | j + 1 => cube j ⋙ spread ⦋1⦌ (j + 2)

/-- Cubes keep monomorphisms. -/
theorem mono_cube_map : ∀ (j : ℕ) {W W' : Local.Diagram 2} (i : W ⟶ W') [Mono i],
    Mono ((cube j).map i)
  | 0, _, _, _, h => h
  | j + 1, _, _, i, _ =>
    have := mono_cube_map j i
    inferInstanceAs (Mono ((spread ⦋1⦌ (j + 2)).map ((cube j).map i)))

/-- **Maps out of a cube are maps into the plane.** -/
def cubeMaps : (j : ℕ) → (W : Local.Diagram 2) → (C : Local.Diagram (j + 2)) →
    (mapSpace ((cube j).obj W) C ≅ mapSpace W (plane j C))
  | 0, _, _ => Iso.refl _
  | j + 1, W, C =>
    spreadMaps ⦋1⦌ ((cube j).obj W) C ≪≫ cubeMaps j W ((consIndex ⦋1⦌ (j + 2)).op ⋙ C)

/-- The identification of maps out of cubes commutes with restriction. -/
theorem cubeMaps_precomp : ∀ (j : ℕ) {W W' : Local.Diagram 2} (α : W ⟶ W')
    (C : Local.Diagram (j + 2)),
    (cubeMaps j W' C).hom ≫ mapSpace.precomp α (plane j C) =
      mapSpace.precomp ((cube j).map α) C ≫ (cubeMaps j W C).hom
  | 0, _, _, _, _ => rfl
  | j + 1, W, W', α, C => by
    change ((spreadMaps ⦋1⦌ _ C).hom ≫ (cubeMaps j W' _).hom) ≫ _ =
      _ ≫ (spreadMaps ⦋1⦌ _ C).hom ≫ (cubeMaps j W _).hom
    exact (Category.assoc _ _ _).trans ((congrArg ((spreadMaps ⦋1⦌ _ C).hom ≫ ·)
      (cubeMaps_precomp j α _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (cubeMaps j W _).hom) (spreadMaps_precomp _ _ _)).trans
          (Category.assoc _ _ _))))

/-- The identification of maps out of cubes commutes with maps of targets. -/
theorem cubeMaps_postcomp : ∀ (j : ℕ) (W : Local.Diagram 2) {C C' : Local.Diagram (j + 2)}
    (p : C ⟶ C'),
    mapSpace.postcomp ((cube j).obj W) p ≫ (cubeMaps j W C').hom =
      (cubeMaps j W C).hom ≫ mapSpace.postcomp W (Functor.whiskerLeft (planeIndex j).op p)
  | 0, _, _, _, _ => rfl
  | j + 1, W, C, C', p => by
    change mapSpace.postcomp ((spread ⦋1⦌ (j + 2)).obj _) p ≫ (spreadMaps ⦋1⦌ _ C').hom ≫
      (cubeMaps j W _).hom = ((spreadMaps ⦋1⦌ _ C).hom ≫ (cubeMaps j W _).hom) ≫ _
    rw [← Category.assoc, spreadMaps_postcomp, Category.assoc, cubeMaps_postcomp j W]
    exact (Category.assoc _ _ _).symm

/-- The plane of an injectively fibrant target is injectively fibrant. -/
theorem isInjectivelyFibrant_plane : ∀ (j : ℕ) {C : Local.Diagram (j + 2)},
    Canon.IsInjectivelyFibrant C → Canon.IsInjectivelyFibrant (plane j C)
  | 0, _, h => h
  | j + 1, _, h => isInjectivelyFibrant_plane j (isInjectivelyFibrant_consIndex h ⦋1⦌)

/-- The plane of a Segal target is a Segal space in two directions. -/
theorem isNFoldSegal_plane : ∀ (j : ℕ) {C : Local.Diagram (j + 2)},
    IsNFoldSegal C → IsNFoldSegal (plane j C)
  | 0, _, h => h
  | j + 1, _, h => isNFoldSegal_plane j (CobordismGeneral.Values.isNFoldSegal_consIndex h ⦋1⦌)

/-- A target complete in its last direction gives a plane complete in the second one. -/
theorem satisfiesCSS_plane_one : ∀ (j : ℕ) {C : Local.Diagram (j + 2)},
    SatisfiesCSS C (Fin.last (j + 1)) → SatisfiesCSS (plane j C) 1
  | 0, _, h => h
  | j + 1, _, h =>
    satisfiesCSS_plane_one j (CobordismGeneral.Values.satisfiesCSS_consIndex h ⦋1⦌)

/-- **The plane of an injectively fibrant Segal target complete in its last direction.** -/
theorem isPlane_plane {j : ℕ} {C : Local.Diagram (j + 2)} (hf : Canon.IsInjectivelyFibrant C)
    (hS : IsNFoldSegal C) (hC : SatisfiesCSS C (Fin.last (j + 1))) : IsPlane (plane j C) :=
  ⟨isInjectivelyFibrant_plane j hf, isNFoldSegal_plane j hS, satisfiesCSS_plane_one j hC⟩

end TangleGeneral.Values
