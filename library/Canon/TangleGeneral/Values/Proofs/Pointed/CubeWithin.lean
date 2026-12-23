import Canon.TangleGeneral.Values.Proofs.Pointed.CubeBased

/-!
# Based maps out of a part, into the based plane

Maps out of a part of a diagram into the based plane which are constant at the base on a smaller
part are the maps out of the sides of the cube over the part which are constant at the object on
the sides over the smaller one.  The identification commutes with restriction from the whole
diagram.

## Main definitions

* `TangleGeneral.Values.basedWithin`: based maps out of a part.
* `TangleGeneral.Values.basedRestrict`, `withinRestrict`: restriction of based maps.
* `TangleGeneral.Values.cubeWithinIso`: **based maps out of a part into the based plane**.

## Main results

* `TangleGeneral.Values.cubeBasedIso_restrict`: naturality of based maps into the based plane.
* `TangleGeneral.Values.isIso_withinRestrict`: based maps out of a part covered by a map.
* `TangleGeneral.Values.cubeWithinIso_restrict`: compatibility with restriction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {n N : ℕ}

/-- Constant maps restrict to constant maps. -/
theorem const_constVertex_precomp {A B X : Local.Diagram N} (g : A ⟶ B)
    (x : NUpleSimplicialSpace.Obj X) :
    (SSet.const (constVertex B x) : Δ[0] ⟶ _) ≫ mapSpace.precomp g X =
      SSet.const (constVertex A x) := by
  rw [SSet.const_comp, constVertex, mapSpace.precomp_ofHom, NUpleSimplicialSpace.comp_constAt]
  rfl

/-- Maps out of a part which are constant at an object on a smaller part. -/
abbrev basedWithin {W : Local.Diagram N} {S T : Local.Sub W} (h : S ≤ T) (X : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj X) : SSet.{0} :=
  pullback (mapSpace.precomp (Local.Sub.homOfLE h) X)
    (SSet.const (constVertex S.toDiagram x) : Δ[0] ⟶ _)

/-- Restriction of based maps along a map respecting the parts. -/
abbrev basedRestrict {W W' : Local.Diagram N} (g : W' ⟶ W) {S : Local.Sub W} {S' : Local.Sub W'}
    (h : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z))
    (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X) :
    basedOn S X x ⟶ basedOn S' X x :=
  pullback.map _ _ _ _ (mapSpace.precomp g X) (𝟙 _)
    (mapSpace.precomp (Local.Sub.lift (S'.ι ≫ g) S fun z ↦ h z.1 z.2) X)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]; rfl)
    (by rw [Category.id_comp, const_constVertex_precomp])

/-- Restriction of based maps to a part. -/
abbrev basedToWithin {W : Local.Diagram N} {S T : Local.Sub W} (h : S ≤ T) (X : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj X) : basedOn S X x ⟶ basedWithin h X x :=
  pullback.map _ _ _ _ (mapSpace.precomp T.ι X) (𝟙 _) (𝟙 _)
    (by rw [← Canon.mapSpace.precomp_comp, Category.comp_id]; rfl) (by simp)

section Within

variable {F A : Local.Diagram N} (φ : A ⟶ F) {V T : Local.Sub F} (hVT : V ≤ T)
  (hφ : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (A.obj d).obj l),
    T.Mem ((φ.app d).app l z))
  {S : Local.Sub A}
  (hS : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (A.obj d).obj l),
    S.Mem z ↔ V.Mem ((φ.app d).app l z))
  (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X)

/-- Restriction of based maps out of a part along a map into it. -/
abbrev withinRestrict : basedWithin hVT X x ⟶ basedOn S X x :=
  pullback.map _ _ _ _ (mapSpace.precomp (Local.Sub.lift φ T hφ) X) (𝟙 _)
    (mapSpace.precomp (Local.Sub.lift (S.ι ≫ φ) V fun z ↦ (hS z.1).1 z.2) X)
    (by rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]; rfl)
    (by rw [Category.id_comp, const_constVertex_precomp])

/-- **Based maps out of a part covered by the base and the image of an injective map** are based
maps out of the source of the map. -/
theorem isIso_withinRestrict
    (hcover : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      T.Mem z → V.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    (hinj : ∀ {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((φ.app d).app l)) :
    IsIso (withinRestrict φ hVT hφ hS X x) := by
  obtain rfl : S = Local.Sub.preimage φ V := Local.Sub.ext fun z ↦ hS z
  have sq := Local.Sub.isPushout_attach φ hVT hφ hcover fun y y' _ _ e ↦ hinj e
  have pb := (IsPullback.of_hasPullback (mapSpace.precomp (Local.Sub.homOfLE hVT) X)
    (SSet.const (constVertex V.toDiagram x) : Δ[0] ⟶ _)).paste_horiz
      (Canon.mapSpace.isPullback_precomp sq X).flip
  rw [const_constVertex_precomp] at pb
  rw [show withinRestrict φ hVT hφ hS X x = pb.isoPullback.hom from pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans pb.isoPullback_hom_fst.symm)
    ((pullback.lift_snd _ _ _).trans ((Category.comp_id _).trans pb.isoPullback_hom_snd.symm))]
  infer_instance

/-- Restriction to a part and along a map into it is restriction along the map. -/
theorem basedToWithin_withinRestrict :
    basedToWithin hVT X x ≫ withinRestrict φ hVT hφ hS X x =
      basedRestrict φ (fun z ↦ (hS z).1) X x := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc,
    ← Canon.mapSpace.precomp_comp]
  rfl

end Within

/-- The identification of based maps into the based fibre, on maps. -/
theorem loopBasedIso_hom_fst {W : Local.Diagram n} (S : Local.Sub W) {X : Local.Diagram (n + 1)}
    (x : NUpleSimplicialSpace.Obj X) :
    (loopBasedIso S x).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.postcomp W (loopSub X x).ι ≫ (spreadMaps ⦋1⦌ W X).inv :=
  (isPullback_loopBased S x).isoPullback_hom_fst

/-- Sides of spreadings are kept by spread maps. -/
theorem spreadSides_mem {W W' : Local.Diagram n} (g : W' ⟶ W) {S : Local.Sub W}
    {S' : Local.Sub W'}
    (h : ∀ {d : (Fin n → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z))
    {d : (Fin (n + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((spread ⦋1⦌ n).obj W').obj d).obj l) (hz : (spreadSides S').Mem z) :
    (spreadSides S).Mem ((((spread ⦋1⦌ n).map g).app d).app l z) :=
  hz.imp id fun hz ↦ h z.2 hz

/-- Based maps into the based fibre are natural in the diagram mapped out of. -/
theorem loopBasedIso_restrict {W W' : Local.Diagram n} (g : W' ⟶ W) {S : Local.Sub W}
    {S' : Local.Sub W'}
    (h : ∀ {d : (Fin n → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z))
    {X : Local.Diagram (n + 1)} (x : NUpleSimplicialSpace.Obj X) :
    basedRestrict g h (loopFibre X x) (loopPoint X x) ≫ (loopBasedIso S' x).hom =
      (loopBasedIso S x).hom ≫
        basedRestrict ((spread ⦋1⦌ n).map g) (fun z ↦ spreadSides_mem g h z) X x := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, loopBasedIso_hom_fst, pullback.lift_fst,
    pullback.lift_fst_assoc, ← Category.assoc (loopBasedIso S x).hom, loopBasedIso_hom_fst,
    Category.assoc, Category.assoc, Category.assoc]
  refine congrArg (pullback.fst _ _ ≫ ·) ?_
  have e : mapSpace.precomp g (loopFibre X x) ≫ mapSpace.postcomp W' (loopSub X x).ι =
      mapSpace.postcomp W (loopSub X x).ι ≫
        mapSpace.precomp g ((consIndex ⦋1⦌ n).op ⋙ X) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
      Category.assoc (Functor.whiskerRight g _) φ (loopSub X x).ι
  rw [← Category.assoc, e, Category.assoc]
  refine congrArg (mapSpace.postcomp W _ ≫ ·) ?_
  rw [Iso.eq_inv_comp, ← Category.assoc, spreadMaps_precomp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Sides of cubes are kept by maps of cubes. -/
theorem cubeSides_mem (j : ℕ) {W W' : Local.Diagram 2} (g : W' ⟶ W) {S : Local.Sub W}
    {S' : Local.Sub W'}
    (h : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z)) :
    ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (((cube j).obj W').obj d).obj l), (cubeSides j S').Mem z →
        (cubeSides j S).Mem ((((cube j).map g).app d).app l z) := by
  induction j with
  | zero => exact h
  | succ j ih => exact fun z hz ↦ spreadSides_mem ((cube j).map g) (fun z ↦ ih z) z hz

/-- **Based maps into the based plane are natural in the diagram mapped out of.** -/
theorem cubeBasedIso_restrict (j : ℕ) {W W' : Local.Diagram 2} (g : W' ⟶ W) {S : Local.Sub W}
    {S' : Local.Sub W'}
    (h : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (W'.obj d).obj l),
      S'.Mem z → S.Mem ((g.app d).app l z))
    (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    basedRestrict g h (basedPlane j X x) (basedPoint j X x) ≫ (cubeBasedIso j S' X x).hom =
      (cubeBasedIso j S X x).hom ≫
        basedRestrict ((cube j).map g) (fun z ↦ cubeSides_mem j g h z) X x := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (ih (loopFibre X x) (loopPoint X x)))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·)
      (loopBasedIso_restrict ((cube j).map g) (fun z ↦ cubeSides_mem j g h z) x)

section Part

variable (j : ℕ) {W : Local.Diagram 2} {S T : Local.Sub W}

/-- Sides of cubes grow with the part. -/
theorem cubeSides_mono (h : S ≤ T) : cubeSides j S ≤ cubeSides j T := by
  induction j with
  | zero => exact h
  | succ j ih => exact fun _ _ z hz ↦ hz.imp id fun hz ↦ ih _ hz

/-- The cube over a part lies in the sides of the cube over it. -/
theorem cubeSides_map_ι {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj T.toDiagram).obj d).obj l) :
    (cubeSides j T).Mem ((((cube j).map T.ι).app d).app l z) := by
  induction j with
  | zero => exact z.2
  | succ j ih => exact Or.inr (ih z.2)

/-- The cube over a part meets the sides over a smaller part in the sides over that. -/
theorem cubeSides_preimage_iff {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj T.toDiagram).obj d).obj l) :
    (cubeSides j (Local.Sub.preimage T.ι S)).Mem z ↔
      (cubeSides j S).Mem ((((cube j).map T.ι).app d).app l z) := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => exact or_congr_right (ih z.2)

/-- The sides over a part are those over a smaller part and the cube over the part. -/
theorem cubeSides_cover {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (z : (((cube j).obj W).obj d).obj l) (hz : (cubeSides j T).Mem z) :
    (cubeSides j S).Mem z ∨ ∃ y, (((cube j).map T.ι).app d).app l y = z := by
  induction j with
  | zero => exact Or.inr ⟨⟨z, hz⟩, rfl⟩
  | succ j ih =>
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · rcases ih z.2 hz with h' | ⟨y, hy⟩
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨(z.1, y), Prod.ext rfl hy⟩

/-- The map of the cube over a part is injective. -/
theorem cube_map_ι_injective {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} :
    Function.Injective ((((cube j).map T.ι).app d).app l) := by
  induction j with
  | zero => exact fun a b e ↦ Subtype.ext e
  | succ j ih => exact fun a b e ↦ Prod.ext (congrArg Prod.fst e :) (ih (congrArg Prod.snd e :))

/-- **Based maps out of a part into the based plane** are based maps out of the sides over it. -/
def cubeWithinIso (h : S ≤ T) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    basedWithin h (basedPlane j X x) (basedPoint j X x) ≅
      basedWithin (cubeSides_mono j h) X x :=
  have : IsIso (withinRestrict T.ι h (fun z ↦ z.2) (S := Local.Sub.preimage T.ι S)
      (fun _ ↦ Iff.rfl) (basedPlane j X x) (basedPoint j X x)) :=
    isIso_withinRestrict _ _ _ _ _ _ (fun z hz ↦ Or.inr ⟨⟨z, hz⟩, rfl⟩)
      (fun {_ _ _ _} e ↦ Subtype.ext e)
  have : IsIso (withinRestrict ((cube j).map T.ι) (cubeSides_mono j h)
      (fun z ↦ cubeSides_map_ι j z) (fun z ↦ cubeSides_preimage_iff j (S := S) z) X x) :=
    isIso_withinRestrict _ _ _ _ _ _ (fun z hz ↦ cubeSides_cover j z hz)
      (fun {_ _ _ _} e ↦ cube_map_ι_injective j e)
  asIso (withinRestrict T.ι h (fun z ↦ z.2) (S := Local.Sub.preimage T.ι S)
      (fun _ ↦ Iff.rfl) (basedPlane j X x) (basedPoint j X x)) ≪≫
    cubeBasedIso j (Local.Sub.preimage T.ι S) X x ≪≫
    (asIso (withinRestrict ((cube j).map T.ι) (cubeSides_mono j h)
      (fun z ↦ cubeSides_map_ι j z) (fun z ↦ cubeSides_preimage_iff j (S := S) z) X x)).symm

/-- **Restriction to a part commutes with the identifications.** -/
theorem cubeWithinIso_restrict (h : S ≤ T) (X : Local.Diagram (j + 2))
    (x : NUpleSimplicialSpace.Obj X) :
    basedToWithin h (basedPlane j X x) (basedPoint j X x) ≫ (cubeWithinIso j h X x).hom =
      (cubeBasedIso j S X x).hom ≫ basedToWithin (cubeSides_mono j h) X x := by
  simp only [cubeWithinIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv,
    ← Category.assoc]
  rw [IsIso.comp_inv_eq, Category.assoc]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (basedToWithin_withinRestrict T.ι h (fun z ↦ z.2) (S := Local.Sub.preimage T.ι S)
      (fun _ ↦ Iff.rfl) (basedPlane j X x) (basedPoint j X x)))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (basedToWithin_withinRestrict ((cube j).map T.ι)
    (cubeSides_mono j h) (fun z ↦ cubeSides_map_ι j z)
    (fun z ↦ cubeSides_preimage_iff j (S := S) z) X x)).symm
  exact cubeBasedIso_restrict j T.ι (S := S) (S' := Local.Sub.preimage T.ι S) (fun _ hz ↦ hz) X x

end Part

end TangleGeneral.Values
