import Canon.TangleGeneral.Values.Proofs.BaseStep.FaceLift
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeBased

/-!
# Based maps read in the based plane

Let `i : A₀ ⟶ A` be a base and `X` a target with an object.  A map of the cube over `W` into `A`
which sends the sides over a part of `W` into the base gives, from the maps out of `A` constant on
the base, the maps out of `W` into the based plane which are constant on the part.  The reading is
natural in `W` and in `A`, and at a multi-index gives values in the based plane.

## Main definitions

* `TangleGeneral.Values.strictBased i X x`, `strictRestrict`: maps constant on a base, restricted.
* `TangleGeneral.Values.basedEmb j X x W`: maps into the based plane as maps out of cubes.
* `TangleGeneral.Values.basedReading`, `basedValue`: the reading, and its value at a multi-index.

## Main results

* `TangleGeneral.Values.basedReading_precomp`, `basedReading_restrict`: naturality.
* `TangleGeneral.Values.basedValue_map`, `basedValue_map_based`: the values at the faces.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The maps out of a diagram which are constant at an object on a base. -/
abbrev strictBased {N : ℕ} {A₀ A : Local.Diagram N} (i : A₀ ⟶ A) (X : Local.Diagram N)
    (x : NUpleSimplicialSpace.Obj X) : SSet.{0} :=
  pullback (mapSpace.precomp i X) (SSet.const (constVertex A₀ x) : Δ[0] ⟶ _)

/-- Restriction of maps constant on a base. -/
abbrev strictRestrict {N : ℕ} {A₀ A A' : Local.Diagram N} {i : A₀ ⟶ A} {i' : A₀ ⟶ A'}
    (h : A' ⟶ A) (hi : i' ≫ h = i) (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X) :
    strictBased i X x ⟶ strictBased i' X x :=
  pullback.map _ _ _ _ (mapSpace.precomp h X) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, ← mapSpace.precomp_comp, hi]) (by simp)

/-- **Maps into the based plane, as maps out of cubes.** -/
def basedEmb (j : ℕ) : (X : Local.Diagram (j + 2)) → (x : NUpleSimplicialSpace.Obj X) →
    (W : Local.Diagram 2) → (mapSpace W (basedPlane j X x) ⟶ mapSpace ((cube j).obj W) X) :=
  Nat.rec (motive := fun j ↦ (X : Local.Diagram (j + 2)) → (x : NUpleSimplicialSpace.Obj X) →
      (W : Local.Diagram 2) → (mapSpace W (basedPlane j X x) ⟶ mapSpace ((cube j).obj W) X))
    (fun _ _ _ ↦ 𝟙 _)
    (fun j F X x W ↦ F (loopFibre X x) (loopPoint X x) W ≫
      mapSpace.postcomp _ (loopSub X x).ι ≫ (spreadMaps ⦋1⦌ _ X).inv) j

instance mono_basedEmb (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    (W : Local.Diagram 2) : Mono (basedEmb j X x W) := by
  induction j with
  | zero => exact inferInstanceAs (Mono (𝟙 _))
  | succ j ih =>
    have := ih (loopFibre X x) (loopPoint X x)
    have : Mono (mapSpace.postcomp ((cube j).obj W) (loopSub X x).ι) := by
      have : ∀ l, Mono ((mapSpace.postcomp ((cube j).obj W) (loopSub X x).ι).app l) := fun l ↦
        (mono_iff_injective _).2 fun f g e ↦ (cancel_mono (loopSub X x).ι).1 e
      exact NatTrans.mono_of_mono_app _
    exact inferInstanceAs (Mono (basedEmb j _ _ W ≫ mapSpace.postcomp _ (loopSub X x).ι ≫
      (spreadMaps ⦋1⦌ _ X).inv))

/-- It is natural in the diagram mapped out of. -/
theorem basedEmb_precomp (j : ℕ) (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)
    {W W' : Local.Diagram 2} (φ : W' ⟶ W) :
    basedEmb j X x W ≫ mapSpace.precomp ((cube j).map φ) X =
      mapSpace.precomp φ (basedPlane j X x) ≫ basedEmb j X x W' := by
  induction j with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ j ih =>
    have hs : (spreadMaps ⦋1⦌ ((cube j).obj W) X).inv ≫
        mapSpace.precomp ((spread ⦋1⦌ (j + 2)).map ((cube j).map φ)) X =
      mapSpace.precomp ((cube j).map φ) _ ≫ (spreadMaps ⦋1⦌ ((cube j).obj W') X).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, spreadMaps_precomp, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    change (basedEmb j _ _ W ≫ mapSpace.postcomp _ (loopSub X x).ι ≫ _) ≫ _ =
      _ ≫ basedEmb j _ _ W' ≫ _ ≫ _
    refine (Category.assoc _ _ _).trans ((congrArg (basedEmb j _ _ W ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ih (loopFibre X x)
        (loopPoint X x))).trans (Category.assoc _ _ _))))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) rfl).trans (Category.assoc _ _ _))

/-- The identification of based maps with based maps out of cubes is given by it. -/
theorem cubeBasedIso_hom_fst (j : ℕ) {W : Local.Diagram 2} (S : Local.Sub W)
    (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X) :
    (cubeBasedIso j S X x).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ basedEmb j X x W := by
  induction j with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ j ih =>
    change ((cubeBasedIso j S (loopFibre X x) (loopPoint X x)).hom ≫
      (loopBasedIso (cubeSides j S) x).hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (isPullback_loopBased (cubeSides j S) x).isoPullback_hom_fst).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ih _ _)).trans (Category.assoc _ _ _))

section Reading

variable {j : ℕ} {W W' : Local.Diagram 2} (S : Local.Sub W) {A₀ A A' : Local.Diagram (j + 2)}
  {i : A₀ ⟶ A} {i' : A₀ ⟶ A'} (g : (cube j).obj W ⟶ A)
  (g₀ : (cubeSides j S).toDiagram ⟶ A₀) (w : g₀ ≫ i = (cubeSides j S).ι ≫ g)
  (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **The reading**: maps constant on the base, as based maps into the based plane. -/
def basedReading : strictBased i X x ⟶ mapSpace W (basedPlane j X x) :=
  pullback.map _ _ (mapSpace.precomp (cubeSides j S).ι X)
      (SSet.const (constVertex (cubeSides j S).toDiagram x) : Δ[0] ⟶ _)
      (mapSpace.precomp g X) (𝟙 _) (mapSpace.precomp g₀ X)
      (by rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, w])
      (by rw [SSet.const_comp, precomp_constVertex, Category.id_comp]) ≫
    (cubeBasedIso j S X x).inv ≫ pullback.fst _ _

/-- As a map out of the cube the reading is the restriction. -/
theorem basedReading_basedEmb :
    basedReading S g g₀ w X x ≫ basedEmb j X x W = pullback.fst _ _ ≫ mapSpace.precomp g X := by
  rw [basedReading, Category.assoc, Category.assoc, ← cubeBasedIso_hom_fst, Iso.inv_hom_id_assoc,
    pullback.lift_fst]

/-- **The reading is constant on the part.** -/
theorem basedReading_based :
    basedReading S g g₀ w X x ≫ mapSpace.precomp S.ι (basedPlane j X x) =
      SSet.const (constVertex S.toDiagram (basedPoint j X x)) := by
  rw [basedReading, Category.assoc, Category.assoc, pullback.condition]
  simp only [SSet.comp_const]

/-- **The reading is natural in the diagram.** -/
theorem basedReading_precomp (φ : W' ⟶ W) {S' : Local.Sub W'} {g' : (cube j).obj W' ⟶ A}
    {g₀' : (cubeSides j S').toDiagram ⟶ A₀} {w' : g₀' ≫ i = (cubeSides j S').ι ≫ g'}
    (hg : (cube j).map φ ≫ g = g') :
    basedReading S g g₀ w X x ≫ mapSpace.precomp φ (basedPlane j X x) =
      basedReading S' g' g₀' w' X x := by
  rw [← cancel_mono (basedEmb j X x W'), Category.assoc, ← basedEmb_precomp, ← Category.assoc,
    basedReading_basedEmb, basedReading_basedEmb, Category.assoc, ← mapSpace.precomp_comp, hg]

/-- **The reading is natural in the diagram mapped out of.** -/
theorem basedReading_restrict (h : A ⟶ A') (hi : i ≫ h = i') {g' : (cube j).obj W ⟶ A'}
    {w' : g₀ ≫ i' = (cubeSides j S).ι ≫ g'} (hg : g ≫ h = g') :
    strictRestrict h hi X x ≫ basedReading S g g₀ w X x = basedReading S g' g₀ w' X x := by
  rw [← cancel_mono (basedEmb j X x W), Category.assoc, basedReading_basedEmb,
    basedReading_basedEmb, pullback.lift_fst_assoc, Category.assoc, ← mapSpace.precomp_comp, hg]

end Reading

section Value

variable {j : ℕ} {J J' : (Fin 2 → SimplexCategory)ᵒᵖ} (S : Local.Sub (mapSpace.corep J))
  {A₀ A : Local.Diagram (j + 2)} {i : A₀ ⟶ A} (g : (cube j).obj (mapSpace.corep J) ⟶ A)
  (g₀ : (cubeSides j S).toDiagram ⟶ A₀) (w : g₀ ≫ i = (cubeSides j S).ι ≫ g)
  (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **The value of the reading at a multi-index.** -/
def basedValue : strictBased i X x ⟶ (basedPlane j X x).obj J :=
  basedReading S g g₀ w X x ≫ (mapSpace.evalCorep J _).hom

/-- **The value at a face** is that of the restricted cube. -/
theorem basedValue_map (a : J ⟶ J') {S' : Local.Sub (mapSpace.corep J')}
    {g' : (cube j).obj (mapSpace.corep J') ⟶ A}
    {g₀' : (cubeSides j S').toDiagram ⟶ A₀} {w' : g₀' ≫ i = (cubeSides j S').ι ≫ g'}
    (hg : (cube j).map (mapSpace.corepMap a) ≫ g = g') :
    basedValue S g g₀ w X x ≫ (basedPlane j X x).map a = basedValue S' g' g₀' w' X x := by
  rw [basedValue, basedValue, Category.assoc, ← mapSpace.precomp_corepMap, ← Category.assoc,
    basedReading_precomp S g g₀ w X x _ hg]

/-- **The value at a face in the part is the base point.** -/
theorem basedValue_map_based (a : J ⟶ J') (ha : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (c : ((mapSpace.corep J').obj d).obj l),
    S.Mem (l := l) (((mapSpace.corepMap a).app d).app l c)) :
    basedValue S g g₀ w X x ≫ (basedPlane j X x).map a =
      SSet.const (objPoint (basedPoint j X x) J') := by
  rw [basedValue, Category.assoc, ← mapSpace.precomp_corepMap,
    show mapSpace.corepMap a = Local.Sub.lift (mapSpace.corepMap a) S ha ≫ S.ι from
      (Local.Sub.lift_ι _ _ ha).symm,
    mapSpace.precomp_comp, Category.assoc, ← Category.assoc, basedReading_based, ← Category.assoc,
    SSet.const_comp, precomp_constVertex, const_constVertex_evalCorep]

end Value

end TangleGeneral.Values
