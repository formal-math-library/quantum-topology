import Canon.TangleGeneral.Values.Proofs.Pointed.AlignedFibre
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeWithin

/-!
# Based squares are fillers of the cell

The cube of the earlier directions over the square of the corner is the cell with a `⦋1⦌` in every
direction, and the sides of this cube with the boundary of the square are the boundary of the cell.
So a based square of the based plane is a map out of the cell, and restricting it to the sides of
the square is restricting it to the boundary of the cell.

## Main definitions

* `TangleGeneral.Values.squareCell j`: the cell, as the cube over the square.
* `TangleGeneral.Values.squareToCell`, `traceToBoundary`: based squares and their sides, as maps
  out of the cell and its boundary.

## Main results

* `TangleGeneral.Values.isPullback_squareToCell`: **the square of these maps is a pullback.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits
open CobordismGeneral.Values (consIndex)
open CobordismLow (Local.cornerBoundary Local.cornerBoundary_le Local.pairIndex)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The index of the cube over a square is the cell. -/
theorem planeIndex_square (j : ℕ) :
    (planeIndex j).obj (DualPart.cellIndex 1 1) = HigherCat.cellIndex (j + 2) (j + 2) := by
  induction j
  case zero =>
    funext i
    fin_cases i <;> rfl
  case succ j ih =>
    funext i
    induction i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos _)).symm
    | succ i =>
      refine (congrFun ih i).trans ?_
      exact if_congr Nat.succ_lt_succ_iff.symm rfl rfl

/-- The cell is the cube over a square. -/
def squareCell (j : ℕ) :
    HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ≅
      (cube j).obj (mapSpace.corep (op (DualPart.cellIndex 1 1))) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun f ↦ Quiver.Hom.op (ULift.down (α := d.unop ⟶ _) f ≫
          eqToHom (planeIndex_square j).symm)
        invFun := fun g : op ((planeIndex j).obj (DualPart.cellIndex 1 1)) ⟶ d ↦
          ULift.up (g.unop ≫ eqToHom (planeIndex_square j))
        left_inv := fun f ↦ congrArg ULift.up ((Category.assoc _ _ _).trans
          ((congrArg (ULift.down (α := d.unop ⟶ _) f ≫ ·) (eqToHom_trans _ _)).trans
            (Category.comp_id _)))
        right_inv := fun g ↦ Quiver.Hom.unop_inj (by
          simp only [Quiver.Hom.unop_op, Category.assoc, eqToHom_trans, eqToHom_refl]
          exact Category.comp_id _) })
      fun {d d'} a ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        Quiver.Hom.unop_inj (Category.assoc _ _ _))
    (SimplicialObject.const Type) ≪≫ (cubeCorep j _).symm

/-- The sides of the cube over a square with the boundary of this are the simplices with a constant
entry. -/
theorem mem_cubeSides_square_iff (j : ℕ)
    (T : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 1))))
    (hT : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (a : ((mapSpace.corep (op (DualPart.cellIndex 1 1))).obj J).obj l),
      T.Mem a ↔ ∃ i, IsConstant (a.unop i))
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : ((mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 1)))).obj d).obj l) :
    (cubeSides j T).Mem (((cubeCorep j _).inv.app d).app l g) ↔
      ∃ i : Fin (j + 2), IsConstant (g.unop i) := by
  induction j
  case zero => exact hT g
  case succ j ih =>
    change IsConstant (g.unop 0) ∨ (cubeSides j T).Mem
      (((cubeCorep j (DualPart.cellIndex 1 1)).inv.app ((tailPart (j + 2)).obj d)).app l
        (Quiver.Hom.op fun i ↦ g.unop i.succ)) ↔ _
    refine (or_congr_right (ih (d := (tailPart (j + 2)).obj d) _)).trans ?_
    exact (Fin.exists_fin_succ (P := fun i ↦ IsConstant (g.unop i))).symm

/-- An entry of a face of the square is constant exactly when the face misses an end there. -/
theorem not_ends_iff_isConstant {A : SimplexCategory} {n : ℕ} (e : ⦋1⦌ ⟶ ⦋n⦌)
    (he : Function.Injective e.toOrderHom) (u v : Fin (n + 1)) (hu : e.toOrderHom 0 = u)
    (hv : e.toOrderHom 1 = v) (φ : A ⟶ ⦋1⦌) :
    ¬(({u, v} : Finset (Fin (n + 1))) ⊆ Finset.univ.image (φ ≫ e).toOrderHom) ↔ IsConstant φ := by
  constructor
  · intro h p q
    by_contra hpq
    have hall : ∀ w : Fin 2, ∃ r, φ.toOrderHom r = w := fun w ↦
      ((by decide : ∀ a b w : Fin 2, a ≠ b → a = w ∨ b = w) _ _ w hpq).elim
        (fun h' ↦ ⟨p, h'⟩) fun h' ↦ ⟨q, h'⟩
    refine h (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_))
    · obtain ⟨r, hr⟩ := hall 0
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, (congrArg e.toOrderHom hr).trans hu⟩
    · obtain ⟨r, hr⟩ := hall 1
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, (congrArg e.toOrderHom hr).trans hv⟩
  · intro h hs
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_self u _))
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1
      (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
    have hp' : φ.toOrderHom p = (0 : Fin 2) := he (hp.trans hu.symm)
    have hq' : φ.toOrderHom q = (1 : Fin 2) := he (hq.trans hv.symm)
    exact absurd (hp'.symm.trans ((h p q).trans hq')) (by decide : (0 : Fin 2) ≠ 1)

/-- The part of the square in the boundary of the corner is its boundary. -/
theorem faceTrace_boundary_mem_iff {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 1))).obj J).obj l) :
    (faceTrace Local.cornerBoundary squareFace squareFace_mem).Mem a ↔
      ∃ i, IsConstant (a.unop i) := by
  have hmem := CobordismLow.Local.pairCorner.lower (labelledFace_comp_le squareFace a)
    squareFace_mem
  have h₀ := not_ends_iff_isConstant (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1))
    (by decide) 1 3 rfl rfl (a.unop 0)
  have h₁ := not_ends_iff_isConstant (SimplexCategory.δ (2 : Fin 3)) (by decide) 0 1 rfl rfl
    (a.unop 1)
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    ((or_congr h₀ h₁).trans (Fin.exists_fin_two (p := fun i ↦ IsConstant (a.unop i))).symm)
  · by_contra hn
    rw [not_or, not_not, not_not] at hn
    exact h.2 ⟨zero_mem_labelledFace _, hn⟩
  · exact ⟨hmem, fun h' ↦ h.elim (fun e ↦ e h'.2.1) fun e ↦ e h'.2.2⟩

variable (j : ℕ)

/-- The boundary of the cell is the sides of the cube over the square with its boundary. -/
theorem mem_cubeSides_squareCell_iff {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (f : ((HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2))).obj d).obj l) :
    (cubeSides j (faceTrace Local.cornerBoundary squareFace squareFace_mem)).Mem
        (((squareCell j).hom.app d).app l f) ↔
      f ∈ (representableBoundaryPresheaf.{0} (HigherCat.cellIndex (j + 2) (j + 2))).obj d := by
  refine (mem_cubeSides_square_iff j _ faceTrace_boundary_mem_iff (Quiver.Hom.op
    (ULift.down (α := d.unop ⟶ _) f ≫ eqToHom (planeIndex_square j).symm))).trans
      (Iff.trans ?_ (mem_representableBoundaryPresheaf_iff f).symm)
  refine exists_congr fun i ↦ ?_
  have h1 : (HigherCat.cellIndex (j + 2) (j + 2) i).len = 1 := by
    simp [HigherCat.cellIndex, i.isLt]
  rw [Quiver.Hom.unop_op]
  change IsConstant (_ ≫ (eqToHom (planeIndex_square j).symm : _ ⟶ _) i) ↔ _
  rw [Functor.eqToHom_proj]
  exact (not_surjective_iff_isConstant h1 _ _).symm

/-- The boundary of the cell, as the sides of the cube over the square. -/
def squareBoundary :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2)) ⟶
      (cubeSides j (faceTrace Local.cornerBoundary squareFace squareFace_mem)).toDiagram :=
  Local.Sub.lift (HigherCat.representableBoundaryι _ ≫ (squareCell j).hom) _ fun z ↦
    (mem_cubeSides_squareCell_iff j z.1).2 z.2

/-- The boundary of the cell is isomorphic to the sides of the cube over the square. -/
theorem isIso_squareBoundary : IsIso (squareBoundary j) := by
  have hb : ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Bijective (((squareCell j).hom.app d).app l) :=
    fun {d l} ↦ (isIso_iff_bijective _).1 inferInstance
  exact Local.Sub.isIso_lift (HigherCat.representableBoundaryι _ ≫ (squareCell j).hom) _
    (fun z ↦ (mem_cubeSides_squareCell_iff j z.1).2 z.2)
    (fun {_ _} a b e ↦ Subtype.ext (hb.1 e)) fun z hz ↦
    let ⟨f, hf⟩ := hb.2 z
    ⟨⟨f, (mem_cubeSides_squareCell_iff j f).1 (hf ▸ hz)⟩, hf⟩

variable {j} (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- The part of the square in the base lies in its part in the boundary. -/
theorem baseTrace_le : faceTrace cornerBase squareFace squareFace_mem ≤
    faceTrace Local.cornerBoundary squareFace squareFace_mem :=
  faceTrace_mono cornerBase_le_boundary squareFace squareFace_mem

/-- Based squares of the based plane, as maps out of the cell. -/
def squareToCell :
    basedFace (basedPlane j X x) (basedPoint j X x) cornerBase squareFace squareFace_mem ⟶
      mapSpace (HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X :=
  (cubeBasedIso j _ X x).hom ≫ pullback.fst _ _ ≫ mapSpace.precomp (squareCell j).hom X

/-- The sides of based squares, as maps out of the boundary of the cell. -/
def traceToBoundary :
    basedTrace (basedPlane j X x) (basedPoint j X x) cornerBase_le_boundary squareFace
        squareFace_mem ⟶
      mapSpace (HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 2))) X :=
  (cubeWithinIso j baseTrace_le X x).hom ≫ pullback.fst _ _ ≫
    mapSpace.precomp (squareBoundary j) X

/-- Based maps are the maps whose restrictions to a part are based. -/
theorem isPullback_basedToWithin {N : ℕ} {W : Local.Diagram N} {S T : Local.Sub W} (h : S ≤ T)
    (X : Local.Diagram N) (x : NUpleSimplicialSpace.Obj X) :
    IsPullback (basedToWithin h X x) (pullback.fst _ _) (pullback.fst _ _)
      (mapSpace.precomp T.ι X) :=
  isPullback_fibre_comp _ _ (by rw [← Canon.mapSpace.precomp_comp]; rfl) _
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

/-- **Based squares are the maps out of the cell whose boundary is a based side.** -/
theorem isPullback_squareToCell :
    IsPullback
      (basedFaceBoundary (basedPlane j X x) (basedPoint j X x) cornerBase_le_boundary squareFace
        squareFace_mem)
      (squareToCell X x) (traceToBoundary X x)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X) := by
  let U := faceTrace cornerBase squareFace squareFace_mem
  let T := faceTrace Local.cornerBoundary squareFace squareFace_mem
  have h₁ : IsPullback (basedToWithin (baseTrace_le) (basedPlane j X x) (basedPoint j X x))
      (cubeBasedIso j U X x).hom (cubeWithinIso j baseTrace_le X x).hom
      (basedToWithin (cubeSides_mono j baseTrace_le) X x) :=
    IsPullback.of_vert_isIso ⟨cubeWithinIso_restrict j baseTrace_le X x⟩
  have h₂ : IsPullback (basedToWithin (cubeSides_mono j (baseTrace_le)) X x) (pullback.fst _ _)
      (pullback.fst _ _) (mapSpace.precomp (cubeSides j T).ι X) :=
    isPullback_basedToWithin _ X x
  have := isIso_squareBoundary j
  have : IsIso (mapSpace.precomp (squareBoundary j) X) :=
    ⟨mapSpace.precomp (inv (squareBoundary j)) X, by
      rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id], by
      rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have : IsIso (mapSpace.precomp (squareCell j).hom X) :=
    ⟨mapSpace.precomp (squareCell j).inv X, by
      rw [← Canon.mapSpace.precomp_comp, Iso.inv_hom_id, Canon.mapSpace.precomp_id], by
      rw [← Canon.mapSpace.precomp_comp, Iso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have h₃ : IsPullback (mapSpace.precomp (cubeSides j T).ι X)
      (mapSpace.precomp (squareCell j).hom X) (mapSpace.precomp (squareBoundary j) X)
      (mapSpace.precomp (HigherCat.representableBoundaryι _) X) :=
    IsPullback.of_vert_isIso ⟨by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp]
      rfl⟩
  exact (h₁.paste_vert h₂).paste_vert h₃ |>.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp) (by simp [squareToCell]; rfl) (by simp [traceToBoundary]) (by simp)

end TangleGeneral.Values
