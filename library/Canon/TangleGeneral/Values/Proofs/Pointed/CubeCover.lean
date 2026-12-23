import Canon.TangleGeneral.Values.Proofs.Pointed.CubeWithin

/-!
# Parts covered by a map, under cubes

When a part is covered by a smaller one and the image of a map, so are the sides of the cubes over
it by those over the smaller part and the cube of the map.  The identifications of based maps out
of parts commute with restriction along the map.

## Main results

* `TangleGeneral.Values.cubeWithinIso_withinRestrict`: **restriction along a map into a part.**
* `TangleGeneral.Values.isIso_withinRestrict_cube`: based maps out of sides covered by a cube.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable (j : ℕ) {W W' : Local.Diagram 2} (φ : W' ⟶ W) {S T : Local.Sub W}

/-- The cube of a map meets the sides over a part in the sides over its preimage. -/
theorem cubeSides_preimage_map_iff {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj W').obj d).obj l) :
    (cubeSides j (Local.Sub.preimage φ S)).Mem z ↔
      (cubeSides j S).Mem ((((cube j).map φ).app d).app l z) := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => exact or_congr_right (ih z.2)

/-- The cube of a map into a part lies in the sides over it. -/
theorem cubeSides_map_mem (hφ : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : (W'.obj d).obj l), T.Mem ((φ.app d).app l z))
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj W').obj d).obj l) :
    (cubeSides j T).Mem ((((cube j).map φ).app d).app l z) := by
  induction j with
  | zero => exact hφ z
  | succ j ih => exact Or.inr (ih z.2)

/-- The sides over a covered part are covered. -/
theorem cubeSides_cover_map (hcover : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ}
      {l : SimplexCategoryᵒᵖ} (z : (W.obj d).obj l), T.Mem z → S.Mem z ∨ ∃ y, (φ.app d).app l y = z)
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (((cube j).obj W).obj d).obj l) (hz : (cubeSides j T).Mem z) :
    (cubeSides j S).Mem z ∨ ∃ y, (((cube j).map φ).app d).app l y = z := by
  induction j with
  | zero => exact hcover z hz
  | succ j ih =>
    rcases hz with hz | hz
    · exact Or.inl (Or.inl hz)
    · rcases ih z.2 hz with h' | ⟨y, hy⟩
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨(z.1, y), Prod.ext rfl hy⟩

variable (h : S ≤ T) (hφ : ∀ {d : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : (W'.obj d).obj l), T.Mem ((φ.app d).app l z))
  (X : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Restriction along a map into a part commutes with the identifications.** -/
theorem cubeWithinIso_withinRestrict :
    withinRestrict φ h hφ (S := Local.Sub.preimage φ S) (fun _ ↦ Iff.rfl)
        (basedPlane j X x) (basedPoint j X x) ≫
      (cubeBasedIso j (Local.Sub.preimage φ S) X x).hom =
    (cubeWithinIso j h X x).hom ≫ withinRestrict ((cube j).map φ) (cubeSides_mono j h)
      (fun z ↦ cubeSides_map_mem j φ hφ z) (fun z ↦ cubeSides_preimage_map_iff j φ z) X x := by
  let ψ : W' ⟶ T.toDiagram := Local.Sub.lift φ T hφ
  have e₁ : withinRestrict φ h hφ (S := Local.Sub.preimage φ S) (fun _ ↦ Iff.rfl)
        (basedPlane j X x) (basedPoint j X x) =
      withinRestrict T.ι h (fun z ↦ z.2) (S := Local.Sub.preimage T.ι S) (fun _ ↦ Iff.rfl)
          (basedPlane j X x) (basedPoint j X x) ≫
        basedRestrict ψ (S' := Local.Sub.preimage φ S) (fun _ hz ↦ hz) _ _ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc, ← mapSpace.precomp_comp]
    rfl
  have e₂ : withinRestrict ((cube j).map T.ι) (cubeSides_mono j h)
        (fun z ↦ cubeSides_map_ι j z) (fun z ↦ cubeSides_preimage_iff j (S := S) z) X x ≫
      basedRestrict ((cube j).map ψ) (S' := cubeSides j (Local.Sub.preimage φ S))
        (fun z hz ↦ cubeSides_mem j ψ (S := Local.Sub.preimage T.ι S) (fun _ hy ↦ hy) z hz) X x =
      withinRestrict ((cube j).map φ) (cubeSides_mono j h)
        (fun z ↦ cubeSides_map_mem j φ hφ z) (fun z ↦ cubeSides_preimage_map_iff j φ z) X x := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
      Category.assoc, ← mapSpace.precomp_comp]
    refine congrArg (fun g ↦ pullback.fst _ _ ≫ mapSpace.precomp g X) ?_
    refine (cancel_mono (cubeSides j T).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Local.Sub.lift_ι _ _ _)).trans ?_)
    exact ((cube j).map_comp ψ T.ι).symm
  rw [e₁, Category.assoc, cubeBasedIso_restrict j ψ (S := Local.Sub.preimage T.ι S) (fun _ hz ↦ hz),
    cubeWithinIso]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [IsIso.eq_inv_comp]
  exact e₂

/-- **Based maps out of the sides are those out of a covering cube.** -/
theorem isIso_withinRestrict_cube [IsIso (withinRestrict φ h hφ (S := Local.Sub.preimage φ S)
      (fun _ ↦ Iff.rfl) (basedPlane j X x) (basedPoint j X x))] :
    IsIso (withinRestrict ((cube j).map φ) (cubeSides_mono j h)
      (fun z ↦ cubeSides_map_mem j φ hφ z) (fun z ↦ cubeSides_preimage_map_iff j φ z) X x) := by
  rw [← (Iso.inv_comp_eq _).2 (cubeWithinIso_withinRestrict j φ h hφ X x)]
  infer_instance

end TangleGeneral.Values
