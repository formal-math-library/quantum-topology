import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Attaching the image of cells to a subdiagram

When cells meet a subdiagram exactly in their boundary and are injective off it, the subdiagram
with their image is the pushout of the subdiagram and the cells along the boundary.

## Main results

* `TangleGeneral.Local.Sub.isPushout_union_range`: the attaching square.
-/

open CategoryTheory Opposite

noncomputable section

namespace TangleGeneral.Local.Sub

variable {k : ℕ} {F P A : Diagram k}

/-- The values of a map are in its image. -/
theorem mem_range (φ : P ⟶ F) {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : (P.obj d).obj l) : (range φ).Mem ((φ.app d).app l y) :=
  ⟨y, rfl⟩

/-- **A subdiagram with the image of cells is the pushout along their boundary.** -/
theorem isPushout_union_range (φ : P ⟶ F) (i : A ⟶ P) (V : Sub F)
    (hA : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (x : (A.obj d).obj l),
      V.Mem (((i ≫ φ).app d).app l x))
    (hi : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((i.app d).app l))
    (hV : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (y : (P.obj d).obj l),
      V.Mem ((φ.app d).app l y) → ∃ x, (i.app d).app l x = y)
    (hinj : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (y y' : (P.obj d).obj l),
      ¬ V.Mem ((φ.app d).app l y) → ¬ V.Mem ((φ.app d).app l y') →
        (φ.app d).app l y = (φ.app d).app l y' → y = y') :
    IsPushout (lift (i ≫ φ) V hA) i (homOfLE (le_union_left V (range φ)))
      (lift φ (union V (range φ)) fun y ↦ Or.inr (mem_range φ y)) := by
  have sq := isPushout_attach φ (le_union_left V (range φ)) (fun y ↦ Or.inr (mem_range φ y))
    (fun _ h ↦ h) hinj
  have : IsIso (lift i (preimage φ V) hA) :=
    isIso_lift i _ hA (fun {_ _} _ _ e ↦ hi e) fun y hy ↦ hV y hy
  refine sq.of_iso (asIso (lift i (preimage φ V) hA)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]
    rfl
  · simp only [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp]
    rfl

end TangleGeneral.Local.Sub
