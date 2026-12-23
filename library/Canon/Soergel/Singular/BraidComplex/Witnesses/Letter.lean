import Canon.Soergel.Singular.BraidComplex.Witnesses.UnitCrossing

/-!
# The variables of the strands of a letter

All colours being one, the variables of the two ends of a strand are homotopic on the complex of a
letter.
-/

noncomputable section

namespace Soergel.BraidComplexSanity

open Singular Braid.BraidGroup GradedBimoduleComplex TensorProduct

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {wl : ι → ℤ} {ν ν' : Fin n → ℕ}

/-- The variable of a slot of colour one. -/
def slotVar (s : Fin n) : ColourVar fun _ : Fin n => 1 := ⟨s, 0⟩

/-- On the complex of a letter the two variables of each strand are homotopic. -/
theorem areHomotopic_letter (j : Fin (n - 1)) (e : Bool) (s : Fin n) :
    AreHomotopic (letterComplex (fun _ : Fin n => 1) j k e)
      ((letterComplex (fun _ : Fin n => 1) j k e).xl (slotVar s))
      ((letterComplex (fun _ : Fin n => 1) j k e).xr (slotVar (adjSwap n j s))) := by
  let E := (unitCrossing k e).extendScalars
    fun y : OtherVar (fun _ : Fin n => 1) j => colourWeight (fun _ : Fin n => 1) y.1
  have key : ∀ x y, AreHomotopic E (E.xl x) (E.xr y) →
      leftStrandVar (fun _ : Fin n => 1) j (slotVar s) = x →
      rightStrandVar (fun _ : Fin n => 1) j (slotVar (adjSwap n j s)) = y →
      AreHomotopic (letterComplex (fun _ : Fin n => 1) j k e)
        ((letterComplex (fun _ : Fin n => 1) j k e).xl (slotVar s))
        ((letterComplex (fun _ : Fin n => 1) j k e).xr (slotVar (adjSwap n j s))) := by
    rintro _ _ ⟨h, hh, he⟩ rfl rfl
    exact ⟨h, ⟨fun x => hh.1 _, fun x => hh.2.1 _, hh.2.2⟩, he⟩
  have hne : hi n j ≠ lo n j := fun h => absurd (congrArg Fin.val h) (by simp [lo, hi])
  by_cases hs : s = lo n j
  · subst hs
    refine key _ _ (areHomotopic_extend (areHomotopic_unitCrossing e).1 _) (dif_pos rfl) ?_
    rw [show adjSwap n j (lo n j) = hi n j from Equiv.swap_apply_left _ _]
    exact (dif_neg hne).trans (dif_pos rfl)
  by_cases hs' : s = hi n j
  · subst hs'
    refine key _ _ (areHomotopic_extend (areHomotopic_unitCrossing e).2 _)
      ((dif_neg hne).trans (dif_pos rfl)) ?_
    rw [show adjSwap n j (hi n j) = lo n j from Equiv.swap_apply_right _ _]
    exact dif_pos rfl
  · refine key (.inr ⟨slotVar s, hs, hs'⟩) (.inr ⟨slotVar s, hs, hs'⟩) (areHomotopic_refl _ _)
      ((dif_neg hs).trans (dif_neg hs')) ?_
    rw [adjSwap_apply_of_ne j hs hs']
    exact (dif_neg hs).trans (dif_neg hs')

theorem areHomotopic_recolour_tensor {κ : Type} {wm : κ → ℤ}
    (h : ν = fun _ => 1) (L : GradedBimoduleComplex k wl wm)
    (M : GradedBimoduleComplex k wm (colourWeight ν)) {x : ι} {j : κ} {s : Fin n}
    (h₁ : AreHomotopic L (L.xl x) (L.xr j))
    (h₂ : AreHomotopic (recolour h M) ((recolour h M).xl j) ((recolour h M).xr (slotVar s))) :
    AreHomotopic (recolour h (L.tensor M)) ((recolour h (L.tensor M)).xl x)
      ((recolour h (L.tensor M)).xr (slotVar s)) := by
  subst h
  exact areHomotopic_tensor h₁ h₂

end Soergel.BraidComplexSanity
