import Canon.TangleGeneral.Local.Proofs.Box

/-!
# Attaching cells in one degree

A family of maps into a diagram pulls a subdiagram back to a family of subdiagrams; if all of
these include locally, so does the pullback to the disjoint union.  Hence a monomorphism is local
in a degree if that degree of its target is covered by the image and by cells, injectively off
the image, whose parts over the image include locally.

## Main results

* `TangleGeneral.Local.isLocal_ι_preimage_sigmaDesc`: pullbacks to disjoint unions.
* `TangleGeneral.Local.isLocal_degreeMap_of_cells`: attaching cells in one degree.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} {ι : Type} {P : ι → Diagram N}

/-- The parts over a subdiagram of the summands, as a map to the part of the disjoint union. -/
def sigmaPart {F : Diagram N} (f : ∀ i, P i ⟶ F) (V : Sub F) :
    sigmaDiagram (fun i ↦ (Sub.preimage (f i) V).toDiagram) ⟶
      (Sub.preimage (sigmaDesc f) V).toDiagram :=
  Sub.lift (sigmaMap fun i ↦ (Sub.preimage (f i) V).ι) _ fun z ↦ z.2.2

/-- The part of a disjoint union over a subdiagram is the disjoint union of the parts. -/
theorem isIso_sigmaPart {F : Diagram N} (f : ∀ i, P i ⟶ F) (V : Sub F) :
    IsIso (sigmaPart f V) := by
  refine Sub.isIso_lift (sigmaMap fun i ↦ (Sub.preimage (f i) V).ι)
    (Sub.preimage (sigmaDesc f) V) (fun z ↦ z.2.2) (fun {K l} x y hxy ↦ ?_) fun {K l} z hz ↦ ?_
  · obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    have h' : (⟨i, x.1⟩ : Σ i, ((P i).obj K).obj l) = ⟨j, y.1⟩ := hxy
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj_iff.1 h'
    exact congrArg (Sigma.mk (β := fun i ↦ ((Sub.preimage (f i) V).toDiagram.obj K).obj l) i)
      (Subtype.ext (eq_of_heq h''))
  · exact ⟨⟨z.1, z.2, hz⟩, rfl⟩

/-- The pullback of a subdiagram to a disjoint union includes locally when each summand's does. -/
theorem isLocal_ι_preimage_sigmaDesc {F : Diagram N} (f : ∀ i, P i ⟶ F) (V : Sub F)
    (h : ∀ i, IsLocal (Sub.preimage (f i) V).ι) :
    IsLocal (Sub.preimage (sigmaDesc f) V).ι :=
  have := isIso_sigmaPart f V
  (isLocal_of_isIso (sigmaPart f V)).of_comp_left
    (isLocal_sigmaMap (fun i ↦ (Sub.preimage (f i) V).ι) h)

/-- **Attaching cells in one degree.** A monomorphism is local in a degree when that degree of
its target is covered by its image and by cells, injectively off the image, and the parts of the
cells over the image include locally. -/
theorem isLocal_degreeMap_of_cells {A B : Diagram N} (α : A ⟶ B) [Mono α] (a : SimplexCategoryᵒᵖ)
    (f : ∀ i, P i ⟶ degree B a)
    (hcover : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (z : ((degree B a).obj K).obj l),
      (Sub.range (degreeMap α a)).Mem z ∨ ∃ i y, ((f i).app K).app l y = z)
    (hinj : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (i j : ι)
      (y : ((P i).obj K).obj l) (y' : ((P j).obj K).obj l),
      ¬ (Sub.range (degreeMap α a)).Mem (((f i).app K).app l y) →
        ((f i).app K).app l y = ((f j).app K).app l y' →
          (⟨i, y⟩ : Σ i, ((P i).obj K).obj l) = ⟨j, y'⟩)
    (hloc : ∀ i, IsLocal (Sub.preimage (f i) (Sub.range (degreeMap α a))).ι) :
    IsLocal (degreeMap α a) := by
  have : Mono (degreeMap α a) :=
    have := fun d ↦
      have := fun l ↦ (mono_iff_injective (((degreeMap α a).app d).app l)).2
        (injective_app_of_mono α d a)
      NatTrans.mono_of_mono_app ((degreeMap α a).app d)
    NatTrans.mono_of_mono_app (degreeMap α a)
  let V := Sub.range (degreeMap α a)
  have hV : V ≤ Sub.full (degree B a) := fun _ _ _ _ ↦ trivial
  have h : IsLocal (Sub.homOfLE hV) :=
    Sub.isLocal_of_attach (sigmaDesc f) hV (fun _ ↦ trivial)
      (fun z _ ↦ (hcover z).imp id fun ⟨i, y, hy⟩ ↦ ⟨⟨i, y⟩, hy⟩)
      (fun y y' hy _ e ↦ hinj y.1 y'.1 y.2 y'.2 hy e)
      (isLocal_ι_preimage_sigmaDesc f V hloc)
  have := Sub.isIso_ι_full (degree B a)
  have hι : IsLocal V.ι := Sub.isLocal_ι_of_le hV h (isLocal_of_isIso _)
  have := Sub.isIso_lift_range (degreeMap α a)
  exact Sub.lift_ι (degreeMap α a) V (fun y ↦ ⟨y, rfl⟩) ▸ (isLocal_of_isIso _).comp hι

end TangleGeneral.Local
