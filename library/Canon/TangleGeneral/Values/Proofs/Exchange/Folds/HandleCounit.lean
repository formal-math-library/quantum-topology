import Canon.CobordismGeneral.Values.Proofs.CapGood.CounitPath
import Canon.TangleGeneral.Values.Proofs.Exchange.BirthInputs
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.FoldCorner
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.HandleFold
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerCaps

/-!
# The counit at the first handle of the exchange

The two births of the exchange force in a solid with adjoints a counit on the upper right box of
the mirrored one.  On that box with the triangle below it the mirrored birth is joined to the first
handle with its middle row cut at zero, and counits there depend on the component alone, so the
values at the first handle are a counit.

## Main definitions

* `TangleGeneral.Values.IsCounitHandle`: a counit on the handle of a map out of it.

## Main results

* `TangleGeneral.Values.IsCounitHandle.of_π₀_eq`: it depends on the component alone.
* `TangleGeneral.Values.IsSolid.isCounitSquare_firstHandle`: **the counit at the first handle.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart (imageAt pairFace)
open CobordismGeneral.Generation CobordismGeneral.Exchange
open CobordismGeneral.Sites.ExchangePlane (sheared time bent)
open CobordismGeneral.Values (consIndex mirrorRegion handleShape handleShape_le_mirrorRegion
  IsCounitSquare)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- Faces of the handle by their vertices. -/
theorem pairFace_mem_handle {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h₀ : ∀ x, α.toOrderHom x ≠ 0) (h₁ : ∀ x, β.toOrderHom x ≠ 0)
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 2) :
    CobordismLow.Local.face
        (d := CobordismLow.Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex a b))
      (pairFace α β) ∈ handleShape := by
  refine ⟨⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨_, hs, ht⟩ ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ y : Fin 4, y ≠ 0 → y ∈ ({1, 2, 3} : Finset (Fin 4))) _ (h₀ x)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact (by decide : ∀ y : Fin 3, y ≠ 0 → y ∈ ({1, 2} : Finset (Fin 3))) _ (h₁ x)
  · rcases h₂ with h | h
    · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs (Finset.mem_singleton_self _))
      exact h q hq
    · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_singleton_self _))
      exact h q hq

variable {Y : Local.Diagram 2} (hY : IsPlane Y)

/-- **The box and the triangle of a map out of the handle carry a counit.** -/
def IsCounitHandle (y : (mapSpace (shape handleShape).toDiagram Y) _⦋0⦌) : Prop :=
  IsCounitSquare hY.isSegalSpace_row hY.isSegalSpace_column
    (pairValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_handle (by decide) (by decide) (Or.inl (by decide))))
    (pairValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (pairFace_mem_handle (by decide) (by decide) (Or.inr (by decide))))

variable {hY}

/-- **Counits at the handle depend only on the component.** -/
theorem IsCounitHandle.of_π₀_eq {y y' : (mapSpace (shape handleShape).toDiagram Y) _⦋0⦌}
    (hy : IsCounitHandle hY y) (e : SSet.π₀.mk y = SSet.π₀.mk y') : IsCounitHandle hY y' := by
  have := Canon.mapSpace.kanComplex hY.fibrant (X := (shape handleShape).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  have hbox := pairFace_mem_handle (α := SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
    (β := SimplexCategory.δ (0 : Fin 3)) (by decide) (by decide) (Or.inl (by decide))
  have htop := pairFace_mem_handle
    (α := SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide) (by decide) (Or.inr (by decide))
  obtain ⟨hU₀, hU₁⟩ := intervalVertex_comp_faceEval γ (pairMap _ _) hbox
  obtain ⟨hz₀, hz₁⟩ := intervalVertex_comp_faceEval γ (pairMap _ _) htop
  refine IsCounitSquare.of_path hy _ _ ?_ hU₀ hU₁ hz₀ hz₁
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (SSet.yonedaEquiv.symm γ.edge ≫ ·) ?_)
    (Category.assoc _ _ _).symm)
  refine (pairEval_snd _ _ _ _
    (pairFace_mem_handle (by decide) (by decide) (Or.inl (by decide)))).trans
    (Eq.trans ?_ (pairEval_fst _ _ _ _
      (pairFace_mem_handle (by decide) (by decide) (Or.inr (by decide)))).symm)
  exact faceEval_congr (congrArg₂ pairMap (by decide) (by decide))

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- The bending starts at the member at one and ends at the growing curve. -/
theorem bentProfile_ends (z : Fin 2 → ℝ) :
    bentProfile 1 handleTime (z, 0) = handleLayout.height (z, 0) ∧
      bentProfile 1 handleTime (z, 1) = foldHeight (fun _ ↦ 0) handleCurve (z, 0) := by
  constructor
  · simp [bentProfile, cutLayout, exchangeHeight, sheared, time, bent]
  · simp [bentProfile, bent, foldHeight, handleCurve, pairCurve,
      Real.smoothTransition.one_of_one_le le_rfl]
    ring

/-- **The first handle is joined to the mirrored birth** on the handle. -/
theorem π₀_mk_handle (hτ : τ.AllowsFolds)
    (h : IsShapeModel τ (consIndex (.mk 1) 2) handleShape
      (handleLayout.shapeGrid (between (m := 3) 0 2) (𝟙 _) handleStrip) handleLayout.height) :
    SSet.π₀.mk (mapSpace.ofHom (shapeMap handleShape_le_mirrorRegion ≫ foldMirroredBirth hτ)) =
      SSet.π₀.mk (mapSpace.ofHom (h.memberMap (0 : ℝ))) := by
  have hb : IsShapeModel τ (consIndex (.mk 1) 2) handleShape handleGrid₀
      (bentProfile 1 handleTime) := fun {J} f hf ↦ isShapeModel_bentHandle hτ.allowsMorse f hf
  have hf : IsShapeModel τ (consIndex (.mk 1) 2) handleShape handleGrid₁
      (foldHeight (fun _ ↦ 0) handleCurve) := fun {J} f hf ↦ isShapeModel_foldHandle hτ f hf
  have hm : IsShapeModel τ (consIndex (.mk 1) 2) handleShape
      (stripsSolid foldEdge foldRows foldTimes) (pairFold 1) := fun {J} f hf ↦
    isShapeModel_foldMirroredBirth hτ f (handleShape_le_mirrorRegion hf)
  have s₀ := Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))
  have s₁ := Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ))
  have e₀ : h.memberMap (0 : ℝ) = hb.memberMap (0 : ℝ) :=
    h.memberMap_congr hb 0 0 (fun r y ↦ by simp [handleGrid₀, handleMotion, SolidGrid.mix])
      (fun r y ↦ by simp [handleGrid₀, handleMotion, SolidGrid.mix])
      fun z ↦ (bentProfile_ends z).1.symm
  have e₁ : hb.memberMap (1 : ℝ) = hf.memberMap (0 : ℝ) :=
    hb.memberMap_congr hf 1 0
      (fun r y ↦ by simp [handleGrid₀, handleGrid₁, handleMotion, SolidGrid.mix, s₀]; rfl)
      (fun r y ↦ by simp [handleGrid₀, handleGrid₁, handleMotion, SolidGrid.mix, s₀]; rfl)
      fun z ↦ (bentProfile_ends z).2
  have e₂ : hf.memberMap (1 : ℝ) = hm.memberMap (0 : ℝ) :=
    hf.memberMap_congr _ 1 0 (fun r y ↦ by simp [handleGrid₁, handleMotion, SolidGrid.mix, s₁]; rfl)
      (fun r y ↦ by simp [handleGrid₁, handleMotion, SolidGrid.mix, s₁]; rfl)
      fun z ↦ by simp [foldHeight, handleCurve, pairCurve, s₁]
  rw [e₀, hb.π₀_mk_memberMap 0 1, e₁, hf.π₀_mk_memberMap 0 1, e₂]
  rfl

variable {hε : |(1 : ℝ)| ≤ 1}

/-- **The values at the first handle are a counit** in a solid with adjoints. -/
theorem IsSolid.isCounitSquare_firstHandle (hf : τ.AllowsFolds) (hZ : IsSolid Z)
    (hA₂ : AdmitsAdjoints 2 Z)
    (hh₁ : (memberSheet τ 1 hε).IsPiece (between (m := 3) 0 2) (between (m := 3) 1 2) (𝟙 ⦋1⦌))
    (hht : (cutSheet τ 1 hε).IsPiece (between (m := 3) 0 2)
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)) (vertexInto 1 0)) :
    IsCounitSquare hZ.isPlane_edgePlane.isSegalSpace_row
      hZ.isPlane_edgePlane.isSegalSpace_column
      (imageAt (tripleSlice Z).hom (SSet.yonedaEquiv ((memberSheet τ 1 hε).value hh₁)))
      (mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv ((cutSheet τ 1 hε).value hht))) := by
  have hbox : handleLayout.IsPiece τ (between (m := 3) 0 2) (between (m := 3) 1 3) (𝟙 ⦋1⦌) :=
    isPiece_cutLayout_of_exchange contDiff_const _ (g' := between (m := 3) 1 2) hh₁ fun w ↦ by
      fin_cases w <;> constructor <;> norm_num [exchangeRows, cutRows, Strips.four] <;> rfl
  have h : IsShapeModel τ (consIndex (.mk 1) 2) handleShape
      (handleLayout.shapeGrid (between (m := 3) 0 2) (𝟙 _) handleStrip) handleLayout.height :=
    fun {J} f hf' ↦ isShapeModel_handleShape hbox hht f hf'
  have hc := (hZ.counits_of_births hA₂ (𝟙 (edgePlane Z)) (isBirth_foldBirth hf)
    (isMirroredBirth_foldMirroredBirth hf) (π₀_mk_shiftedCorner_foldMirroredBirth hf)).2
  rw [Category.comp_id] at hc
  have hc' : IsCounitHandle hZ.isPlane_edgePlane
      (mapSpace.ofHom (shapeMap handleShape_le_mirrorRegion ≫ foldMirroredBirth hf)) := hc
  have key := hc'.of_π₀_eq (π₀_mk_handle hf h)
  have e₀ : SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) ≫ 𝟙 _ = between (m := 3) 1 3 := by
    decide
  have e₁ : SimplexCategory.δ (0 : Fin 3) ≫ handleStrip = 𝟙 ⦋1⦌ := by decide
  have e₂ : SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) ≫ 𝟙 _ =
      SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) := Category.comp_id _
  have e₃ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 ≫ handleStrip = vertexInto 1 0 := by decide
  refine cast (congrArg₂ (IsCounitSquare _ _) ?_ ?_) key
  · refine (MemberLayout.pairValue_memberMap (L := handleLayout) (0 : ℝ) h _ _ _
      (e₀ ▸ e₁ ▸ hbox)).trans ?_
    refine congrArg (fun v ↦ imageAt _ (SSet.yonedaEquiv v))
      (MemberLayout.value_eq_of_agree _ hh₁ (fun r y ↦ ?_) (fun r y ↦ ?_) fun _ ↦ rfl)
    all_goals rw [e₀, e₁]
    all_goals fin_cases r
    all_goals
      first
      | rfl
      | (fin_cases y <;> norm_num [cutLayout, exchangeLayout, SolidGrid.withRows, exchangeSolid,
          SolidGrid.reindex, directionStrips, exchangeRows, cutRows, Strips.four] <;> rfl)
  · refine (MemberLayout.pairValue_memberMap (L := handleLayout) (0 : ℝ) h _ _ _
      (e₂.symm ▸ e₃.symm ▸ hht)).trans ?_
    exact congrArg (fun v ↦ mapPoint _ (SSet.yonedaEquiv v))
      (MemberLayout.value_eq_of_agree _ hht (fun r y ↦ by rw [e₂, e₃]) (fun r y ↦ by rw [e₂, e₃])
        fun _ ↦ rfl)

end TangleGeneral.Values

end
