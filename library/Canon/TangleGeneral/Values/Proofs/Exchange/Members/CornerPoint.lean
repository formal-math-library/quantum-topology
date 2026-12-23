import Canon.TangleGeneral.Values.Proofs.Exchange.MemberData
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.LayoutShape

/-!
# Corners given by layouts

A layout with one row through a cut and one strip of the last time gives a map out of the corner
of a pair into the edge plane: its square is a part over the two outer rows, its triangle one over
the three rows and the upper end of the last time.  Both being admissible is enough.

## Main results

* `TangleGeneral.Values.MemberLayout.isShapeModel_pairCorner`: **layouts give corners.**
* `TangleGeneral.Values.MemberLayout.capBox_memberMap`, `capTop_memberMap`: the two values.
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge
open CobordismGeneral.Exchange
open CobordismLow.DimensionTwo.DualPart (imageAt)
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- The strips of the corner among the vertices of the last time. -/
abbrev cornerStrip : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.σ (1 : Fin 2)

/-- A face of the corner has its vertices in `1`, `2`, `3` and `0`, `1`, not `2` over `0`. -/
theorem pairMap_mem_pairCorner {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ CobordismLow.Local.pairCorner) :
    (∀ x, α.toOrderHom x ≠ 0) ∧ (∀ x, β.toOrderHom x ≠ 2) ∧
      ((∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 0) := by
  have hα : ∀ x, α.toOrderHom x ∈ (labelledFace (pairMap α β)).1 0 :=
    fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hβ : ∀ x, β.toOrderHom x ∈ (labelledFace (pairMap α β)).1 1 :=
    fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
  refine ⟨fun x e ↦ (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))) (e ▸ h.1.1 (hα x)),
    fun x e ↦ (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) (e ▸ h.1.2 (hβ x)), ?_⟩
  by_contra hc
  simp only [not_or, not_forall, not_not] at hc
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hc
  exact h.2 ⟨CobordismLow.Local.mem_labels.2 fun e ↦ Fin.succ_ne_zero (0 : Fin 1) e,
    Finset.singleton_subset_iff.2 (hx ▸ hα x), Finset.singleton_subset_iff.2 (hy ▸ hβ y)⟩

namespace MemberLayout

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : Local.Diagram 3}
  {τ : ModelTheory Z} {A : ℕ} {L : MemberLayout E A 3 1} {f : ⦋1⦌ ⟶ ⦋A⦌}

/-- **A layout with an admissible square and triangle gives a corner.** -/
theorem isShapeModel_pairCorner (hbox : L.IsPiece τ f (between (m := 3) 1 3) (𝟙 ⦋1⦌))
    (htop : L.IsPiece τ f (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (vertexInto 1 1)) :
    IsShapeModel τ (consIndex (.mk 1) 2) CobordismLow.Local.pairCorner
      (L.shapeGrid f (𝟙 ⦋3⦌) cornerStrip) L.height := by
  refine isShapeModel_of_isPiece fun {a b} α β hs ↦ ?_
  obtain ⟨h₀, h₂, h | h⟩ := pairMap_mem_pairCorner hs
  · let α' : ⦋a⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun x ↦ (![0, 0, 1, 1] : Fin 4 → Fin 2) (α.toOrderHom x), fun x y hxy ↦
        (by decide : ∀ u v : Fin 4, u ≤ v →
          (![0, 0, 1, 1] : Fin 4 → Fin 2) u ≤ (![0, 0, 1, 1] : Fin 4 → Fin 2) v) _ _
            (α.toOrderHom.monotone hxy)⟩
    have e : α' ≫ between (m := 3) 1 3 = α ≫ 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 4, v ≠ 0 → v ≠ 2 →
          (between (m := 3) 1 3).toOrderHom ((![0, 0, 1, 1] : Fin 4 → Fin 2) v) = v := by decide
      exact key _ (h₀ x) (h x)
    have h' := hbox.comp (𝟙 ⦋1⦌) α' (β ≫ cornerStrip)
    rwa [Category.id_comp, e, Category.comp_id (β ≫ cornerStrip)] at h'
  · let α' : ⦋a⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk
      ⟨fun x ↦ (![0, 0, 1, 2] : Fin 4 → Fin 3) (α.toOrderHom x), fun x y hxy ↦
        (by decide : ∀ u v : Fin 4, u ≤ v →
          (![0, 0, 1, 2] : Fin 4 → Fin 3) u ≤ (![0, 0, 1, 2] : Fin 4 → Fin 3) v) _ _
            (α.toOrderHom.monotone hxy)⟩
    have e : α' ≫ SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) = α ≫ 𝟙 _ := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 4, v ≠ 0 →
          (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)).toOrderHom
            ((![0, 0, 1, 2] : Fin 4 → Fin 3) v) = v := by decide
      exact key _ (h₀ x)
    have eβ : SimplexCategory.const ⦋b⦌ ⦋0⦌ 0 ≫ vertexInto 1 1 = β ≫ cornerStrip := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
      have key : ∀ v : Fin 3, v ≠ 0 → (1 : Fin 2) = cornerStrip.toOrderHom v := by decide
      exact key _ (h x)
    have h' := htop.comp (𝟙 ⦋1⦌) α' (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)
    rwa [Category.id_comp, e, eβ] at h'

variable (p : E) (hbox : L.IsPiece τ f (between (m := 3) 1 3) (𝟙 ⦋1⦌))
  (htop : L.IsPiece τ f (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (vertexInto 1 1))

/-- **The square of the corner of a layout.** -/
theorem capBox_memberMap (h : IsShapeModel τ (consIndex (.mk 1) 2) CobordismLow.Local.pairCorner
      (L.shapeGrid f (𝟙 ⦋3⦌) cornerStrip) L.height) :
    capBox (mapSpace.ofHom (h.memberMap p)) =
      imageAt (tripleSlice Z).hom (SSet.yonedaEquiv ((L.toSheet τ p).value hbox)) := by
  have e₀ : SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) ≫ 𝟙 _ = between (m := 3) 1 3 := by
    decide
  have e₁ : SimplexCategory.δ (2 : Fin 3) ≫ cornerStrip = 𝟙 ⦋1⦌ := by decide
  refine (pairValue_memberMap (L := L) p h _ _ _ (e₀ ▸ e₁ ▸ hbox)).trans ?_
  exact congrArg (fun v ↦ imageAt _ (SSet.yonedaEquiv v))
    (value_eq_of_agree _ _ (fun r y ↦ by rw [e₀, e₁]) (fun r y ↦ by rw [e₀, e₁]) fun _ ↦ rfl)

/-- **The triangle of the corner of a layout.** -/
theorem capTop_memberMap (h : IsShapeModel τ (consIndex (.mk 1) 2) CobordismLow.Local.pairCorner
      (L.shapeGrid f (𝟙 ⦋3⦌) cornerStrip) L.height) :
    capTop (mapSpace.ofHom (h.memberMap p)) =
      mapPoint (tripleSlice Z).hom (SSet.yonedaEquiv ((L.toSheet τ p).value htop)) := by
  have e₀ : SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) ≫ 𝟙 _ =
      SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) := Category.comp_id _
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 ≫ cornerStrip = vertexInto 1 1 := by decide
  refine (pairValue_memberMap (L := L) p h _ _ _ (e₀.symm ▸ e₁.symm ▸ htop)).trans ?_
  exact congrArg (fun v ↦ mapPoint _ (SSet.yonedaEquiv v))
    (value_eq_of_agree _ _ (fun r y ↦ by rw [e₀, e₁]) (fun r y ↦ by rw [e₀, e₁]) fun _ ↦ rfl)

end MemberLayout

end TangleGeneral.Values
