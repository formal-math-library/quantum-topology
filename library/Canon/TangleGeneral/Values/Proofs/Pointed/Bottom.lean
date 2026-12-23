import Canon.TangleGeneral.Values.Proofs.Forced.Slabs
import Canon.TangleGeneral.Values.Proofs.Pointed.Sides

/-!
# The bottom of based sides

Based sides are degenerate at the base object on every face of the base.  In particular their bottom
is an idle edge, which is what the existence of universal caps over them asks besides adjointable
edges.

## Main results

* `TangleGeneral.Values.faceValue_of_based`: **based maps are degenerate at the base object.**
* `TangleGeneral.Values.bottom_mem_cornerBase`, `isIdleEdge_bottom_of_based`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow (Local.pairIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Generic

variable {N : ℕ} {K : Fin N → SimplexCategory} {Y : Local.Diagram N}
  {y : NUpleSimplicialSpace.Obj Y} {b s : Faces K} {J : (Fin N → SimplexCategory)ᵒᵖ}

/-- A constant map is the degenerate image of the object at every face. -/
theorem faceValue_constVertex (f : op K ⟶ J) (h : labelledFace f ∈ b) :
    faceValue (constVertex (shape b).toDiagram y) f h =
      (Y.map (toZero J.unop).op).app (op ⦋0⦌) y :=
  (ConcreteCategory.congr_hom (SSet.const_app _ (op ⦋0⦌)) _).trans
    ((congrArg (fun t ↦ (Y.obj J).map t _) (Subsingleton.elim _ (𝟙 (op ⦋0⦌)))).trans
      ((Y.obj J).map_id_apply _ _))

/-- **A based map is the degenerate image of the object** at the faces of the base. -/
theorem faceValue_of_based (hbs : b ≤ s) {o : (mapSpace (shape s).toDiagram Y) _⦋0⦌}
    (ho : (mapSpace.precomp (shapeMap hbs) Y).app (op ⦋0⦌) o = constVertex (shape b).toDiagram y)
    (f : op K ⟶ J) (h : labelledFace f ∈ b) :
    faceValue o f (hbs h) = (Y.map (toZero J.unop).op).app (op ⦋0⦌) y := by
  rw [← faceValue_precomp hbs o f h, ho, faceValue_constVertex]

end Generic

/-- The bottom is part of the base. -/
theorem bottom_mem_cornerBase {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hα : ∀ x, α.toOrderHom x = 1 ∨ α.toOrderHom x = 3) (hβ : ∀ x, β.toOrderHom x = 0) :
    labelledFace (pairMap α β) ∈ cornerBase := by
  have h₁ : ∀ {c : Finset (Fin 3)}, (1 : Fin 3) ∈ c →
      ¬c ⊆ (labelledFace (pairMap α β)).1 1 := fun hc h ↦ by
    obtain ⟨q, hq⟩ := (mem_labelledFace_iff (pairMap α β) 1 1).1 (h hc)
    exact absurd ((hβ q).symm.trans hq : (0 : Fin 3) = 1) (by decide)
  have hcorner : labelledFace (pairMap α β) ∈ CobordismLow.Local.pairCorner :=
    CobordismLow.DimensionTwo.DualPart.pairFace_mem_corner
      (fun x ↦ (hα x).elim (fun e ↦ e ▸ (by decide)) fun e ↦ e ▸ (by decide))
      (fun x ↦ (hβ x).symm ▸ (by decide))
      (Or.inl fun x ↦ (hα x).elim (fun e ↦ e ▸ (by decide)) fun e ↦ e ▸ (by decide))
  have hsides : labelledFace (pairMap α β) ∈ CobordismLow.Local.cornerSides :=
    ⟨⟨hcorner, fun h ↦ h₁ (by decide) h.2.2⟩, fun h ↦ h₁ (by decide) h.2.2⟩
  exact ⟨⟨hsides, fun h ↦ h₁ (by decide) h.2.2⟩, hsides, fun h ↦ h₁ (by decide) h.2.2⟩

variable {Y : Local.Diagram 2} {y : NUpleSimplicialSpace.Obj Y}
  {s : Faces Local.pairIndex}

/-- **The bottom of based sides is idle.** -/
theorem isIdleEdge_bottom_of_based (hbs : cornerBase ≤ s)
    {o : (mapSpace (shape s).toDiagram Y) _⦋0⦌}
    (ho : (mapSpace.precomp (shapeMap hbs) Y).app (op ⦋0⦌) o =
      constVertex (shape cornerBase).toDiagram y) :
    IsIdleEdge (pairValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (hbs (bottom_mem_cornerBase (by decide) (by decide)))) := by
  refine ⟨pairValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (hbs (bottom_mem_cornerBase (by decide) (by decide))), congrArg SSet.π₀.mk ?_⟩
  refine (faceValue_of_based hbs ho _ (bottom_mem_cornerBase (by decide) (by decide))).trans
    ((faceValue_of_based hbs ho _ ?_).symm.trans
      (map_fst_pairValue o (α := SimplexCategory.const ⦋0⦌ ⦋3⦌ 1) (SimplexCategory.σ (0 : Fin 1))
        (h' := hbs (bottom_mem_cornerBase (by decide) (by decide)))).symm)
  exact bottom_mem_cornerBase (by decide) (by decide)

end TangleGeneral.Values
