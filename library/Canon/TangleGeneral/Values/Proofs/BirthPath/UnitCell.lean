import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Values.Proofs.BaseStep.Attach

/-!
# The cell with one interval in every direction

When every direction of a multi-index has one interval, a map into it is surjective in a direction
exactly when it hits both ends.  So the corepresented diagram with the shape of the faces which
miss an end is the representable with its boundary.  A diagram is that diagram times a point.

## Main definitions

* `TangleGeneral.Values.cornerBoundaryMap`: the faces which miss an end, in the boundary.
* `TangleGeneral.Values.pointParamsIso`: a diagram as itself times a point.

## Main results

* `TangleGeneral.Values.isIso_cornerBoundaryMap`, `cornerBoundaryMap_ι`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismLow.Local (hullBoundary)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {q : Fin N → SimplexCategory}

/-- With one interval in every direction a map misses an end exactly when it is on the
boundary. -/
theorem labelledFace_mem_hullBoundary_iff (hq : ∀ i, (q i).len = 1)
    {J : (Fin N → SimplexCategory)ᵒᵖ} (f : op q ⟶ J) :
    labelledFace f ∈ hullBoundary 1 q ↔
      (ULift.up f.unop : ULift.{0} (J.unop ⟶ q)) ∈
        (HigherCat.representableBoundaryPresheaf.{0} q).obj J := by
  rw [HigherCat.mem_representableBoundaryPresheaf_iff, ← mem_nonSpanning_iff (l := op ⦋0⦌)]
  refine exists_congr fun i ↦ ?_
  have h1 : ∀ y : Fin ((q i).len + 1), y = 0 ∨ y = Fin.last _ := fun y ↦ by
    have := y.isLt
    have := hq i
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  change ((f.unop i).toOrderHom 0 ≠ 0 ∨ (f.unop i).toOrderHom (Fin.last _) ≠ Fin.last _) ↔ _
  refine ⟨fun h hs ↦ h.elim (fun h ↦ h ?_) fun h ↦ h ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hs 0
    exact le_antisymm (hx ▸ (f.unop i).toOrderHom.monotone (Fin.zero_le x)) (Fin.zero_le _)
  · obtain ⟨x, hx⟩ := hs (Fin.last _)
    exact le_antisymm (Fin.le_last _)
      (hx.ge.trans ((f.unop i).toOrderHom.monotone (Fin.le_last x)))
  · by_contra h'
    simp only [not_or, not_not] at h'
    exact h fun y ↦ (h1 y).elim (fun e ↦ ⟨0, h'.1.trans e.symm⟩)
      fun e ↦ ⟨Fin.last _, h'.2.trans e.symm⟩

/-- The faces which miss an end, in the boundary of the representable. -/
def cornerBoundaryMap (hq : ∀ i, (q i).len = 1) :
    (shape (hullBoundary 1 q)).toDiagram ⟶ HigherCat.representableBoundary.{0} q where
  app J :=
    { app := fun _ ↦ ↾fun f ↦
        (⟨ULift.up f.1.unop, (labelledFace_mem_hullBoundary_iff hq f.1).1 f.2⟩ :
          (HigherCat.representableBoundaryPresheaf.{0} q).obj J)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The faces which miss an end are the boundary. -/
theorem isIso_cornerBoundaryMap (hq : ∀ i, (q i).len = 1) : IsIso (cornerBoundaryMap hq) :=
  have : ∀ J, IsIso ((cornerBoundaryMap hq).app J) := fun J ↦
    have : ∀ l, IsIso (((cornerBoundaryMap hq).app J).app l) := fun _ ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ e ↦ Subtype.ext (Quiver.Hom.unop_inj (congrArg (fun z ↦ z.1.down) e :)),
        fun z ↦ ⟨⟨z.1.down.op, (labelledFace_mem_hullBoundary_iff hq _).2 z.2⟩, rfl⟩⟩
    NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- The boundary is included as the faces which miss an end. -/
theorem cornerBoundaryMap_ι (hq : ∀ i, (q i).len = 1) :
    cornerBoundaryMap hq ≫ HigherCat.representableBoundaryι.{0} q =
      (shape (hullBoundary 1 q)).ι ≫ corepToRepresentable q :=
  rfl

/-- A diagram is itself times a point. -/
def pointParamsIso (X : Local.Diagram N) : X ≅ X ⋙ tensorRight (Δ[0] : SSet.{0}) :=
  NatIso.ofComponents (fun K ↦ (ρ_ (X.obj K)).symm ≪≫ whiskerLeftIso (X.obj K)
    (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀))
    fun {K K'} f ↦ by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      simp

end TangleGeneral.Values
