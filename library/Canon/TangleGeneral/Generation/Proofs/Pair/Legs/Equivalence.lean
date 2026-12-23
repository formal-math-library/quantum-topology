import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Homotopy

/-!
# The forms of a pair at a slot are their readings

At the slot of a cell the forms of a pair with least slopes in a convex cone are pair data in that
cell up to agreement.  The deformations of the marks, the heights, the contraction and the move to
the standard cell join, simplicially, the identity to reading followed by the standard model.  So
reading is a weak equivalence onto the turns with signs with smooth starts.

## Main definitions

* `TangleGeneral.Generation.SlotForms`: the forms of a pair at the slot of a cell.
* `TangleGeneral.Generation.SlotForms.model`: the standard forms of turns with signs.

## Main results

* `TangleGeneral.Generation.isWeakEquivalence_readForm`: the reading at every slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {c : ∀ i, Fin (K.unop i).len}

variable {J : Set ℝ} {L L' : SimplexCategoryᵒᵖ}

/-- The forms of a pair at the slot of a cell. -/
abbrev SlotForms (J : Set ℝ) (c : ∀ i, Fin (K.unop i).len) : SSet.{0} :=
  partSlot (pairSlot J K) ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩

namespace SlotForms

/-- The family of data, at the slot of their cell. -/
def member (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len) (hD : D.HasSlopes J) :
    (SlotForms J c).obj L :=
  ⟨⟨D.toMarked, ⟨c, D.arc, D.isFormOf_toMarked, hD⟩⟩, Subtype.ext
    ((pairSlot_eq _ D.isFormOf_toMarked (ExtSimplex.vertex 0)).trans
      (D.isFormOf_toMarked.slotAt_centre _))⟩

/-- Agreeing data give one member. -/
theorem member_congr {D D' : PairData (fun i ↦ (K.unop i).len) c L.unop.len} (h : D.Agree D')
    {hD : D.HasSlopes J} {hD' : D'.HasSlopes J} : member D hD = member D' hD' :=
  Subtype.ext (Subtype.ext h.toMarked_eq)

/-- The members commute with maps of vertices. -/
theorem map_member (f : L ⟶ L') (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len)
    (hD : D.HasSlopes J) :
    (SlotForms J c).map f (member D hD) =
      member (D.comap f.unop.toOrderHom) fun s ↦ hD (ExtSimplex.map f.unop.toOrderHom s) :=
  Subtype.ext (Subtype.ext (PairData.toMarked_comap f.unop.toOrderHom D).symm)

/-- The forms at the slot are families of data in the cell. -/
theorem exists_data (x : (SlotForms J c).obj L) :
    ∃ D : PairData (fun i ↦ (K.unop i).len) c L.unop.len, D.toMarked = x.1.1 := by
  have key : ∀ (c' : ∀ i, Fin (K.unop i).len)
      (D : PairData (fun i ↦ (K.unop i).len) c' L.unop.len),
      D.toMarked = x.1.1 →
        ∃ D' : PairData (fun i ↦ (K.unop i).len) c L.unop.len, D'.toMarked = x.1.1 := by
    intro c' D h
    have hA : D.arc.IsFormOf x.1.1 c' := h ▸ D.isFormOf_toMarked
    obtain rfl : c' = c := gapSlot_injective ((hA.slotAt_centre (ExtSimplex.vertex 0)).symm.trans
      ((pairSlot_eq x.1 hA _).symm.trans (congrArg Subtype.val x.2)))
    exact ⟨D, h⟩
  exact key _ _ (toMarked_formData x.1)

variable (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) (c) {c₀ : ℝ}

/-- **The standard forms of turns with signs.** -/
def model (hc₀ : c₀ ∈ J) : (smoothSignedTurnSet 0 k : SSet.{0}) ⟶ SlotForms J c where
  app L := ↾fun γ ↦ member ((StandardParams.ofTurns c γ.1 γ.2).toData c₀)
    (StandardParams.hasSlopes_toData _ c₀ hJ hc₀)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun γ ↦ by
    have hb := sign_eq (γ.1 : C(ExtSimplex L.unop.len, Turn 0 k × Bool)) (ExtSimplex.vertex 0)
      (ExtSimplex.map f.unop.toOrderHom (ExtSimplex.vertex 0))
    let Q := StandardParams.ofTurns c ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ).1
      ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ).2
    change member (Q.toData c₀) (Q.hasSlopes_toData c₀ hJ hc₀) =
      (SlotForms J c).map f (member ((StandardParams.ofTurns c γ.1 γ.2).toData c₀)
        (StandardParams.hasSlopes_toData _ c₀ hJ hc₀))
    rw [map_member]
    exact member_congr (PairData.Agree.symm
      (StandardParams.agree_comap_toData _ c₀ f.unop.toOrderHom Q (fun i ↦ rfl) hb (fun _ ↦ rfl)
        (fun _ ↦ rfl) (fun s ↦ funext fun i ↦ congrArg (orientation · * _) hb)
        fun _ _ ↦ ⟨1, one_pos, (one_smul _ _).symm⟩))

/-- The reading of a member. -/
theorem readForm_member (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len)
    (hD : D.HasSlopes J) : ((readForm J K).app L (member D hD).1).1 = D.readData :=
  readForm_eq _ D rfl

/-- The standard forms read as the given turns and signs. -/
theorem model_readForm (hc₀ : c₀ ∈ J) :
    model c hJ hc₀ ≫ (partSlot (pairSlot J K) _).ι ≫ readForm J K = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun γ ↦ by
    refine Subtype.ext ?_
    change ((readForm J K).app L (member ((StandardParams.ofTurns c γ.1 γ.2).toData c₀)
      (StandardParams.hasSlopes_toData _ c₀ hJ hc₀)).1).1 = γ.1
    rw [readForm_member]
    exact StandardParams.readData_ofTurns (c := c) γ.1 γ.2

/-- **Every form deforms to the standard one of its reading.** -/
theorem mk_readForm_model (hconv : Convex ℝ J) (hc₀ : c₀ ∈ J) :
    HigherCat.HomotopyClass.mk (((partSlot (pairSlot J K) _).ι ≫ readForm J K) ≫ model c hJ hc₀) =
      HigherCat.HomotopyClass.mk (𝟙 (SlotForms J c)) := by
  refine Eq.trans (congrArg HigherCat.HomotopyClass.mk (SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_)) (mk_slotStage_centre hJ _ hconv hc₀).symm
  obtain ⟨D, hD⟩ := exists_data x
  change (model c hJ hc₀).app L ((readForm J K).app L x.1) =
    slotDeformed hJ (fun c ↦ centreDeformation _ c hJ hc₀) _ x fun _ ↦ 1
  refine Subtype.ext (Subtype.ext (Eq.trans ?_ (deformedForm_eq hJ _ x.1 _ D hD).symm))
  have h : ∀ γ : (smoothSignedTurnSet 0 k : SSet.{0}).obj L, γ.1 = D.readData →
      ((model c hJ hc₀).app L γ).1.1 =
        ((centreDeformation _ c hJ hc₀).deform (fun _ ↦ 1) D).toMarked := by
    rintro ⟨γ, hγ⟩ rfl
    exact ((centreDeformation_one hJ hc₀ D).trans
      (D.standardParams.agree_model c₀)).symm.toMarked_eq
  exact h _ (readForm_eq x.1 D hD)

end SlotForms

/-- **At each slot reading the forms of a pair with least slopes in a convex cone is a weak
equivalence** onto the turns with signs with smooth starts. -/
theorem isWeakEquivalence_readForm (hconv : Convex ℝ J)
    (hJ : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J) {c₀ : ℝ} (hc₀ : c₀ ∈ J)
    (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) :
    Canon.IsWeakEquivalence ((partSlot (pairSlot J K) t).ι ≫ readForm J K) := by
  obtain ⟨c, hc⟩ := exists_gapSlot t
  obtain rfl : t = ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ := Subtype.ext hc
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_of_homotopyInverse _
      (SlotForms.model c hJ hc₀) (SlotForms.mk_readForm_model c hJ hconv hc₀)
      (congrArg HigherCat.HomotopyClass.mk (SlotForms.model_readForm c hJ hc₀)))

end TangleGeneral.Generation
