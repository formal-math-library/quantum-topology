import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.TangleGeneral.Generation.Proofs.Arc.ToSlot
import Canon.TangleGeneral.Generation.Proofs.Pair.DataExists
import Canon.TangleGeneral.Generation.Proofs.Pair.FormSlot
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Marks
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Model
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Contract
import Canon.TangleGeneral.Generation.Proofs.Pair.Legs.Reading
import Canon.TangleGeneral.Generation.Proofs.PathSlots

/-!
# The homotopies of a slot of forms of a pair

A deformation of pair data, applied to the data of the families with the form of a pair, is
natural, as data with one family agree, and keeps the cell of the form and hence the slot. So it
is a simplicial homotopy of self-maps of each slot. The four deformations in a row deform the
identity of a slot to the standard models of its families.

## Main definitions

* `TangleGeneral.Generation.slotStage`: the self-map of a slot at a stage of a deformation.

## Main results

* `TangleGeneral.Generation.mk_slotStage`: the two ends are homotopic.
* `TangleGeneral.Generation.mk_slotStage_centre`: **a slot deforms to its standard models.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle HigherCat
open HigherTangle.Bridge (cylinderMap ι₀_cylinderMap ι₁_cylinderMap)

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {c : ∀ i, Fin (K.unop i).len}

/-- The sides of a gap give the gap. -/
theorem gapSide_injective {n : ℕ} : Function.Injective (gapSide (n := n)) := by
  intro a b h
  have key : ∀ j, j ≤ a.castSucc ↔ j ≤ b.castSucc := fun j ↦ by
    have e : (if j ≤ a.castSucc then (0 : Fin 2) else 1) = if j ≤ b.castSucc then 0 else 1 :=
      DFunLike.congr_fun h j
    split_ifs at e with h₁ h₂ h₂
    exacts [iff_of_true h₁ h₂, absurd e (by decide), absurd e (by decide), iff_of_false h₁ h₂]
  exact Fin.castSucc_injective _ (le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl))

/-- The slot of a choice of gaps gives the choice. -/
theorem gapSlot_injective : Function.Injective (gapSlot (k := k) (K := K)) := fun _ _ h ↦
  funext fun i ↦ gapSide_injective (OrderHom.ext _ _ (funext fun j ↦
    (Fin.castOrderIso (two_eq_len i)).injective
      (DFunLike.congr_fun (congrArg SimplexCategory.Hom.toOrderHom (congrFun h i)) j :)))

/-- **The centre of a form has the slot of its cell.** -/
theorem PairArc.IsFormOf.slotAt_centre {A : PairArc k l}
    {σ : MarkedSimplex (fun i ↦ (K.unop i).len) l} (hA : A.IsFormOf σ c) (s : ExtSimplex l) :
    slotAt σ.I s (A.path (0, s.1)) = gapSlot c := by
  funext i
  refine congrArg (fun f : _ →o Fin 2 ↦ SimplexCategory.Hom.mk
    ((Fin.castOrderIso (two_eq_len i) :
      Fin 2 →o Fin ((HigherCat.cellIndex (k + 1) (k + 1) i).len + 1)).comp f)) ?_
  refine OrderHom.ext _ _ (funext fun j ↦ ?_)
  change _ = if j ≤ (c i).castSucc then (0 : Fin 2) else 1
  split_ifs with h
  · exact (hA.side_centre s i j).2 h
  · exact (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun e ↦ h ((hA.side_centre s i j).1 e)

variable {L L' : SimplexCategoryᵒᵖ} {J : Set ℝ}

variable (hcone : ∀ a : ℝ, 0 < a → ∀ x ∈ J, a * x ∈ J)

include hcone in
/-- Data of a family with a form have the least slopes of the form, up to positive factors. -/
theorem hasSlopes_formData (z : (pairPart J K : SSet.{0}).obj L) : (formData z).HasSlopes J := by
  intro s
  let hA := z.2.choose_spec.choose_spec.1
  have h0 : (0 : ℝ) ∈ hA.unitArc.times s := hA.unitArc.zero_mem s
  change deriv (hA.unitArc.height s) 0 ∈ J
  rw [hA.unitArc.deriv_height h0, PairArc.rise, hA.velocity_unitArc h0, Pi.smul_apply, smul_eq_mul,
    mul_zero]
  refine hcone _ (inv_pos.2 (PairArc.speedAt_pos _ _)) _ ?_
  rw [← PairArc.rise, ← PairArc.deriv_height _ (PairArc.zero_mem _ s)]
  exact z.2.choose_spec.choose_spec.2 s

variable (Φ : ∀ c : ∀ i, Fin (K.unop i).len, PairDeformation (fun i ↦ (K.unop i).len) c J)

/-- A family with a form, deformed. -/
def deformedForm (z : (pairPart J K : SSet.{0}).obj L) (w : Fin (L.unop.len + 1) → ℝ) :
    (pairPart J K : SSet.{0}).obj L :=
  ⟨((Φ (formCell z)).deform w (formData z)).toMarked, formCell z, _,
    PairData.isFormOf_toMarked _, (Φ _).slopes w _ (hasSlopes_formData hcone z)⟩

/-- **It is computed by any data of the family.** -/
theorem deformedForm_eq (z : (pairPart J K : SSet.{0}).obj L) (w : Fin (L.unop.len + 1) → ℝ)
    {c : ∀ i, Fin (K.unop i).len} (D : PairData (fun i ↦ (K.unop i).len) c L.unop.len)
    (h : D.toMarked = z.1) :
    (deformedForm hcone Φ z w).1 = ((Φ c).deform w D).toMarked := by
  have hA : D.arc.IsFormOf z.1 c := h ▸ D.isFormOf_toMarked
  have hB : (formData z).arc.IsFormOf z.1 (formCell z) :=
    toMarked_formData z ▸ (formData z).isFormOf_toMarked
  obtain rfl := hA.cell_eq hB
  exact ((Φ _).agree w (hasSlopes_formData hcone z) (PairData.agree_of_toMarked_eq
    ((toMarked_formData z).trans h.symm))).toMarked_eq

/-- **Deformed forms commute with maps of vertices.** -/
theorem map_deformedForm (f : L ⟶ L') (z : (pairPart J K : SSet.{0}).obj L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    (pairPart J K : SSet.{0}).map f (deformedForm hcone Φ z w) =
      deformedForm hcone Φ ((pairPart J K : SSet.{0}).map f z) (w ∘ f.unop.toOrderHom) := by
  refine Subtype.ext (Eq.trans ?_ (deformedForm_eq hcone Φ ((pairPart J K : SSet.{0}).map f z) _
    ((formData z).comap f.unop.toOrderHom) ((PairData.toMarked_comap _ _).trans
      (congrArg (fun σ : MarkedSimplex (fun i ↦ (K.unop i).len) L.unop.len ↦
        σ.spatial f.unop.toOrderHom) (toMarked_formData z)))).symm)
  exact (PairData.toMarked_comap _ _).symm.trans
    ((Φ _).comap _ w _ (hasSlopes_formData hcone z)).toMarked_eq

/-- The slot of a form is decided by its cell. -/
theorem pairSlotOf_eq_of_cell {z z' : (pairPart J K : SSet.{0}).obj L}
    {c : ∀ i, Fin (K.unop i).len} {A A' : PairArc k L.unop.len} (hA : A.IsFormOf z.1 c)
    (hA' : A'.IsFormOf z'.1 c) : (pairSlotOf z).1 = (pairSlotOf z').1 := by
  rw [pairSlot_eq z hA (ExtSimplex.vertex 0), pairSlot_eq z' hA' (ExtSimplex.vertex 0),
    hA.slotAt_centre, hA'.slotAt_centre]

/-- **A deformation keeps the slot.** -/
theorem pairSlot_deformedForm (z : (pairPart J K : SSet.{0}).obj L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    (pairSlot J K).app L (deformedForm hcone Φ z w) = (pairSlot J K).app L z :=
  Subtype.ext (pairSlotOf_eq_of_cell (PairData.isFormOf_toMarked _)
    (toMarked_formData z ▸ (formData z).isFormOf_toMarked))

variable (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K)

/-- A simplex of a slot, deformed. -/
def slotDeformed (z : (partSlot (pairSlot J K) t : SSet.{0}).obj L)
    (w : Fin (L.unop.len + 1) → ℝ) : (partSlot (pairSlot J K) t : SSet.{0}).obj L :=
  ⟨deformedForm hcone Φ z.1 w, (pairSlot_deformedForm hcone Φ z.1 w).trans z.2⟩

/-- Deformed simplices of a slot commute with maps of vertices. -/
theorem map_slotDeformed (f : L ⟶ L') (z : (partSlot (pairSlot J K) t : SSet.{0}).obj L)
    (w : Fin (L.unop.len + 1) → ℝ) :
    (partSlot (pairSlot J K) t : SSet.{0}).map f (slotDeformed hcone Φ t z w) =
      slotDeformed hcone Φ t ((partSlot (pairSlot J K) t : SSet.{0}).map f z)
        (w ∘ f.unop.toOrderHom) :=
  Subtype.ext (map_deformedForm hcone Φ f z.1 w)

/-- **The slot at one stage of a deformation.** -/
def slotStage (a : ℝ) :
    (partSlot (pairSlot J K) t : SSet.{0}) ⟶ (partSlot (pairSlot J K) t : SSet.{0}) where
  app _ := ↾fun z ↦ slotDeformed hcone Φ t z fun _ ↦ a
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦
    (map_slotDeformed hcone Φ t f z fun _ ↦ a).symm

/-- **The two ends of a deformation are homotopic.** -/
theorem mk_slotStage :
    HomotopyClass.mk (slotStage hcone Φ t 0) = HomotopyClass.mk (slotStage hcone Φ t 1) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap (fun _ ↦ slotDeformed hcone Φ t) fun f ↦ map_slotDeformed hcone Φ t f
      h₀ := ι₀_cylinderMap _ _ fun _ _ ↦ rfl
      h₁ := ι₁_cylinderMap _ _ fun _ _ ↦ rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Stages whose data agree are equal. -/
theorem slotStage_congr {Ψ : ∀ c : ∀ i, Fin (K.unop i).len,
      PairDeformation (fun i ↦ (K.unop i).len) c J} {a b : ℝ}
    (h : ∀ (c : ∀ i, Fin (K.unop i).len) (l : ℕ) (D : PairData (fun i ↦ (K.unop i).len) c l),
      ((Φ c).deform (fun _ ↦ a) D).Agree ((Ψ c).deform (fun _ ↦ b) D)) :
    slotStage hcone Φ t a = slotStage hcone Ψ t b :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    Subtype.ext (Subtype.ext (h _ _ (formData z.1)).toMarked_eq)

/-- A stage whose data are the given ones is the identity. -/
theorem slotStage_eq_id {a : ℝ}
    (h : ∀ (c : ∀ i, Fin (K.unop i).len) (l : ℕ) (D : PairData (fun i ↦ (K.unop i).len) c l),
      ((Φ c).deform (fun _ ↦ a) D).Agree D) :
    slotStage hcone Φ t a = 𝟙 _ := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  have e : deformedForm hcone Φ z.1 (fun _ ↦ a) = z.1 :=
    Subtype.ext ((h _ L.unop.len (formData z.1)).toMarked_eq.trans (toMarked_formData z.1))
  change slotDeformed hcone Φ t z (fun _ ↦ a) = z
  exact Subtype.ext e

variable {c₀ : ℝ}

/-- **A slot deforms to its standard models.** -/
theorem mk_slotStage_centre (hJ : Convex ℝ J) (hc₀ : c₀ ∈ J) :
    HomotopyClass.mk (𝟙 (partSlot (pairSlot J K) t : SSet.{0})) =
      HomotopyClass.mk (slotStage hcone
        (fun c ↦ centreDeformation (fun i ↦ (K.unop i).len) c hcone hc₀) t 1) := by
  rw [← slotStage_eq_id hcone (fun c ↦ markDeformation (fun i ↦ (K.unop i).len) c J) t
      fun _ _ D ↦ D.marksTo_zero,
    mk_slotStage, slotStage_congr hcone _ t
      (Ψ := fun c ↦ heightDeformation (fun i ↦ (K.unop i).len) c hJ hcone hc₀) (b := 0)
      fun _ _ D ↦ D.marksTo_one.trans (D.heighten_zero c₀).symm,
    mk_slotStage, slotStage_congr hcone _ t
      (Ψ := fun c ↦ contractDeformation (fun i ↦ (K.unop i).len) c J hcone c₀ hc₀) (b := 0)
      fun _ _ D ↦ (D.agree_contracted_zero c₀).symm,
    mk_slotStage, slotStage_congr hcone _ t
      (Ψ := fun c ↦ centreDeformation (fun i ↦ (K.unop i).len) c hcone hc₀) (b := 0)
      fun _ _ D ↦ (D.agree_contracted_one c₀).trans (centreDeformation_zero hcone hc₀ D).symm,
    mk_slotStage]

end TangleGeneral.Generation
