import Canon.TangleGeneral.Higher.Proofs.Birth.SlotModel
import Canon.TangleGeneral.Higher.Proofs.Birth.OldLegChain
import Canon.TangleGeneral.Higher.Proofs.Birth.StarLeg
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep

/-!
# The starts of a cell as models of the middle at its slots

A cell over parameters in a centred step, new where it is itself and in a part off its boundary,
gives in every slot of the new middle families of the part the models of its parameters, read as
exactly these.  So when the values of the parameters are read by a weak equivalence between Kan
complexes and a deformation of the part ends on a slot at the models of some parameters of its
families, the reading is a weak equivalence on the slot.  These parameters need not have the
values of the start of the deformation.

## Main definitions

* `TangleGeneral.Higher.IsCentredStep.startModel`: **the models at a slot.**

## Main results

* `TangleGeneral.Higher.IsCentredStep.startModel_reading`: they are read as the parameters.
* `TangleGeneral.Higher.IsCentredStep.isWeakEquivalence_middleSlot_reading_of_start`, `_chain`:
  **the leg.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open TangleGeneral.Generation (IsOnBoundary OffBoundary newPart partSlot)

noncomputable section

namespace TangleGeneral.Higher

/-- **A reading is a weak equivalence on the part over a point** when it reads models there as
their parameters by a weak equivalence between Kan complexes and the identity is homotopic to a
map which lands on that part in the models. -/
theorem isWeakEquivalence_ι_comp_of_parameters {X : SSet.{0}} {Y : Type}
    (q : X ⟶ Canon.discreteSSet Y) {A : X.Subcomplex} {t : Y}
    (hA : ∀ L x, x ∈ A.obj L ↔ (q.app L x : Y) = t) {T R : SSet.{0}} [SSet.KanComplex T]
    [SSet.KanComplex R] (r : X ⟶ R) (m : T ⟶ (A : SSet.{0}))
    (hm : Canon.IsWeakEquivalence (m ≫ A.ι ≫ r)) (u : X ⟶ X)
    (hu : HomotopyClass.mk (𝟙 X) = HomotopyClass.mk u) (v : (A : SSet.{0}) ⟶ T)
    (hend : A.ι ≫ u = v ≫ m ≫ A.ι) : Canon.IsWeakEquivalence (A.ι ≫ r) := by
  have hq : u ≫ q = q :=
    (eq_of_homotopyClass_mk_eq_discrete (HomotopyClass.mk_comp_congr_left hu q)).symm.trans
      (Category.id_comp q)
  have hv : HomotopyClass.mk (v ≫ m) = HomotopyClass.mk (𝟙 (A : SSet.{0})) := by
    have e := mk_restrictPart q hA hu (Category.id_comp q) hq
    rw [show restrictPart q hA (𝟙 X) (Category.id_comp q) = 𝟙 _ from rfl,
      show restrictPart q hA u hq = v ≫ m from SSet.hom_ext fun L ↦
        ConcreteCategory.hom_ext _ _ fun x ↦
          Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hend L) x)] at e
    exact e.symm
  obtain ⟨g, hg, hg'⟩ := ((Bridge.isWeakEquivalence_iff _).1 hm).exists_homotopyInverse
  refine (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_of_homotopyInverse _ (g ≫ m) ?_ (by rw [Category.assoc]; exact hg'))
  have h₁ := HomotopyClass.mk_comp_congr_left hv (A.ι ≫ r ≫ g ≫ m)
  have h₂ := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right v hg) m
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
  exact h₁.symm.trans (h₂.trans hv)

namespace IsCentredStep

variable {N : ℕ} {F : Local.Diagram N} {M : PointMarking F} {U : Local.Sub F}
  (h : IsCentredStep M U) {K : (Fin N → SimplexCategory)ᵒᵖ} (Z : (F.obj K).Subcomplex)
  {T : SSet.{0}} (φ : representable.{0} (cellIndex N N) ⋙ tensorRight T ⟶ F)
  (hφ : ∀ {L : SimplexCategoryᵒᵖ}
    (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L),
      U.Mem ((φ.app K).app L z))
  (hnew : ∀ (L : SimplexCategoryᵒᵖ) (u : T.obj L), ¬ M.unmarked.Mem
    ((φ.app (op (cellIndex N N))).app L (ULift.up (𝟙 _), u)))
  (hZ : ∀ {L : SimplexCategoryᵒᵖ}
    (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L),
      ¬ IsOnBoundary (cellIndex N N) z.1.down → (φ.app K).app L z ∈ Z.obj L)

include hφ hnew hZ in
/-- The cell reaches the new middle families of the part exactly off its boundary. -/
theorem app_mem_inf_newPart_iff {L : SimplexCategoryᵒᵖ}
    (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L) :
    (φ.app K).app L z ∈ (Z ⊓ newPart h.mem_of_simplicial K).obj L ↔
      ¬ IsOnBoundary (cellIndex N N) z.1.down :=
  ⟨fun hz hb ↦ hz.2.2 ((mem_unmarked_app_iff φ hnew z).2 hb),
    fun hb ↦ ⟨hZ z hb, hφ z, fun hv ↦ hb ((mem_unmarked_app_iff φ hnew z).1 hv)⟩⟩

/-- **The models at a slot**: the cell at its parameters. -/
def startModel (t : OffBoundary (cellIndex N N) K) :
    T ⟶ (partSlot (h.middleSlot Z) t : SSet.{0}) :=
  slotModel φ (h.app_mem_inf_newPart_iff Z φ hφ hnew hZ) (h.middleSlot Z)
    (fun _ z hz ↦ h.slotMap_app φ z hz.2) t

/-- **They are read as the parameters.** -/
theorem startModel_reading {R : SSet.{0}}
    (r : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ R) (ρ : T ⟶ R)
    (hread : ∀ (L : SimplexCategoryᵒᵖ)
      (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (Z ⊓ newPart h.mem_of_simplicial K).obj L),
        r.app L ⟨_, hz⟩ = ρ.app L z.2)
    (t : OffBoundary (cellIndex N N) K) :
    h.startModel Z φ hφ hnew hZ t ≫ (partSlot (h.middleSlot Z) t).ι ≫ r = ρ :=
  slotModel_reading φ (h.app_mem_inf_newPart_iff Z φ hφ hnew hZ) (h.middleSlot Z) _
    r ρ hread t

/-- **The leg at a slot from the starts of a cell**: a map homotopic to the identity which ends on
the slot at the models of parameters makes the reading a weak equivalence there. -/
theorem isWeakEquivalence_middleSlot_reading_of_start {R : SSet.{0}} [SSet.KanComplex T]
    [SSet.KanComplex R]
    (r : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ R) (ρ : T ⟶ R)
    (hρ : Canon.IsWeakEquivalence ρ)
    (hread : ∀ (L : SimplexCategoryᵒᵖ)
      (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (Z ⊓ newPart h.mem_of_simplicial K).obj L),
        r.app L ⟨_, hz⟩ = ρ.app L z.2)
    (t : OffBoundary (cellIndex N N) K)
    (u : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶
      (Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex))
    (hu : HomotopyClass.mk (𝟙 _) = HomotopyClass.mk u)
    (v : (partSlot (h.middleSlot Z) t : SSet.{0}) ⟶ T)
    (hend : (partSlot (h.middleSlot Z) t).ι ≫ u =
      v ≫ h.startModel Z φ hφ hnew hZ t ≫ (partSlot (h.middleSlot Z) t).ι) :
    Canon.IsWeakEquivalence ((partSlot (h.middleSlot Z) t).ι ≫ r) :=
  isWeakEquivalence_ι_comp_of_parameters (h.middleSlot Z) (fun _ _ ↦ Iff.rfl) _
    (h.startModel Z φ hφ hnew hZ t)
    (by rw [h.startModel_reading Z φ hφ hnew hZ r ρ hread t]; exact hρ) u hu v hend

/-- **The leg at a slot from a chain**: deformations of data of the new middle families of the
part at the births joined end to end from the identity, the last ending on those of the slot at
the models of parameters. -/
theorem isWeakEquivalence_middleSlot_reading_of_start_chain {R : SSet.{0}} [SSet.KanComplex T]
    [SSet.KanComplex R]
    (r : ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶ R) (ρ : T ⟶ R)
    (hρ : Canon.IsWeakEquivalence ρ)
    (hread : ∀ (L : SimplexCategoryᵒᵖ)
      (z : ((representable.{0} (cellIndex N N) ⋙ tensorRight T).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (Z ⊓ newPart h.mem_of_simplicial K).obj L),
        r.app L ⟨_, hz⟩ = ρ.app L z.2)
    (t : OffBoundary (cellIndex N N) K)
    {S : SimplexData ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0})}
    {c : ℕ} (Φ : Fin (c + 1) → S.Stage)
    (h₀ : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ 0).deform (fun _ ↦ 0) D) = S.toSimplex D)
    (hjoin : ∀ (i : Fin c) (L : SimplexCategoryᵒᵖ) (D : S.Data L),
      S.toSimplex ((Φ i.castSucc).deform (fun _ ↦ 1) D) =
        S.toSimplex ((Φ i.succ).deform (fun _ ↦ 0) D))
    (v : (partSlot (h.middleSlot Z) t : SSet.{0}) ⟶ T)
    (hend : ∀ (L : SimplexCategoryᵒᵖ) (D : S.Data L)
      (ht : ((h.middleSlot Z).app L (S.toSimplex D) : OffBoundary (cellIndex N N) K) = t),
        (S.toSimplex ((Φ (Fin.last c)).deform (fun _ ↦ 1) D)).1 =
          ((h.startModel Z φ hφ hnew hZ t).app L (v.app L ⟨S.toSimplex D, ht⟩)).1.1) :
    Canon.IsWeakEquivalence ((partSlot (h.middleSlot Z) t).ι ≫ r) := by
  refine h.isWeakEquivalence_middleSlot_reading_of_start Z φ hφ hnew hZ r ρ hρ hread t _
    (SimplexData.Stage.mk_id_eq_of_chain Φ h₀ hjoin) v
    (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have hD := S.toSimplex_choose x.1
  refine Subtype.ext ((hend L (S.choose x.1) (by rw [hD]; exact x.2)).trans ?_)
  exact congrArg (fun w ↦ ((h.startModel Z φ hφ hnew hZ t).app L (v.app L w)).1.1)
    (Subtype.ext hD)

end IsCentredStep

end TangleGeneral.Higher

end
