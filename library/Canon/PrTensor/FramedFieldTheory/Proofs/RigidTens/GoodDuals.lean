/-
Duals of pointed objects labelled in `RigidTens`.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Bridge
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Good

/-!
# Duals of pointed objects

The multiplication opposite of a cp-rigid tensor category is cp-rigid. The chosen unit and counit
of a tensor category, changed by the scalar of the comparison with vector spaces, are good, and
their zigzags keep points. So a framed point has a framed dual point and an exact pairing with good
unit and counit.

* `BraidedDualizability.TensBridge.isCpRigid_mulOpposite`.
* `BraidedDualizability.TensBridge.LabelData.IsFramed.exists_dual`.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k]

/-- Duals pass to the reversed monoidal structure with sides exchanged. -/
@[reducible]
def reverseExactPairing {A : Type*} [Category A] [MonoidalCategory A] {x y : A}
    (P : ExactPairing y x) : @ExactPairing A _ (PrTensorLemmas.reverseMonoidal A) x y :=
  @ExactPairing.mk A _ (PrTensorLemmas.reverseMonoidal A) x y P.coevaluation' P.evaluation'
    P.evaluation_coevaluation' P.coevaluation_evaluation'

/-- The multiplication opposite of a cp-rigid tensor category is cp-rigid. -/
theorem isCpRigid_mulOpposite {C : TensCat k} (h : IsCpRigid k C.carrier) :
    IsCpRigid k C.mulOpposite.carrier := by
  refine @IsCpRigid.mk k _ C.carrier _ _ _ (PrTensorLemmas.reverseMonoidal C.carrier)
    C.mulOpposite.isPrTensor h.hasEnoughCompactProjectives (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨i⟩ := h.hasLeftDual_of_isCompactProjective x hx
    exact ⟨@HasRightDual.mk _ _ (PrTensorLemmas.reverseMonoidal C.carrier) x
      (HasLeftDual.leftDual (self := i)) (reverseExactPairing i.exact)⟩
  · obtain ⟨i⟩ := h.hasRightDual_of_isCompactProjective x hx
    exact ⟨@HasLeftDual.mk _ _ (PrTensorLemmas.reverseMonoidal C.carrier) x
      (HasRightDual.rightDual (self := i)) (reverseExactPairing i.exact)⟩

section Snakes

variable {H : Type v} [Category.{v} H] [MonoidalCategory H] {x y : H}

/-- Invertible scalars before the unit and after the counit keep the zigzags invertible. -/
theorem isIso_snakes_scalar (s : 𝟙_ H ≅ 𝟙_ H) (g : 𝟙_ H ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ H)
    [IsIso (rightSnake g e)] [IsIso (leftSnake g e)] :
    IsIso (rightSnake (s.hom ≫ g) (e ≫ s.inv)) ∧ IsIso (leftSnake (s.hom ≫ g) (e ≫ s.inv)) := by
  have hr : rightSnake (s.hom ≫ g) (e ≫ s.inv) = ((ρ_ y).inv ≫ y ◁ s.hom ≫ (ρ_ y).hom) ≫
      rightSnake g e ≫ (scalarAction s.symm y).hom := by
    simp [rightSnake, scalarAction]
  have hl : leftSnake (s.hom ≫ g) (e ≫ s.inv) = (scalarAction s x).hom ≫
      leftSnake g e ≫ ((ρ_ x).inv ≫ x ◁ s.inv ≫ (ρ_ x).hom) := by
    simp [leftSnake, scalarAction]
  rw [hr, hl]
  exact ⟨inferInstance, inferInstance⟩

end Snakes

namespace LabelData

variable {H : Type v} [Category.{v} H] [MonoidalCategory H] (L : LabelData k H)

/-- The unit of a tensor category, moved by the scalar so that it keeps points. -/
abbrev pointedUnit (C : TensCat k) : 𝟙_ H ⟶ L.obj C.mulOpposite ⊗ L.obj C :=
  L.unitScalar.hom ≫ L.coev C

/-- The counit of a tensor category, moved by the inverse scalar. -/
abbrev pointedCounit (C : TensCat k) : L.obj C ⊗ L.obj C.mulOpposite ⟶ 𝟙_ H :=
  L.ev C ≫ L.unitScalar.inv

/-- The point of a cp-rigid tensor category is framed by itself. -/
abbrev labelFrame {C : TensCat k} (hC : IsCpRigid k C.carrier) : L.Frame (L.point C) :=
  ⟨C, hC, Iso.refl _, Category.comp_id _⟩

/-- The coevaluation is a cell of `RigidTens`. -/
theorem isRigidTensOneCell_coevaluation {C : TensCat k} (hC : IsCpRigid k C.carrier) :
    IsRigidTensOneCell (TensDual.coevaluation (pairProduct C)) :=
  ⟨isCpRigid_moduleCat k, (rigidTens k).obj_product (TensDual.leftMopProduct (pairProduct C))
    (isCpRigid_mulOpposite hC) hC, hC.hasEnoughCompactProjectives⟩

/-- The normalised unit is good. -/
theorem isGood_pointedUnit {C : TensCat k} (hC : IsCpRigid k C.carrier) :
    L.IsGood (𝟙 _) (tensorPoint (L.point C.mulOpposite) (L.point C)) (L.pointedUnit C) := by
  refine ⟨unitFrame, (L.labelFrame (isCpRigid_mulOpposite hC)).tensor (L.labelFrame hC)
    (TensDual.leftMopProduct (pairProduct C)), TensDual.coevaluation (pairProduct C),
    isRigidTensOneCell_coevaluation hC, ?_⟩
  simp only [unitFrame, Frame.tensor, Iso.symm_hom, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
    id_tensorHom_id, Category.comp_id, pointedProduct]
  rw [Iso.inv_comp_eq, pointedUnit, coev, unitHom, ← reassoc_of% scalarAction_unit L.unitScalar,
    ← reassoc_of% scalarAction_natural L.unitScalar L.unitIso.hom,
    ← reassoc_of% scalarAction_natural L.unitScalar
      (L.hom (TensDual.coevaluation (pairProduct C)))]

/-- The normalised counit is good. -/
theorem isGood_pointedCounit {C : TensCat k} (hC : IsCpRigid k C.carrier) :
    L.IsGood (tensorPoint (L.point C) (L.point C.mulOpposite)) (𝟙 _) (L.pointedCounit C) := by
  let P := TensDual.leftMopProduct (pairProduct C)
  let K := TensDual.coevaluation (pairProduct C)
  have hE := (rigidTens k).obj_product P (isCpRigid_mulOpposite hC) hC
  obtain ⟨c⟩ := nonempty_composite_restrictRight_regular (vectToReverse k)
    (isCocontinuousLinear_vectToReverse k) (reverse K)
  let M := restrictRight (vectToReverse k) (isCocontinuousLinear_vectToReverse k) (reverse K)
  let P' : TensCat.Product C C.mulOpposite (pairTarget C).mulOpposite := reverseProduct P
  refine ⟨(L.labelFrame hC).tensor (L.labelFrame (isCpRigid_mulOpposite hC)) P',
    unitFrame, M,
    ⟨isCpRigid_mulOpposite hE, isCpRigid_moduleCat k, hC.hasEnoughCompactProjectives⟩, ?_⟩
  change (((scalarAction L.unitScalar _).hom ≫ (L.prodIso P').inv) ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
      ((L.prodIso P').hom ≫ L.hom (reverse K) ≫ L.hom (vectReversal k) ≫ L.unitIso.inv) ≫
        L.unitScalar.inv = L.hom M ≫ L.unitIso.inv
  rw [show L.hom M = L.hom (reverse K) ≫ L.hom (vectReversal k) from L.hom_composite c]
  simp only [id_tensorHom_id, Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% scalarAction_natural L.unitScalar (L.hom (reverse K)),
    ← reassoc_of% scalarAction_natural L.unitScalar (L.hom (vectReversal k)),
    ← reassoc_of% scalarAction_natural L.unitScalar L.unitIso.inv, scalarAction_unit,
    Iso.hom_inv_id, Category.comp_id]

/-- The zigzags of the normalised unit and counit are invertible and keep points. -/
theorem pointedSnakes (C : TensCat k) :
    IsIso (rightSnake (L.pointedUnit C) (L.pointedCounit C)) ∧
      IsIso (leftSnake (L.pointedUnit C) (L.pointedCounit C)) ∧
      L.point C ≫ rightSnake (L.pointedUnit C) (L.pointedCounit C) = L.point C ∧
      L.point C.mulOpposite ≫ leftSnake (L.pointedUnit C) (L.pointedCounit C) =
        L.point C.mulOpposite := by
  obtain ⟨hr, hl⟩ := L.isIso_snakes
    (fun D C F _ hF => (L.coev_exchange_and_ev_exchange F hF).symm) L.exists_fixed C
  obtain ⟨h₁, h₂⟩ := isIso_snakes_scalar L.unitScalar (L.coev C) (L.ev C)
  obtain ⟨U, -⟩ := exists_leftUnitProduct (BrTensCat.vect k).toTensCat
  obtain ⟨U', -⟩ := exists_rightUnitProduct (BrTensCat.vect k).toTensCat
  have hu := isCocontinuousLinear_vectFunctor C
  have hu' := isCocontinuousLinear_vectFunctor C.mulOpposite
  refine ⟨h₁, h₂, ?_, ?_⟩
  · exact comp_rightSnake_eq
      (q' := L.cofunctorHom (vectFunctor C.mulOpposite) hu' ≫ L.unitIso.inv)
      (s := (L.unitIso.hom ≫ (L.leftUnitComparison U).hom ≫ L.unitIso.inv) ≫ L.unitScalar.inv)
      (t := L.unitScalar.hom ≫ L.unitIso.hom ≫ (L.leftUnitComparison U).inv ≫ L.unitIso.inv)
      (by simpa [pointedCounit, point, ev]
        using L.counitHom_fixed_left (pairProduct C) (UV := U) hu hu' =≫ L.unitScalar.inv)
      (by simpa [pointedUnit, point, coev]
        using L.unitScalar.hom ≫= L.unitHom_fixed_left (pairProduct C) (UV := U) hu hu')
      (by simp)
  · exact comp_leftSnake_eq
      (q := L.cofunctorHom (vectFunctor C) hu ≫ L.unitIso.inv)
      (s := (L.unitIso.hom ≫ (L.rightUnitComparison U').hom ≫ L.unitIso.inv) ≫ L.unitScalar.inv)
      (t := L.unitScalar.hom ≫ L.unitIso.hom ≫ (L.rightUnitComparison U').inv ≫ L.unitIso.inv)
      (by simpa [pointedCounit, point, ev]
        using L.counitHom_fixed_right (pairProduct C) (UV := U') hu hu' =≫ L.unitScalar.inv)
      (by simpa [pointedUnit, point, coev]
        using L.unitScalar.hom ≫= L.unitHom_fixed_right (pairProduct C) (UV := U') hu hu')
      (by simp)

/-- A framed point has a framed dual point with good unit and counit. -/
theorem IsFramed.exists_dual {L : LabelData k H} {x : H} {p : 𝟙_ H ⟶ x} (hp : L.IsFramed p) :
    ∃ (y : H) (q : 𝟙_ H ⟶ y) (_ : ExactPairing x y), L.IsFramed q ∧
      L.IsGood (𝟙 _) (tensorPoint p q) (η_ x y) ∧ L.IsGood (tensorPoint q p) (𝟙 _) (ε_ x y) := by
  obtain ⟨a⟩ := hp
  let C := a.cat.mulOpposite
  have hC : IsCpRigid k C.carrier := isCpRigid_mulOpposite a.isCpRigid
  let g : 𝟙_ H ⟶ L.obj a.cat ⊗ L.obj C := L.pointedUnit C
  let e : L.obj C ⊗ L.obj a.cat ⟶ 𝟙_ H := L.pointedCounit C
  obtain ⟨hr, hl, hfr, hfl⟩ : IsIso (rightSnake g e) ∧ IsIso (leftSnake g e) ∧
      L.point C ≫ rightSnake g e = L.point C ∧
      L.point a.cat ≫ leftSnake g e = L.point a.cat := L.pointedSnakes C
  have hF : L.IsFramed (L.point C) := ⟨L.labelFrame hC⟩
  have hB : L.IsFramed (L.point a.cat) := ⟨L.labelFrame a.isCpRigid⟩
  have hi : L.IsGood (L.point a.cat) (L.point a.cat) (inv (leftSnake g e)) := by
    have h := hB.isGood_iso (asIso (leftSnake g e)).symm
    rwa [Iso.symm_hom, asIso_inv, (IsIso.comp_inv_eq _).2 hfl.symm] at h
  let e' : L.obj C ⊗ L.obj a.cat ⟶ 𝟙_ H := L.obj C ◁ inv (leftSnake g e) ≫ e
  have hl' : leftSnake g e' = 𝟙 _ := by rw [leftSnake_comp_whiskerLeft, IsIso.inv_hom_id]
  have hr' : rightSnake g e' = 𝟙 _ := by
    have hb : rightSnake g (inv (rightSnake g e) ▷ L.obj a.cat ≫ e) = 𝟙 _ := by
      rw [rightSnake_comp_whiskerRight, IsIso.inv_hom_id]
    have h := whiskerLeft_leftSnake_comp g e' (inv (rightSnake g e) ▷ L.obj a.cat ≫ e)
    rw [hl', hb, whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.id_comp] at h
    rwa [h] at hb
  let P : ExactPairing (L.obj a.cat) (L.obj C) :=
    { coevaluation' := g
      evaluation' := e'
      coevaluation_evaluation' := by
        rw [← cancel_epi (ρ_ (L.obj C)).inv, ← cancel_mono (λ_ (L.obj C)).hom]
        simpa [rightSnake] using hr'
      evaluation_coevaluation' := by
        rw [← cancel_epi (λ_ (L.obj a.cat)).inv, ← cancel_mono (ρ_ (L.obj a.cat)).hom]
        simpa [leftSnake] using hl' }
  have hg : L.IsGood (𝟙 _) (tensorPoint (L.point a.cat) (L.point C)) g := L.isGood_pointedUnit hC
  have he : L.IsGood (tensorPoint (L.point C) (L.point a.cat)) (𝟙 _) e :=
    L.isGood_pointedCounit hC
  have he' : L.IsGood (tensorPoint (L.point C) (L.point a.cat)) (𝟙 _) e' :=
    (by simpa using hF.isGood_id.tensor hi : L.IsGood _ _ (L.obj C ◁ _)).comp he
  have h₁ := hB.isGood_iso a.iso
  have h₂ := hB.isGood_iso_inv a.iso
  rw [a.point_iso] at h₁ h₂
  refine ⟨L.obj C, L.point C, exactPairingCongrLeft (X' := L.obj a.cat) a.iso.symm, hF, ?_, ?_⟩
  · exact hg.comp (by simpa using h₁.tensor hF.isGood_id)
  · exact (by simpa using hF.isGood_id.tensor h₂ : L.IsGood _ _ (L.obj C ◁ _)).comp he'

end LabelData

end BraidedDualizability.TensBridge

end
