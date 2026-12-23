import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.SignatureTransformation

/-!
# The equations of disjoint union with signatures

Both sides of each equation of a symmetric monoidal bicategory are composites of structural
2-morphisms, so the equations are those of bordisms with corners.

## Main results

* `Canon.SignatureBordismBicategory.sm₁` to `Canon.SignatureBordismBicategory.sm₇`.
-/

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace Canon.SignatureBordismBicategory

open SymmetricMonoidalBicategoryData SignatureBordism

variable (a b c e e' : SignatureBordismBicategory)

/-- The equation (SM1) holds for disjoint union with signatures. -/
theorem sm₁ : SM1 a b c e e' := by
  unfold SM1
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₁
    (a := a.underlying) (b := b.underlying) (c := c.underlying) (e := e.underlying)
      (e' := e'.underlying)
  unfold SM1 at h
  simp only [associatorNatFirst, associatorNatSecond, associatorNatThird] at h
  exact h

/-- The equation (SM2.i) holds for disjoint union with signatures. -/
theorem sm₂i : SM2i a b c := by
  unfold SM2i
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₂i
    (a := a.underlying) (b := b.underlying) (c := c.underlying)
  unfold SM2i at h
  simp only [associatorNatFirst, associatorNatSecond] at h
  exact h

/-- The equation (SM2.ii) holds for disjoint union with signatures. -/
theorem sm₂ii : SM2ii a b c := by
  unfold SM2ii
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₂ii
    (a := a.underlying) (b := b.underlying) (c := c.underlying)
  unfold SM2ii at h
  simp only [associatorNatSecond, associatorNatThird] at h
  exact h

set_option synthInstance.maxSize 2000 in
/-- The equation (SM3.i) holds for disjoint union with signatures. -/
theorem sm₃i : SM3i a b c e := by
  unfold SM3i
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₃i
    (a := a.underlying) (b := b.underlying) (c := c.underlying) (e := e.underlying)
  unfold SM3i at h
  simp only [associatorNatFirst, associatorNatSecond, associatorNatThird] at h
  exact h

set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 2000 in
/-- The equation (SM3.ii) holds for disjoint union with signatures. -/
theorem sm₃ii : SM3ii a b c e := by
  unfold SM3ii
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₃ii
    (a := a.underlying) (b := b.underlying) (c := c.underlying) (e := e.underlying)
  unfold SM3ii at h
  simp only [associatorInvNatFirst, associatorInvNatSecond, associatorInvNatThird, associatorInvNat,
      BicatSquare.mate, pentagonatorInv] at h
  exact h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 2000 in
/-- The equation (SM4) holds for disjoint union with signatures. -/
theorem sm₄ : SM4 a b c e := by
  unfold SM4
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₄
    (a := a.underlying) (b := b.underlying) (c := c.underlying) (e := e.underlying)
  unfold SM4 at h
  simp only [associatorNatFirst, associatorNatSecond, associatorNatThird, associatorInvNatSecond,
      associatorInvNatThird, associatorInvNat, BicatSquare.mate, pentagonatorMixed,
          pentagonatorSplit, hexagonatorShift, hexagonatorSplit] at h
  exact h

/-- The equation (SM5) holds for disjoint union with signatures. -/
theorem sm₅ : SM5 a b c := by
  unfold SM5
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₅
    (a := a.underlying) (b := b.underlying) (c := c.underlying)
  unfold SM5 at h
  simp only [hexagonatorShift, hexagonatorSplit] at h
  exact h

/-- The equation (SM6.i) holds for disjoint union with signatures. -/
theorem sm₆i : SM6i a b c := by
  unfold SM6i
  refine IsStructural.iso_eq ?_
  have h := congrArg Iso.hom (BordismBicategory.sm₆i
    (a := a.underlying) (b := b.underlying) (c := c.underlying))
  exact h

/-- The equation (SM6.ii) holds for disjoint union with signatures. -/
theorem sm₆ii : SM6ii a b c := by
  unfold SM6ii
  refine IsStructural.iso_eq ?_
  have h := congrArg Iso.hom (BordismBicategory.sm₆ii
    (a := a.underlying) (b := b.underlying) (c := c.underlying))
  exact h

/-- The equation (SM7) holds for disjoint union with signatures. -/
theorem sm₇ : SM7 a b := by
  unfold SM7
  refine IsStructural.eq ?_
  have h := BordismBicategory.sm₇
    (a := a.underlying) (b := b.underlying)
  unfold SM7 at h
  exact h

end Canon.SignatureBordismBicategory

end
