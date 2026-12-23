import Canon.StandardForms.AnySize.Algebras.Proofs.BarCells
import Canon.StandardForms.AnySize.Algebras.Proofs.DualEdgeData

/-!
# The two zigzags of an algebra and its opposite

The unit whiskered by the algebra followed by the counit whiskered by it is the isomorphism that
moves the last letter to the second one, and likewise for the opposite algebra.

## Main results

* `StandardForms.AnySize.Algebras.isComposite_left`, `isComposite_right`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat MulOpposite Morita
open scoped TensorProduct

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k] {A : Alg2.{u} k} [Module.Finite k A.carrier]
  (hA : Frobenius.IsSeparableAlgebra k A.carrier)

/-- The unit then the counit, whiskered by the algebra, is the shift of the last letter. -/
theorem isComposite_left (hL : LiftsAllVertices (separableFunctor k))
    (hG : IsSegalCategories (separableFunctor k))
    (φ : wordTriangle hA 0 1 2 ≅ wordTriangle hA 2 3 4)
    (hφ : ∀ r (x : (sepAlg (wordSide hA 0 1 2 0)).carrier),
      sepVec x = (dualFamily A).vec (letter₂ A r) →
        sepVec (sepAlgEquiv (sideIso φ 0) x) =
              (dualFamily A).vec (letter₄ A r))
    {H : SepEdge (wordSide hA 3 3 4 2) (wordSide hA 1 3 4 2)} (f : A.carrier ≃ₗ[k] H.car)
    (hH : ∀ x p q, H.ract (f x) (unitCoord hA (p ⊗ₜ op q)) = f (q * x * p))
    {E : SepEdge (wordSide hA 1 2 4 0) (wordSide hA 1 2 2 0)} (f' : A.carrier ≃ₗ[k] E.car)
    (hE : ∀ q t y, E.lact (counitCoord hA (op q ⊗ₜ t)) (f' y) = f' (t * y * q))
    (p₁ : wordSide hA 3 3 4 0 = wordSide hA 1 3 4 0)
    (F₁ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) (wordTriangle hA 3 3 4)
      (wordTriangle hA 1 3 4))
    (h₁X : (sideEdge F₁ 2).Rel H)
    (h₁R : (sideEdge F₁ 0).Rel
      (FramedEdge.const (eqToIso p₁)))
    (p₂ : wordSide hA 1 2 4 2 = wordSide hA 1 2 2 2)
    (F₂ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) (wordTriangle hA 1 2 4)
      (wordTriangle hA 1 2 2))
    (h₂X : (sideEdge F₂ 0).Rel E)
    (h₂R : (sideEdge F₂ 2).Rel
      (FramedEdge.const (eqToIso p₂))) :
    HoArrow.IsComposite
      ((sideEdge F₁ 1).arrow
        (hL 1 1))
      ((sideEdge F₂ 1).arrow
        (hL 1 1))
      ((FramedEdge.const (sideIso φ 0).symm).arrow (hL 1 1)) := by
  have e₁ := sideLabels_eq_empty (a := 3) (b := 3) (c := 4) (i := 2) (by decide)
  have c₁ := sideLabels_eq_single (a := 3) (b := 3) (c := 4) (i := 0) 3 (by decide)
  have d₁ := sideLabels_eq_single (a := 1) (b := 3) (c := 4) (i := 0) 3 (by decide)
  have c₂ := sideLabels_eq_single (a := 1) (b := 2) (c := 4) (i := 2) 1 (by decide)
  have d₂ := sideLabels_eq_single (a := 1) (b := 2) (c := 2) (i := 2) 1 (by decide)
  have e₂ := sideLabels_eq_empty (a := 1) (b := 2) (c := 2) (i := 0) (by decide)
  have ha := sideLabels_eq_single (a := 3) (b := 3) (c := 4) (i := 1) 3 (by decide)
  have hc := sideLabels_eq_single (a := 1) (b := 2) (c := 2) (i := 1) 1 (by decide)
  have qa : wordSide hA 3 3 4 1 = wordSide hA 2 3 4 0 :=
    face_eq_face _ (dualWord hA) 1 0 3 3 4 2 3 4 (by decide)
  have qc : wordSide hA 0 1 2 0 = wordSide hA 1 2 2 1 :=
    face_eq_face _ (dualWord hA) 0 1 0 1 2 1 2 2 (by decide)
  have hmid : wordSide hA 1 3 4 1 = wordSide hA 1 2 4 1 :=
    face_eq_face _ (dualWord hA) 1 1 1 3 4 1 2 4 (by decide)
  refine isComposite_whiskered_left hG (hL 1 1) (hL 1 2) F₁ p₁ h₁X h₁R F₂ p₂ h₂X h₂R hmid
    f (unitCoord hA) hH f' (counitCoord hA) hE
    (sideLetter hA c₁ (letter₄ A)) (sideLetter hA d₁ (letter₄ A))
    (sepVec_sideLetter_eq hA c₁ d₁ _)
    (sideLetter hA c₂ (letter₂ A)) (sideLetter hA d₂ (letter₂ A))
    (sepVec_sideLetter_eq hA c₂ d₂ _)
    (sideLetter hA ha (letter₄ A)) (sideLetter hA hc (letter₂ A)) (sideIso φ 0) qa qc
    (fun r z hz => (hφ r z (hz.trans (sepVec_sideLetter hA hc _ r))).trans
      (sepVec_sideLetter hA ha _ r).symm)
    (fun r => sepVec_one_sideProduct hA e₁ c₁ ha _ r)
    (fun r => sepVec_sideProduct_one hA d₂ e₂ hc _ r)
    fun p q t => sepVec_sideProduct_assoc hA (letter₂ A) (letter₃ A) (letter₄ A) _ _ _ _
      (sideLabels_congr (by decide)) d₁ c₂ (sideLabels_congr (by decide)) p (MulOpposite.op q) t

/-- The first two letters on the side from `0` to `2`. -/
abbrev counitCoord' :
    A.carrierᵐᵒᵖ ⊗[k] A.carrier ≃ₐ[k] (sepAlg (wordSide hA 0 2 3 2)).carrier :=
  sideLetter hA (sideLabels_congr (a' := 0) (b' := 1) (c' := 2) (i' := 1) (by decide)) (pair₁₂ A)

/-- The two middle letters on the side from `1` to `3`, as the last side of a triangle. -/
abbrev unitCoord' :
    A.carrier ⊗[k] A.carrierᵐᵒᵖ ≃ₐ[k] (sepAlg (wordSide hA 0 1 3 0)).carrier :=
  sideLetter hA (sideLabels_congr (a' := 1) (b' := 2) (c' := 3) (i' := 1) (by decide)) (pair₂₃ A)

/-- The unit then the counit, whiskered by the opposite, is the shift of the first letter. -/
theorem isComposite_right (hL : LiftsAllVertices (separableFunctor k))
    (hG : IsSegalCategories (separableFunctor k))
    (φ : wordTriangle hA 0 1 2 ≅ wordTriangle hA 2 3 4)
    (hφ : ∀ r (x : (sepAlg (wordSide hA 0 1 2 2)).carrier),
      sepVec x = (dualFamily A).vec (letter₁ A r) →
        sepVec (sepAlgEquiv (sideIso φ 2) x) = (dualFamily A).vec (letter₃ A r))
    {H : SepEdge (wordSide hA 0 1 1 0) (wordSide hA 0 1 3 0)} (f : A.carrier ≃ₗ[k] H.car)
    (hH : ∀ x p q, H.ract (f x) (unitCoord' hA (p ⊗ₜ op q)) = f (q * x * p))
    {E : SepEdge (wordSide hA 0 2 3 2) (wordSide hA 2 2 3 2)} (f' : A.carrier ≃ₗ[k] E.car)
    (hE : ∀ q t y, E.lact (counitCoord' hA (op q ⊗ₜ t)) (f' y) = f' (t * y * q))
    (p₁ : wordSide hA 0 1 1 2 = wordSide hA 0 1 3 2)
    (F₁ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) (wordTriangle hA 0 1 1)
      (wordTriangle hA 0 1 3))
    (h₁X : (sideEdge F₁ 0).Rel H) (h₁R : (sideEdge F₁ 2).Rel (FramedEdge.const (eqToIso p₁)))
    (p₂ : wordSide hA 0 2 3 0 = wordSide hA 2 2 3 0)
    (F₂ : FramedEdge ((separableFunctor k).obj (2 : ℕ)) (wordTriangle hA 0 2 3)
      (wordTriangle hA 2 2 3))
    (h₂X : (sideEdge F₂ 2).Rel E) (h₂R : (sideEdge F₂ 0).Rel (FramedEdge.const (eqToIso p₂))) :
    HoArrow.IsComposite ((sideEdge F₁ 1).arrow (hL 1 1)) ((sideEdge F₂ 1).arrow (hL 1 1))
      ((FramedEdge.const (sideIso φ 2)).arrow (hL 1 1)) := by
  have e₁ := sideLabels_eq_empty (a := 0) (b := 1) (c := 1) (i := 0) (by decide)
  have c₁ := sideLabels_eq_single (a := 0) (b := 1) (c := 1) (i := 2) 0 (by decide)
  have d₁ := sideLabels_eq_single (a := 0) (b := 1) (c := 3) (i := 2) 0 (by decide)
  have c₂ := sideLabels_eq_single (a := 0) (b := 2) (c := 3) (i := 0) 2 (by decide)
  have d₂ := sideLabels_eq_single (a := 2) (b := 2) (c := 3) (i := 0) 2 (by decide)
  have e₂ := sideLabels_eq_empty (a := 2) (b := 2) (c := 3) (i := 2) (by decide)
  have ha := sideLabels_eq_single (a := 0) (b := 1) (c := 1) (i := 1) 0 (by decide)
  have hc := sideLabels_eq_single (a := 2) (b := 2) (c := 3) (i := 1) 2 (by decide)
  have qa : wordSide hA 0 1 1 1 = wordSide hA 0 1 2 2 :=
    face_eq_face _ (dualWord hA) 1 2 0 1 1 0 1 2 (by decide)
  have qc : wordSide hA 2 3 4 2 = wordSide hA 2 2 3 1 :=
    face_eq_face _ (dualWord hA) 2 1 2 3 4 2 2 3 (by decide)
  have hmid : wordSide hA 0 1 3 1 = wordSide hA 0 2 3 1 :=
    face_eq_face _ (dualWord hA) 1 1 0 1 3 0 2 3 (by decide)
  exact isComposite_whiskered_right hG (hL 1 1) (hL 1 2) F₁ p₁ h₁X h₁R F₂ p₂ h₂X h₂R hmid
    f (unitCoord' hA) hH f' (counitCoord' hA) hE
    (sideLetter hA c₁ (letter₁ A)) (sideLetter hA d₁ (letter₁ A))
    (sepVec_sideLetter_eq hA c₁ d₁ _)
    (sideLetter hA c₂ (letter₃ A)) (sideLetter hA d₂ (letter₃ A))
    (sepVec_sideLetter_eq hA c₂ d₂ _)
    (sideLetter hA ha (letter₁ A)) (sideLetter hA hc (letter₃ A)) (sideIso φ 2) qa qc
    (fun r z hz => (hφ r z (hz.trans (sepVec_sideLetter hA ha _ r))).trans
      (sepVec_sideLetter hA hc _ r).symm)
    (fun r => sepVec_sideProduct_one hA c₁ e₁ ha _ r)
    (fun r => sepVec_one_sideProduct hA e₂ d₂ hc _ r)
    fun p q t => (sepVec_sideProduct_assoc hA (letter₁ A) (letter₂ A) (letter₃ A) _ _ _ _
      (sideLabels_congr (by decide)) c₂ d₁ (sideLabels_congr (by decide)) t q p).symm

end StandardForms.AnySize.Algebras
