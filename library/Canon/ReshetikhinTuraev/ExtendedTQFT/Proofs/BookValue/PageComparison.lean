/-
The parts of the closed 2-cell of an open book, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.PieceComparisons
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.Circle
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.CellWeights

/-!
# The pages of an open book, forwarded

For data of the circle forwarded to an input, the comparisons of the page and of its reverse with
those of the input are mapping cylinders, and the two parts of the closed 2-cell of an open book
are forwarded to those of the input.

## Main definitions

* `FurtherProofs.BookValue.pageCmp`, `coPageCmp`: the comparisons of the page and its reverse.

## Main results

* `FurtherProofs.BookValue.exists_pageCmp`, `exists_coPageCmp`: they are mapping cylinders.
* `FurtherProofs.BookValue.forwards_pageUnit`, `forwards_pageTail`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation BordismPresentation.Signature BordismPresentation.Model
open BordismPresentation.Signature.ForwardsData (genCmp)
open FurtherProofs.PlanarBook
open TwoBordism (Class)

noncomputable section

namespace FurtherProofs.BookValue

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} (hx : (B.obj D.obj).manifold = circleObj)
  (em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul)
  (ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul)
  (eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit)
  (ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit)

include hx in
/-- The manifold of a power of the object. -/
theorem obj_power (n : ℕ) : (B.obj (power D n)).manifold = power I.data n :=
  B.cells.obj_evalWord (o := fun _ => D.obj) (o' := fun _ => I.data.obj) (fun _ => hx) (powerWord n)

/-- The comparison of the value of a sentence. -/
abbrev valueCmp {a b : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence RibbonGen₁.{0} a b) :=
  B.cells.sentenceCmp (o := fun _ => D.obj) (o' := fun _ => I.data.obj) (fun _ => hx)
    (fun e => genCmp hx em ec eu ee e) f

/-- The comparison of the page. -/
abbrev pageCmp (n : ℕ) : B.cells.bord (obj_power hx n) B.cells.obj_unit_eq
    (product D n ≫ D.counit) ≅ product I.data n ≫ I.data.counit :=
  B.cells.compCmp (valueCmp hx em ec eu ee (productSentence n)) ee

/-- The comparison of the reverse of the page. -/
abbrev coPageCmp (n : ℕ) : B.cells.bord B.cells.obj_unit_eq (obj_power hx n)
    (D.unit ≫ coproduct D n) ≅ I.data.unit ≫ coproduct I.data n :=
  B.cells.compCmp eu (valueCmp hx em ec eu ee (coproductSentence n))

variable {hx em ec eu ee}

section Comparisons

variable (h : AreDiffeoComparisons D I hx em ec eu ee)

include h

/-- The comparison of the product is a mapping cylinder. -/
theorem exists_productCmp : ∀ n, ∃ φ : CollarDiffeo _ _,
    (valueCmp hx em ec eu ee (productSentence n)).hom = Class.ofDiffeo φ
  | 0 => h.2.2.1
  | n + 1 => by
    obtain ⟨φ, hφ⟩ := exists_productCmp n
    obtain ⟨ψ, hψ, -⟩ := B.cells.exists_idIso_ofDiffeo hx
    obtain ⟨χ, hχ, -⟩ := B.cells.exists_tensorCmp_ofDiffeo hψ hφ
    obtain ⟨m, hm⟩ := h.1
    obtain ⟨Φ, hΦ, -⟩ := B.cells.exists_compCmp_ofDiffeo hχ hm
    exact ⟨Φ, hΦ⟩

/-- The comparison of the coproduct is a mapping cylinder. -/
theorem exists_coproductCmp : ∀ n, ∃ φ : CollarDiffeo _ _,
    (valueCmp hx em ec eu ee (coproductSentence n)).hom = Class.ofDiffeo φ
  | 0 => h.2.2.2
  | n + 1 => by
    obtain ⟨φ, hφ⟩ := exists_coproductCmp n
    obtain ⟨ψ, hψ, -⟩ := B.cells.exists_idIso_ofDiffeo hx
    obtain ⟨χ, hχ, -⟩ := B.cells.exists_tensorCmp_ofDiffeo hψ hφ
    obtain ⟨m, hm⟩ := h.2.1
    obtain ⟨Φ, hΦ, -⟩ := B.cells.exists_compCmp_ofDiffeo hm hχ
    exact ⟨Φ, hΦ⟩

/-- **The comparison of the page** is a mapping cylinder. -/
theorem exists_pageCmp (n : ℕ) :
    ∃ φ : CollarDiffeo _ _, (pageCmp hx em ec eu ee n).hom = Class.ofDiffeo φ := by
  obtain ⟨φ, hφ⟩ := exists_productCmp h n
  obtain ⟨c, hc⟩ := h.2.2.2
  obtain ⟨Φ, hΦ, -⟩ := B.cells.exists_compCmp_ofDiffeo hφ hc
  exact ⟨Φ, hΦ⟩

/-- **The comparison of the reverse of the page** is a mapping cylinder. -/
theorem exists_coPageCmp (n : ℕ) :
    ∃ φ : CollarDiffeo _ _, (coPageCmp hx em ec eu ee n).hom = Class.ofDiffeo φ := by
  obtain ⟨φ, hφ⟩ := exists_coproductCmp h n
  obtain ⟨c, hc⟩ := h.2.2.1
  obtain ⟨Φ, hΦ, -⟩ := B.cells.exists_compCmp_ofDiffeo hc hφ
  exact ⟨Φ, hΦ⟩

end Comparisons

variable (F : ForwardsData B.cells D I hx em ec eu ee)

include F

/-- The value of a paragraph is forwarded to that in the input. -/
theorem forwards_dataValue {a b : FreeMonoidalCategory PUnit.{1}}
    {f g : BinarySentence RibbonGen₁.{0} a b} (p : Paragraph RibbonGen₂.{0} f g) :
    B.cells.Forwards (B.cells.obj_evalWord (fun _ => hx) a) (B.cells.obj_evalWord (fun _ => hx) b)
      (valueCmp hx em ec eu ee f) (valueCmp hx em ec eu ee g) (dataValue D p)
      (dataValue I.data p) :=
  B.cells.forwards_evalParagraph (fun _ => hx) (fun e => genCmp hx em ec eu ee e)
    F.forwards_dataHom₂ p

/-- **The first step of the closed 2-cell is forwarded** to that of the input. -/
theorem forwards_pageUnit (n : ℕ) :
    B.cells.Forwards B.cells.obj_unit_eq B.cells.obj_unit_eq (B.cells.idIso B.cells.obj_unit_eq)
      (B.cells.compCmp (coPageCmp hx em ec eu ee n) (pageCmp hx em ec eu ee n))
      (pageUnit D n) (pageUnit I.data n) := by
  have hs := forwards_dataValue F (splitPara n)
  rw [dataValue_splitPara, dataValue_splitPara] at hs
  exact F.nu.comp <| ((MonoidalCells.Forwards.leftUnitor B.cells ee).inv.whiskerLeft eu).comp <|
    ((hs.whiskerRight ee).whiskerLeft eu).comp <|
    ((MonoidalCells.Forwards.associator B.cells _ _ _).whiskerLeft eu).comp <|
    (MonoidalCells.Forwards.associator B.cells _ _ _).inv

/-- **The rest of the closed 2-cell is forwarded** to that of the input. -/
theorem forwards_pageTail {n : ℕ} (b : Monodromy n) :
    B.cells.Forwards B.cells.obj_unit_eq B.cells.obj_unit_eq
      (B.cells.compCmp (coPageCmp hx em ec eu ee (n + 2)) (pageCmp hx em ec eu ee (n + 2)))
      (B.cells.idIso B.cells.obj_unit_eq) (pageTail D b) (pageTail I.data b) := by
  have hj := forwards_dataValue F (joinPara (n + 2))
  rw [dataValue_joinPara, dataValue_joinPara] at hj
  have hb := forwards_dataValue F (liftPair b.paragraphs).1
  rw [(hasValue_lift b.hasValue).1, (hasValue_lift b.hasValue).1] at hb
  exact ((hb.whiskerRight ee).whiskerLeft _).comp <|
    (MonoidalCells.Forwards.associator B.cells _ _ _).comp <|
    ((MonoidalCells.Forwards.associator B.cells _ _ _).inv.whiskerLeft eu).comp <|
    ((hj.whiskerRight ee).whiskerLeft eu).comp <|
    ((MonoidalCells.Forwards.leftUnitor B.cells ee).whiskerLeft eu).comp F.nuDagger

end FurtherProofs.BookValue
