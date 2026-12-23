/-
The weight of the closed 2-cell of an open book.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PageDouble
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PageMap
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.StrandSignature
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.PageSides
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.ShearDefect

/-!
# The weight of an open book

In good data of the circle the closed 2-cell of an open book is a vertical composite of two cells of
weight zero through the double of the page, a closed surface whose genus is the number of strands of
the monodromy.  The maps on this surface which extend over the two sides differ by the linking
matrix of the closure.  So the weight of the closed 2-cell is the negative of the signature of the
linking matrix.

## Main results

* `FurtherProofs.BookValue.isOfType_closed_pageDouble`: the type of the middle surface.
* `FurtherProofs.BookValue.isSignature_closed`: the signature, for a map of the page.
* `FurtherProofs.PlanarBook.exists_weight_closed`: the weight.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig Set Function AlgebraicTopology
open BordismPresentation BordismPresentation.Signature FurtherProofs.PlanarBook
open BordismPresentation.Model BordismPresentation.SignatureLayer
open TwoBordism (Class)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev ReshetikhinTuraev.BookValue
open Manifold (halfLineMk IsFundamentalCycle)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}

namespace BookValue

/-- The closed-up surface of the double of the page has genus `n`. -/
theorem isOfType_closed_pageDouble (hI : I.IsCircleInput)
    (hcmp : AreDiffeoComparisons D I hx em ec eu ee) (n : ℕ) :
    Surface.IsOfType (pageDouble D (n + 1)).closed.carrier n 0 0 := by
  obtain ⟨φP, hφP⟩ := exists_pageCmp hcmp (n + 1)
  obtain ⟨φR, hφR⟩ := exists_coPageCmp hcmp (n + 1)
  obtain ⟨Φ, -⟩ := B.cells.exists_compCmp_ofDiffeo hφR hφP
  obtain ⟨e, -⟩ := MonoidalCells.exists_bord_diffeo
    (f' := glue (glue I.data.unit (coproduct I.data (n + 1)))
      (glue (product I.data (n + 1)) I.data.counit)) Φ
  have := isEmpty_bounding_unit B
  have hc : IsHomeomorph (pageDouble D (n + 1)).inclBordism :=
    isHomeomorph_iff_continuous_bijective.2 ⟨(pageDouble D (n + 1)).continuous_incl.1.1,
      (isClosedEmbedding_boundaryIncl_inclBordism (pageDouble D (n + 1))).injective.of_comp,
      forall_closedComposite (B.bicategoryCells.isGluing (D.unit ≫ coproduct D (n + 1))
        (product D (n + 1) ≫ D.counit)) (fun x => ⟨_, rfl⟩) fun x => ⟨_, rfl⟩⟩
  exact (isOfType_pageDouble hI n).of_homeomorph (e.toHomeomorph.symm.trans hc.homeomorph)

/-- **The signature of an open book**, for a map of the page into the plane which carries the
monodromy to that of the framed pure braid. -/
theorem isSignature_closed (hD : IsGoodData D) (F : ForwardsData B.cells D I hx em ec eu ee)
    (hI : I.IsCircleInput) (hcmp : AreDiffeoComparisons D I hx em ec eu ee) {n : ℕ}
    (b : Monodromy n)
    {χ : BordismB.carrier (glue (product I.data (n + 2)) I.data.counit) → ℂ} (hχ : Continuous χ)
    (hinj : Injective χ) (hpage : ∀ p, χ p ∈ page (n + 1))
    (hend : ∀ y, χ (BordismB.inCollar (glue (product I.data (n + 2)) I.data.counit)
      (halfLineMk 0, y)) ∉ pageInterior (n + 1))
    (hsm : ∀ k : Fin (n + 1), ∃ p₀, ‖χ p₀ - k.val‖ ∈ Ioo (1 / 20) (1 / 2) ∧
      MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) χ p₀ ∧
      (BordismB.orientation (glue (product I.data (n + 2)) I.data.counit)).PreservesAt
        PlanarDomain.planeOrientation χ p₀)
    {L : CollarDiffeo (N := circle) (product I.data (n + 2)) (product I.data (n + 2))}
    (hL : (lift I.data (b.cell I.data)).hom = Class.ofDiffeo L)
    (hχL : ∀ p, χ (glueDiffeo L (CollarDiffeo.refl I.data.counit) p) =
      framedMonodromy b.word b.framing (χ p))
    {X : TwoHom (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))
      (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit))}
    (hX : TwoClass.mk X = B.hom₂ (closed D (lift D (b.cell D)).hom)) :
    Manifold.IsSignature 1 (X.bounding.orientation.restrictOpens ⊤) (-b.signature) := by
  obtain ⟨q, q', a, hqq, ha, hval, hq, hq'⟩ :=
    exists_page_sides F hI hcmp b hχ hinj hpage hend hsm hL hχL
  obtain ⟨x, y, z, e₁, e₂, e₃, hv⟩ := B.bicategoryCells.isVComp (pageUnit D (n + 2)) (pageTail D b)
  have hzero : ∀ {f g : B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
      B.toSymMonBicat.monoidal.tensorUnit.unit} {η : f ⟶ g} (w : TwoHom (B.hom f) (B.hom g)),
      TwoClass.mk w = B.hom₂ η → (B.hom₂ η).HasZeroSignature →
      Manifold.IsSignature 1 w.bounding.orientation 0 := fun w hw h0 =>
    (isSignature_top_iff _).1 ((TwoClass.hasZeroSignature_mk_iff w).1 (hw ▸ h0) ⊤ isClosed_univ)
  obtain ⟨u, hu⟩ :=
    z.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
  have key := (signature_eq_sub_signature hv (ι := Fin (n + 1))
    ((Fintype.card_fin (n + 1)).symm ▸ isOfType_closed_pageDouble hI hcmp (n + 1)) _ hqq
    (hq x e₁) (hq' y e₂) ha hval (hzero x e₁ (hasZeroSignature_pageUnit hD _))
    (hzero y e₂ (hasZeroSignature_pageTail hD b)) ((isSignature_top_iff _).1 hu)).2
  rw [signature_strandMatrix, zero_add, zero_sub] at key
  exact key ▸ (TwoClass.isSignature_iff_of_mk_eq_mk
    (hX.trans ((congrArg B.hom₂ (closed_eq D _)).trans e₃.symm))).2 hu

end BookValue

/-- **The weight of the closed 2-cell of an open book** is the negative of the signature of the
linking matrix. -/
theorem PlanarBook.exists_weight_closed (hD : IsGoodData D)
    (F : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput)
    (hcmp : AreDiffeoComparisons D I hx em ec eu ee) {n : ℕ} (b : Monodromy n) :
    ∃ X, TwoClass.mk X = B.hom₂ (closed D (lift D (b.cell D)).hom) ∧ X.weight ⊤ = -b.signature := by
  obtain ⟨χ, hχ, hinj, hr, hend, -, hsm, hL⟩ := exists_pageMap hI n
  obtain ⟨L, hL, hχL⟩ := hL b
  obtain ⟨X, hX⟩ := Quot.exists_rep (B.hom₂ (closed D (lift D (b.cell D)).hom))
  exact ⟨X, hX, X.weight_eq (U := ⊤) isClosed_univ (fun _ => Iff.rfl)
    (BookValue.isSignature_closed hD F hI hcmp b hχ hinj (fun p => hr ▸ mem_range_self p)
      (fun y h => (hend _).1 h y rfl) hsm hL hχL hX)⟩

end FurtherProofs
