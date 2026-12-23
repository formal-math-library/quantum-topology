import Canon.PrTensor.Presentation.Proofs.Model.CompositeAssociativity
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Glue
import Canon.PrTensor.Presentation.Proofs.Model.CollageMorita

/-!
# Universality in a collage glued from a tail

A tail makes the compositions through the old top point universal. The remaining compositions of
the glued collage are then universal by associativity of balanced Deligne–Kelly products, so the
glued collage again satisfies the Morita condition.

## Main results

* `Tail.isMoritaDiagram_glue`.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

namespace Tail

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- Every composite through the old top point is a balanced Deligne–Kelly product. -/
theorem glue_universal_junction (x : WithTop I) :
    (T.glue.balanced (i := (x : WithTop (WithTop I))) (j := ((⊤ : WithTop I) : WithTop (WithTop I)))
      (l := ⊤) (WithTop.coe_le_coe.2 le_top) le_top).IsBalancedDeligneKellyProduct :=
  T.productTop_universal x

/-- The glued collage satisfies the Morita condition if the old collage and its restriction to the
two last points do. -/
theorem isMoritaDiagram_glue (hB : B.IsMoritaDiagram)
    (hend : (T.glue.restrict (lastPoints I)).IsMoritaDiagram) : T.glue.IsMoritaDiagram where
  universal {i j l} h h' :=
    match i, j, l, h, h' with
    | some _, some _, some _, h, h' =>
      hB.universal (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some x, some y, none, h, _ =>
      Collage.isBalancedDeligneKellyProduct_of_through (B := T.glue) (h₁ := h)
        (h₂ := WithTop.coe_le_coe.2 le_top) (h₃ := le_top)
        (hB.universal (WithTop.coe_le_coe.1 h) le_top) (T.glue_universal_junction y)
        (T.glue_universal_junction x)
    | some x, none, none, h, _ =>
      T.glue.isBalancedDeligneKellyProduct_balanced_right (i := some x) (j := none) h
    | none, none, none, _, _ => hend.universal (i := none) (j := none) (l := none) le_rfl le_rfl
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

end Tail

end BraidedDualizability.TensModel

end
