import Canon.PrTensor.Presentation.Proofs.Model4.Interchange.Assembly

/-!
# The Morita condition on composite intervals

When the rows of a plane are Morita diagrams and the columns over `[i, j]`, `[j, l]` and `[j, j]`
are, the column over `[i, l]` is one; so the columns over short intervals decide the condition.

## Main results

* `BraidedDualizability.BrTensModel.Plane.isMoritaDiagram_col_trans`: columns over composites.
-/

noncomputable section

open CategoryTheory Limits
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)

/-- With Morita rows, the column over a composite interval is a Morita diagram as soon as those
over its parts and over the point between them are. -/
theorem isMoritaDiagram_col_trans (hrow : ∀ p q g, (A.row p q g).IsMoritaDiagram) {i j l : P}
    (h : i ≤ j) (h' : j ≤ l) (h₁ : (A.col i j h).IsMoritaDiagram)
    (h₂ : (A.col j l h').IsMoritaDiagram) (hmid : (A.col j j le_rfl).IsMoritaDiagram) :
    (A.col i l (h.trans h')).IsMoritaDiagram where
  universal g g' := A.isBalancedDeligneKellyProduct_col h h' g g' ((hrow _ _ _).universal h h')
    ((hrow _ _ _).universal h h') ((hrow _ _ _).universal h h') ((hrow _ _ _).universal h h')
    (h₁.universal g g') (h₂.universal g g') (hmid.universal g g')

end Plane

end BraidedDualizability.BrTensModel

end
