import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

namespace SoergelTypeA

open MvPolynomial TensorProduct

variable {n : ℕ}

/-- For a word `w = s_1 ⋯ s_r` of positions, the ideal of `ℚ[x_{i,j}]` (`i` a layer `0, …, r`,
`j` a strand) spanned by the first `r m` elements of Khovanov's sequence: for each layer
`1 ≤ i ≤ r`, whose wide edge sits at `s = s_i`, the two elements
`x_{i,s} + x_{i,s+1} - x_{i-1,s} - x_{i-1,s+1}`, `x_{i,s} x_{i,s+1} - x_{i-1,s} x_{i-1,s+1}`, and
`x_{i,j} - x_{i-1,j}` for every strand `j ≠ s, s + 1`. (In the index `i : Fin r` below the layer
is `i.succ`, the layer beneath it `i.castSucc`, and the position is `w.get i`.) The remaining `m`
elements `x_{0,j} - x_{r,j}` of the printed sequence close the diagram and are not included.
See more: Khovanov, Triply-graded link homology and Hochschild homology of Soergel bimodules,
proof of Theorem 1 (Lemma 1 and after), pdf pp. 8–9.
Catalogue: qt-con-type-a-soergel-bimodule-tensor-products-as-quotient-rings. -/
noncomputable def tensorIdeal (w : List (Fin n)) :
    Ideal (MvPolynomial (Fin (w.length + 1) × Fin (n + 1)) ℚ) :=
  Ideal.span {p | ∃ i : Fin w.length,
    p = X (i.succ, (w.get i).castSucc) + X (i.succ, (w.get i).succ)
        - X (i.castSucc, (w.get i).castSucc) - X (i.castSucc, (w.get i).succ) ∨
    p = X (i.succ, (w.get i).castSucc) * X (i.succ, (w.get i).succ)
        - X (i.castSucc, (w.get i).castSucc) * X (i.castSucc, (w.get i).succ) ∨
    ∃ j, j ≠ (w.get i).castSucc ∧ j ≠ (w.get i).succ ∧
      p = X (i.succ, j) - X (i.castSucc, j)}

/-- The quotient ring `ℚ[x_{i,j}] / tensorIdeal w`: Khovanov's presentation of the tensor product
`B'_{s_1} ⊗_{R'} ⋯ ⊗_{R'} B'_{s_r}` of type-A Soergel bimodules over `R' = ℚ[x_1, …, x_m]`,
a commutative `ℚ`-algebra; for the empty word it is `R'` in the variables of layer `0`.
See more: Khovanov, Triply-graded link homology and Hochschild homology of Soergel bimodules,
proof of Theorem 1 (Lemma 1 and after), pdf pp. 8–9; `B'_i`: pdf p. 3.
Catalogue: qt-con-type-a-soergel-bimodule-tensor-products-as-quotient-rings. -/
abbrev TensorRing (w : List (Fin n)) : Type :=
  MvPolynomial (Fin (w.length + 1) × Fin (n + 1)) ℚ ⧸ tensorIdeal w

/-- The action of `R' = ℚ[x_1, …, x_m]` through layer `i`: `x_j ↦ x_{i,j}`.
See more: Khovanov, Triply-graded link homology and Hochschild homology of Soergel bimodules,
proof of Theorem 1, pdf p. 8 (the marks `(i, j)` on the arcs of a resolution).
Catalogue: qt-con-type-a-soergel-bimodule-tensor-products-as-quotient-rings. -/
noncomputable def layer (w : List (Fin n)) (i : Fin (w.length + 1)) :
    MvPolynomial (Fin (n + 1)) ℚ →ₐ[ℚ] TensorRing w :=
  (Ideal.Quotient.mkₐ ℚ (tensorIdeal w)).comp (rename fun j ↦ (i, j))

/-- The `R'`-bimodule structure of the quotient ring, as an `R' ⊗ R'`-module:
`(f ⊗ g) · b = f(x_{0,·}) g(x_{r,·}) b`, the left action through the bottom layer `0` and the right
action through the top layer `r`. The print names the actions for one wide edge by `x_1, …, x_4`;
which layer bears them is in a figure of [KR2], not in the text; that the left factor is the
bottom layer is a convention here.
See more: Khovanov, Triply-graded link homology and Hochschild homology of Soergel bimodules,
proof of Theorem 1, pdf p. 8.
Catalogue: qt-con-type-a-soergel-bimodule-tensor-products-as-quotient-rings. -/
noncomputable instance bimodule (w : List (Fin n)) :
    Module (MvPolynomial (Fin (n + 1)) ℚ ⊗[ℚ] MvPolynomial (Fin (n + 1)) ℚ) (TensorRing w) :=
  (Algebra.TensorProduct.productMap (layer w 0) (layer w (Fin.last w.length))).toRingHom.toModule

end SoergelTypeA
