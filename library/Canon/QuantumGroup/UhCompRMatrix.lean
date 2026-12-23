/-
The universal R-matrix of the h-adic quantum group of an invariant inner product.
-/
import Canon.QuantumGroup.UhComp
import Canon.QuantumGroup.UhRMatrix
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.QuantumGroup.UhComp.ClassMap
import Canon.Lemmas.Hadic.RMatrixProduct

/-!
# The universal R-matrix of `UhComp`

Let `C` be a Cartan datum of finite type on a finite index set `I`, let `B` be an invariant
inner product on its simple roots and `t = C.formConstant k B` the family of its constants on
the components of the Dynkin diagram, and let `UhComp k C B` be the `h`-adic quantum group of
`B`.  For every component `κ` the algebra `UhB k C (t κ)` maps to `UhComp k C B` by the class map of
`κ`, which keeps the generators of the nodes of `κ` and sends those of the other nodes to `0`;
the images of two components commute.  This file defines the universal R-matrix of
`UhComp k C B` along a reduced word `w` of the longest element of the Weyl group as the
product over the components of the images of the R-matrices `D Θ⁻¹` of these algebras.

## Main definitions

* `QuantumGroup.UhComp.rMatrixOp k C B hC w hw`: the universal R-matrix, an element of the
  completed tensor square of `UhComp k C B`.
* `QuantumGroup.UhComp.rMatrixOp.ofSeries k C t hC w`: the same product for any family `t` of
  power series and any word `w`, an element of the completed tensor square of
  `UhComp.ofSeries k C t`, on which the formulas are proved.
-/

namespace QuantumGroup

open PowerSeries

namespace UhComp.ofSeries

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : C.Component → k⟦X⟧)

/-- The product, over the components `κ` of the Dynkin diagram, of the images in the completed
tensor square of `UhComp.ofSeries k C t` of the elements `UhB.rMatrixOp k C (t κ) hC w` along a
word `w` in the index set, for a family `t` of power series.  The image is taken under the
completed tensor square of the class map of `κ`; the factors commute, so the product does not
depend on an order of the components.  The word and the series are arbitrary here, which
allows the product to be computed by recursion on the word; `UhComp.rMatrixOp` is the case of
a reduced word of the longest element and of the family of the constants of an invariant
form. -/
noncomputable def _root_.QuantumGroup.UhComp.rMatrixOp.ofSeries (hC : C.IsFiniteType) (w : List I) :
    Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t) :=
  (@Finset.univ C.Component (Fintype.ofFinite _)).noncommProd
    (fun κ => Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ)
      (UhB.rMatrixOp k C (t κ) hC w))
    fun _ _ _ _ h => Hadic.commute_completedTensorMap k _ _ _ _ (commute_classMap h)
      (commute_classMap h) _ _

end UhComp.ofSeries

namespace UhComp

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The universal R-matrix `R = D Θ⁻¹` of the `h`-adic quantum group `UhComp k C B` of a
Cartan datum `C` of finite type with an invariant inner product `B` on the simple roots, an
element of the completed tensor square; on a connected component `κ` of the Dynkin diagram the
constant of `B` is `C.formConstant k B κ = B i i / (4 d_i)`.  It is formed along a reduced word
`w` of the longest element of the Weyl group, the longest reduced sequence of Habiro and Lê: it
is the product, over the components `κ`, of the images of the R-matrices `D Θ⁻¹` of Habiro and
Lê of the algebras `UhB k C (C.formConstant k B κ)`, the elements `UhB.rMatrixOp`.  The image is
taken under the completed tensor square of the class map of `κ` from that algebra to
`UhComp k C B`, which sends the generators `E_i`, `F_i`, `H_i` of the nodes `i` of `κ` to the
generators with the same names and those of the other nodes to `0`.  Generators of nodes of
different components commute, so the factors commute and the product does not depend on an
order of the components.

For a form with one constant `s` on all the components it is the element
`UhB.rMatrixOp k C s hC w` of Habiro and Lê; theirs is the form `B i j = d_i a_ij`, with the
constant `1/2`.  For a connected Dynkin diagram it is the image of such an element under the
class map.  It does not depend on the word `w`.  Over a field of characteristic zero it is a
universal R-matrix for the coproduct `UhComp.comul k C B`, the one with
`Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ F_i = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i`.

See more: habiro-le-unified-simple-lie p.43
Convention: `w` is a reduced word of the longest element of the Weyl group, the source's longest reduced sequence forming `Θ`; several components: the product over them, each at its constant of `B`; the source has one component and `B i j = d_i a_ij`, constant `1/2`: there this is `UhB.rMatrixOp` at `1/2`. -/
noncomputable def rMatrixOp
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)})
    (hC : C.IsFiniteType) (w : List I) (_hw : C.IsLongestWord w) :
    Hadic.completedTensor k (UhComp k C B) (UhComp k C B) :=
  rMatrixOp.ofSeries k C (C.formConstant k B) hC w

end UhComp

end QuantumGroup
