/-
The generators of Poincaré–Birkhoff–Witt type of the h-adic quantum group.
-/
import Canon.QuantumGroup.RootVector

/-!
# The generators `F_γ`, `H_i`, `E_γ` of `U_h(𝔤)` and their multiples by `h`

A word in the simple reflections of a Cartan datum determines the root vectors `F_γ` and `E_γ` of
the quantized enveloping algebra `U_h(𝔤)`.  The topological basis of Poincaré–Birkhoff–Witt type of
a longest reduced word consists of ordered monomials in these root vectors and the Cartan generators
`H_i`.  The products of these generators by `h` generate a smaller algebra, whose closure is the
subalgebra of `U_h(𝔤)` of Drinfeld's duality principle.

## Main definitions

* `Published3.DrinfeldJimbo.pbwGenerator k C t w`: the family of the `F_γ`, the `H_i` and the `E_γ`.
* `Published3.DrinfeldJimbo.rescaledGenerator k C t w`: the family of their products by `h`.
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} [DecidableEq I] (C : CartanDatum I)
  (t : k⟦X⟧) (w : List I)

/-- The **Poincaré–Birkhoff–Witt generators** of the quantized enveloping algebra `U_h(𝔤)` of a
Cartan datum `C`, attached to a word `w` in the simple reflections.  They are indexed by the
disjoint union of the positions of `w`, the index set `I` of the simple roots and the positions of
`w` again: the family consists of the root vectors `F_γ` of `w`, the Cartan generators `H_i` and the
root vectors `E_γ` of `w`, in this order, which is that of the factors of the monomials of the
basis.

See more: habiro-le-unified-simple-lie p.42
Convention: `H_i` is normalised as a coroot, the source's `H_α` for `α = α_i` is `d_i H_i`; the parameter is `v = e^{t h}`, with `t = 1/2` in the source; any Cartan datum and word are allowed, the source has a simple Lie algebra and a longest reduced word. -/
def pbwGenerator : Fin w.length ⊕ I ⊕ Fin w.length → UhB k C t :=
  Sum.elim (UhB.negRootVector k C t w) (Sum.elim (UhB.H k C t) (UhB.posRootVector k C t w))

/-- The **rescaled Poincaré–Birkhoff–Witt generators** `h F_γ`, `h H_i` and `h E_γ` of a word `w` in
the simple reflections: the products by `h` of the generators `pbwGenerator k C t w`.  For a longest
reduced word the closure of the algebra that they generate is the subalgebra of `U_h(𝔤)` that
corresponds to it in Drinfeld's duality principle.

See more: habiro-le-unified-simple-lie p.47
Convention: as for `pbwGenerator`; with `H_i` in the place of `H_α = d_i H_i` the generated algebra is the same. -/
def rescaledGenerator (x : Fin w.length ⊕ I ⊕ Fin w.length) : UhB k C t :=
  (X : k⟦X⟧) • pbwGenerator k C t w x

end Published3.DrinfeldJimbo

end
