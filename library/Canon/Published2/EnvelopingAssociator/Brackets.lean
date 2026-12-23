/-
Twists and exchanges of factors for tensor powers with brackets.
-/
import Canon.Lemmas.Lie.Cabling.Units
import Canon.Lemmas.StrandChord.BraidRep
import Mathlib.Algebra.Free

/-!
# Twists and exchanges for tensor powers with brackets

The modules of `U(g)[[ℏ]]`, for a Lie algebra `g`, have an associativity constraint and a braiding
that are given by an invertible series `Φ` in `U(g)^{⊗ 3}[[ℏ]]` and an invertible series `R` in
`U(g)^{⊗ 2}[[ℏ]]`. The tensor product of `n` modules needs brackets. This file defines two series in
`U(g)^{⊗ n}[[ℏ]]` that act on such products.

## Main definitions

* `Published2.EnvelopingAssociator.wordTwist F n o w`: the series that a twist `F` gives to a word
  `w` with brackets.
* `Published2.EnvelopingAssociator.exchange R Φ n i`: the series of the exchange of the factors `i`
  and `i + 1` in a product with all brackets on the left.
-/

open scoped TensorProduct

noncomputable section

namespace Published2.EnvelopingAssociator

open UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The places of two consecutive words of `a` and `b` letters that begin at the place `o`: the
letters of the first word lie over `0`, those of the second word over `1`. -/
def twoWords (n o a b : ℕ) (p : Fin n) : Option (Fin 2) :=
  if p < o then none else if p < o + a then some 0 else if p < o + a + b then some 1 else none

/-- The **twist of a word with brackets**, for an invertible series `F` in `U(g)^{⊗ 2}[[ℏ]]`: a
letter has the series `1`, and the word `A B` the product of the series of `A`, of the series of `B`
and of `F` with its first factor spread over the letters of `A` and its second factor over the
letters of `B` by the iterated coproducts. The letters are the factors `o`, `o + 1`, … of the `n`-th
tensor power.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Neshveyev, Tuset, Notes on the Kazhdan-Lusztig theorem, arXiv:0711.4302, Section 1:
twists of quasi-bialgebras, on products with brackets)
See more: le-murakami-universal-vk p.13
Convention: the source has series of chord diagrams, and the word fills all places, `o = 0` and `n` the number of its letters; here the series are those of the enveloping algebra, in which chord diagrams take their values. -/
def wordTwist (F : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ) (n : ℕ) :
    ℕ → FreeMagma Unit → (PowerSeries (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g))ˣ
  | _, .of _ => 1
  | o, A * B => wordTwist F n o A * wordTwist F n (o + A.length) B *
      seriesPullU k g (twoWords n o A.length B.length) F

/-- The **exchange of the factors `i` and `i + 1`** of a tensor power with all brackets on the left,
`((V ⊗ V) ⊗ ⋯) ⊗ V`, for invertible series `R` and `Φ` in two and in three factors. First `Φ` moves
the brackets from `(B ⊗ V) ⊗ V` to `B ⊗ (V ⊗ V)`, where `B` is the product of the factors before
`i`, then `R` acts on the two factors `V`, and then, the two factors being exchanged, the inverse of
`Φ` moves the brackets back. This is the action of the generator `σ_i` of the braid group, without
the permutation of the factors.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Links, Gould and Zhang, Twisting invariance of link polynomials derived from ribbon
quasi-Hopf algebras, arXiv:math/9904069, Section 3, Theorem 5: the action of the braid group with
the brackets to the left)
See more: egno-tensor-categories p.285
See more: le-murakami-universal-vk p.9
Convention: `R` and `Φ` are any invertible series; in the sources they are `exp(ℏ t / 2)` and an associator, and the second source has series of chord diagrams in place of those of the enveloping algebra. The operator of `σ_i` is the series followed by the exchange of the factors `i`, `i + 1`, numbered from 0. -/
def exchange (R : (PowerSeries (⨂[k] _ : Fin 2, UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : (PowerSeries (⨂[k] _ : Fin 3, UniversalEnvelopingAlgebra k g))ˣ) (n i : ℕ) :
    (PowerSeries (⨂[k] _ : Fin n, UniversalEnvelopingAlgebra k g))ˣ :=
  seriesPullU k g (StrandChord.BraidRep.cab n i)
    ((seriesPullU k g ![some 0, some 2, some 1] Φ)⁻¹ *
      seriesPullU k g ![none, some 0, some 1] R * Φ)

end Published2.EnvelopingAssociator

end
