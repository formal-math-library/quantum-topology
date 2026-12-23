/-
The basis of the skein algebra of the torus made of the threaded curves.
-/
import Canon.Lemmas.Skein.TorusGenerators

/-!
# The threaded basis of the skein algebra of the torus

The threaded curves `(p, q)_T` of the torus, one for each nonzero pair of integers up to sign, and
the empty link are a basis of the Kauffman bracket skein algebra of the torus.  Its products are
given by the product-to-sum formula of Frohman and Gelca.

## Main definitions

* `Published2.TorusSkein.threadedBasis R A`: this basis, over any commutative ring `R`.
-/

noncomputable section

namespace Published2.TorusSkein

/-- The members of the basis are those of the family used by the lemmas. -/
private theorem elim_eq_repFamily (R : Type*) [CommRing R] (A : Rˣ) :
    (fun i : Option {v : ℤ × ℤ // 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2} =>
      i.elim 1 fun v => Skein.torusThreaded R A v) =
      Skein.TorusProductToSum.repFamily (Skein.torusThreaded R A) :=
  funext fun i => by cases i <;> rfl

/-- The **threaded basis** of the Kauffman bracket skein algebra of the torus over a commutative
ring `R`, at a unit `A`: the class `1` of the empty link and the elements `(p, q)_T`
(`Skein.torusThreaded`) for the nonzero pairs of integers `(p, q)` up to sign.  The pairs `(p, q)`
and `(-p, -q)` give one element, so they are listed by those with `p > 0` and those with `p = 0`
and `q > 0`.

See more: frohman-gelca-torus p.7
Convention: the source lists the pairs with `p ≥ 0`; here each element occurs once, and the empty link takes the place of `(0, 0)_T`, its double, so that the family is a basis over every ring. -/
def threadedBasis (R : Type*) [CommRing R] (A : Rˣ) :
    Module.Basis (Option {v : ℤ × ℤ // 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2}) R
      (Skein.SkeinAlgebra Surface.torusOrientation R A) :=
  Module.Basis.mk (v := fun i => i.elim 1 fun v => Skein.torusThreaded R A v)
    (elim_eq_repFamily R A ▸ Skein.linearIndependent_repFamily_torusThreaded R A)
    (elim_eq_repFamily R A ▸ (Skein.span_repFamily_torusThreaded_eq_top R A
      (Skein.span_curveClass_torus_eq_top R A)).ge)

end Published2.TorusSkein
