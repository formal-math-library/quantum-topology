/-
The complexes of the hat version of the surgery mapping cone of a knot.
-/
import Canon.FloerAnalysis.HatSurgeryComplex

/-!
# The complexes `Âₛ` and `B̂` of a knot

Let `C` be the full knot complex `CFK^∞` of a knot in the three-sphere.  The mapping cone of a
surgery on the knot is built from the quotient complexes `A⁺ₛ` and `B⁺` of `C`.  For its hat version
one takes the chains of these complexes that the variable `U` kills.

## Main definitions

* `Published3.KnotFloer.hatAComplex C s`: the complex `Âₛ`.
* `Published3.KnotFloer.hatBComplex C`: the complex `B̂`.
-/

noncomputable section

namespace Published3.KnotFloer

open _root_.KnotFloer FloerAnalysis

variable {G : Type*}

/-- The complex `Âₛ` of a knot complex `C`: the subcomplex of `A⁺ₛ` of the chains that the variable
`U` kills.  Its basis consists of the elements whose level `(i, j)` satisfies `max (i, j - s) = 0`,
so that `Âₛ = C{max (i, j - s) = 0}`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.26
Convention: over the field with two elements; `C` is any algebraic knot complex. -/
abbrev hatAComplex (C : KnotComplex G) (s : ℤ) : GradedUComplex (G × ℤ) :=
  region C (hookRegion s) (ordConnected_hookRegion s)

/-- The complex `B̂` of a knot complex `C`: the subcomplex of `B⁺` of the chains that the variable
`U` kills.  Its basis consists of the elements with the first level `i = 0`, so that
`B̂ = C{i = 0}`.

See more: ozsvath-szabo-knot-floer-integer-surgeries p.26
Convention: over the field with two elements; `C` is any algebraic knot complex. -/
abbrev hatBComplex (C : KnotComplex G) : GradedUComplex (G × ℤ) :=
  region C {p | p.1 = 0}
    ⟨fun _ hp _ hq _ h => le_antisymm (h.2.1.trans hq.le) (hp.ge.trans h.1.1)⟩

end Published3.KnotFloer
