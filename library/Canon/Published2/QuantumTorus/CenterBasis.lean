/-
A quantum torus of rank two at a root of unity as a free module over its centre.
-/
import Canon.Lemmas.Links2.Skein.QuantumTorusCentre

/-!
# The basis of a quantum torus over its centre

At a root of unity the quantum torus of rank two has a large centre, over which it is a free module
of finite rank.

## Main definition

* `Published2.QuantumTorus.centerBasis`: the monomials `e (i, j)` with `0 ≤ i, j < N` as a basis
  over the centre, where `N` is the order of `q²`.
-/

open Skein

namespace Published2.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- The *basis of the quantum torus of rank two over its centre*, at a parameter `q` whose square
has the finite order `N`: the `N²` monomials `e (i, j)` with `0 ≤ i, j < N`.

The two generators `l = e (1, 0)` and `m = e (0, 1)` of the quantum torus satisfy `l m = q² m l`, so
that `l ^ N` and `m ^ N` generate the centre together with their inverses.

See more: standard textbooks
Convention: the ground ring is any commutative domain, and `q²`, the factor by which the generators fail to commute, is a root of unity of order `N`; `q` itself has the order `N` or `2 N`. -/
noncomputable def centerBasis {N : ℕ} [NeZero N] (hq : orderOf (q ^ 2) = N) :
    Module.Basis (Fin N × Fin N) (Subring.center (Skein.QuantumTorus R q detForm))
      (Skein.QuantumTorus R q detForm) :=
  .mk (v := fun p => Skein.QuantumTorus.e q detForm ((p.1 : ℤ), (p.2 : ℤ)))
    (QuantumTorusCentre.linearIndependent_e hq) (QuantumTorusCentre.span_e hq).ge

end Published2.QuantumTorus
