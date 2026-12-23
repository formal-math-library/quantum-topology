import Canon.CharacterStack.Torsor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The division map of a torsor

Two points of a torsor over the same point of the base differ by exactly one point of the group.

## Main definitions

* `Published2.AffineTorsor.divide P h`: the point of the group that carries `p` to `q`.
-/

universe u

open scoped TensorProduct
open AffineGroup

noncomputable section

namespace Published2.AffineTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R] {T : Type u} [CommRing T] [Algebra k T]

/-- The **division map** of a torsor `P` under the affine group scheme `G = Spec H`.  For two
points `p` and `q` of `P` with values in `T`, over the same point of the base, it is the unique
point `g` of `G` with `p g = q`: the second component of the image of `(p, q)` under the inverse of
the isomorphism `(p, g) ↦ (p, p g)` from `P × G` to the fibre product of `P` with itself over the
base.

Original citation: Poonen (2017), Rational points on varieties, p.165; Poonen (2017), Rational points on varieties, p.193.
See more: Brion, Some structure theorems for algebraic groups, arXiv:1509.03059, Definition 2.6.1;
Remarks 2.6.2 (i); Edixhoven, van der Geer, Moonen, Abelian Varieties, (11.35) -/
def divide (P : Torsor k H R) {p q : P.carrier →ₐ[k] T} (h : p.comp P.str = q.comp P.str) :
    Points k H T :=
  .of <| (AlgHom.liftOfSurjective (canonicalMap P.coact) P.canonicalMap_surjective
    (Algebra.TensorProduct.lift p q fun _ _ => .all _ _) (by
      refine P.ker_canonicalMap.trans_le (Ideal.span_le.2 ?_)
      rintro _ ⟨r, rfl⟩
      simpa [sub_eq_zero] using DFunLike.congr_fun h r)).comp Algebra.TensorProduct.includeRight

end Published2.AffineTorsor
