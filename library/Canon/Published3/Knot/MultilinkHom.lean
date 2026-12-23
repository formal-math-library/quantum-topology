/-
The homomorphism to the integers given by a multilink.
-/
import Canon.Published3.Knot.LinkingHom

/-!
# The homomorphism of a multilink

A multilink is an oriented link with an integer, its multiplicity, for every component.  The
multiplicities weigh the linking numbers of a loop with the components, and the weighted sum is a
homomorphism from the group of the link to the integers.  It determines an infinite cyclic covering
of the complement.

## Main definitions

* `Published3.multilinkHom L m x`: the homomorphism of the link `L` with the multiplicities `m`.
-/

open scoped Manifold

noncomputable section

namespace Published3

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The homomorphism of the **multilink** `L(m)`, the link `L` in `ℝ³` with the multiplicity `m i`
for its component `i`: it sends the class of a loop `γ` in the complement of the link to the sum of
the numbers `m i * lk (L i, γ)`.

See more: cimasoni-studying-multivariable-alexander p.3
Convention: the link lies in `ℝ³`; the homomorphism is defined on the fundamental group of the complement, through which it factors over the first homology; the group of integers is written multiplicatively, as `Multiplicative ℤ`. -/
def multilinkHom (m : Fin n → ℤ) (x : L.complement) :
    FundamentalGroup L.complement x →* Multiplicative ℤ :=
  (∑ i, m i • Pi.evalAddMonoidHom (fun _ : Fin n => ℤ) i).toMultiplicative.comp (linkingHom L x)

end Published3
