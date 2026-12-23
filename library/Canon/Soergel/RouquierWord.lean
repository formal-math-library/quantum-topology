import Canon.Soergel.Rouquier

/-!
# The Rouquier complex of a braid word

The Rouquier complex of a braid word is the tensor product, over the polynomial ring, of the
two-term complexes of the letters of the word.

## Main definitions

* `Soergel.rouquierComplex k n β`: the Rouquier complex `F(β)` of the braid word `β` on `n`
  strands, over the ring of coefficients `k`, in the normalisation of Elias and Hogancamp.
-/

namespace Soergel

variable (k : Type) [CommRing k] (n : ℕ)

/-- The Rouquier complex `F(β)` of a braid word `β` on `n` strands, a complex of graded bimodules
over the polynomial ring `R` in `n` variables of degree two: the tensor product over `R`, in the
order of the word, of the two-term complexes of its letters. The letter `σ_i` contributes
`B_i → R(1)`, where `B_i = R ⊗ R(1)` is the tensor product over the polynomials invariant under
the exchange of the variables `x_i` and `x_(i+1)`; here `B_i` sits in homological degree zero,
`R(1)` in homological degree one, and the differential is the multiplication. The letter `σ_i⁻¹`
contributes `R(-1) → B_i`, with `R(-1)` in homological degree minus one, `B_i` in homological
degree zero and the differential that sends `1` to `x_i ⊗ 1 - 1 ⊗ x_(i+1)`. The empty word gives
`R` in homological degree zero.

See more: elias-hogancamp-torus-link-homology p.17
See more: elias-hogancamp-torus-link-homology p.18
See more: elias-hogancamp-torus-link-homology p.17
See more: elias-hogancamp-torus-link-homology p.18
Convention: a braid word is a list of pairs `(i, e)`, the strands counted from zero, where `(i, true)` is the generator crossing the strands `i` and `i + 1` and `(i, false)` is its inverse; the coefficients form any commutative ring (the rationals in the source); the complex itself is given, which represents the object of the homotopy category. -/
noncomputable def rouquierComplex (β : List (Fin (n - 1) × Bool)) : BimoduleComplex k n :=
  β.foldr (fun x M =>
    BimoduleComplex.tensor (if x.2 then positiveEH k n x.1 else negativeEH k n x.1) M)
    (regular k n)

end Soergel
