/-
Quasitriangular Hopf algebras, for the algebraic and for a completed tensor product.
-/
import Canon.Hopf.QuasitriangularQuasiHopf

/-!
# Quasitriangular Hopf algebras

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra.  Write `⊗̂` for the
`I`-adically completed tensor product, which is the algebraic one for `I = ⊥` and the `ℏ`-adic one
for `k = K⟦ℏ⟧` and `I = (ℏ)`.

A quasitriangular Hopf algebra is a Hopf algebra with an invertible element `R` of `H ⊗̂ H` such
that `R Δ(h) = Δᵒᵖ(h) R` for all `h`, `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`.  These
are the quasitriangular quasi-Hopf algebras whose associator is `1`.

## Main definition

* `Published3.QuasitriangularHopfAlgebra I H`: quasitriangular Hopf algebra structures on `H`.
-/

namespace Published3

/-- A **quasitriangular Hopf algebra** structure on a `k`-algebra `H`, for the tensor product `⊗̂`
completed at an ideal `I` of `k`: a quasitriangular quasi-Hopf algebra whose associator is `1`.  So
it is a Hopf algebra, with comultiplication `Δ : H → H ⊗̂ H`, and an invertible element `R` of `H
⊗̂ H` with `R Δ(h) = Δᵒᵖ(h) R`, `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`.

See more: habiro-le-unified-simple-lie p.15
Convention: `⊗̂` is the algebraic tensor product for `I = ⊥` and the `ℏ`-adic one of the source for `k = K⟦ℏ⟧`, `I = (ℏ)`; `H` is any algebra; the antipode is bijective, and is asked to exist in the form `(S, α, β)` of a quasi-Hopf algebra, which for associator `1` is an ordinary antipode. -/
structure QuasitriangularHopfAlgebra {k : Type*} [CommRing k] (I : Ideal k) (H : Type*) [Ring H]
    [Algebra k H] extends Hopf.QuasitriangularQuasiHopfAlgebra I H where
  /-- The comultiplication is coassociative: the associator is `1`. -/
  associator_eq_one : associator = 1

end Published3
