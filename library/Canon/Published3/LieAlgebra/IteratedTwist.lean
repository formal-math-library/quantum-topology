/-
The iterated twist on a tensor power of an enveloping algebra.
-/
import Canon.Lemmas.Lie.Cabling.Units

/-!
# The iterated twist

Let `F` be an invertible series over the tensor square of the enveloping algebra `U(g)`.  A twist by
`F` changes the coproduct `Δ` into `F Δ F⁻¹`, and the `n`-fold coproduct is conjugated by a series
`F^(n)` over the `n`-th tensor power, which is built up from `F` factor by factor.

## Main definitions

* `Published3.iteratedTwist F n`: the series `F^(n)`.
-/

open scoped TensorProduct

namespace Published3

open UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- The **iterated twist** `F^(n)` of a twist `F` of the Hopf algebra `U(g)⟦ℏ⟧`: an invertible
series over the `n`-th tensor power of `U(g)`.  It is given by `F^(0) = 1` and
`F^(n + 1) = (F^(n) ⊗ 1) (Δ^(n) ⊗ id)(F)`, where `Δ^(n)` is the `n`-fold coproduct, which sends an
element `x` of `g` to the sum of the `n` tensors with `x` in one factor and `1` in the others.  So
`F^(2) = F` and `F^(3) = (F ⊗ 1) (Δ ⊗ id)(F)` if `(ε ⊗ id)(F) = 1`, as it is for a twist.

See more: standard textbooks
Convention: `F` is any invertible series; the `0`-fold coproduct is the counit `ε`. -/
noncomputable def iteratedTwist
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    (n : ℕ) → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ
  | 0 => 1
  | n + 1 => seriesPullU k g (Fin.snoc some none) (iteratedTwist F n) *
      seriesPullU k g (Fin.snoc (fun _ => some 0) (some 1)) F

end Published3
