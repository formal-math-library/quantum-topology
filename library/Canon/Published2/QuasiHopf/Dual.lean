/-
The dual of a representation of an algebra by an anti-endomorphism.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The dual representation by an anti-endomorphism

The transpose turns a representation of an algebra `H` on `V` into an action on the dual `V*` that
reverses products. A linear map `S` from `H` to itself that also reverses products makes it a
representation again. For a Hopf algebra or a quasi-Hopf algebra `S` is the antipode or its inverse.

## Main definition

* `Published2.QuasiHopf.dualRep S one mul ρ`: the dual of the representation `ρ` by `S`.
-/

namespace Published2.QuasiHopf

/-- The **dual** of a representation `ρ` of an algebra `H` on `V`, for a linear map `S` from `H` to
itself with `S(1) = 1` and `S(a b) = S(b) S(a)`: the representation of `H` on the dual `V*` in which
`a` acts as the transpose of `ρ(S(a))`, so that `(a φ)(v) = φ(S(a) v)`.

See more: egno-tensor-categories p.130 -/
noncomputable def dualRep {k H V : Type*} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V]
    [Module k V] (S : H →ₗ[k] H) (one : S 1 = 1) (mul : ∀ a b : H, S (a * b) = S b * S a)
    (ρ : H →ₐ[k] Module.End k V) : H →ₐ[k] Module.End k (Module.Dual k V) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := k) ∘ₗ ρ.toLinearMap ∘ₗ S)
    (LinearMap.ext fun φ => LinearMap.ext fun v => by
      show φ (ρ (S 1) v) = φ v
      rw [one, map_one, Module.End.one_apply])
    (fun a b => LinearMap.ext fun φ => LinearMap.ext fun v => by
      show φ (ρ (S (a * b)) v) = φ (ρ (S b) (ρ (S a) v))
      rw [mul, map_mul, Module.End.mul_apply])

end Published2.QuasiHopf
