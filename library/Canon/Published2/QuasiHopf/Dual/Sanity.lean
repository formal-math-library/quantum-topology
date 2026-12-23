/-
Tests for the dual of a representation by an anti-endomorphism.
-/
import Canon.Hopf.Representation
import Canon.Published2.QuasiHopf.Dual

/-!
# Tests for the dual representation by an anti-endomorphism

The antipode of a Hopf algebra gives the known dual. On the dual of the dual an element `a` acts as
`S(S(a))` does on the first space.
-/

namespace Published2.QuasiHopfDualSanity

open QuasiHopf

variable {k H V : Type*} [CommRing k] [Ring H] [AddCommGroup V] [Module k V]

/-- Value. For the antipode of a Hopf algebra the dual representation is the known one. -/
theorem dualRep_antipode [HopfAlgebra k H] (ρ : H →ₐ[k] Module.End k V) :
    dualRep (HopfAlgebra.antipode k) HopfAlgebra.antipode_one
      HopfAlgebra.antipode_mul_antidistrib ρ = Hopf.dualRep ρ :=
  rfl

variable [Algebra k H] (S : H →ₗ[k] H) (one : S 1 = 1) (mul : ∀ a b : H, S (a * b) = S b * S a)
  (ρ : H →ₐ[k] Module.End k V)

/-- Property. The pairing of `V*` and `V` moves the action of `a` on `V*` to the action of `S(a)` on
`V`. -/
theorem dualRep_apply (a : H) (φ : Module.Dual k V) (v : V) :
    dualRep S one mul ρ a φ v = φ (ρ (S a) v) :=
  rfl

/-- Property. The map from `V` to `V**` takes the action of `S(S(a))` to the action of `a` on the
dual of the dual. -/
theorem dualRep_dualRep_eval (a : H) (v : V) :
    dualRep S one mul (dualRep S one mul ρ) a (Module.Dual.eval k V v) =
      Module.Dual.eval k V (ρ (S (S a)) v) :=
  rfl

end Published2.QuasiHopfDualSanity
