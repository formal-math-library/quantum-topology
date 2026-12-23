import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep
import Canon.TensorCat.DrinfeldCenterCat
import Canon.TensorCat.Functor
import Canon.TensorCat.GaussSum
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.SameModularData
import Canon.TensorCat.Simples
import Canon.TensorCat.VecG
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Two twisted doubles of the group of order 55 with the same modular data

Mignard and Schauenburg's smallest example: two twisted Drinfeld doubles of the non-abelian
group of order 55 whose representation categories have the same modular data and are not
braided equivalent.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped SemidirectProduct

namespace TensorCat

/-- **Two twisted doubles of the group of order 55.** Let `G = ℤ/11 ⋊ ℤ/5`, the generator of
`ℤ/5` acting on `ℤ/11` as multiplication by `3`. There are normalized 3-cocycles `ω`, `ω'` on
`G` with values in `ℂˣ` such that each of the braided categories `Rep D^ω G` and `Rep D^ω' G`,
which are braided equivalent to the Drinfeld centres of `Vec_G^ω` and `Vec_G^ω'`, has a spherical
structure in which all simple objects have positive dimension and with which it is a modular
tensor category; each has exactly `49` classes of simple objects; with these structures the two
have the same modular data; and there is no `ℂ`-linear braided monoidal equivalence between
them (Galois conjugate cocycles give semilinear equivalences).

The spherical structure is given by its ribbon twist.

Catalogue: qt-thm-w-two-twisted-doubles-of-the-group-of-order-55-wit
First proved or stated (we believe): Mignard, Schauenburg (2017), Modular categories are not determined by their modular data. -/
theorem exists_twistedDouble_order55_haveSameModularData_not_isBraidedEquivalent :
    ∃ φ : Multiplicative (ZMod 5) →* MulAut (Multiplicative (ZMod 11)),
      (∀ a : ZMod 11,
        φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a) = Multiplicative.ofAdd (3 * a)) ∧
      ∃ (_ : Fintype (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)))
        (ω ω' : mulCocycles₃ (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)) ℂˣ)
        (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)
        (hω' : IsNormalizedMulCocycle₃ fun a b c => ω'.1 a b c)
        (_ : RightRigidCategory (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
        (_ : RightRigidCategory (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω'))
        (θ : 𝟭 (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω) ≅
          𝟭 (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
        (θ' : 𝟭 (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') ≅
          𝟭 (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω')),
        (IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
            (DrinfeldCenter.linearMonoidalCat ℂ (VecG ℂ ω)) ∧
          IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω')
            (DrinfeldCenter.linearMonoidalCat ℂ (VecG ℂ ω'))) ∧
        (IsModularTensorCategory ℂ θ ∧ IsPositiveTwist (RingHom.id ℂ) θ) ∧
        (IsModularTensorCategory ℂ θ' ∧ IsPositiveTwist (RingHom.id ℂ) θ') ∧
        (rank (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω) = 49 ∧
          rank (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') = 49) ∧
        HaveSameModularData ℂ θ θ' ∧
        ¬ IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
          (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') :=
  sorry

end TensorCat
