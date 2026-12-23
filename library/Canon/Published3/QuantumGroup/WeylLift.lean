import Canon.Lemmas.FurtherTheory.TiltingRibbon.WeylUniversal
import Canon.Published3.QuantumGroup.WeylVector

/-!
# The universal property of Weyl modules

The Weyl module of a dominant weight `x` is the largest finitely generated module with a generator
of weight `x` that the raising operators kill: every such generator of another module is the image
of the highest weight vector under a homomorphism.

## Main definitions

* `Published3.weylLift hC hx ρ hv hE hF`: the homomorphism from the Weyl module of highest weight
  `x` that sends the highest weight vector to the vector `v` of the representation `ρ`.
-/

namespace Published3

open QuantumGroup

/-- The homomorphism given by the **universal property of the Weyl module**. Let `v` be a vector of
weight `x` of a representation `ρ` of the restricted quantum group, which is killed by the divided
powers `E_i^(r)` with `r ≥ 1` and by the `F_i^(r)` with `r > x i`. There is exactly one homomorphism
from the Weyl module of highest weight `x` to `ρ` that sends the highest weight vector to `v`.

See more: ganev-jordan-safronov p.20
Convention: in the source `v` generates a finitely generated module, here it need not generate the representation; the condition on the `F_i^(r)`, which holds in a Weyl module, takes the place of the finite generation. -/
noncomputable def weylLift {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {B : Type*} [CommRing B] {ζ : Bˣ} {x : I → ℤ} {V : Type*} [AddCommGroup V] [Module B V]
    (hC : C.IsFiniteType) (hx : C.IsDominant x)
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) v = 0)
    (hF : ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) v = 0) :
    Tilting.WeylModule C B ζ x →ₗ[B] V :=
  (FurtherTheory.TiltingRibbon.exists_isRepHom_weylModule C hC ζ hx ρ hv hE hF).choose

end Published3
