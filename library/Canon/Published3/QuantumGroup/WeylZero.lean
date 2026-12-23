/-
The Weyl module of highest weight zero is the trivial module.
-/
import Canon.Lemmas.Tilting.TrivialModule

/-!
# The Weyl module of highest weight zero

The restricted quantum group `U`, Lusztig's form with divided powers, acts on its ring of scalars
`B` through the counit: the divided powers `E_i^(r)` and `F_i^(r)`, `r ≥ 1`, act as zero and the
`K_μ` as the identity.  This trivial module is the Weyl module of highest weight `0`.

## Main definitions

* `Published3.weylZeroEquiv C B ζ`: the isomorphism from the Weyl module of highest weight `0` to
  the trivial module that sends the highest weight vector to `1`.
-/

namespace Published3

open QuantumGroup

variable {I : Type*}

/-- The isomorphism of `U`-modules from the Weyl module of highest weight `0` to the trivial module,
for the restricted quantum group `U` of a Cartan datum `C` at a unit `ζ` of a commutative
`ℚ`-algebra `B`.  The trivial module is `B`, on which `a` in `U` acts as multiplication by the
counit `ε a`; the isomorphism sends the highest weight vector to `1`.

See more: standard textbooks -/
noncomputable def weylZeroEquiv (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B]
    (ζ : Bˣ) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
      Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
    Tilting.WeylModule C B ζ 0 ≃ₗ[RestrictedUq (RootDatum.rootLattice C) B ζ] B :=
  letI : Module (RestrictedUq (RootDatum.rootLattice C) B ζ) B :=
    Module.compHom B (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)).toRingHom
  { Tilting.weylZeroEquiv C B ζ with
    map_smul' := fun a w => (Tilting.isRepHom_weylZeroEquiv C B ζ).apply a w }

end Published3
