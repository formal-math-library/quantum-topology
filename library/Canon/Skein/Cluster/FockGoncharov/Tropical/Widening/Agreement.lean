import Canon.Skein.Cluster.FockGoncharov.Tropical
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

namespace TropicalAgreement

open CategoryTheory AlgebraicGeometry

/-- The cocharacters as homomorphisms of group schemes. Over a domain `R`, for every torus `H`
with character lattice `Λ = X^*(H)`, the homomorphisms of group schemes `𝔾_m → X_Λ` over
`Spec R` (morphisms of Mathlib's group objects `hopfSpec`, from the Hopf algebras `R[ℤ]` and
`R[Λ]`) are in bijection with `Module.Dual ℤ Λ = Hom_ℤ(Λ, ℤ)`, the first factor of
`H.cocharacterPoints P`: the morphism of `a` has the library's cocharacter
`latticeTorus.cocharacter R a` as its map of schemes, and the bijection is natural in `Λ`:
composing with the torus map `X_Λ → X_Λ'` whose map on characters is `f : Λ' → Λ` corresponds to
`a ↦ a ∘ f`. -/
theorem exists_cocharacter_equiv_dual (R : Type) [CommRing R] [IsDomain R] :
    ∃ e : ∀ H : PositiveTorus, ((hopfSpec (CommRingCat.of R)).obj
          (Opposite.op (CommHopfAlgCat.of R (AddMonoidAlgebra R ℤ))) ⟶
        (hopfSpec (CommRingCat.of R)).obj
          (Opposite.op (CommHopfAlgCat.of R (AddMonoidAlgebra R H.Λ)))) ≃ Module.Dual ℤ H.Λ,
      (∀ (H : PositiveTorus) (a : Module.Dual ℤ H.Λ),
        ((e H).symm a).hom.hom.left = latticeTorus.cocharacter R a) ∧
      ∀ (H H' : PositiveTorus) (f : H'.Λ →+ H.Λ) (a : Module.Dual ℤ H.Λ),
        (e H).symm a ≫ (hopfSpec (CommRingCat.of R)).map
            (CommHopfAlgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom R f)).op =
          (e H').symm (Module.Dual.transpose (R := ℤ) f.toIntLinearMap a) := by
  refine ⟨fun H => ((hopfSpec.fullyFaithful (R := CommRingCat.of R)).homEquiv.symm.trans
      (Quiver.Hom.opEquiv.symm.trans
        ⟨fun f => f.hom, fun f => CommHopfAlgCat.ofHom f, fun _ => rfl, fun _ => rfl⟩)).trans
      (AddMonoidAlgebra.mapDomainBialgHomEquiv.symm.trans
        (addMonoidHomLequivInt (B := ℤ) ℤ).toEquiv), fun _ _ => rfl, fun H H' f a => ?_⟩
  change (hopfSpec (CommRingCat.of R)).map _ ≫ (hopfSpec (CommRingCat.of R)).map _ =
    (hopfSpec (CommRingCat.of R)).map _
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommHopfAlgCat.hom_ext
  exact (AddMonoidAlgebra.mapDomainBialgHom_comp (R := R) a.toAddMonoidHom f).symm

/-- The cocharacter group as a group. Over a domain `R`, for every torus `H` with character
lattice `Λ = X^*(H)`, `Module.Dual ℤ Λ` is isomorphic as a group to the bialgebra maps
`R[Λ] → R[ℤ]` under Mathlib's convolution product (the group law of `Hom(𝔾_m, X_Λ)` read on Hopf
algebras), by `a ↦` the map `X^v ↦ T^{a(v)}`, whose `Spec` is the library's cocharacter
`latticeTorus.cocharacter R a`. -/
theorem exists_cocharacter_addEquiv_dual (R : Type) [CommRing R] [IsDomain R]
    (H : PositiveTorus) :
    ∃ e : Module.Dual ℤ H.Λ ≃+
        Additive (WithConv (AddMonoidAlgebra R H.Λ →ₐc[R] AddMonoidAlgebra R ℤ)),
      ∀ a : Module.Dual ℤ H.Λ,
        e a = Additive.ofMul (WithConv.toConv
          (AddMonoidAlgebra.mapDomainBialgHom R a.toAddMonoidHom)) ∧
        Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainBialgHom R a.toAddMonoidHom : AddMonoidAlgebra R H.Λ →+*
            AddMonoidAlgebra R ℤ)) = latticeTorus.cocharacter R a :=
  ⟨(addMonoidHomLequivInt ℤ).symm.toAddEquiv.trans AddMonoidAlgebra.mapDomainBialgHomAddEquiv,
    fun _ => ⟨rfl, rfl⟩⟩

end TropicalAgreement
