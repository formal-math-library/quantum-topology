/-
The counit of an inclusion of algebras.
-/
import Canon.Subfactor.EvenPartAlgebra

/-!
# The counit of an inclusion

A subfactor `N ⊆ M` makes `M` an algebra in the tensor category of `N`-`N`-bimodules.  The unit of
this algebra, `inclusionBimodule.unit N`, is the inclusion of `N`.  The conditional expectation of
`M` onto `N` is a map of bimodules in the other direction, the counit.  It is defined here for a
subalgebra `N` of an algebra `M` over a commutative ring.

## Main definitions

* `Published3.Subfactor.inclusionCounit`: the counit, from `M` to `N`.
-/

namespace Published3.Subfactor

open CategoryTheory MonoidalCategory _root_.Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- The **counit** of an inclusion `N ⊆ M` of algebras with a conditional expectation `E` of `M`
onto `N`: the map of `N`-`N`-bimodules from `M` to `N`, the unit object, that is given by `E`.

See more: standard notion (L. Kadison, New Examples of Frobenius Extensions, 1999)
Convention: `E` is any linear map with `E (a m b) = a E(m) b` for `a`, `b` in `N`; it need not fix the elements of `N`. -/
noncomputable def inclusionCounit {N : Subalgebra k M} (E : M →ₗ[k] N)
    (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b) :
    inclusionBimodule N ⟶ 𝟙_ (BimodCatB k N) :=
  bimodTensor.homOfPure (A := N) (B := N) (X := (inclusionBimodule N).toModuleCat)
    (Z := regularBimod k N)
    (((regularBimod.equiv k N).toAddMonoidHom.comp E.toAddMonoidHom).comp
      (inclusionBimodule.equiv N).symm.toAddMonoidHom)
    (fun a b x => by
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe]
      rw [inclusionBimodule.equiv_symm_smul, regularBimod.smul_equiv, hE])

theorem inclusionCounit_apply {N : Subalgebra k M} (E : M →ₗ[k] N)
    (hE : ∀ (a b : N) (m : M), E (a * m * b) = a * E m * b) (m : M) :
    (inclusionCounit E hE).hom (inclusionBimodule.equiv N m) = regularBimod.equiv k N (E m) := rfl

end Published3.Subfactor
