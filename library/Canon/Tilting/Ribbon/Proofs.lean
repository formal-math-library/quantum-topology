/-
Proof that the tilting modules at a root of unity form a ribbon category.
-/
import Canon.Tilting.Ribbon.Statements
import Canon.Lemmas.Tilting.Ribbon.Braided

/-!
# Tilting modules at roots of unity form a ribbon category: the proof

The statement `Tilting.exists_braidedCategory_isRibbon` is the case of a simple Cartan datum of
`Tilting.exists_braidedCategory_isRibbon_of_isFiniteType`, which holds for every Cartan datum
of finite type and every nonzero complex number `s`.  It has two halves.

* The tilting modules are closed under tensor products
  (`Tilting.isMonoidal_isTilting_of_isFiniteType`), because the tensor product of two Weyl
  modules has a Weyl filtration
  (`Tilting.hasWeylFiltration_tensorModule_weylModule_of_isFiniteType`), and under duals
  (`Tilting.isTilting_rightDual`).
* On finite-dimensional modules of type 1 the product formula of the R-matrix along a reduced
  word of the longest element is a braiding
  (`QuantumGroup.RestrictedUq.braidedCategoryOfIsLongestWord`), it does not depend on the word
  (`QuantumGroup.RestrictedUq.braiding_eq_of_isLongestWord`), and the twist of the pivotal
  structure of `K_{2ρ}` is a ribbon structure (`QuantumGroup.RestrictedUq.isRibbon_pivotalTwist`).
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Tilting modules form a ribbon category.**  For the Cartan datum of a simple Lie algebra
and a nonzero complex number `s` such that `q = s ^ D` is a root of unity other than `1` and
`-1`, the tilting modules of the restricted quantum group at `q` are closed under duals,
contain the trivial module and are closed under tensor products, and the R-matrix and the
inverse of the ribbon element, along every reduced word of the longest element, give them a
braiding and a ribbon structure.

Route: the proof of Sawin's Theorem 4, which has two steps. Its second step, that a class of
modules closed under tensor products and duals inherits the ribbon structure, rests on his
Corollary 4: tilting modules are closed under tensor products, here
`Tilting.isMonoidal_isTilting_of_isFiniteType`, drawn as in the source from Corollary 3 (a
tensor product of modules with Weyl filtrations has one), in the case of two Weyl modules to
which its proof reduces,
`Tilting.hasWeylFiltration_tensorModule_weylModule_of_isFiniteType`; closure under duals is
`Tilting.isTilting_rightDual`. Departure: Corollary 3 is not drawn from Proposition 3, whose
induction needs quotients of lattices that stay free; it is proved with Kashiwara's global
bases. The lattice of the tensor product of two integrable modules of the generic quantum group
has a basis fixed by a bar map and triangular for the crystal lattice
(`Tilting.IsTensorBar.exists_triangularBasis`, `Tilting.exists_globalDatum_tensorMinus`), a
module with such a basis has a filtration by the lattices of the integrable modules
(`Tilting.GlobalDatum.hasFiltration`), this filtration is carried to the coproduct of the Hopf
algebra (`Tilting.hasFiltration_tensorModuleRationalForm`) and specialised at the root of unity
(`Tilting.HasFiltration.specialization`). The first step of the source, that the
finite-dimensional modules form a ribbon category, is quoted there from Kassel's theorem on
ribbon Hopf algebras and the ribbon element of the source's page 9. Departure: the R-matrix is
not taken as an element of a completed tensor square; the axioms are proved for the product
formula acting on modules of type 1: it is a bijective map of modules
(`QuantumGroup.RestrictedUq.isRepHom_braiding`, `QuantumGroup.RestrictedUq.bijective_braiding`),
natural (`QuantumGroup.RestrictedUq.braiding_naturality`), satisfies the two hexagon identities
(`QuantumGroup.RestrictedUq.braiding_tensorRep_left`,
`QuantumGroup.RestrictedUq.braiding_tensorRep_right`), does not depend on the reduced word
(`QuantumGroup.RestrictedUq.braiding_eq_of_isLongestWord`), and the twist is compatible with
duals (`QuantumGroup.RestrictedUq.twist_dualRep`). Each of these holds for the generic quantum
group, hence on base changes of lattice modules over the Laurent polynomials, and every
finite-dimensional module of type 1 is a quotient of such a base change
(`QuantumGroup.RestrictedUq.exists_isLatticeBaseChange_surjective`), to which the identities
descend by naturality. The braided structure is
`QuantumGroup.RestrictedUq.braidedCategoryOfIsLongestWord` and the ribbon structure
`QuantumGroup.RestrictedUq.isRibbon_pivotalTwist`; all is assembled in
`Tilting.exists_braidedCategory_isRibbon_of_isFiniteType`, for every Cartan datum of finite
type and every nonzero `s`, so the hypotheses that `q` is a root of unity other than `1` and
`-1` are not used. -/
theorem exists_braidedCategory_isRibbon_proved (hC : C.IsSimple) (s : ℂˣ)
    (_hq : IsOfFinOrder (s ^ C.index)) (_hq1 : s ^ C.index ≠ 1) (_hq2 : s ^ C.index ≠ -1) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      (∀ w, C.IsLongestWord w → ∀ X Y : (isTilting C (s ^ C.index)).FullSubcategory,
        (∀ t : TensorProduct ℂ X.obj.V Y.obj.V,
          (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
        ∀ x : X.obj.V, (θ.hom.app X).hom x = RestrictedUq.twist C s X.obj.ρ w x) ∧
      TensorCat.IsRibbon θ :=
  exists_braidedCategory_isRibbon_of_isFiniteType C hC.1 s

end Tilting
