/-
Proof that the tilting modules at a root of unity of odd order give a finite non-degenerate
spherical category of non-zero dimension.
-/
import Canon.Tilting.Category.Statements
import Canon.Lemmas.Tilting.Spherical
import Canon.Lemmas.Tilting.General.BoxNegligible
import Canon.Lemmas.Tilting.General.CategoryDimNeZero
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# Tilting modules give finite non-degenerate spherical categories: the proof

The statement `Tilting.isSpherical_and_quotient_categoryDim_ne_zero` has three parts.

* The tilting modules are closed under duals (`Tilting.isTilting_rightDual`) and tensor
  products (`Tilting.isMonoidal_isTilting_of_isFiniteType`), and the pivotal structure of
  `K_{2ρ}` is spherical on them (`Tilting.isSpherical_isTilting`).
* The quotient by the negligible morphisms is semisimple, its simple objects being the images
  of the indecomposable tilting modules whose identity is not negligible
  (`Tilting.isFiniteSemisimpleSpherical_quotient`); these are finitely many because their
  highest weights lie in a box (`Tilting.finite_survivingWeights`).
* The dimension of the quotient is a sum of squares of non-zero real numbers, one of which
  belongs to the trivial module (`Tilting.categoryDim_quotient_ne_zero`).
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **Tilting modules give finite non-degenerate spherical categories.**  For the Cartan datum
of a semisimple Lie algebra and a complex root of unity `ζ` whose order is odd, at least the
Coxeter number, and not divisible by `3` if a factor of type `G₂` occurs: the tilting modules
of the restricted quantum group at `ζ` are closed under duals and tensor products and form a
spherical category, and their quotient by the negligible morphisms is a non-degenerate finite
semisimple spherical category whose dimension is not zero.

Route: the proof of Barrett and Westbury's Theorem 6.11, step by step. Closure under duals is
`Tilting.isTilting_rightDual`, closure under direct summands `Tilting.isTilting_of_prod`, and
closure under tensor products, which the source draws from Lusztig's canonical bases, is
`Tilting.isMonoidal_isTilting_of_isFiniteType`; the spherical structure is
`Tilting.isSpherical_isTilting`. The indexing of the indecomposable tilting modules by the
dominant weights is `Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType` for
existence, `Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType` for uniqueness,
and every tilting module is a direct sum of them (`Tilting.isTilting_induction_of_isFiniteType`).
Departure: the source quotes from Andersen that the quantum dimension of an indecomposable
tilting module is not zero exactly when its highest weight is inside the fundamental alcove.
This proof uses only a weaker result, the box lemma `Tilting.id_mem_negligible_of_le_apply`:
the identity of such a module is negligible as soon as one coordinate of its highest weight is
at least `ℓ - 1`, where `ℓ` is the order of `ζ ^ 2`. Indeed the module is then a direct summand
of a tensor product with the indecomposable tilting module of highest weight `(ℓ - 1) ϖ_i`
(`Tilting.exists_iso_prod_of_isIndecomposableTilting_add`); the Weyl factors of the latter
have highest weights linked to `(ℓ - 1) ϖ_i`
(`Tilting.hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting`); and by Weyl's
character formula (`Tilting.character_weylModule`) the trace of `K_{2ρ}` vanishes on a Weyl
module whose highest weight `y` lies on a wall, `ℓ ∣ ⟨y + ρ, β^∨⟩` for a root `β`
(`Tilting.trace_K_twoRho_weylModule_eq_zero_of_dvd`), as every dominant weight linked to
`(ℓ - 1) ϖ_i` does. The bound by the Coxeter number is used there, for the Weyl denominator
not to vanish at `ζ`
(`QuantumGroup.CartanDatum.IsFiniteType.expEval_weylAlternant_rho_ne_zero_of_maxCoxeterNumber_le`),
and the conditions that the order is odd and prime to `3` for `G₂` make `ℓ` prime to the
symmetrizers (`QuantumGroup.CartanDatum.IsSemisimple.coprime_d`). Hence the highest weights
of the indecomposable tilting modules that are not killed lie in a finite box
(`Tilting.finite_survivingWeights`). The images of these modules in the quotient are simple
(`Tilting.isSimpleObject_quotientFunctor_obj`), the morphisms between two non-isomorphic
indecomposable tilting modules are negligible (`Tilting.mem_negligible_of_not_nonempty_iso`),
so the quotient is finite and semisimple (`Tilting.isSplittingFamily_quotientSimple`,
`Tilting.isFiniteSemisimpleSpherical_quotient`); it is non-degenerate, as the quotient of an
additive spherical category by its negligible morphisms
(`CategoryTheory.IsAdditiveSpherical.negligible_quotient_isNonDegenerate`), which is part of
being semisimple spherical, and the proof below reads it off from there. Departure: the Kac formula
for the dimensions
of the Weyl modules in the alcove is not used. The dimension of every tilting module is real
because the trace of `K_{-2ρ}` is the complex conjugate of the trace of `K_{2ρ}` and both
compute it (`Tilting.star_scalarDim`), and it is not zero for the surviving modules
(`Tilting.id_mem_negligible_iff_dim_eq_zero`), so the dimension of the quotient is a sum of
squares of non-zero real numbers (`Tilting.categoryDim_quotient_eq_finsum`). Departure: the
sum is not empty because the trivial module survives (`Tilting.zero_mem_survivingWeights`),
for every order; the source needs the bound by the Coxeter number here, to find a weight
inside the alcove. All is assembled in `Tilting.categoryDim_quotient_ne_zero`. -/
theorem isSpherical_and_quotient_categoryDim_ne_zero_proved (hC : C.IsSemisimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hh : C.maxCoxeterNumber ≤ orderOf ζ) (hodd : Odd (orderOf ζ))
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      ∃ _ : IsAdditiveSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
        IsNonDegenerate (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        IsFiniteSemisimpleSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        IsAdditiveSpherical.categoryDim ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≠ 0 := by
  classical
  have hF : Fact C.IsFiniteType := ⟨hC.1⟩
  have hD : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C ζ hC.1 h⟩
  have hM : (isTilting C ζ).IsMonoidal := isMonoidal_isTilting_of_isFiniteType C ζ hC.1
  have hS : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  have hℓ : orderOf (ζ ^ 2) = orderOf ζ := CartanDatum.orderOf_sq_of_odd ζ hodd
  have hfin : (survivingWeights C ζ).Finite :=
    finite_survivingWeights C ζ (exists_zpow_index_eq C hC.1 ζ) hζ
      (fun i => by rw [hℓ]; exact hC.coprime_d hodd hG i) (by rw [hℓ]; exact hh)
  obtain ⟨hQ, hQf⟩ := isFiniteSemisimpleSpherical_quotient C ζ hfin
  exact ⟨hD, hM, hS, hQ, hQf.1.2.1, hQf, categoryDim_quotient_ne_zero C ζ hζ hfin⟩

end Tilting
