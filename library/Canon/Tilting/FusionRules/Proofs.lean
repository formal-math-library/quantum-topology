/-
Proof of the quantum Racah formula for the tilting modules modulo negligible morphisms.
-/
import Canon.Tilting.FusionRules.Statements
import Canon.Tilting.Category.Proofs.Alcove
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.TensorCat.QuotientBraided
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.Lemmas.Tilting.FusionRules.Formula
import Canon.Lemmas.Tilting.Fusion.Assembly
import Canon.Lemmas.RootSystem.AlcoveFinite
import Canon.Lemmas.RootSystem.TripleBond

/-!
# The quantum Racah formula: the proof

The statement `Tilting.fusionCoeff_quotient_negligible_eq_finsum` has three parts, all for a
root of unity `ζ` of odd order `ℓ`; then `ℓ` is the order of `ζ ^ 2` and is prime to the lacing
number, so that Andersen's criterion `Tilting.dim_ne_zero_iff_mem_alcove_proved` applies: the
indecomposable tilting modules of nonzero dimension are those of the Weyl alcove.

* The quotient of the tilting modules by the negligible morphisms is a fusion category whose
  simple objects are the classes of the indecomposable tilting modules of the alcove
  (`Tilting.isFusion_quotient_negligible_of_forall_dim_ne_zero_iff`).
* The quotient is a ribbon category: the tilting modules are one
  (`Tilting.exists_braidedCategory_isRibbon_of_isFiniteType`), and a braiding and a ribbon
  structure descend to the quotient by a tensor ideal (`TensorCat.IsRibbon.quotient`).
* The formula: `Tilting.fusionCoeff_quotient_eq_finsum`, which counts the classes of `T(z)` in
  the class of a tilting module by an alternating sum over the affine Weyl group of the
  multiplicities of the Weyl characters in its formal character.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The quantum Racah formula for the tilting modules modulo negligible morphisms.**  For the
Cartan datum of a simple Lie algebra and a complex root of unity `ζ` of odd order `ℓ`, at least
the Coxeter number and not divisible by `3` in type `G₂`, the quotient of the tilting modules
of the restricted quantum group at `ζ` by the negligible morphisms is a fusion category and a
ribbon category, its simple objects are the classes of the indecomposable tilting modules
`T(x)` of the weights `x` of the Weyl alcove, and the multiplicity of the class of `T(z)` in the
tensor product of the classes of `T(x)` and `T(y)` is the alternating sum over the affine Weyl
group `W_ℓ` of the classical multiplicities `m_{xy}^{w · z}`.

Route: the proof follows Andersen and Paradowski in the form that Sawin's paper on quantum groups
at roots of unity, here the source, gives to their argument. The results on tilting modules that
they cite are proved: to every dominant weight belongs exactly one indecomposable tilting module
(`Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType`,
`Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType`), tensor products of tilting
modules are tilting modules (`Tilting.isMonoidal_isTilting_of_isFiniteType`), and the Weyl module
of a weight of the alcove is simple (`Tilting.eq_bot_or_eq_top_of_mem_alcove`). The statement
joins Sawin's Theorem 5, that the quotient of the tilting modules is a semisimple ribbon category
whose simple objects are the classes of the modules of the alcove, and his Proposition 5, whose
equation (8) is the formula; his Corollary 8 is not needed. An odd order not divisible by `3` in
type `G₂` is the order of `ζ ^ 2` and is prime to the lacing number
(`QuantumGroup.CartanDatum.coprime_lacingNumber_of_odd`), so Theorem 2 and Lemma 9 of the source
hold in the form `Tilting.dim_ne_zero_iff_mem_alcove_proved`. Theorem 5 is drawn
from them as in the source: the semisimplicity and the list of the simple objects are
`Tilting.isFusion_quotient_negligible_of_forall_dim_ne_zero_iff`, and the ribbon structure is
that of the tilting modules, Theorem 4 of the source, here
`Tilting.exists_braidedCategory_isRibbon_of_isFiniteType`, carried to the quotient by
`TensorCat.IsRibbon.quotient`. The proof of Proposition 5 cites two decompositions. The
decomposition (6) of a tensor product of two Weyl modules for generic `q` is used through
formal characters: the character of a tensor product is the product of the characters
(`Tilting.character_tensorObj`), the module `T(x)` of a weight of the alcove has the Weyl
character (`Tilting.character_of_isIndecomposableTilting_of_mem_alcove`), and the
multiplicities of the Weyl characters in a product of two of them are the classical ones
(`QuantumGroup.CartanDatum.weylMultiplicity_weylCharacter_mul`). The decomposition (7) of a
tilting module into modules of the alcove and a negligible module is the induction over the
tilting modules of Corollary 5 of the source, `Tilting.isTilting_induction_of_isFiniteType`.
Departure: the source then compares two expansions of the quantum trace of the tensor product
as a functional on the centre of the quantum group, by its Corollary 7 (on the centre the
quantum traces are alternating under `W_ℓ`) and its Corollary 2 (those of the alcove are
linearly independent on the centre). No centre is used here. Instead the dimension of the
space of morphisms from the class of `T(z)` to the class of a tilting module is shown to be
the alternating sum over `W_ℓ` of the multiplicities of the Weyl characters in the character
of the module (`Tilting.finrank_hom_quotient_eq_alcoveMultiplicity`). Both sides are additive,
so this is checked on the indecomposable tilting modules: for a highest weight in the alcove
by Schur's lemma (`Tilting.finrank_hom_quotient_of_isIndecomposableTilting`) and the free
action of `W_ℓ` on the weights of the alcove (`Tilting.alcoveMultiplicity_of_mem_alcove`,
`QuantumGroup.CartanDatum.IsSimple.eq_of_dotAction_eq`); for a highest weight outside the
alcove both sides are zero: the Weyl factors of the module are linked to its highest weight
(the linkage principle, Corollary 6 of the source,
`Tilting.hasFiltration_weylModule_isLinkedAt_of_isIndecomposableTilting`) and Weyl's product
is alternating under `W_ℓ` (Lemma 9 (a) of the source,
`QuantumGroup.CartanDatum.qWeylProduct_dotAction_add_rho`), so the alternating sum is the
quantum dimension of the module, zero, divided by that of a Weyl module of the alcove
(`Tilting.alcoveMultiplicity_eq_zero_of_dim_eq_zero`). This one equation, at the element
`K_{2ρ}`, takes the place of Corollaries 7 and 2. -/
theorem fusionCoeff_quotient_negligible_eq_finsum_proved (hC : C.IsSimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hodd : Odd (orderOf ζ)) (hh : C.coxeterNumber ≤ orderOf ζ)
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      (∃ (_ : BraidedCategory
            (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
          (θ : 𝟭 (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≅ 𝟭 _),
          TensorCat.IsRibbon θ) ∧
      (∀ x ∈ C.alcove (orderOf ζ),
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          Simple ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      (∀ x ∈ C.alcove (orderOf ζ), ∀ y ∈ C.alcove (orderOf ζ),
        ∀ T T' : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
        Nonempty ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
        x = y) ∧
      (∀ X : (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient, Simple X →
        ∃ x ∈ C.alcove (orderOf ζ), ∃ T : (isTilting C ζ).FullSubcategory,
          IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      ∀ x ∈ C.alcove (orderOf ζ), ∀ y ∈ C.alcove (orderOf ζ), ∀ z ∈ C.alcove (orderOf ζ),
        ∀ Tx Ty Tz : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x Tx.obj → IsIndecomposableTilting C ζ y Ty.obj →
        IsIndecomposableTilting C ζ z Tz.obj →
        (Function.support fun w : C.affineWeylGroup (orderOf ζ) =>
          ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
            C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z)).Finite ∧
        (TensorCat.fusionCoeff ℂ
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tx)
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Ty)
            ((TensorIdeal.negligible ℂ
              (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz) :
            ℤ) =
          ∑ᶠ w : C.affineWeylGroup (orderOf ζ),
            ((LinearEquiv.det (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear : ℤˣ) : ℤ) *
              C.tensorMultiplicity x y (C.dotAction (w : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) z) := by
  have hft : Fact C.IsFiniteType := ⟨hC.1⟩
  have hsq : orderOf (ζ ^ 2) = orderOf ζ :=
    Nat.Coprime.orderOf_pow (Nat.coprime_two_right.2 hodd)
  have hco : (orderOf ζ).Coprime C.lacingNumber := C.coprime_lacingNumber_of_odd hC hodd hG
  -- the dimensions of the indecomposable tilting modules
  obtain ⟨hF, hM, hdim⟩ :=
    dim_ne_zero_iff_mem_alcove_proved C hC ζ hζ (hsq.symm ▸ hh) (hsq.symm ▸ hco)
  rw [hsq] at hdim
  -- the quotient is a fusion category with the simple objects `T(x)`, `x` in the alcove
  obtain ⟨-, -, hfus, hex, hinj, hsurj⟩ :=
    isFusion_quotient_negligible_of_forall_dim_ne_zero_iff C ζ (C.finite_alcove (orderOf ζ))
      (fun x hx => C.isDominant_of_mem_alcove hx)
      fun x hx => ⟨(hdim x hx).1, fun T hT => ((hdim x hx).2 T hT).1⟩
  refine ⟨hF, hM, hfus, ?_, hex, hinj, hsurj, fun x hx y hy z hz Tx Ty Tz hTx hTy hTz =>
    fusionCoeff_quotient_eq_finsum C ζ hC hodd hG hfus (fun x hx => (hex x hx).2) hinj
      (fun x hx T hT => ⟨((hdim x hx).2 T hT).1, fun hxa => (((hdim x hx).2 T hT).2 hxa).1⟩)
      hx hy hz Tx Ty Tz hTx hTy hTz⟩
  -- the ribbon structure of the quotient
  obtain ⟨s, rfl⟩ := exists_zpow_index_eq C hC.1 ζ
  obtain ⟨_, _, hbr, θ, -, hθ⟩ := exists_braidedCategory_isRibbon_of_isFiniteType C hC.1 s
  let _ := hbr
  exact ⟨TensorIdeal.Quotient.braidedCategory _, TensorIdeal.Quotient.natIsoId _ θ, hθ.quotient _⟩

end Tilting
