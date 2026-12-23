/-
Proof of the modularity of the tilting modules modulo negligible morphisms.
-/
import Canon.Tilting.Modular.Statements
import Canon.Tilting.Modular.Proofs.Assembly
import Canon.Tilting.Category.Proofs.Fusion
import Canon.Tilting.Ribbon.Proofs
import Canon.Lemmas.Tilting.Modular.Transparent
import Canon.Lemmas.Tilting.Modular.UnitObject
import Canon.Lemmas.Tilting.Ribbon.Structure

/-!
# Modularity of the tilting modules modulo negligible morphisms: the proof

`Tilting.isModular_quotient_negligible_proved` proves the statement
`Tilting.isModular_quotient_negligible` from the fusion category of the tilting modules modulo
negligible morphisms, the ribbon structure of the tilting modules, and the fact that a simple
object of the quotient in the Müger centre is the unit.  The assembly
`Tilting.isModular_quotient_negligible_of` gives the braiding and the twist by their action on
the modules; `Tilting.isRibbonStructure_iff_forall_isLongestWord` turns this into the ribbon
structure `Tilting.IsRibbonStructure` that the statement names.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- Modularity of the tilting modules modulo negligible morphisms, and the Verlinde formula.

Route: Sawin's Theorem 6 quotes Bruguières' criterion, that a semisimple ribbon category is modular
unless a simple object other than the unit has a row of the S-matrix proportional to that of the
unit; it is used in Müger's form,
`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter` with
`TensorCat.hasTrivialMugerCenter_iff_forall_simple` and `TensorCat.globalDim_ne_zero_proved`,
assembled in `TensorCat.IsRibbon.isModular_of_forall_simple`. The semisimple ribbon quotient with
its simple objects (his Theorem 5) is `Tilting.isFusion_quotient_negligible_proved`, with the ribbon
structure of `Tilting.exists_braidedCategory_isRibbon_proved` carried to the quotient by
`TensorCat.IsRibbon.quotient`; the braiding and the twist of that theorem, which act as the R-matrix
and as the inverse of the ribbon element, are the ribbon structure `Tilting.IsRibbonStructure` by
`Tilting.isRibbonStructure_iff_forall_isLongestWord`. His formula for the S-matrix and
Propositions 6 and 7 with Table 1, by which a weight of the alcove whose row is proportional to
that of `0` is its image under an isometry of the alcove, trivial at integer level, are
`Tilting.eq_zero_of_mugerCenter_quotient`; the orders of the roots of unity are
`Tilting.orderOf_of_eq_exp` and `Tilting.pow_index_ne`. The
Verlinde formula, which the source does not state and the statement adds as a standard consequence
of modularity, is `TensorCat.verlinde_formula_proved` in the form
`TensorCat.IsModular.fusionCoeff_eq_finsum`. Departure: the S-matrix is not computed through the
Drinfel'd map and the Harish-Chandra homomorphism; transparency is tested on the trace of the double
braiding on highest weight vectors (`Tilting.rightTrace_braiding_comp_braiding`), and an
indecomposable tilting module of highest weight `0` is identified with the unit by
`Tilting.nonempty_iso_unit_of_isIndecomposableTilting_zero`. -/
theorem isModular_quotient_negligible_proved (hC : C.IsSimple) (κ : ℕ)
    (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
      (_ : (isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (isTilting C (s ^ C.index)).FullSubcategory),
      IsRibbonStructure C s (fun X Y => β_ X Y) θ ∧
      ∃ _ : TensorCat.IsFusion ℂ
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
        IsSpherical
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient ∧
        TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ) ∧
        ∀ D : ℂ, D ^ 2 = TensorCat.globalDim ℂ
            (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient →
          ∀ a b c : TensorCat.SimpleClass
              (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
            (TensorCat.fusionCoeff ℂ a.out b.out c.out : ℂ) =
              ∑ᶠ m : TensorCat.SimpleClass
                  (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
                TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    a m / D *
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    b m / D) *
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    (TensorCat.SimpleClass.dual ℂ c) m / D) /
                  (TensorCat.sMatrix ℂ (TensorIdeal.Quotient.natIsoId
                    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ)
                    (TensorCat.SimpleClass.unit ℂ (TensorIdeal.negligible ℂ
                      (isTilting C (s ^ C.index)).FullSubcategory).Quotient) m / D) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hD, hM, br, θ, hform, hrest⟩ := isModular_quotient_negligible_of C hC κ hκ s hs
    (exists_braidedCategory_isRibbon_proved C hC s)
    (isFusion_quotient_negligible_proved C hC (s ^ C.index))
    (fun hsph _ _ hw hβ _ hx T hT hsimple hmu =>
      eq_zero_of_mugerCenter_quotient C hC κ hκ s hs hsph hw hβ hx T hT hsimple hmu)
    (fun T hT => nonempty_iso_unit_of_isIndecomposableTilting_zero C s hC.1 T hT)
  exact ⟨hD, hM, br, θ, (isRibbonStructure_iff_forall_isLongestWord C s).2 hform, hrest⟩

end Tilting
