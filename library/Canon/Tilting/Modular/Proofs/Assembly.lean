/-
Assembly of the modularity of the tilting modules modulo negligible morphisms.
-/
import Canon.Tilting.Modular.Statements
import Canon.TensorCat.GlobalDim.Proofs
import Canon.TensorCat.Verlinde.Proofs
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.Lemmas.Tilting.Modular.RootOfUnity

/-!
# Modularity of the tilting modules modulo negligible morphisms: the assembly

The statement `Tilting.isModular_quotient_negligible` is reduced here to four inputs
(`Tilting.isModular_quotient_negligible_of`):

* the ribbon structure of the tilting modules, with the braiding and the twist of the R-matrix;
* the semisimplicity of the quotient by the negligible morphisms, with the classification of its
  simple objects by the weights of the alcove;
* a transparent image of an indecomposable tilting module of the alcove has highest weight `0`;
* an indecomposable tilting module of highest weight `0` is the unit object.

Everything else is categorical and holds for every braided fusion category over an
algebraically closed field of characteristic zero with a ribbon structure `θ`:

* `TensorCat.IsRibbon.isModular_of_forall_simple`: if every transparent simple object is
  isomorphic to the unit object, the category is modular (Müger's criterion and the
  non-vanishing of the global dimension);
* `TensorCat.IsModular.fusionCoeff_eq_finsum`: the Verlinde formula of a modular category, with
  a square root of the global dimension and the sum over all classes of simple objects.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C]

/-- A braided fusion category over an algebraically closed field of characteristic zero with
a ribbon structure `θ`, in which every transparent simple object is isomorphic to the unit
object, is modular. -/
theorem IsRibbon.isModular_of_forall_simple [CharZero k] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (h : ∀ X : C, Simple X → mugerCenter C X → Nonempty (X ≅ 𝟙_ C)) : IsModular k θ := by
  have hu : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ
    ⟨inferInstance, hθ⟩ fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).2
    ⟨?_, (hasTrivialMugerCenter_iff_forall_simple k).2 h⟩
  rw [← hθ.globalDim_eq_premodularDim k]
  exact globalDim_ne_zero_proved k C

/-- The Verlinde formula of a modular category, with `D` a square root of the global dimension
and the sum taken over all classes of simple objects. -/
theorem IsModular.fusionCoeff_eq_finsum {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) (D : k)
    (hD : D ^ 2 = globalDim k C) (a b c : SimpleClass C) :
    (fusionCoeff k a.out b.out c.out : k) =
      ∑ᶠ m : SimpleClass C, sMatrix k θ a m / D * (sMatrix k θ b m / D) *
        (sMatrix k θ (SimpleClass.dual k c) m / D) /
          (sMatrix k θ (SimpleClass.unit k C) m / D) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact (verlinde_formula_proved θ hθ D
    (by rw [hD, hθ.1.2.globalDim_eq_premodularDim k])).2.2.2.2.2 a b c

end TensorCat

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Assembly of the modularity of the tilting modules modulo negligible morphisms.**  At
`s = exp(πi/(dκD))` the statement follows from four inputs: `hrib`, the ribbon structure of the
tilting modules at `q = s ^ D`; `hfus`, the semisimplicity of the quotient by the negligible
morphisms with the classification of its simple objects; `hzero`, a transparent simple image of
an indecomposable tilting module whose highest weight lies in the alcove has highest weight
`0`; and `hunit`, an indecomposable tilting module of highest weight `0` is isomorphic to the
unit object.  The hypotheses of `hrib` and `hfus` on `q` are discharged here. -/
theorem isModular_quotient_negligible_of (hC : C.IsSimple) (κ : ℕ)
    (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    (hrib : IsOfFinOrder (s ^ C.index) → s ^ C.index ≠ 1 → s ^ C.index ≠ -1 →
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
        TensorCat.IsRibbon θ)
    (hfus : IsOfFinOrder (s ^ C.index) →
      (¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
        C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2)) →
      (C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
        C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber) →
      haveI : Fact C.IsFiniteType := ⟨hC.1⟩
      ∃ (_ : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ))
        (_ : (isTilting C (s ^ C.index)).IsMonoidal),
        IsSpherical (isTilting C (s ^ C.index)).FullSubcategory ∧
        IsSpherical
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient ∧
        TensorCat.IsFusion ℂ
          (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient ∧
        (∀ x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)),
          (∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
            IsIndecomposableTilting C (s ^ C.index) x T.obj) ∧
          ∀ T : (isTilting C (s ^ C.index)).FullSubcategory,
            IsIndecomposableTilting C (s ^ C.index) x T.obj →
            Simple ((TensorIdeal.negligible ℂ
              (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
        (∀ x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)),
          ∀ y ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)),
          ∀ T T' : (isTilting C (s ^ C.index)).FullSubcategory,
          IsIndecomposableTilting C (s ^ C.index) x T.obj →
          IsIndecomposableTilting C (s ^ C.index) y T'.obj →
          Nonempty ((TensorIdeal.negligible ℂ
              (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
            (TensorIdeal.negligible ℂ
              (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
          x = y) ∧
        ∀ X : (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient,
          Simple X → ∃ x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)),
            ∃ T : (isTilting C (s ^ C.index)).FullSubcategory,
              IsIndecomposableTilting C (s ^ C.index) x T.obj ∧
              Nonempty (X ≅ (TensorIdeal.negligible ℂ
                (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hzero : ∀ [Fact C.IsFiniteType]
      [Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ)]
      [(isTilting C (s ^ C.index)).IsMonoidal]
      [BraidedCategory (isTilting C (s ^ C.index)).FullSubcategory]
      [TensorCat.IsFusion ℂ
        (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient],
      IsSpherical (isTilting C (s ^ C.index)).FullSubcategory →
      IsSpherical
        (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient →
      ∀ {w : List I}, C.IsLongestWord w →
      (∀ (X Y : (isTilting C (s ^ C.index)).FullSubcategory)
        (t : TensorProduct ℂ X.obj.V Y.obj.V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) →
      ∀ {x : I → ℤ}, x ∈ C.alcove (C.lacingNumber * κ) →
      ∀ T : (isTilting C (s ^ C.index)).FullSubcategory,
      IsIndecomposableTilting C (s ^ C.index) x T.obj →
      Simple ((TensorIdeal.negligible ℂ
        (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T) →
      TensorCat.mugerCenter
        (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory).Quotient
        ((TensorIdeal.negligible ℂ
          (isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T) →
      x = 0)
    (hunit : ∀ [Fact C.IsFiniteType] [(isTilting C (s ^ C.index)).IsMonoidal]
      (T : (isTilting C (s ^ C.index)).FullSubcategory),
      IsIndecomposableTilting C (s ^ C.index) 0 T.obj →
      Nonempty (T ≅ 𝟙_ (isTilting C (s ^ C.index)).FullSubcategory)) :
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
  have hF : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hq, hq1, hq2⟩ := pow_index_ne C hC hκ hs
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  obtain ⟨hD, hM, br, θ, hform, hθ⟩ := hrib hq hq1 hq2
  obtain ⟨_, _, hsphT, hsphQ, hQ, -, -, hsimp⟩ := hfus hq
    (fun h => absurd (hord ▸ dvd_mul_right _ _) h)
    (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
  obtain ⟨w₀, hw₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC.1
  have hmod : TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
      (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) θ) := by
    refine (hθ.quotient _).isModular_of_forall_simple ℂ fun X hX hmu => ?_
    obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hsimp X hX
    have hx0 : x = 0 := hzero hsphT hsphQ hw₀ (fun X Y => (hform w₀ hw₀ X Y).1) (hord ▸ hx) T
      hT (Simple.of_iso e.symm) (TensorCat.centralizer_of_iso e hmu)
    subst hx0
    obtain ⟨e₀⟩ := hunit T hT
    exact ⟨e ≪≫ (TensorIdeal.negligible ℂ
      (isTilting C (s ^ C.index)).FullSubcategory).quotientFunctor.mapIso e₀⟩
  exact ⟨hD, hM, br, θ, hform, hQ, hsphQ, hmod, fun D hD' a b c =>
    hmod.fusionCoeff_eq_finsum ℂ D hD' a b c⟩

end Tilting
