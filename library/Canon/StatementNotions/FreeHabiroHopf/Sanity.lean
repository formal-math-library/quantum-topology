/-
Tests for the generating Habiro Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.QuotientImage
import Canon.Lemmas.FurtherTheory.HabiroHopf.Automorphisms
import Canon.Lemmas.FurtherTheory.HabiroHopf.CopairingProduct
import Canon.Lemmas.FurtherTheory.HabiroHopf.Equivalence
import Canon.Lemmas.FurtherTheory.HabiroHopf.PairValues
import Canon.Lemmas.StatementNotions.HabiroHopf.Orientation
import Canon.StatementNotions.FreeHabiroHopf

/-!
# Tests for the generating Habiro Hopf algebra

Every Habiro Hopf algebra is the image of the generating one under a braided monoidal functor, which
is unique up to monoidal isomorphism.  The values of the ten structure morphisms are given in the
pairs of elements of any group.

The generator has a ribbon morphism and a Hopf copairing with the properties of those of a BP Hopf
algebra, and two-sided integrals.  The functor to the free category on a factorizable, anomaly-free
BP Hopf algebra that takes it to the generator there is an equivalence.

The generating object carries other Habiro Hopf algebras, whose products differ.
-/

noncomputable section

open CategoryTheory MonoidalCategory PROB PROB.Presented
open scoped MonObj ComonObj HopfObj

namespace StatementNotions.FreeHabiroHopfSanity

open FreeHabiroHopfCat

/-- **The universal property**: every Habiro Hopf algebra is the image of the generating one under a
braided monoidal functor, any two of which are monoidally isomorphic. -/
theorem universal {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D] {Y : D}
    (A : HabiroHopfObj Y) :
    (∃ (Φ : FreeHabiroHopfCat ⥤ D) (_ : Φ.Braided) (e : Φ.obj gen ≅ Y),
        CarriesHabiro Φ e habiroHopfObj A) ∧
      ∀ (Φ Ψ : FreeHabiroHopfCat ⥤ D) [Φ.Braided] [Ψ.Braided] (e : Φ.obj gen ≅ Y)
        (e' : Ψ.obj gen ≅ Y), CarriesHabiro Φ e habiroHopfObj A →
          CarriesHabiro Ψ e' habiroHopfObj A → ∃ φ : Φ ≅ Ψ, NatTrans.IsMonoidal φ.hom := by
  refine ⟨⟨_, inferInstance, _, carriesHabiro_liftOfInterp A⟩, fun Φ Ψ _ _ e e' h h' => ?_⟩
  obtain ⟨φ, _⟩ := h.exists_iso
  obtain ⟨ψ, _⟩ := h'.exists_iso
  exact ⟨φ.symm ≪≫ ψ, inferInstanceAs (NatTrans.IsMonoidal (φ.inv ≫ ψ.hom))⟩

/-! ### Values in the pairs of elements of a group -/

section Pairs

variable (G : Type) [Group G] (x y z : G × G)

/-- The product composes the pairs `(k h k⁻¹, g)` and `(h, k)` to `(h, g k)`. -/
theorem mul_value : pairRel G (a := 2) (b := 1) habiroHopfObj.hopf.mul ((.unit, x), y) (.unit, z) ↔
    x.1 = y.2 * y.1 * y.2⁻¹ ∧ z = (y.1, x.2 * y.2) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  change ((λ_ _).hom ▷ _ ≫ CrossedSetRel.pairMul ≫ (λ_ _).inv).rel _ _ ↔ _
  simp
  constructor
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    simp
  · rintro ⟨rfl, rfl, rfl⟩
    simp

/-- The unit consists of the pairs `(h, 1)`. -/
theorem one_value : pairRel G (a := 0) (b := 1) habiroHopfObj.hopf.one .unit (.unit, x) ↔
    x.2 = 1 := by
  change (CrossedSetRel.pairOne ≫ (λ_ _).inv).rel _ _ ↔ _
  simp

/-- The coproduct divides the first entry. -/
theorem comul_value :
    pairRel G (a := 1) (b := 2) habiroHopfObj.hopf.comul (.unit, x) ((.unit, y), z) ↔
      z.2 = x.2 ∧ y.2 = x.2 * (CrossedSetRel.commutator z.1 x.2)⁻¹ ∧
        y.1 = CrossedSetRel.commutator z.1 x.2 * (x.1 * z.1⁻¹) *
          (CrossedSetRel.commutator z.1 x.2)⁻¹ := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  change ((λ_ _).hom ≫ CrossedSetRel.pairComul ≫ (λ_ _).inv ▷ _).rel _ _ ↔ _
  simp
  rintro rfl
  exact ⟨fun h => by cases h; simp, fun ⟨h, h'⟩ => by rw [h, h']⟩

/-- The counit holds at the pairs `(1, g)`. -/
theorem counit_value :
    pairRel G (a := 1) (b := 0) habiroHopfObj.hopf.counit (.unit, x) .unit ↔ x.1 = 1 := by
  change ((λ_ _).hom ≫ CrossedSetRel.pairCounit).rel _ _ ↔ _
  simp

/-- The antipode takes `(h, g)` to the pair of `g h⁻¹ g⁻¹` and `g h g⁻¹ h⁻¹ g⁻¹`. -/
theorem antipode_value :
    pairRel G (a := 1) (b := 1) habiroHopfObj.hopf.antipode (.unit, x) (.unit, y) ↔
      y = (x.2 * x.1⁻¹ * x.2⁻¹, x.2 * x.1 * x.2⁻¹ * x.1⁻¹ * x.2⁻¹) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((λ_ _).hom ≫ CrossedSetRel.pairAntipode ≫ (λ_ _).inv).rel _ _ ↔ _
  simp [CrossedSetRel.commutator]

/-- The inverse antipode is the converse relation. -/
theorem antipodeInv_value :
    pairRel G (a := 1) (b := 1) habiroHopfObj.antipodeInv (.unit, x) (.unit, y) ↔
      x = (y.2 * y.1⁻¹ * y.2⁻¹, y.2 * y.1 * y.2⁻¹ * y.1⁻¹ * y.2⁻¹) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((λ_ _).hom ≫ CrossedSetRel.pairAntipodeInv ≫ (λ_ _).inv).rel _ _ ↔ _
  simp [CrossedSetRel.commutator]

/-- The copairing. -/
theorem copairing_value :
    pairRel G (a := 0) (b := 2) habiroHopfObj.copairing .unit ((.unit, x), y) ↔
      x = (y.2 * y.1 * y.2⁻¹ * y.1⁻¹ * y.2⁻¹, y.2 * y.1⁻¹ * y.2⁻¹) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change (CrossedSetRel.pairCopairing ≫ (λ_ _).inv ▷ _).rel _ _ ↔ _
  simp
  exact ⟨fun h => by cases h; simp, fun ⟨h, h'⟩ => by rw [h, h']⟩

/-- The pairing. -/
theorem pairing_value :
    pairRel G (a := 2) (b := 0) habiroHopfObj.pairing ((.unit, x), y) .unit ↔
      y = (x.2 * x.1 * x.2⁻¹ * x.1⁻¹ * x.2⁻¹, x.2 * x.1⁻¹ * x.2⁻¹) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((λ_ _).hom ▷ _ ≫ pairPairing).rel _ _ ↔ _
  simp
  exact and_congr eq_comm eq_comm

/-- The ribbon element consists of the pairs `(h, h⁻¹)`. -/
theorem ribbon_value :
    pairRel G (a := 0) (b := 1) habiroHopfObj.ribbon .unit (.unit, x) ↔ x.2 = x.1⁻¹ := by
  rcases x with ⟨a, b⟩
  change ((CrossedSetRel.pairOne ≫ CrossedSetRel.pairRibbon.inv) ≫ (λ_ _).inv).rel _ _ ↔ _
  simp

/-- The inverse of the ribbon element consists of the pairs `(h, h)`. -/
theorem ribbonInv_value :
    pairRel G (a := 0) (b := 1) habiroHopfObj.ribbonInv .unit (.unit, x) ↔ x.2 = x.1 := by
  rcases x with ⟨a, b⟩
  change ((CrossedSetRel.pairOne ≫ CrossedSetRel.pairRibbon.hom) ≫ (λ_ _).inv).rel _ _ ↔ _
  simp

end Pairs

/-! ### Relations between the structure morphisms -/

/-- **The ribbon morphism** of the generator, multiplication by the inverse of the ribbon element,
is invertible, commutes with the antipode, has the same counit and passes through the product from
either factor. -/
theorem ribbon_morphism : letI := habiroHopfObj.hopf
    ∃ v : gen ≅ gen, η[gen] ≫ v.hom = habiroHopfObj.ribbonInv ∧
      η[gen] ≫ v.inv = habiroHopfObj.ribbon ∧ v.hom ≫ 𝒮[gen] = 𝒮[gen] ≫ v.hom ∧
      v.hom ≫ ε[gen] = ε[gen] ∧ v.hom ▷ gen ≫ μ[gen] = μ[gen] ≫ v.hom ∧
      gen ◁ v.hom ≫ μ[gen] = μ[gen] ≫ v.hom := by
  let := habiroHopfObj.hopf
  refine ⟨habiroHopfObj.ribbonIso, one_comp_mulL _, one_comp_mulL _,
    habiroHopfObj.ribbonIso_antipode, habiroHopfObj.ribbonIso_counit, mulL_whiskerRight_mul _, ?_⟩
  rw [HabiroHopfObj.ribbonIso_hom, HabiroHopfObj.mulL_ribbonInv, whiskerLeft_mulR_mul]

/-- **The copairing** of the generator is a Hopf copairing in the left leg as well, it is also made
from the inverse of the ribbon element, and the antipode can be on either leg and on both. -/
theorem copairing_relations : letI := habiroHopfObj.hopf
    habiroHopfObj.copairing ≫ Δ[gen] ▷ gen ≫ (α_ gen gen gen).hom =
        habiroHopfObj.copairing ≫
          ((ρ_ gen).inv ≫ gen ◁ habiroHopfObj.copairing ≫ (α_ gen gen gen).inv) ▷ gen ≫
            (α_ (gen ⊗ gen) gen gen).hom ≫ (α_ gen gen (gen ⊗ gen)).hom ≫ gen ◁ gen ◁ μ[gen] ∧
      habiroHopfObj.copairing ≫ ε[gen] ▷ gen ≫ (λ_ gen).hom = η[gen] ∧
      habiroHopfObj.copairing ≫ gen ◁ ε[gen] ≫ (ρ_ gen).hom = η[gen] ∧
      habiroHopfObj.copairing = habiroHopfObj.ribbonInv ≫ Δ[gen] ≫ gen ◁ 𝒮[gen] ≫
        (((λ_ gen).inv ≫ habiroHopfObj.ribbon ▷ gen ≫ μ[gen]) ⊗ₘ
          ((ρ_ gen).inv ≫ gen ◁ habiroHopfObj.ribbon ≫ μ[gen])) ∧
      habiroHopfObj.copairing ≫ 𝒮[gen] ▷ gen = habiroHopfObj.copairing ≫ gen ◁ 𝒮[gen] ∧
      habiroHopfObj.copairing ≫ (𝒮[gen] ⊗ₘ 𝒮[gen]) ≫ (β_ gen gen).hom = habiroHopfObj.copairing :=
  ⟨habiroHopfObj.comul_copairing, habiroHopfObj.copairing_counit_left,
    habiroHopfObj.copairing_counit_right, habiroHopfObj.copairing_eq_antipode,
    habiroHopfObj.copairing_antipode, habiroHopfObj.copairing_reversal⟩

/-- **The legs of the copairing** multiply to the square of the ribbon element, and with the
antipode on one leg to the square of its inverse. -/
theorem copairing_mul : letI := habiroHopfObj.hopf
    habiroHopfObj.copairing ≫ μ[gen] =
        (λ_ (𝟙_ FreeHabiroHopfCat)).inv ≫ (habiroHopfObj.ribbon ⊗ₘ habiroHopfObj.ribbon) ≫ μ[gen] ∧
      habiroHopfObj.copairing ≫ 𝒮[gen] ▷ gen ≫ μ[gen] =
        (λ_ (𝟙_ FreeHabiroHopfCat)).inv ≫
          (habiroHopfObj.ribbonInv ⊗ₘ habiroHopfObj.ribbonInv) ≫ μ[gen] :=
  ⟨habiroHopfObj.copairing_mul, habiroHopfObj.copairing_antipode_mul⟩

/-- **The monodromy** of the generator is invertible: its inverse is the monodromy of the copairing
with the antipode on one leg. -/
theorem exists_monodromy : letI := habiroHopfObj.hopf
    ∃ m : gen ⊗ gen ≅ gen ⊗ gen, m.hom = BPHopfObj.monodromy habiroHopfObj.copairing ∧
      m.inv = BPHopfObj.monodromy (habiroHopfObj.copairing ≫ gen ◁ 𝒮[gen]) :=
  ⟨HandleCalculus.BP.monodromyIso habiroHopfObj.toBP, rfl, rfl⟩

/-- **The integrals** of the generator: the form that multiplies by the ribbon element and pairs the
product with the ribbon element, and its value on the left leg of the copairing. -/
theorem exists_integrals : letI := habiroHopfObj.hopf
    ∃ (l : gen ⟶ 𝟙_ FreeHabiroHopfCat) (L : 𝟙_ FreeHabiroHopfCat ⟶ gen),
      l = ((ρ_ gen).inv ≫ gen ◁ habiroHopfObj.ribbon ≫ μ[gen]) ≫
          (ρ_ gen).inv ≫ gen ◁ habiroHopfObj.ribbon ≫ habiroHopfObj.pairing ∧
        L = habiroHopfObj.copairing ≫ l ▷ gen ≫ (λ_ gen).hom ∧
        Δ[gen] ≫ gen ◁ l ≫ (ρ_ gen).hom = l ≫ η[gen] ∧
        (λ_ gen).inv ≫ L ▷ gen ≫ μ[gen] = ε[gen] ≫ L ∧ L ≫ l = 𝟙 _ ∧ L ≫ 𝒮[gen] = L ∧
        𝒮[gen] ≫ l = l := by
  let := habiroHopfObj.hopf
  refine ⟨habiroHopfObj.integral, habiroHopfObj.cointegral, ?_, rfl, habiroHopfObj.comul_integral,
    habiroHopfObj.mulL_cointegral, habiroHopfObj.cointegral_integral,
    habiroHopfObj.cointegral_antipode, habiroHopfObj.antipode_integral⟩
  rw [HabiroHopfObj.integral, HabiroHopfObj.ribbonIso_inv, HabiroHopfObj.mulL_ribbon]
  rfl

/-- **The equivalence with the free category on a factorizable, anomaly-free BP Hopf algebra**: a
braided monoidal functor takes the generating Habiro Hopf algebra to the generator there. -/
theorem exists_equivalence : ∃ K : BPHopfObj FreeFactorizableBPHopfCat.gen,
    K.IsFactorizable ∧ K.IsAnomalyFree ∧
      FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K ∧
      ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
        habiroHopfObj.IsMappedToBP Γ K ∧ Γ.IsEquivalence := by
  obtain ⟨K, hf, hn, hK⟩ := FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj
  exact ⟨K, hf, hn, hK, exists_isEquivalence_isMappedToBP hf hn hK⟩

/-- **The generating object carries other Habiro Hopf algebras**: one whose copairing is crossed and
whose pairing is crossed back. -/
theorem exists_ne : ∃ A : HabiroHopfObj gen, A ≠ habiroHopfObj ∧
    A.copairing = habiroHopfObj.copairing ≫ (β_ gen gen).inv ∧
      A.pairing = (β_ gen gen).hom ≫ habiroHopfObj.pairing := by
  obtain ⟨A, h, -, -, -, -, -, h₇, h₈, -⟩ := HabiroHopfObj.exists_crossed exists_hasStructureMaps
  refine ⟨A, ?_, h₇, h₈⟩
  rintro rfl
  exact mul_not_comm (homMk_eq_iff.1 h.symm)

end StatementNotions.FreeHabiroHopfSanity

end
