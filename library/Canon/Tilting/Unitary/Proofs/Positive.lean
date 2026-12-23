/-
Positive Hermitian forms on the morphisms of the category of a quantum group: proof.
-/
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Tilting.PositiveStar
import Canon.Tilting.Unitary.Statements

/-!
# Positive Hermitian forms on the morphisms of a quantum group category: proof

The proof of `Tilting.exists_dagger_forms_positive`.  The work is in

* `Canon.Lemmas.Tilting.QuantumGroupFusion`: the negligible morphisms form a tensor ideal with
  semisimple quotient;
* `Canon.Lemmas.Tilting.LowRank.FrobeniusPerron`: at `q = exp(πi/(dκ))` the quantum dimensions of
  its simple objects are positive;
* `Canon.Lemmas.TensorCat.PositiveStar`, `Canon.Lemmas.Tilting.PositiveStar`: a dagger with
  positive trace forms from the semisimplicity and the positivity of the dimensions.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- A conjugate-linear involution of a quotient of a pivotal category with trace forms that
are Hermitian and positive definite on representatives is a dagger with such forms for the trace
of the quotient. -/
theorem exists_daggerCategory_quotient {D : Type*} [Category D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RightRigidCategory D]
    [PivotalCategoryB D] (N : TensorIdeal ℂ D) (tr : ∀ X : D, (X ⟶ X) → ℂ)
    (htr : ∀ (X : D) (e : X ⟶ X), PivotalCategoryB.rightTrace e = tr X e • 𝟙 (𝟙_ D))
    (st : ∀ ⦃X Y : N.Quotient⦄, (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X))
    (h1 : ∀ ⦃X Y : N.Quotient⦄ (f : X ⟶ Y), st (st f) = f)
    (h2 : ∀ ⦃X Y Z : N.Quotient⦄ (f : X ⟶ Y) (g : Y ⟶ Z), st (f ≫ g) = st g ≫ st f)
    (h3 : ∀ ⦃X Y : D⦄ (f : X ⟶ Y) (f' : Y ⟶ X),
      N.quotientFunctor.map f' = st (N.quotientFunctor.map f) →
      (∀ (h : X ⟶ Y) (h' : Y ⟶ X), N.quotientFunctor.map h' = st (N.quotientFunctor.map h) →
        conj (tr X (f ≫ h')) = tr X (h ≫ f')) ∧
      (N.quotientFunctor.map f ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr X (f ≫ f') = r)) :
    ∃ _ : TensorCat.DaggerCategory N.Quotient, ∀ X Y : N.Quotient,
      (∀ f h : X ⟶ Y, ∃ a : ℂ,
        PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger h) = a • 𝟙 _ ∧
        PivotalCategoryB.rightTrace (h ≫ TensorCat.DaggerCategory.dagger f) =
          starRingEnd ℂ a • 𝟙 _) ∧
      ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
        PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger f) = (r : ℂ) • 𝟙 _ := by
  refine ⟨⟨fun {X Y} => @st X Y, fun f g => h2 f g, fun f => h1 f⟩, fun X Y => ?_⟩
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  have hmap : ∀ {A : D} (e : A ⟶ A),
      PivotalCategoryB.rightTrace (N.quotientFunctor.map e) = tr A e • 𝟙 _ := fun e => by
    rw [← N.quotientFunctor_map_rightTrace, htr, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun f h => ?_, fun f hf => ?_⟩
  · obtain ⟨f₀, rfl⟩ := N.quotientFunctor_map_surjective X Y f
    obtain ⟨h₀, rfl⟩ := N.quotientFunctor_map_surjective X Y h
    obtain ⟨f', hf'⟩ := N.quotientFunctor_map_surjective Y X (st (N.quotientFunctor.map f₀))
    obtain ⟨h', hh'⟩ := N.quotientFunctor_map_surjective Y X (st (N.quotientFunctor.map h₀))
    refine ⟨tr X (f₀ ≫ h'), ?_, ?_⟩
    · change PivotalCategoryB.rightTrace (N.quotientFunctor.map f₀ ≫ st _) = _
      rw [← hh', ← Functor.map_comp, hmap]
    · change PivotalCategoryB.rightTrace (N.quotientFunctor.map h₀ ≫ st _) = _
      rw [← hf', ← Functor.map_comp, hmap, ← (h3 f₀ f' hf').1 h₀ h' hh']
  · obtain ⟨f₀, rfl⟩ := N.quotientFunctor_map_surjective X Y f
    obtain ⟨f', hf'⟩ := N.quotientFunctor_map_surjective Y X (st (N.quotientFunctor.map f₀))
    obtain ⟨r, hr, e⟩ := (h3 f₀ f' hf').2 hf
    refine ⟨r, hr, ?_⟩
    change PivotalCategoryB.rightTrace (N.quotientFunctor.map f₀ ≫ st _) = _
    rw [← hf', ← Functor.map_comp, hmap, e]

/-- The quotient of any class of modules equal to the tilting modules by any tensor ideal made
of their negligible morphisms has a dagger whose quantum trace forms are Hermitian and positive
definite. -/
theorem exists_positiveStar_quotient (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))))
    [P.IsMonoidal] (hP : P = quantumGroupCategory.tilting C (s ^ C.index))
    (J : TensorIdeal ℂ P.FullSubcategory)
    (hJ : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y), f ∈ J.hom X Y ↔ ∀ g : Y ⟶ X,
      Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho) (f ≫ g).hom.1 = 0) :
    ∃ st : ∀ ⦃X Y : J.Quotient⦄, (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X),
      (∀ ⦃X Y : J.Quotient⦄ (f : X ⟶ Y), st (st f) = f) ∧
      (∀ ⦃X Y Z : J.Quotient⦄ (f : X ⟶ Y) (g : Y ⟶ Z), st (f ≫ g) = st g ≫ st f) ∧
      ∀ ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y) (f' : Y ⟶ X),
        J.quotientFunctor.map f' = st (J.quotientFunctor.map f) →
        (∀ (h : X ⟶ Y) (h' : Y ⟶ X), J.quotientFunctor.map h' = st (J.quotientFunctor.map h) →
          conj (Hopf.quantumTraceB X.obj.ρ
              (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho)
              (f ≫ h').hom.1) =
            Hopf.quantumTraceB X.obj.ρ
              (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho)
              (h ≫ f').hom.1) ∧
        (J.quotientFunctor.map f ≠ 0 → ∃ r : ℝ, 0 < r ∧ Hopf.quantumTraceB X.obj.ρ
          (RestrictedUq.K (RootDatum.rootLattice C) ℂ (s ^ C.index) C.twoRho)
          (f ≫ f').hom.1 = r) := by
  subst hP
  obtain rfl : J = quantumGroupCategory.negligible C (s ^ C.index) :=
    TensorIdeal.ext' fun X Y => by
      ext f
      exact (hJ X Y f).trans
        (quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero C (s ^ C.index)
          hC.1 f).symm
  obtain ⟨st, h1, h2, h3, h4⟩ := quantumGroupCategory.exists_positiveStar C hC hκ hs
  exact ⟨st, h1, h2, fun X Y f f' e => ⟨fun h h' e' => h3 f h f' h' e e', fun hf => h4 f f' e hf⟩⟩

set_option maxHeartbeats 400000 in
-- unification across the bundled category of the quantum group is expensive
/-- The Hermitian forms on the morphisms of `C(g, q, l)` at `q = exp(πi/l)` are positive definite
for some dagger.

Route: Wenzl cites that the quotient is semisimple, which is
`Tilting.quantumGroupCategory.isFusion_of_eq_exp`; he obtains the forms from Hermitian forms on the
tensor powers of a generating module, twisted by the R-matrix, and their positivity from Kashiwara's
bases along paths. Departure: these forms, bases and paths are not used. Since no compatibility of
the dagger with the tensor product is claimed, it is enough that the simple objects of the quotient
have positive quantum dimensions (`Tilting.quantumGroupCategory.isPositiveTwist`): the conjugate
transpose in decompositions into simple objects is such a dagger
(`CategoryTheory.Semisimple.exists_positiveStar`,
`Tilting.quantumGroupCategory.exists_positiveStar`). -/
theorem exists_dagger_forms_positive_proved (hC : C.IsSimple) (l : ℕ) (hd : C.lacingNumber ∣ l)
    (hl : C.dualCoxeterNumber ≤ l / C.lacingNumber) (q : ℂˣ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / l)) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C q M → isTilting C q Mᘁ))
      (_ : (isTilting C q).IsMonoidal),
      (∀ (X Y : (isTilting C q).FullSubcategory) (f : X ⟶ Y),
        f ∈ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).hom X Y ↔
          ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ h) = 0) ∧
      ∃ _ : TensorCat.DaggerCategory
          (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient,
        ∀ X Y : (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).Quotient,
          (∀ f h : X ⟶ Y, ∃ a : ℂ,
            PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger h) = a • 𝟙 _ ∧
            PivotalCategoryB.rightTrace (h ≫ TensorCat.DaggerCategory.dagger f) =
              starRingEnd ℂ a • 𝟙 _) ∧
          ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧
            PivotalCategoryB.rightTrace (f ≫ TensorCat.DaggerCategory.dagger f) =
              (r : ℂ) • 𝟙 _ := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have hdual : Fact (∀ M, isTilting C q M → isTilting C q Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C q hC.1 h⟩
  have hmon : (isTilting C q).IsMonoidal := isMonoidal_isTilting_of_isFiniteType C q hC.1
  have hsph : IsSpherical (isTilting C q).FullSubcategory := isSpherical_isTilting C q
  have hmem : ∀ (X Y : (isTilting C q).FullSubcategory) (f : X ⟶ Y),
      f ∈ (TensorIdeal.negligible ℂ (isTilting C q).FullSubcategory).hom X Y ↔
        ∀ h : Y ⟶ X, PivotalCategoryB.rightTrace (f ≫ h) = 0 := fun X Y f => by
    rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f]
    simp only [IsSpherical.leftTrace_eq_rightTrace]
  have htr : ∀ {X : (isTilting C q).FullSubcategory} (e : X ⟶ X),
      PivotalCategoryB.rightTrace e = Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) ℂ q C.twoRho) e.hom.1 • 𝟙 _ :=
    fun e => RestrictedUq.rightTrace_eq_smul ..
  refine ⟨hdual, hmon, hmem, ?_⟩
  obtain ⟨κ, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left κ hC.lacingNumber_pos] at hl
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℂˣ,
      (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)) ∧
        s ^ C.index = q := by
    refine ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul, hq]
    congr 1
    have : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
    have := hC.lacingNumber_pos
    field_simp
    push_cast
    ring
  obtain ⟨st, h1, h2, h3⟩ := exists_positiveStar_quotient C hC hl hs _
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C _ hC.1).symm
    (TensorIdeal.negligible ℂ (isTilting C (s ^ C.index)).FullSubcategory) fun X Y f => by
      refine (hmem X Y f).trans (forall_congr' fun g => ?_)
      rw [htr]
      exact ⟨fun h => TensorCat.smul_id_injective ℂ
        (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C _ (isTilting C _))
        (h.trans (zero_smul ℂ _).symm), fun h => by rw [h, zero_smul]⟩
  exact exists_daggerCategory_quotient _ _ (fun _ e => htr e) st h1 h2 h3

end Tilting
