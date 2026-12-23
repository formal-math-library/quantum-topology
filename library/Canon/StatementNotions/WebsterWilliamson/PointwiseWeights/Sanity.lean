import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.NoWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.QuadraticWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.WeilRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SpectrumStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumWeights
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Tests of the pointwise weights of Weil sheaves

* On an affine variety, a sheaf is pointwise pure if the eigenvalues of `F_(q ^ n)^*` on the stalks
  at the points with coordinates in the field with `q ^ n` elements have the right weights.
* The weights of direct sums and of extensions.
* The weights of constant sheaves of rank one on a stack and on a stratum.
* The weight of the first cohomology group of an elliptic curve.
* Constant sheaves that are not mixed.
-/

namespace WebsterWilliamson.PointwiseWeights.Sanity

open CategoryTheory DerivedCategory Limits QuotientStack Weil StatementNotions.WebsterWilliamson

noncomputable section

section Points

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

open WebsterWilliamson.spectrum

/-- A constructible `ℓ`-adic sheaf on an affine variety is pointwise pure of weight `u`, if and only
if at every point with coordinates in the field with `q ^ n` elements, the eigenvalues of
`F_(q ^ n)^*` on the stalk have the weight `u`. -/
theorem isPointwisePure_spectrum_iff {O : Type} [CommRing O] [IsDomain O] [CharZero O] {ℓ : ℕ}
    {V : WeilSystem (spectrum k A) F O} (hV : Weil.IsConstructible ℓ V.obj.a) {u : ℤ} :
    IsPointwisePure V u ↔ ∀ (e : A →ₐ[k] F) (n : ℕ), n ≠ 0 → (∀ a, e a ^ Nat.card k ^ n = e a) →
      ∃ f : frobeniusPoint^[n] (affinePoint F e).toPoint ≅ (affinePoint F e).toPoint,
        ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
          (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) (pointFrobenius V f).hom) α →
            IsWeilNumber (Nat.card k ^ n) u α := by
  refine ⟨fun h e n hn he ↦ ?_, fun h P n f hn α hα ↦ ?_⟩
  · obtain ⟨f⟩ := nonempty_iterate_affinePoint_iso he
    exact ⟨f, h _ n f hn⟩
  · obtain ⟨f', hf'⟩ := h (coordinates P) n hn (coordinates_pow f)
    obtain ⟨π⟩ := nonempty_hom_affinePoint P
    obtain ⟨i⟩ := nonempty_frobeniusStalk_iso π (fun m ↦ (hV m.unop).2.1) f f'
    exact hf' α (((withEigenvalue α).prop_iff_of_iso i).2 hα)

end Points

section Extensions

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V W : WeilSystem S F O}
  {u : ℤ} {U : Set ℤ}

/-- A direct sum is pointwise pure if and only if the summands are pure of the same weight. -/
theorem isPointwisePure_biprod_iff :
    IsPointwisePure (V ⊞ W) u ↔ IsPointwisePure V u ∧ IsPointwisePure W u := by
  refine ⟨fun h ↦ ⟨fun P n f hn α hα ↦ ?_, fun P n f hn α hα ↦ ?_⟩, fun h P n f hn α hα ↦ ?_⟩
  · exact h P n f hn α (withEigenvalue_frobeniusStalk_of_mono f biprod.inl hα)
  · exact h P n f hn α (withEigenvalue_frobeniusStalk_of_mono f biprod.inr hα)
  · exact (withEigenvalue_frobeniusStalk_of_shortExact f
      (ShortComplex.Splitting.ofHasBinaryBiproduct V W).shortExact hα).elim
        (h.1 P n f hn α) (h.2 P n f hn α)

/-- The pointwise weights of a direct sum are those of the summands. -/
theorem hasPointwiseWeights_biprod_iff : HasPointwiseWeights (V ⊞ W) U ↔
    HasPointwiseWeights V U ∧ HasPointwiseWeights W U :=
  ⟨fun h ↦ ⟨h.of_mono biprod.inl, h.of_mono biprod.inr⟩, fun h ↦ hasPointwiseWeights_of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct V W).shortExact h.1 h.2⟩

/-- The pointwise weights of an extension are those of the subobject and of the quotient. -/
theorem hasPointwiseWeights_extension {T : ShortComplex (WeilSystem S F O)} (hT : T.ShortExact)
    (h₁ : HasPointwiseWeights T.X₁ U) (h₃ : HasPointwiseWeights T.X₃ U) :
    HasPointwiseWeights T.X₂ U :=
  hasPointwiseWeights_of_shortExact hT h₁ h₃

/-- A subobject has the pointwise weights of the sheaf. -/
theorem hasPointwiseWeights_subobject (hW : HasPointwiseWeights W U) (g : V ⟶ W) [Mono g] :
    HasPointwiseWeights V U :=
  hW.of_mono g

/-- The zero sheaf has no pointwise weights. -/
theorem hasPointwiseWeights_zero (hV : IsZero V) : HasPointwiseWeights V ∅ :=
  hasPointwiseWeights_of_isZero hV ∅

/-- Every eigenvalue on a stalk of a mixed sheaf has one of its pointwise weights. -/
theorem exists_isWeilNumber (hV : HasPointwiseWeights V U) {P : GeometricPoint S F} {n : ℕ}
    (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) (hn : n ≠ 0)
    {α : AlgebraicClosure (FractionRing O)} (hα : Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) (pointFrobenius V f).hom) α) :
    ∃ u ∈ U, IsWeilNumber (Nat.card k ^ n) u α :=
  hV.hasStalkWeights P n f hn α hα

end Extensions

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {U : Set ℤ}

local instance : IsAdicComplete (Ideal.span {(ℓ : IntegerRing E)})
    (ModuleCat.of (IntegerRing E) (IntegerRing E)) :=
  isAdicComplete_integerRing E (IntegerRing E)

section Constant

variable {S : QuotientStack k} {A : Type} [CommRing A] [Nontrivial A] [Algebra k A]
  [Algebra.FiniteType k A] {x : S.Points A} (hx : IsSmooth x)

include hx

/-- A constant sheaf of rank one on a stack that is not empty has the weights of the number. -/
theorem hasPointwiseWeights_rankOneSystem_iff {u : (IntegerRing E)ˣ} :
    HasPointwiseWeights (rankOneSystem S F u) U ↔ ∃ v ∈ U, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  constructor
  · intro h
    obtain ⟨e, n, hn, he⟩ := exists_algHom_pow_eq k F A
    obtain ⟨f⟩ := nonempty_iterate_atlasPoint_iso F hx e he
    obtain ⟨v, hv, h'⟩ :=
      h.hasStalkWeights _ n f hn _ ((withEigenvalue_rankOneSystem_iff u f).2 rfl)
    exact ⟨v, hv, isWeilNumber_of_pow hn h'⟩
  · rintro ⟨v, hv, h⟩
    refine HasStalkWeights.hasPointwiseWeights
      (hasStalkWeights_constantSystem _ fun α hα ↦ ⟨v, Set.mem_singleton v, ?_⟩) hv
    rwa [← hasEigenvalue_scalarAut_iff.1 hα]

/-- The constant sheaf of rank one where the Frobenius automorphism acts by the power `v` of a
square root of `q` has the weight `v`, and no other weight. -/
theorem hasPointwiseWeights_squareRoot_iff (r : SquareRoot E k) {v : ℤ} :
    HasPointwiseWeights (rankOneSystem S F (r.1 ^ v)) U ↔ v ∈ U := by
  have h := isWeilNumber_algebraMap_zpow (AlgebraicClosure (FractionRing (IntegerRing E))) r.2 v
  refine (hasPointwiseWeights_rankOneSystem_iff hx).trans
    ⟨fun ⟨v', hv', h'⟩ ↦ ?_, fun hv ↦ ⟨v, hv, h⟩⟩
  exact eq_of_isWeilNumber Finite.one_lt_card h' h ▸ hv'

/-- It is pointwise pure of this weight. -/
theorem isPointwisePure_squareRoot_iff (r : SquareRoot E k) {u v : ℤ} :
    IsPointwisePure (rankOneSystem S F (r.1 ^ v)) u ↔ u = v := by
  have h := hasPointwiseWeights_squareRoot_iff (F := F) (U := {u}) hx r (v := v)
  refine ⟨fun h' ↦ (h.1 ((isPointwisePure_iff.1 h').hasPointwiseWeights rfl)).symm, ?_⟩
  rintro rfl
  exact isPointwisePure_iff.2 (h.2 (Set.mem_singleton u)).hasStalkWeights

open Polynomial in
/-- The Frobenius automorphism of an elliptic curve over the field with `q` elements has the
characteristic polynomial `X ^ 2 - t * X + q` on the first cohomology group, with `t ^ 2 ≤ 4 * q`.
A constant sheaf with such a stalk is pointwise pure of weight one, and of no other weight. -/
theorem isPointwisePure_ellipticCurve_iff {t : ℤ} (ht : t ^ 2 ≤ 4 * Nat.card k)
    {φ : Aut (ModuleCat.of (IntegerRing E) (Fin 2 → IntegerRing E))}
    (hφ : φ.hom.hom.charpoly = X ^ 2 - C (t : IntegerRing E) * X + C (Nat.card k : IntegerRing E))
    {u : ℤ} : IsPointwisePure (constantSystem S F ((adicSystem ℓ).mapIso φ)) u ↔ u = 1 := by
  have : IsAdicComplete (Ideal.span {(ℓ : IntegerRing E)})
    (ModuleCat.of (IntegerRing E) (Fin 2 → IntegerRing E)) :=
      isAdicComplete_integerRing E (Fin 2 → IntegerRing E)
  have h₁ : IsPointwisePure (constantSystem S F ((adicSystem ℓ).mapIso φ)) 1 := by
    refine isPointwisePure_iff.2 (hasStalkWeights_constantSystem φ fun α hα ↦ ⟨1, rfl,
      isWeilNumber_of_sq_add_eq ?_ ht⟩)
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange, hφ] at hα
    simp [-Nat.card_eq_fintype_card] at hα
    linear_combination hα
  refine ⟨fun h ↦ ?_, fun hu ↦ hu ▸ h₁⟩
  obtain ⟨e, n, hn, he⟩ := exists_algHom_pow_eq k F A
  obtain ⟨f⟩ := nonempty_iterate_atlasPoint_iso F hx e he
  obtain ⟨i⟩ := nonempty_frobeniusStalk_constantSystem_iso (ℓ := ℓ) φ f
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (LinearMap.baseChange
    (AlgebraicClosure (FractionRing (IntegerRing E))) (φ ^ n).hom.hom)
  have hα' := ((withEigenvalue α).prop_iff_of_iso i).2 hα
  exact eq_of_isWeilNumber (Nat.one_lt_pow hn Finite.one_lt_card) (h _ n f hn α hα')
    (h₁ _ n f hn α hα')

variable (F ℓ)

/-- The constant sheaf where the Frobenius automorphism acts by the number `1 + √2` is not mixed. -/
theorem exists_not_hasPointwiseWeights :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), (u : IntegerRing E) ^ 2 = 2 * u + 1 ∧
        ¬ HasPointwiseWeights (rankOneSystem S F u) Set.univ := by
  obtain ⟨E, hE, u, hu⟩ := exists_unit_sq_eq ℓ
  refine ⟨E, hE, u, hu, fun h ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := (hasPointwiseWeights_rankOneSystem_iff hx).1 h
  have hu' := congr(algebraMap _ (AlgebraicClosure (FractionRing (IntegerRing E))) $hu)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at hu'
  exact not_isWeilNumber_of_sq_eq hu' _ _ hv

/-- All complex conjugates of an eigenvalue have to have the same absolute value. A root of the
polynomial `X ^ 4 - 2 * X ^ 3 - 2 * X + 1` has only two conjugates with the absolute value one. -/
theorem exists_not_isPointwisePure :
    ∃ (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (_ : FiniteDimensional ℚ_[ℓ] E)
      (u : (IntegerRing E)ˣ), (u : IntegerRing E) ^ 4 + 1 = 2 * u ^ 3 + 2 * u ∧
        ∀ v, ¬ IsPointwisePure (rankOneSystem S F u) v := by
  obtain ⟨E, hE, u, hu⟩ := exists_unit_pow_eq ℓ
  refine ⟨E, hE, u, hu, fun v h ↦ ?_⟩
  obtain ⟨v, -, hv⟩ := (hasPointwiseWeights_rankOneSystem_iff hx).1
    ((isPointwisePure_iff.1 h).hasPointwiseWeights (Set.mem_univ v))
  have hu' := congr(algebraMap _ (AlgebraicClosure (FractionRing (IntegerRing E))) $hu)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one] at hu'
  exact not_isWeilNumber_of_pow_eq hu' _ _ hv

end Constant

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (r : SquareRoot E k) {v : ℤ}

/-- The restriction to a stratum has the same weight. It has no weights outside the stratum. -/
theorem isPointwisePure_stratum_iff (J : Finset (Fin w.length)) {u : ℤ} :
    IsPointwisePure ((Plus.homologyFunctor _ 0).obj (Weil.stratumPart J false
      ((Plus.singleFunctor _ 0).obj (rankOneSystem (braidStack w k) F (r.1 ^ v))))) u ↔ u = v := by
  have h := isWeilNumber_algebraMap_zpow (AlgebraicClosure (FractionRing (IntegerRing E))) r.2 v
  have hφ : IsConstantOn ℓ J ((Plus.homologyFunctor _ 0).obj (Weil.stratumPart J false
      ((Plus.singleFunctor _ 0).obj (rankOneSystem (braidStack w k) F (r.1 ^ v)))))
        (scalarAut (ModuleCat.of (IntegerRing E) (IntegerRing E)) (r.1 ^ v)) :=
    ⟨inferInstanceAs (Module.Finite (IntegerRing E) (IntegerRing E)),
      inferInstanceAs (Module.Free (IntegerRing E) (IntegerRing E)), 𝟙 _, 𝟙 _, 0,
        (Category.comp_id _).trans (by rw [pow_zero, one_smul]),
        (Category.comp_id _).trans (by rw [pow_zero, one_smul])⟩
  refine isPointwisePure_iff.trans ((hasStalkWeights_iff_of_isConstantOn (NeZero.ne ℓ) hφ).trans
    ⟨fun h' ↦ ?_, fun hv α hα ↦ ?_⟩)
  · obtain ⟨_, rfl, hu⟩ := h' _ (hasEigenvalue_scalarAut_iff.2 rfl)
    exact eq_of_isWeilNumber Finite.one_lt_card hu h
  · rw [← hasEigenvalue_scalarAut_iff.1 hα]
    exact ⟨u, rfl, hv ▸ h⟩

end

end WebsterWilliamson.PointwiseWeights.Sanity
