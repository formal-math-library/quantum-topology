import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.LowerWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.StalkWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.BraidZeros
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ClosedConstantWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualSheaves
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.RankOneDual
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VarietyDuality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RationalWeights
import Canon.StatementNotions.WebsterWilliamson.Adic.Weights

/-!
# Tests of the weights of complexes

* The weights of a complex do not depend on the lattice. The upper bounds are those of its
  cohomology sheaves with coefficients in the algebraic closure, and the lower bounds are those of
  the cohomology sheaves of its Verdier dual on the charts.
* On a smooth variety, the dual of the complex itself decides on the lower bounds. On a closed
  subscheme of a smooth affine scheme, the dual for this embedding decides.
* A shift raises the weights, and a half Tate twist lowers them.
* Constant sheaves on smooth closed substacks are pure. On the union of two lines they are not, and
  some sums of shifts of them are not.
-/

namespace WebsterWilliamson.Adic.Weights.Sanity

open CategoryTheory Limits DerivedCategory MvPolynomial Opposite QuotientStack
open StatementNotions.WebsterWilliamson FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {a b v : ℤ}

section

variable {S : QuotientStack k} [S.IsAlgebraic] {L : (constructibleComplex S F E).FullSubcategory}
  {K : RationalComplex S F E}

instance : (HasWeightLE v : ObjectProperty (RationalComplex S F E)).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

/-- Two lattices of direct summands have cohomology sheaves with the same weights. -/
theorem hasPointwiseWeights_of_retract {S' : QuotientStack k}
    {X : (Weil.latticeComplex S F E).FullSubcategory}
    (r : Retract ((toWeilRational S F E).obj ((ofLattice S F E).obj L))
      ((Weil.ofLattice S F E).obj X))
    (G : Plus (WeilSystem S F (IntegerRing E)) ⥤ WeilSystem S' F (IntegerRing E)) [G.Additive]
    {U : Set ℤ} (h : HasPointwiseWeights (G.obj X.obj) U) (hU : U.Nonempty) :
    HasPointwiseWeights (G.obj ((adicι S F E).mapDerivedPlus.obj L.obj)) U :=
  Weil.hasPointwiseWeights_of_retract (L := (toWeilLattice S F E).obj L)
    ((Retract.ofIso ((ofLatticeWeilIso S F).symm.app L)).trans r) G h hU

/-- The weights of a complex are those of the cohomology sheaves of a lattice. They do not depend on
the lattice, and they are those of the complex of Weil systems. -/
theorem hasWeightLE_tfae : List.TFAE [HasWeightLE v ((ofLattice S F E).obj L),
    Weil.HasWeightLE v ((toWeilRational S F E).obj ((ofLattice S F E).obj L)),
    ∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L.obj).obj (Set.Iic (v + j))] := by
  tfae_have 1 → 2 := hasWeightLE_toWeilRational
  tfae_have 2 → 3 := fun ⟨_, ⟨X, hX, ⟨e⟩⟩, ⟨r⟩⟩ j ↦ (hasPointwiseWeights_of_retract
    (r.trans (.ofIso e.symm)) (Plus.homologyFunctor _ j) (hX j) Set.nonempty_Iic).of_iso
      (((adicι S F E).mapDerivedPlusHomologyIso j).symm.app L.obj)
  tfae_have 3 → 1 := fun h ↦ hasLattice_iff.2 ⟨L, h, ⟨.refl _⟩⟩
  tfae_finish

/-- A complex has weights at most `v` if and only if its cohomology sheaf in degree `j` has a finite
filtration whose quotients are pointwise pure of weights at most `v + j`, for every `j`. These are
sheaves with coefficients in the algebraic closure of the `ℓ`-adic numbers, as in the source. -/
theorem hasWeightLE_iff_hasFiniteFiltration : HasWeightLE v K ↔
    ∀ j, HasFiniteFiltration (IsPureIn (Set.Iic (v + j))) ((cohomologySheaf S F E j).obj K) :=
  Adic.hasWeightLE_iff_hasFiniteFiltration

/-- The pointwise weights are those of the eigenvalues of Frobenius on the stalks, if the cohomology
sheaves are mixed. -/
theorem hasWeightLE_iff_hasStalkWeights : HasWeightLE v K ↔
    ∀ j, HasFiniteFiltration (IsPureIn Set.univ) ((cohomologySheaf S F E j).obj K) ∧
      ((cohomologySheaf S F E j).obj K).HasStalkWeights (Set.Iic (v + j)) := by
  simp_rw [← RationalSheaf.hasPointwiseWeights_iff_hasFiniteFiltration Set.univ_nonempty]
  exact Adic.hasWeightLE_iff_hasStalkWeights

instance : (HasWeightGE v : ObjectProperty (RationalComplex S F E)).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.retractClosure _).IsStableUnderRetracts

/-- The lower bounds do not depend on the lattice either. They are upper bounds for the weights of
the cohomology sheaves of the Verdier dual of the lattice on all charts. -/
theorem hasWeightGE_iff_verdierDual : HasWeightGE v ((ofLattice S F E).obj L) ↔
    ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
      (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
        HasPointwiseWeights ((verdierDual F E hx j).obj (op L.obj)) (Set.Iic (-v + j)) :=
  hasWeightGE_ofLattice_iff

/-- A complex has weights at least `v` if and only if the cohomology sheaf in degree `j` of its
Verdier dual on every chart has a finite filtration, whose quotients are pointwise pure of weights
at most `-v + j`. These are sheaves with coefficients in the algebraic closure. -/
theorem hasWeightGE_iff_hasFiniteFiltration : HasWeightGE v K ↔
    ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.Smooth k B] (I : Ideal B)
      (x : S.Points (B ⧸ I)) (hx : IsSmooth x) (j : ℤ),
        HasFiniteFiltration (IsPureIn (Set.Iic (-v + j))) ((dualSheaf F E hx j).obj K).unop :=
  Adic.hasWeightGE_iff_hasFiniteFiltration

/-- **Weights and duality.** On the quotient of a smooth variety by a group, a complex has weights
at least `v` if and only if the dual `RHom(K, Λ)` of the underlying complex `K` on the variety has
weights at most `-v`. -/
theorem hasWeightGE_iff_extSystem (hS : S.HasSmoothSpace) : HasWeightGE v ((ofLattice S F E).obj L) ↔
    ∀ j, HasPointwiseWeights (((extSystem S.spaceStack F E j).obj
      (op ((forgetGroup S F E).obj L).obj)).obj ((Plus.singleFunctor _ 0).obj (constantSheaf _ F E)))
        (Set.Iic (-v + j)) :=
  hasWeightGE_ofLattice_iff_forgetGroup hS

/-- The lower bounds are those of the underlying complex on the variety. -/
theorem hasWeightGE_forget_iff :
    HasWeightGE v ((complexInverseImage F S.isSmooth_fromSpace E).obj K) ↔ HasWeightGE v K :=
  Adic.hasWeightGE_forget_iff

/-- On a smooth stack, a lower bound for the complex of Weil systems is one for the complex. -/
theorem hasWeightGE_of_weil [Fact S.HasSmoothSpace]
    (h : Weil.HasWeightGE v ((toWeilRational S F E).obj K)) : HasWeightGE v K :=
  hasWeightGE_of_toWeilRational h

/-- A bound for the weights stays one if it is weakened. -/
theorem hasWeight_mono (h : a ≤ b) :
    (HasWeightLE a K → HasWeightLE b K) ∧ (HasWeightGE b K → HasWeightGE a K) :=
  ⟨fun ⟨_, ⟨X, hX, e⟩, r⟩ ↦ ⟨_, ⟨X, fun j ↦ (hX j).mono (Set.Iic_subset_Iic.2 (by lia)), e⟩, r⟩,
    fun ⟨_, ⟨X, hX, e⟩, r⟩ ↦ ⟨_, ⟨X, fun B _ _ _ I x hx j ↦
      (hX B I x hx j).mono (Set.Iic_subset_Iic.2 (by lia)), e⟩, r⟩⟩

/-- A shift adds to the weights, and a half Tate twist subtracts from them. -/
theorem hasWeight_twist (r : SquareRoot E k) (d : ℤ) :
    (HasWeightLE v K →
      HasWeightLE (v + d) (K⟦d⟧) ∧ HasWeightLE (v - d) ((halfTwist S F r d).obj K)) ∧
    (HasWeightGE v K →
      HasWeightGE (v + d) (K⟦d⟧) ∧ HasWeightGE (v - d) ((halfTwist S F r d).obj K)) :=
  ⟨fun h ↦ ⟨(hasWeight_shift d).1 h, (hasWeight_halfTwist r d).1 h⟩,
    fun h ↦ ⟨(hasWeight_shift d).2 h, (hasWeight_halfTwist r d).2 h⟩⟩

/-- Shifted by `d`, a constant sheaf of rank one on a smooth closed substack is pure. Its weight is
that of the Frobenius automorphism plus `d`. -/
theorem isPure_closedConstant {Z : Set (SemiInvariant S)} (hZ : HasSmoothZeros Z) (hZ' : Z.Finite)
    {u : (IntegerRing E)ˣ} (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) (d : ℤ) :
    IsPure (v + d) (((ofLattice S F E).obj ⟨_, constructibleComplex_constant u Z⟩)⟦d⟧) := by
  let L : (constructibleComplex S F E).FullSubcategory := ⟨_, constructibleComplex_constant u Z⟩
  refine (IsPure _).prop_of_iso (((ofLattice S F E).commShiftIso d).app L)
    ⟨(hasWeightLE_tfae.out 0 2).2 fun j ↦ ?_, hasWeightGE_ofLattice_iff_hasChartWeights.2
      (hasChartWeights_closedConstant hu d hZ)⟩
  exact hasPointwiseWeights_closedConstant hu d hZ' fun hj ↦ by simp [hj]

end

section RankOne

variable {S : QuotientStack k} [S.IsAlgebraic] {A : Type} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] [Nontrivial A] {x : S.Points A} (hx : IsSmooth x) {u : (IntegerRing E)ˣ}

include hx

/-- On a stack that is not empty, a constant sheaf of rank one has weights at most `b` if and only
if the Frobenius automorphism has such a weight. -/
theorem hasWeightLE_rankOneSheaf_iff : HasWeightLE b (rankOneSheaf S F u) ↔
    ∃ v ≤ b, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  have h₀ := (hasWeightLE_tfae (v := b) (L := ⟨_, constructibleComplex_rankOneSystem S F u⟩)).out 0 2
  refine h₀.trans ⟨fun h ↦ exists_isWeilNumber_of_rankOneSystem (F := F) hx (A := Set.Iic b) ?_,
    fun ⟨v, hv, hu⟩ j ↦
      hasPointwiseWeights_homology_rankOneSystem hu fun hj ↦ by simpa [hj] using hv⟩
  simpa using (h 0).of_iso ((adicι S F E).mapIso
    ((singleFunctorCompHomologyFunctorIso _ 0).symm.app (rankOneSystem S F u)))

/-- On a smooth stack that is not empty, a constant sheaf of rank one has weights at least `b` if
and only if the Frobenius automorphism has such a weight. -/
theorem hasWeightGE_rankOneSheaf_iff (hS : S.HasSmoothSpace) : HasWeightGE b (rankOneSheaf S F u) ↔
    ∃ v ≥ b, IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u) := by
  constructor
  · intro h
    have : Algebra.Smooth k A := hS.smooth hx
    have hx' : IsSmooth (mapPoint (Ideal.Quotient.mkₐ k (⊥ : Ideal A)) x) := hx.mapPoint _
      (RingHom.Etale.of_bijective ((Ideal.Quotient.mk_bijective_iff_eq_bot ⊥).2 rfl)).formallyEtale
    obtain ⟨v, hv, hu⟩ := exists_isWeilNumber_of_verdierDual hx'
      (hasWeightGE_ofLattice_iff.1 h A ⊥ _ hx' 0)
    exact ⟨v, by simpa using hv, hu⟩
  · rintro ⟨v, hv, hu⟩
    have h := (isPure_closedConstant (F := F) (hasSmoothZeros_empty hS) Set.finite_empty hu 0).2
    rw [add_zero] at h
    exact (hasWeight_mono hv).2 ((HasWeightGE v).prop_of_iso ((shiftFunctorZero _ ℤ).app _ ≪≫
      (ofLattice S F E).mapIso (ObjectProperty.isoMk _ ((Plus.singleFunctor _ 0).mapIso
        (closedConstantEmptyIso S F u)))) h)

/-- Duality. On a smooth stack of dimension `d`, the dual of the constant sheaf of rank one for a
unit `u` is the constant sheaf for `u⁻¹`, shifted by `2 * d` and twisted by `d`. The first one has
weights at least `v` if and only if the second one has weights at most `-v`. -/
theorem hasWeightGE_iff_dual (hS : S.HasSmoothSpace) (r : SquareRoot E k) (d : ℤ) :
    HasWeightGE v (rankOneSheaf S F u) ↔
      HasWeightLE (-v) ((twistShift S F r (2 * d)).obj (rankOneSheaf _ F u⁻¹)) := by
  let K := AlgebraicClosure (FractionRing (IntegerRing E))
  obtain ⟨hq, hr⟩ := pos_and_algebraMap_sq_eq K r.2
  obtain ⟨i⟩ := nonempty_twist_rankOneSheaf_iso (S := S) (F := F)
    (v := r.1 ^ (-(2 * d))) (u := u⁻¹) rfl (G := sheafTwist _ F r (2 * d)) rfl
    (T := latticeTwist _ F r (2 * d)) rfl (H := halfTwist _ F r (2 * d)) rfl
  have h₁ (x : ℤ) : IsWeilNumber (Nat.card k) x
      (algebraMap (IntegerRing E) K (r.1 ^ (-(2 * d)) * u⁻¹ : (IntegerRing E)ˣ)) ↔
        IsWeilNumber (Nat.card k) (-(2 * d) - x) (algebraMap (IntegerRing E) K u) := by
    rw [← isWeilNumber_zpow_mul_inv_iff hq hr, Units.val_mul, map_mul, algebraMap_units_zpow,
      ← zpow_neg_one u, algebraMap_units_zpow, zpow_neg_one]
  have h₂ (L : RationalComplex S F E) :
      HasWeightLE (-v) (L⟦2 * d⟧) ↔ HasWeightLE (-v - 2 * d) L :=
    ⟨fun h ↦ (HasWeightLE _).prop_of_iso (shiftShiftNeg L (2 * d))
      ((hasWeight_shift (-(2 * d))).1 h),
      fun h ↦ by simpa using (hasWeight_shift (2 * d)).1 h⟩
  rw [hasWeightGE_rankOneSheaf_iff hx hS]
  refine Iff.trans ?_ (((h₂ _).trans (((HasWeightLE _).prop_iff_of_iso i).trans
    (hasWeightLE_rankOneSheaf_iff hx))).symm)
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-(2 * d) - x, by lia, (h₁ _).2 (by simpa using h)⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨-(2 * d) - x, by lia, (h₁ x).1 h⟩⟩

end RankOne

section Embedding

variable {B : Type} [CommRing B] [Algebra k B] [Algebra.Smooth k B] {I : Ideal B}

/-- On a closed subscheme of a smooth affine scheme, the Verdier dual for this embedding decides on
the lower bounds. -/
theorem hasWeightGE_iff_identityPoint
    {L : (constructibleComplex (affineStack k (B ⧸ I)) F E).FullSubcategory} :
    HasWeightGE v ((ofLattice _ F E).obj L) ↔ ∀ j, HasPointwiseWeights
      ((verdierDual F E isSmooth_identityPoint j).obj (op L.obj)) (Set.Iic (-v + j)) :=
  hasWeightGE_ofLattice_iff_identityPoint

/-- On the curve `x y = 0` in the plane, the constant sheaf of rank one and weight `v` has weights
at least `v - 1` only. -/
theorem hasWeightGE_axes_iff {u : (IntegerRing E)ˣ} (hu : IsWeilNumber (Nat.card k) v
      (algebraMap (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) u)) :
    HasWeightGE b (rankOneSheaf (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) F u) ↔
      b ≤ v - 1 :=
  hasWeightGE_rankOneSheaf_axes_iff hu

/-- So it is not pure of any weight. -/
theorem not_isPure_axes {u : (IntegerRing E)ˣ} :
    ¬ IsPure b (rankOneSheaf (affineStack k (MvPolynomial (Fin 2) k ⧸ axesIdeal k)) F u) := by
  intro h
  have : Nontrivial (MvPolynomial (Fin 2) k ⧸ axesIdeal k) := Ideal.Quotient.nontrivial_iff.2
    (Ideal.span_singleton_ne_top fun h ↦ X_prime.not_isUnit (isUnit_of_mul_isUnit_left h))
  obtain ⟨v, hv, hu⟩ := (hasWeightLE_rankOneSheaf_iff isSmooth_identityPoint).1 h.1
  have := (hasWeightGE_axes_iff hu).1 h.2
  lia

end Embedding

section Strata

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {S : Finset (Fin w.length)} (r : SquareRoot E k)

/-- Let `r` be a square root of the number of elements of the finite field. The constant sheaf on
the closure of a stratum on which the Frobenius automorphism acts by `r ^ v` has the weight `v`, and
a shift adds to the weight. -/
theorem hasWeight_stratum_iff :
    let K := (ofLattice _ F E).obj
      ⟨_, constructibleComplex_constant (r.1 ^ v) (braidStack.letter w k '' S)⟩
    (HasWeightLE b (K⟦a⟧) ↔ v + a ≤ b) ∧ (HasWeightGE b (K⟦a⟧) ↔ b ≤ v + a) := by
  intro K
  have hK : IsPure (v + a) (K⟦a⟧) := isPure_closedConstant (hasSmoothZeros_letter _)
    (S.finite_toSet.image _) (isWeilNumber_algebraMap_zpow _ r.2 v) a
  have key {c d : ℤ} (hc : HasWeightGE c (K⟦a⟧)) (hd : HasWeightLE d (K⟦a⟧)) : c ≤ d := by
    obtain ⟨q, hq⟩ : ∃ q : (IntegerRing E)ˣ, (q : IntegerRing E) = Nat.card k :=
      ⟨Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom (isUnit_natCard k ℓ).unit, by simp⟩
    have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
    have h : IsPerverse (K⟦(w.length * (n + 2) + n - S.card : ℤ)⟧) := isPerverse_shift_ofLattice
      (nonempty_singleFunctor_iso (.refl _)) (perverseDegrees_constant hq S (r.1 ^ v))
    exact le_of_hasWeightGE (fun h ↦ not_isZero_stratumSheaf _ S
      (IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ a) K h))
        (IsPerverse.prop_of_iso ((shiftFunctorAdd' _ a _ _ (add_sub_cancel a _)).app K) h) hc hd
  exact ⟨⟨fun h ↦ key hK.2 h, fun h ↦ (hasWeight_mono h).1 hK.1⟩,
    ⟨fun h ↦ key h hK.1, fun h ↦ (hasWeight_mono h).2 hK.2⟩⟩

/-- It is pure of this weight only. -/
theorem isPure_stratum_iff : IsPure b (((ofLattice _ F E).obj
    ⟨_, constructibleComplex_constant (r.1 ^ v) (braidStack.letter w k '' S)⟩)⟦a⟧) ↔ b = v + a :=
  (and_congr (hasWeight_stratum_iff r).1 (hasWeight_stratum_iff r).2).trans
    ⟨fun h ↦ h.2.antisymm h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The sum of two shifts of it is pure only if the shifts are the same. -/
theorem eq_of_isPure_biprod {c : ℤ} :
    let K := (ofLattice _ F E).obj
      ⟨_, constructibleComplex_constant (r.1 ^ v) (braidStack.letter w k '' S)⟩
    IsPure b (K⟦a⟧ ⊞ K⟦c⟧) → a = c := by
  intro K h
  have h₁ : IsPure b (K⟦a⟧) := ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h.1,
    ObjectProperty.IsStableUnderRetracts.of_biprod_left _ h.2⟩
  have h₂ : IsPure b (K⟦c⟧) := ⟨ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h.1,
    ObjectProperty.IsStableUnderRetracts.of_biprod_right _ h.2⟩
  exact add_left_cancel (((isPure_stratum_iff r).1 h₁).symm.trans ((isPure_stratum_iff r).1 h₂))

end Strata

end WebsterWilliamson.Adic.Weights.Sanity
