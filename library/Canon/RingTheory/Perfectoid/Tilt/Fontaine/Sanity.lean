import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Filtration.Sanity
import Canon.RingTheory.Perfectoid.Tilt.Fontaine
import Canon.RingTheory.Perfectoid.Tilt.Units.Sanity
import Mathlib.FieldTheory.IsSepClosed

universe u v w

open PowerSeries

namespace Perfection

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] (I : Ideal O) [CharP (O ⧸ I) p]
  [IsAdicComplete I O]

/-- `x⁽ⁿ⁾ ∈ O` lifts the `n`-th coordinate `x_n ∈ O/𝔞`. -/
theorem mk_untiltCoeff (x : Perfection (O ⧸ I) p) (n : ℕ) :
    Ideal.Quotient.mk I (untiltCoeff p I n x) = Perfection.coeff (O ⧸ I) p n x :=
  congrArg (Perfection.coeff (O ⧸ I) p n) ((quotientMulEquiv p I).apply_symm_apply x)

/-- `(x⁽ⁿ⁺¹⁾)ᵖ = x⁽ⁿ⁾`: `(x⁽ⁿ⁾)_n` is a `p`-power compatible sequence of `O`. -/
theorem untiltCoeff_succ_pow (x : Perfection (O ⧸ I) p) (n : ℕ) :
    untiltCoeff p I (n + 1) x ^ p = untiltCoeff p I n x :=
  coeffMonoidHom_pow_p' ((quotientMulEquiv p I).symm x) n

/-- For `p` odd, `(−x)⁽ⁿ⁾ = −x⁽ⁿ⁾` (Brinon–Conrad, p. 53). -/
theorem untiltCoeff_neg (hp : Odd p) (x : Perfection (O ⧸ I) p) (n : ℕ) :
    untiltCoeff p I n (-x) = -untiltCoeff p I n x := by
  let y : Perfection O p := ⟨fun m => -untiltCoeff p I m x, fun m => by
    rw [hp.neg_pow, untiltCoeff_succ_pow]⟩
  have hy : quotientMulEquiv p I y = -x := Perfection.ext fun m => by
    change Ideal.Quotient.mk I (-untiltCoeff p I m x) = _
    rw [map_neg (Ideal.Quotient.mk I), map_neg (Perfection.coeff (O ⧸ I) p m), mk_untiltCoeff]
  rw [← hy]
  exact congrArg (coeffMonoidHom O p n) ((quotientMulEquiv p I).symm_apply_apply y)

/-- `x⁽⁰⁾` is Mathlib's Teichmüller map `R(O/𝔞) → O`. -/
theorem untiltCoeff_zero_apply (x : Perfection (O ⧸ I) p) :
    untiltCoeff p I 0 x = teichmuller p I x := by
  rw [untiltCoeff, MonoidHom.comp_apply]
  exact coeff_zero_symm_quotientMulEquiv (I := I) x

end Perfection

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [Fact (¬IsUnit (p : O))]
  {k : Type v} [Field k] [CharP k p] [PerfectRing k p] (j : k →+* ModP O p)

/-- The `0`-th coordinate of the image of `c ∈ k` in `R` is `j(c)`. -/
theorem coeff_zero_residueFieldEmbedding (c : k) :
    coeff 0 (residueFieldEmbedding p j c) = j c :=
  rfl

/-- The `n`-th coordinate of the image of `c ∈ k` is `j(c^{1/pⁿ})`. -/
theorem coeff_residueFieldEmbedding (c : k) (n : ℕ) :
    coeff n (residueFieldEmbedding p j c) = j ((frobeniusEquiv k p).symm^[n] c) :=
  rfl

/-- Evaluation of a power series sends `X` to the point of evaluation. -/
theorem powerSeriesEval_X {A : Type w} [CommRing A] (ι : A →+* PreTilt O p) (x : PreTilt O p)
    (hx : IsNilpotent (coeff 0 x)) : powerSeriesEval p ι x hx X = x :=
  Perfection.ext fun n => by
    let _ : UniformSpace A := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    exact (congrFun (coe_eval₂Hom (φ := (coeff n).comp ι) continuous_of_discreteTopology
      (IsNilpotent.isTopologicallyNilpotent <| IsNilpotent.of_pow (m := p ^ n) <|
        (Perfection.coeffMonoidHom_pow_p_pow_self x n).symm ▸ hx)) X).trans (eval₂_X _ _)

/-- Evaluation of a power series sends a constant `a` to `ι(a)`. -/
theorem powerSeriesEval_C {A : Type w} [CommRing A] (ι : A →+* PreTilt O p) (x : PreTilt O p)
    (hx : IsNilpotent (coeff 0 x)) (a : A) : powerSeriesEval p ι x hx (C a) = ι a :=
  Perfection.ext fun n => by
    let _ : UniformSpace A := ⊥
    let _ : UniformSpace (ModP O p) := ⊥
    exact (congrFun (coe_eval₂Hom (φ := (coeff n).comp ι) continuous_of_discreteTopology
      (IsNilpotent.isTopologicallyNilpotent <| IsNilpotent.of_pow (m := p ^ n) <|
        (Perfection.coeffMonoidHom_pow_p_pow_self x n).symm ▸ hx)) (C a)).trans (eval₂_C _ _ _)

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- For `𝔞 = pO` the coordinate `x⁽ⁿ⁾` is `PreTilt.untiltCoeff` of `Tilt.Units`. -/
theorem untiltCoeff_eq_untiltCoeff_span (n : ℕ) :
    untiltCoeff (O := O) p n = Perfection.untiltCoeff p (Ideal.span {(p : O)}) n :=
  rfl

/-- The unit `1 ∈ R` is not a compatible system of primitive `p`-power roots of unity. -/
theorem not_isCompatibleRootsOfUnity_one : ¬IsCompatibleRootsOfUnity p (1 : PreTilt O p) := by
  intro h
  have h2 := h.2
  rw [map_one] at h2
  have := h2.eq_orderOf
  rw [orderOf_one] at this
  exact (Fact.out : p.Prime).one_lt.ne' this

/-- Every coordinate `ε⁽ⁿ⁾` of `ε` is a primitive `pⁿ`-th root of unity. -/
theorem IsCompatibleRootsOfUnity.isPrimitiveRoot {ε : PreTilt O p}
    (h : IsCompatibleRootsOfUnity p ε) (n : ℕ) : IsPrimitiveRoot (untiltCoeff p n ε) (p ^ n) := by
  have e : ∀ i, untiltCoeff p i ε = Perfection.coeffMonoidHom O p i
      ((Perfection.quotientMulEquiv p (Ideal.span {(p : O)})).symm ε) := fun _ => rfl
  obtain ⟨h0, h1⟩ := h
  simp only [e] at h0 h1 ⊢
  cases n with
  | zero => rwa [pow_zero, IsPrimitiveRoot.one_right_iff]
  | succ m =>
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow ?_ ?_
    · rw [add_comm m 1, Perfection.coeffMonoidHom_pow_p_pow']
      exact h1.ne_one (Fact.out : p.Prime).one_lt
    · rw [Perfection.coeffMonoidHom_pow_p_pow_self, h0]

/-- `IsCompatibleRootsOfUnity` agrees with the Canon twin `PreTilt.IsCyclotomicGenerator`
(`nt-def-the-element-1-and-the-valuations-v-0-v-r`): `ε⁽⁰⁾ = 1` and `ε⁽¹⁾ ≠ 1`. -/
theorem isCompatibleRootsOfUnity_iff_isCyclotomicGenerator (ε : PreTilt O p) :
    IsCompatibleRootsOfUnity p ε ↔ IsCyclotomicGenerator p ε := by
  have h1 : untiltCoeff p 1 ε = untilt ((frobeniusEquiv (PreTilt O p) p).symm ε) := by
    conv_lhs => rw [← frobeniusEquiv_symm_pow_p (PreTilt O p) p ε]
    rw [map_pow, PreTiltUnitsSanity.untiltCoeff_succ_pow, PreTiltUnitsSanity.untiltCoeff_zero]
  unfold IsCompatibleRootsOfUnity IsCyclotomicGenerator
  rw [← h1, ← PreTiltUnitsSanity.untiltCoeff_zero]
  constructor
  · rintro ⟨h0, hζ⟩
    exact ⟨h0, hζ.ne_one (Fact.out : p.Prime).one_lt⟩
  · rintro ⟨h0, hζ⟩
    refine ⟨h0, ?_⟩
    have hp : untiltCoeff p 1 ε ^ p = 1 := by
      rw [PreTiltUnitsSanity.untiltCoeff_succ_pow, h0]
    rw [IsPrimitiveRoot.iff_orderOf]
    exact orderOf_eq_prime hp hζ

/-- Example 4.3.4: `v_R(ε − 1) = p/(p − 1)` for `v` normalised by `v(p) = 1`. -/
theorem addVal_sub_one_of_isCompatibleRootsOfUnity {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℝ)) [Algebra O K] (hv : v.expNeg.Integers O)
    (hvp : v (p : K) = 1) {ε : PreTilt O p} (hε : IsCompatibleRootsOfUnity p ε) :
    addVal v hv p (ε - 1) = (((p : ℝ) / (p - 1) : ℝ) : WithTop ℝ) :=
  FiltrationSanity.addVal_epsilon_sub_one v hv p hvp ε
    ((isCompatibleRootsOfUnity_iff_isCyclotomicGenerator p ε).1 hε)

/-- The map `k⟦u⟧ → R` sends `u` to `ε − 1`. -/
theorem epsilonPowerSeriesHom_X (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε) :
    epsilonPowerSeriesHom p j ε hε X = ε - 1 :=
  powerSeriesEval_X p _ _ _

/-- The map `k⟦u⟧ → R` is a `k`-algebra map: it sends `c ∈ k` to its image in `R`. -/
theorem epsilonPowerSeriesHom_C (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε) (c : k) :
    epsilonPowerSeriesHom p j ε hε (C c) = residueFieldEmbedding p j c :=
  powerSeriesEval_C p _ _ _ c

variable [IsDomain (PreTilt O p)]

/-- `ε ∈ E`. -/
theorem algebraMap_mem_normField (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε) :
    algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) ε ∈ normField p j ε hε :=
  Subfield.subset_closure ⟨X + 1, by
    change algebraMap _ _ (epsilonPowerSeriesHom p j ε hε (X + 1)) = _
    rw [map_add, map_one, epsilonPowerSeriesHom_X, sub_add_cancel]⟩

/-- `k ⊆ E`. -/
theorem algebraMap_residueFieldEmbedding_mem_normField (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) (c : k) :
    algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) (residueFieldEmbedding p j c) ∈
      normField p j ε hε :=
  Subfield.subset_closure ⟨C c, by
    change algebraMap _ _ (epsilonPowerSeriesHom p j ε hε (C c)) = _
    rw [epsilonPowerSeriesHom_C]⟩

/-- The whole image of `k⟦u⟧ → R`, `u ↦ ε − 1`, lies in `E` (not only that of `k[u]`). -/
theorem algebraMap_epsilonPowerSeriesHom_mem_normField (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) (F : k⟦X⟧) :
    algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) (epsilonPowerSeriesHom p j ε hε F) ∈
      normField p j ε hε :=
  Subfield.subset_closure ⟨F, rfl⟩

/-- `E` is the smallest subfield of `Frac(R)` containing the image of `k⟦u⟧`. -/
theorem normField_le (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε)
    {L : Subfield (FractionRing (PreTilt O p))}
    (hL : ∀ F : k⟦X⟧, algebraMap (PreTilt O p) (FractionRing (PreTilt O p))
      (epsilonPowerSeriesHom p j ε hε F) ∈ L) :
    normField p j ε hε ≤ L :=
  Subfield.closure_le.2 (Set.range_subset_iff.2 hL)

/-- `E_s` is separable over `E`. -/
theorem isSeparable_normFieldSepClosure (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε) :
    Algebra.IsSeparable (normField p j ε hε) (normFieldSepClosure p j ε hε) :=
  separableClosure.isSeparable _ _

/-- Every element of `Frac(R)` separable over `E` lies in `E_s`. -/
theorem mem_normFieldSepClosure_of_isSeparable (ε : PreTilt O p)
    (hε : IsCompatibleRootsOfUnity p ε) {x : FractionRing (PreTilt O p)}
    (hx : IsSeparable (normField p j ε hε) x) : x ∈ normFieldSepClosure p j ε hε :=
  mem_separableClosure_iff.2 hx

/-- If `Frac(R)` is algebraically closed (Theorem 4.3.5), `E_s` is a separable closure of `E`. -/
theorem isSepClosure_normFieldSepClosure [IsAlgClosed (FractionRing (PreTilt O p))]
    (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε) :
    IsSepClosure (normField p j ε hε) (normFieldSepClosure p j ε hε) :=
  separableClosure.isSepClosure _ _

variable {G : Type w} [Group G] [MulSemiringAction G (FractionRing (PreTilt O p))]

/-- The restriction of `g ∈ G_{K∞}` to `E_s` acts as `g`. -/
theorem normFieldGalRestrict_apply (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε)
    (g : fixingSubgroup G (normField p j ε hε : Set (FractionRing (PreTilt O p))))
    (x : separableClosure (normField p j ε hε) (FractionRing (PreTilt O p))) :
    (normFieldGalRestrict p j ε hε g x : FractionRing (PreTilt O p)) = (g : G) • x :=
  rfl

/-- The kernel of `G_{K∞} → G_E` is the pointwise stabiliser of `E_s`. -/
theorem normFieldGalRestrict_eq_one_iff (ε : PreTilt O p) (hε : IsCompatibleRootsOfUnity p ε)
    (g : fixingSubgroup G (normField p j ε hε : Set (FractionRing (PreTilt O p)))) :
    normFieldGalRestrict p j ε hε g = 1 ↔
      ∀ x ∈ separableClosure (normField p j ε hε) (FractionRing (PreTilt O p)),
        (g : G) • x = x := by
  constructor
  · intro h x hx
    exact congrArg (fun σ => (σ ⟨x, hx⟩ : FractionRing (PreTilt O p))) h
  · intro h
    exact AlgEquiv.ext fun x => Subtype.ext (h x x.2)

end PreTilt
