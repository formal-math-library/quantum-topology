/-
Tests of Tate's residue.
-/
import Canon.Published3.FunctionField.AlmostStableCriteria
import Canon.Published3.FunctionField.CommutatorTrace
import Canon.Published3.FunctionField.TateResidue

/-!
# Tate's residue, tested

The residue may be computed with any two endomorphisms of `A` that differ from the multiplications
by `f` and `g` by operators of finite rank.  Exact differentials have the residue zero, and the
residue of `g⁻¹ dg` is the codimension of `g A` in `A`.  For the power series in the field of
Laurent series the residue of `f dX` is the coefficient of `X⁻¹` in `f`.
-/

namespace Published3.TateResidueSanity

open KaehlerDifferential LinearMap Module

variable {k : Type*} [Field k]

section

variable {R V : Type*} [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V] [Module R V]
  [IsScalarTower k R V] {A : Submodule k V} (hA : IsAlmostStable R A)

/-- **Tate's Theorem 2.**  The residue of `f dg` is the trace of the commutator of any two
endomorphisms `S` and `T` of `A` that agree with the multiplications by `f` and `g` up to operators
of finite rank. -/
theorem tateResidue_smul_D {f g : R} {S T : End k A}
    (hS : (Algebra.lsmul k k V f ∘ₗ A.subtype - A.subtype ∘ₗ S).HasFiniteRange)
    (hT : (Algebra.lsmul k k V g ∘ₗ A.subtype - A.subtype ∘ₗ T).HasFiniteRange) :
    tateResidue hA (f • D k R g) = (S * T - T * S).finiteRankTrace := by
  let F (f : R) : End k A := compression A f
  have h (f : R) (S : End k A)
      (hS : (Algebra.lsmul k k V f ∘ₗ A.subtype - A.subtype ∘ₗ S).HasFiniteRange) :
      (F f - S).HasFiniteRange := by
    have h := hS.comp_left (projectionTo A)
    have e : projectionTo A ∘ₗ (Algebra.lsmul k k V f ∘ₗ A.subtype - A.subtype ∘ₗ S) = F f - S := by
      ext a
      simp [F, compression, projectionTo_coe]
    rwa [e] at h
  have h0 : (S - F f).HasFiniteRange := by
    simpa using HasFiniteRange.zero.sub (h f S hS)
  have h1 := finiteRankTrace_add_commutator (hA.hasFiniteRange_commutator f g) h0 T
  have h2 := finiteRankTrace_add_commutator h1.1 (h g T hT) (F f)
  rw [tateResidue, formOfDerivation_smul_D]
  refine (h1.2.symm.trans h2.2.symm).trans (congrArg finiteRankTrace ?_)
  change F f * F g - F g * F f + _ + _ = _
  simp only [sub_mul, mul_sub]
  abel

include hA in
/-- The multiplication by `f`, followed by a projection `P` onto `A`, agrees on `A` with the
multiplication by `f` up to an operator of finite rank. -/
theorem hasFiniteRange_sub {P : V →ₗ[k] A} (hP : ∀ a : A, P a = a) (f : R) :
    (Algebra.lsmul k k V f ∘ₗ A.subtype -
      A.subtype ∘ₗ P ∘ₗ Algebra.lsmul k k V f ∘ₗ A.subtype).HasFiniteRange := by
  have h := (hA f).comp_left (A.liftQ (LinearMap.id - A.subtype ∘ₗ P) fun a ha => by
    simp [hP ⟨a, ha⟩])
  rwa [show _ ∘ₗ _ = Algebra.lsmul k k V f ∘ₗ A.subtype -
      A.subtype ∘ₗ P ∘ₗ Algebra.lsmul k k V f ∘ₗ A.subtype from LinearMap.ext fun a => rfl] at h

/-- Exact differentials have the residue zero. -/
theorem tateResidue_D (g : R) : tateResidue hA (D k R g) = 0 := by
  have h := tateResidue_smul_D hA (f := 1) (g := g) (S := 1) (by
    convert HasFiniteRange.zero (K := k) (V := A) (V₂ := V)
    ext
    simp) (hasFiniteRange_sub hA (projectionTo_coe A) g)
  rwa [one_smul, one_mul, mul_one, sub_self, CurveField.finiteRankTrace_zero] at h

omit hA in
/-- An element `f` under which `A` is stable gives an endomorphism of `A`. -/
theorem exists_restrict {f : R} (hf : ∀ a ∈ A, f • a ∈ A) :
    ∃ S : End k A, (∀ a, (S a : V) = f • (a : V)) ∧
      (Algebra.lsmul k k V f ∘ₗ A.subtype - A.subtype ∘ₗ S).HasFiniteRange := by
  have h (a : A) :
      ((Algebra.lsmul k k V f).restrict (p := A) (q := A) hf a : V) = f • (a : V) := rfl
  refine ⟨_, h, ?_⟩
  convert HasFiniteRange.zero (K := k) (V := A) (V₂ := V)
  ext a
  simp [h]

/-- The residue of `f dg` is zero if `A` is stable under `f` and `g`. -/
theorem tateResidue_eq_zero {f g : R} (hf : ∀ a ∈ A, f • a ∈ A) (hg : ∀ a ∈ A, g • a ∈ A) :
    tateResidue hA (f • D k R g) = 0 := by
  obtain ⟨S, hS, hS'⟩ := exists_restrict hf
  obtain ⟨T, hT, hT'⟩ := exists_restrict hg
  rw [tateResidue_smul_D hA hS' hT', ← CurveField.finiteRankTrace_zero (k := k) (V := A)]
  congr 1
  ext a
  simp [hS, hT, smul_comm f g]

/-- The residue of `g⁻¹ dg` is the dimension of `A / g A` if `g A` is contained in `A`. -/
theorem tateResidue_inv_smul_D {f g : R} (hfg : f * g = 1) (hg : ∀ a ∈ A, g • a ∈ A) :
    tateResidue hA (f • D k R g) =
      finrank k (A ⧸ (A.map (Algebra.lsmul k k V g)).submoduleOf A) := by
  let S : End k A := compression A f
  let T : End k A := compression A g
  have hT (a : A) : (T a : V) = g • (a : V) :=
    congrArg Subtype.val (projectionTo_coe A ⟨g • (a : V), hg a a.2⟩)
  have hST : S * T = 1 := by
    ext a
    simp [S, compression, hT, smul_smul, hfg, projectionTo_coe]
  have hrange : (A.map (Algebra.lsmul k k V g)).submoduleOf A = T.range := by
    ext a
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨⟨b, hb⟩, Subtype.ext ((hT _).trans h)⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.2, (hT b).symm⟩
  rw [tateResidue, formOfDerivation_smul_D, hrange]
  exact finiteRankTrace_commutator hST (hA.hasFiniteRange_commutator f g)

end

/-- The trace of an operator `v ↦ l(v) e` of rank one is `l(e)`. -/
theorem finiteRankTrace_rankOne {V : Type*} [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) (e : V) :
    (toSpanSingleton k V e ∘ₗ l).finiteRankTrace = l e := by
  have h1 : (LinearMap.id : k →ₗ[k] k).finiteRankTrace = 1 := by
    rw [CurveField.finiteRankTrace_eq_trace_restrict _ ⊤ fun _ => trivial]
    exact (trace_id k _).trans (by simp)
  have h : l ∘ₗ toSpanSingleton k V e = l e • LinearMap.id := by
    ext
    simp
  rw [CurveField.finiteRankTrace_comp_comm _ (by simp), h,
    CurveField.finiteRankTrace_smul (by simp), h1, mul_one]

attribute [local instance 2000] HahnSeries.instAlgebra

/-- The residue of `f dX` for a Laurent series `f` is the coefficient of `X⁻¹`. -/
theorem tateResidue_laurentSeries (f : LaurentSeries k) :
    tateResidue isAlmostStable_powerSeries
      (f • D k (LaurentSeries k) (HahnSeries.single 1 1)) = f.coeff (-1) := by
  have hc (f : LaurentSeries k) (n : ℤ) :
      (HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n => f.coeff n)).coeff n =
        if n < 0 then 0 else f.coeff n := by
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · rfl
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 h)]
  let A : Submodule k (LaurentSeries k) :=
    (HahnSeries.ofPowerSeriesAlg ℤ k (A := k)).toLinearMap.range
  have hA (a : A) {n : ℤ} (hn : n < 0) : (a : LaurentSeries k).coeff n = 0 := by
    obtain ⟨_, b, rfl⟩ := a
    exact (PowerSeries.coeff_coe b n).trans (if_pos hn)
  let P : LaurentSeries k →ₗ[k] A :=
    { toFun f := ⟨HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n => f.coeff n), _, rfl⟩
      map_add' f g := by
        ext n
        refine (hc (f + g) n).trans ((?_ : _ = _ + _).trans (congrArg₂ _ (hc f n) (hc g n)).symm)
        split_ifs <;> simp
      map_smul' c f := by
        ext n
        refine (hc (c • f) n).trans ((?_ : _ = c * _).trans (congrArg _ (hc f n)).symm)
        split_ifs <;> simp }
  have hP (f : LaurentSeries k) (n : ℤ) :
      (P f : LaurentSeries k).coeff n = if n < 0 then 0 else f.coeff n := hc f n
  have hP' (a : A) : P a = a := by
    ext n
    rw [hP]
    split_ifs with h
    exacts [(hA a h).symm, rfl]
  have hX (f : LaurentSeries k) (n : ℤ) :
      (HahnSeries.single (1 : ℤ) (1 : k) * f).coeff n = f.coeff (n - 1) := by
    have h := HahnSeries.coeff_single_mul_add (r := (1 : k)) (x := f) (a := n - 1) (b := 1)
    rwa [sub_add_cancel, one_mul] at h
  obtain ⟨T, hT, hT'⟩ := exists_restrict (A := A) (f := HahnSeries.single (1 : ℤ) (1 : k)) (by
    rintro _ ⟨b, rfl⟩
    refine ⟨PowerSeries.X * b, ?_⟩
    exact (map_mul (HahnSeries.ofPowerSeries ℤ k) _ _).trans
      (congrArg (· * _) HahnSeries.ofPowerSeries_X))
  let l : A →ₗ[k] k :=
    { toFun a := (f * (a : LaurentSeries k)).coeff (-1)
      map_add' a b := by simp [mul_add]
      map_smul' c a := by simp }
  rw [tateResidue_smul_D _
    (hasFiniteRange_sub isAlmostStable_powerSeries hP' f) hT']
  refine (congrArg finiteRankTrace (?_ : _ = toSpanSingleton k A (P 1) ∘ₗ l)).trans ?_
  · ext a n
    change (P (f * (T a : LaurentSeries k)) : LaurentSeries k).coeff n -
      (T (P (f * (a : LaurentSeries k))) : LaurentSeries k).coeff n =
        (f * (a : LaurentSeries k)).coeff (-1) * (P 1 : LaurentSeries k).coeff n
    rw [hT, hT, smul_eq_mul, smul_eq_mul, mul_left_comm, hX, hP, hP, hP, hX]
    rcases lt_trichotomy n 0 with h | rfl | h
    · simp [h, h.trans zero_lt_one]
    · simp
    · simp [h.not_gt, h.ne', show ¬ n < 1 by omega]
  · rw [finiteRankTrace_rankOne]
    have h1 : (1 : LaurentSeries k) ∈ A := ⟨1, map_one (HahnSeries.ofPowerSeriesAlg ℤ k)⟩
    have h : (P 1 : LaurentSeries k) = 1 := congrArg Subtype.val (hP' ⟨1, h1⟩)
    change (f * (P 1 : LaurentSeries k)).coeff (-1) = f.coeff (-1)
    rw [h, mul_one]

/-- The residue of `X⁻¹ dX` is one. -/
theorem tateResidue_inv (hA : IsAlmostStable (LaurentSeries ℚ)
      (HahnSeries.ofPowerSeriesAlg ℤ ℚ (A := ℚ)).toLinearMap.range) :
    tateResidue hA (HahnSeries.single (-1 : ℤ) (1 : ℚ) •
      D ℚ (LaurentSeries ℚ) (HahnSeries.single 1 1)) = 1 := by
  rw [tateResidue_laurentSeries, HahnSeries.coeff_single_same]

end Published3.TateResidueSanity
