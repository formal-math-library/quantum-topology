import Canon.RingTheory.FormalGroup.FormalAModule.Endomorphism
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace FormalAModule.EndomorphismSanity

/-- Degenerate case: over the zero ring `C = 0`, `ℤ-End_C(𝔾_a)` is a single point (every series
over `0` is `0`), although `ℤ-End_ℤ(𝔾_a)` is not: the endomorphisms live over `C`, not `B`. -/
theorem subsingleton_end_punit : Subsingleton ((additive ℤ ℤ).End PUnit.{1}) :=
  ⟨fun _ _ ↦ Hom.ext (PowerSeries.ext fun _ ↦ Subsingleton.elim _ _)⟩

/-- `[a]_{𝔾_a}(X) = aX` for the additive formal `A`-module, as the product `C(a) · X`. -/
theorem additive_smul_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (a : A) :
    (additive A B).smul a = PowerSeries.C (algebraMap A B a) * PowerSeries.X := by
  ext n
  change PowerSeries.coeff n (algebraMap A B a • PowerSeries.X) = _
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul]

/-- `𝔽₂[t]`. -/
abbrev R := Polynomial (ZMod 2)

/-- The Frobenius `X²`, an endomorphism of `𝔾_a` over `𝔽₂[t]` as a formal `𝔽₂`-module. -/
def frobeniusEnd : (additive (ZMod 2) R).Hom (additive (ZMod 2) R) where
  toPowerSeries := PowerSeries.X ^ 2
  constantCoeff_eq_zero := by simp
  map_add := by
    have h2R : (2 : R) = 0 := by
      rw [← map_ofNat Polynomial.C 2]
      exact (map_eq_zero_iff _ Polynomial.C_injective).2 rfl
    have h2 : (2 : MvPowerSeries (Fin 2) R) = 0 := by
      rw [← map_ofNat (algebraMap R (MvPowerSeries (Fin 2) R)) 2, h2R, map_zero]
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero
      (FormalGroup.𝔾ₐ (R := R)).zero_constantCoeff
    have hg : (fun i : Fin 2 ↦ (PowerSeries.X ^ 2 : PowerSeries R).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) = fun i ↦ MvPowerSeries.X i ^ 2 :=
      funext fun i ↦ by
        rw [PowerSeries.subst_pow (PowerSeries.HasSubst.X i),
          PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
    have hX : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ 2 :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
    change (PowerSeries.X ^ 2 : PowerSeries R).subst (FormalGroup.𝔾ₐ (R := R)).toPowerSeries =
      (FormalGroup.𝔾ₐ (R := R)).toPowerSeries.subst fun i ↦
        (PowerSeries.X ^ 2 : PowerSeries R).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)
    rw [hg, PowerSeries.subst_pow hG, PowerSeries.subst_X hG, FormalGroup.𝔾ₐ_toPowerSeries,
      MvPowerSeries.subst_add hX, MvPowerSeries.subst_X hX, MvPowerSeries.subst_X hX]
    show (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) ^ 2 =
      MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2
    rw [add_sq, h2]
    ring
  map_smul a := by
    have ha := PowerSeries.HasSubst.of_constantCoeff_zero'
      ((additive (ZMod 2) R).constantCoeff_smul a)
    have hX2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries R) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    change PowerSeries.subst ((additive (ZMod 2) R).smul a) (PowerSeries.X ^ 2 : PowerSeries R) =
      PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries R) ((additive (ZMod 2) R).smul a)
    rw [PowerSeries.subst_pow ha, PowerSeries.subst_X ha, additive_smul_eq,
      PowerSeries.subst_mul hX2, PowerSeries.subst_C, PowerSeries.subst_X hX2, mul_pow,
      ← map_pow, ← map_pow, ZMod.pow_card]
    rfl

/-- The endomorphism `[t](X) = tX` of `𝔾_a` over `𝔽₂[t]` as a formal `𝔽₂`-module. -/
def mulX : (additive (ZMod 2) R).Hom (additive (ZMod 2) R) where
  toPowerSeries := (additive R R).smul Polynomial.X
  constantCoeff_eq_zero := (additive R R).constantCoeff_smul _
  map_add := (additive R R).smul_map_add Polynomial.X
  map_smul a := by
    change ((additive R R).smul Polynomial.X).subst
        ((additive R R).smul (algebraMap (ZMod 2) R a)) =
      ((additive R R).smul (algebraMap (ZMod 2) R a)).subst ((additive R R).smul Polynomial.X)
    rw [← (additive R R).smul_mul, ← (additive R R).smul_mul, mul_comm]

/-- Composition order: in `End(𝔾_a)` over `𝔽₂[t]`, `Frob * [t] = Frob ∘ [t]` (first `[t]`) is
`(tX)² = t²X²`, whereas `[t] ∘ Frob = tX²`; the monoid is not commutative. -/
theorem frobeniusEnd_mul_mulX :
    (frobeniusEnd * mulX).toPowerSeries = (additive R R).smul Polynomial.X ^ 2 := by
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero'
    ((additive R R).constantCoeff_smul Polynomial.X)
  change PowerSeries.subst ((additive R R).smul Polynomial.X)
    (PowerSeries.X ^ 2 : PowerSeries R) = _
  rw [PowerSeries.subst_pow ht, PowerSeries.subst_X ht]

/-- Additive side over `𝔾_a`: the sum `𝔾_a(α(X), β(X))` of two endomorphisms of the additive formal
module is the sum `α(X) + β(X)` of the series. -/
theorem additive_add_toPowerSeries {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (α β : (additive A B).Hom (additive A B)) :
    (α + β).toPowerSeries = α.toPowerSeries + β.toPowerSeries := by
  have hαβ : MvPowerSeries.HasSubst ![α.toPowerSeries, β.toPowerSeries] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
      fin_cases i; exacts [α.constantCoeff_eq_zero, β.constantCoeff_eq_zero]
  change (FormalGroup.𝔾ₐ (R := B)).toPowerSeries.subst ![α.toPowerSeries, β.toPowerSeries] = _
  rw [FormalGroup.𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hαβ, MvPowerSeries.subst_X hαβ,
    MvPowerSeries.subst_X hαβ]
  rfl

/-- Characterisation: `[0]_F = 0` (Hazewinkel (18.6.1)), the zero of `A-End_B(N)` being `ρ_F(0)`:
`[0]_F = [0]_F ∘ [0]_F` has linear term `0`, so its order is `0` or infinite. -/
theorem smul_zero_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (N : FormalAModule A B) : N.smul 0 = 0 := by
  set e := N.smul 0 with he_def
  have hc : e.constantCoeff = 0 := N.constantCoeff_smul 0
  have hd : PowerSeries.HasSubst e := PowerSeries.HasSubst.of_constantCoeff_zero' hc
  have hee : e.subst e = e := by rw [he_def, ← N.smul_mul, mul_zero]
  have key : ∀ n, PowerSeries.X ^ (n + 2) ∣ e := by
    intro n
    induction n with
    | zero =>
      refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
      interval_cases m
      · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply e).trans hc
      · rw [he_def, N.coeff_one_smul, map_zero]
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      have h1 : e = e ^ (n + 2) * g.subst e :=
        calc e = e.subst e := hee.symm
          _ = (PowerSeries.X ^ (n + 2) * g).subst e := by rw [← hg]
          _ = _ := by
            rw [PowerSeries.subst_mul hd, PowerSeries.subst_pow hd, PowerSeries.subst_X hd]
      have h2 : PowerSeries.X ^ ((n + 2) * (n + 2)) ∣ e := by
        rw [h1, pow_mul]
        exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd ⟨g, hg⟩ _) _
      exact (pow_dvd_pow _ (by nlinarith)).trans h2
  ext m
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.1 (key m) m (by omega)

/-- Characterisation: the formal inverse `ι_F` of the law of a formal `A`-module is `[-1]_F`, so
the negative `[-1]_F(α(X))` of `A-End_B(N)` is the source's `ι_F(α(X))`: `F(X, [-1]_F(X)) = [0]_F(X)
= 0`, and the inverse is unique (`ι = F(ι, F(X, j)) = F(F(X, ι), j) = j`). -/
theorem inverse_eq_smul_neg_one {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (N : FormalAModule A B) :
    (N.law.toFormalGroup.inverse : PowerSeries B) = N.smul (-1) := by
  set F := N.law.toFormalGroup
  have hj : PowerSeries.HasSubst (N.smul (-1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (N.constantCoeff_smul _)
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries B) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' PowerSeries.constantCoeff_X
  have hex : F.toPowerSeries.subst ![PowerSeries.X, N.smul (-1)] = (0 : PowerSeries B) := by
    rw [← N.smul_one, ← N.smul_add, add_neg_cancel, smul_zero_eq N]
  have hspec : F.toPowerSeries.subst ![PowerSeries.X, F.inverse.1] = (0 : PowerSeries B) :=
    Classical.epsilon_spec (p := fun ι : {ι : PowerSeries B // ι.constantCoeff = 0} ↦
      F.toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries B))
      ⟨⟨N.smul (-1), N.constantCoeff_smul _⟩, hex⟩
  have hi : PowerSeries.HasSubst (F.inverse.1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' F.inverse.2
  calc (F.inverse.1 : PowerSeries B)
      = F.toPowerSeries.subst ![F.inverse.1, 0] := (FormalGroup.add_zero F hi).symm
    _ = F.toPowerSeries.subst ![F.inverse.1,
          F.toPowerSeries.subst ![PowerSeries.X, N.smul (-1)]] := by rw [hex]
    _ = F.toPowerSeries.subst ![F.toPowerSeries.subst ![F.inverse.1, PowerSeries.X],
          N.smul (-1)] := (F.assoc' hi hX hj).symm
    _ = F.toPowerSeries.subst ![F.toPowerSeries.subst ![PowerSeries.X, F.inverse.1],
          N.smul (-1)] := by rw [F.comm' hi hX]
    _ = N.smul (-1) := by rw [hspec, FormalGroup.zero_add F hj]

/-- Additive side over `𝔾_a`: the negative `[-1](α(X))` is `-α(X)` (`[-1]_{𝔾_a}(X) = -X`). -/
theorem additive_neg_toPowerSeries {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (α : (additive A B).Hom (additive A B)) : (-α).toPowerSeries = -α.toPowerSeries := by
  have hα := PowerSeries.HasSubst.of_constantCoeff_zero' α.constantCoeff_eq_zero
  change ((additive A B).smul (-1)).subst α.toPowerSeries = _
  rw [additive_smul_eq, PowerSeries.subst_mul hα, PowerSeries.subst_C, PowerSeries.subst_X hα,
    map_neg, map_one, map_neg, map_one, neg_one_mul]

/-- In characteristic `2` the sum is not the composite: `Frob + Frob = 0` in `End(𝔾_a)` over
`𝔽₂[t]` (`X² + X² = 2X² = 0`), whereas `Frob * Frob = X⁴`. -/
theorem frobeniusEnd_add_self : frobeniusEnd + frobeniusEnd = 0 := by
  have h2R : (2 : R) = 0 := by
    rw [← map_ofNat Polynomial.C 2]
    exact (map_eq_zero_iff _ Polynomial.C_injective).2 rfl
  apply Hom.ext
  rw [additive_add_toPowerSeries]
  change (PowerSeries.X ^ 2 : PowerSeries R) + PowerSeries.X ^ 2 = 0
  rw [← two_mul, ← map_ofNat PowerSeries.C 2, h2R, map_zero, zero_mul]

/-- `a ↦ [a]_F` turns sums into the sum of `A-End`:
`[a]_F + [b]_F = F([a]_F, [b]_F) = [a + b]_F`. -/
theorem smulRingHom_add_smulRingHom {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (N : FormalAModule A B) (a b : A) :
    N.smulRingHom a + N.smulRingHom b = N.smulRingHom (a + b) :=
  Hom.ext (N.smul_add a b).symm

/-- Over `𝔾_a`, `[a] + [b]` is the series `(a + b)X`. -/
theorem additive_smulRingHom_add {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (a b : A) :
    ((additive A B).smulRingHom a + (additive A B).smulRingHom b).toPowerSeries =
      PowerSeries.C (algebraMap A B (a + b)) * PowerSeries.X := by
  rw [additive_add_toPowerSeries]
  change (additive A B).smul a + (additive A B).smul b = _
  rw [additive_smul_eq, additive_smul_eq, map_add, map_add, add_mul]

section BaseChange

variable {A B C C' : Type*} [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C]
  [Algebra B C] [IsScalarTower A B C] [CommRing C'] [Algebra A C'] [Algebra B C']
  [IsScalarTower A B C'] (M : FormalAModule A B)

/-- Base change preserves `[a]`: `End.map ψ` sends `[a]_{F^φ}` over `C` to `[a]_{F^{ψφ}}` over
`C'`. -/
theorem end_map_smulRingHom (ψ : C →ₐ[B] C') (a : A) :
    End.map M ψ ((M.map (IsScalarTower.toAlgHom A B C)).smulRingHom a) =
      (M.map (IsScalarTower.toAlgHom A B C')).smulRingHom a := by
  apply Hom.ext
  change PowerSeries.map (ψ : C →+* C') (PowerSeries.map (algebraMap B C) (M.smul a)) =
    PowerSeries.map (algebraMap B C') (M.smul a)
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
  exact congrArg (PowerSeries.map · (M.smul a)) (RingHom.ext fun b ↦ ψ.commutes b)

/-- Degenerate case: base change along the identity of `C` is the identity. -/
theorem end_map_id (α : M.End C) : End.map M (AlgHom.id B C) α = α :=
  Hom.ext (congrFun PowerSeries.map_id α.toPowerSeries)

end BaseChange

/-- Degenerate case: restricting a formal `A`-module along the identity `A → A` returns it. -/
theorem restrictScalars_self {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : FormalAModule A B) : restrictScalars A M = M := rfl

/-- Restriction in two steps along `A → A' → A''` is restriction along the composite `A → A''`
(`[a]` is `[algebraMap A A'' a]` either way). -/
theorem restrictScalars_restrictScalars {A A' A'' B : Type*} [CommRing A] [CommRing A']
    [CommRing A''] [CommRing B] [Algebra A A'] [Algebra A' A''] [Algebra A A'']
    [IsScalarTower A A' A''] [Algebra A'' B] [Algebra A' B] [Algebra A B]
    [IsScalarTower A' A'' B] [IsScalarTower A A'' B] [IsScalarTower A A' B]
    (M : FormalAModule A'' B) :
    restrictScalars A (restrictScalars A' M) = restrictScalars A M := by
  have h : (restrictScalars A (restrictScalars A' M)).smul = (restrictScalars A M).smul :=
    funext fun a ↦ congrArg M.smul (IsScalarTower.algebraMap_apply A A' A'' a).symm
  unfold restrictScalars at h ⊢
  congr

/-- A series `f ≡ X` modulo degree `2` cancels on the left of substitutions. -/
theorem subst_injective_of_coeff_one {L σ : Type*} [CommRing L] {f : PowerSeries L}
    (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1) {P Q : MvPowerSeries σ L}
    (hP : PowerSeries.HasSubst P) (hQ : PowerSeries.HasSubst Q) (h : f.subst P = f.subst Q) :
    P = Q := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have hf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have key (R : MvPowerSeries σ L) (hR : PowerSeries.HasSubst R) :
      (f.substInvOfIsUnit hu).subst (f.subst R) = R := by
    rw [← PowerSeries.subst_comp_subst_apply hf hR,
      PowerSeries.subst_substInvOfIsUnit_left f h0 hu, PowerSeries.subst_X hR]
  rw [← key P hP, h, key Q hQ]

/-- Two formal `O`-modules over `O` with a common `O`-logarithm over `L ⊃ O` are equal. -/
theorem eq_of_isALogarithm {O L : Type*} [CommRing O] [CommRing L] [Algebra O L]
    (hinj : Function.Injective (algebraMap O L)) {M M' : FormalAModule O O} {f : PowerSeries L}
    (hM : M.IsALogarithm f) (hM' : M'.IsALogarithm f) : M = M' := by
  obtain ⟨⟨h0, h1, hF⟩, hs⟩ := hM
  obtain ⟨⟨-, -, hF'⟩, hs'⟩ := hM'
  have hlaw : M.law = M'.law := by
    have hmap : MvPowerSeries.map (algebraMap O L) M.law.toFormalGroup.toPowerSeries =
        MvPowerSeries.map (algebraMap O L) M'.law.toFormalGroup.toPowerSeries :=
      subst_injective_of_coeff_one h0 h1
        (PowerSeries.HasSubst.of_constantCoeff_zero
          (M.law.toFormalGroup.map (algebraMap O L)).zero_constantCoeff)
        (PowerSeries.HasSubst.of_constantCoeff_zero
          (M'.law.toFormalGroup.map (algebraMap O L)).zero_constantCoeff)
        (hF.trans hF'.symm)
    have hF : M.law.toFormalGroup = M'.law.toFormalGroup :=
      FormalGroup.ext (MvPowerSeries.ext fun n ↦ hinj (by
        simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) hmap))
    have fgl_ext : ∀ {F F' : FormalGroup.FGL O}, F.toFormalGroup = F'.toFormalGroup → F = F' := by
      rintro ⟨F, _⟩ ⟨F', _⟩ rfl
      rfl
    exact fgl_ext hF
  have hsmul : M.smul = M'.smul := funext fun a ↦ by
    have hm : PowerSeries.map (algebraMap O L) (M.smul a) =
        PowerSeries.map (algebraMap O L) (M'.smul a) :=
      subst_injective_of_coeff_one h0 h1
        (PowerSeries.HasSubst.of_constantCoeff_zero'
          ((M.map (Algebra.ofId O L)).constantCoeff_smul a))
        (PowerSeries.HasSubst.of_constantCoeff_zero'
          ((M'.map (Algebra.ofId O L)).constantCoeff_smul a))
        ((hs a).trans (hs' a).symm)
    exact PowerSeries.ext fun n ↦ hinj (by
      simpa only [PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hm)
  cases M
  cases M'
  simp only at hlaw hsmul
  subst hlaw hsmul
  rfl

section LubinTate

variable (O : Type*) [CommRing O] [IsDomain O] [IsLocalRing O] (L : Type*) [Field L]
  [Algebra O L] [IsFractionRing O L]

/-- Characterisation: `F` has `O`-logarithm `Σ π_L⁻ⁱ X^{q'^i}` (exponents `q'^i`, height `1`) as
soon as some formal `O`-module does (existence is the functional-equation lemma, a statement). -/
theorem lubinTate_isALogarithm (πL : O)
    (hex : ∃ M : FormalAModule O O, M.IsALogarithm
      (FormalGroup.lubinTateLog (algebraMap O L πL) (Nat.card (IsLocalRing.ResidueField O)))) :
    (lubinTate O L πL).IsALogarithm
      (FormalGroup.lubinTateLog (algebraMap O L πL) (Nat.card (IsLocalRing.ResidueField O))) := by
  have h : standardLog O L πL 1 =
      FormalGroup.lubinTateLog (algebraMap O L πL) (Nat.card (IsLocalRing.ResidueField O)) := by
    rw [standardLog, PNat.one_coe, pow_one]
  rw [← h] at hex ⊢
  exact Classical.epsilon_spec hex

/-- Characterisation (uniqueness): a formal `O`-module over `O` whose `O`-logarithm is
`Σ π_L⁻ⁱ X^{q'^i}` is `lubinTate O L π_L` (the law and every `[a]` are determined by the logarithm,
`O → L` being injective). -/
theorem eq_lubinTate_of_isALogarithm (πL : O) (M : FormalAModule O O)
    (hM : M.IsALogarithm
      (FormalGroup.lubinTateLog (algebraMap O L πL) (Nat.card (IsLocalRing.ResidueField O)))) :
    M = lubinTate O L πL := by
  have h : standardLog O L πL 1 =
      FormalGroup.lubinTateLog (algebraMap O L πL) (Nat.card (IsLocalRing.ResidueField O)) := by
    rw [standardLog, PNat.one_coe, pow_one]
  rw [← h] at hM
  have hl : (lubinTate O L πL).IsALogarithm (standardLog O L πL 1) :=
    Classical.epsilon_spec (p := fun M : FormalAModule O O ↦ M.IsALogarithm (standardLog O L πL 1))
      ⟨M, hM⟩
  exact eq_of_isALogarithm (IsFractionRing.injective O L) hM hl

/-- The Lubin–Tate logarithm at `π_L = 0` is `X`. -/
theorem lubinTateLog_zero (q : ℕ) : FormalGroup.lubinTateLog (0 : L) q = PowerSeries.X := by
  ext n
  rw [FormalGroup.lubinTateLog, PowerSeries.coeff_mk, PowerSeries.coeff_X, inv_zero]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · rw [if_neg (show n ≠ 1 by omega)]
    split_ifs with h
    · refine zero_pow fun h0 ↦ ?_
      rw [h0, pow_zero] at h
      omega
    · rfl

omit [IsDomain O] [IsLocalRing O] [IsFractionRing O L] in
/-- `X` is an `O`-logarithm of the additive formal `O`-module over any `L`. -/
theorem additive_isALogarithm_X : (additive O O).IsALogarithm (PowerSeries.X : PowerSeries L) := by
  refine ⟨⟨PowerSeries.constantCoeff_X, PowerSeries.coeff_one_X, ?_⟩, fun a ↦ ?_⟩
  · have hG : PowerSeries.HasSubst
        ((additive O O).law.toFormalGroup.map (algebraMap O L)).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (FormalGroup.zero_constantCoeff _)
    rw [PowerSeries.subst_X hG, PowerSeries.subst_X (PowerSeries.HasSubst.X 0),
      PowerSeries.subst_X (PowerSeries.HasSubst.X 1)]
    change MvPowerSeries.map (algebraMap O L) (FormalGroup.𝔾ₐ (R := O)).toPowerSeries = _
    rw [FormalGroup.𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
  · have hs : PowerSeries.HasSubst (PowerSeries.map (algebraMap O L) ((additive O O).smul a)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero'
        (((additive O O).map (Algebra.ofId O L)).constantCoeff_smul a)
    rw [PowerSeries.subst_X hs]
    rw [additive_smul_eq, map_mul, PowerSeries.map_C, PowerSeries.map_X]

/-- Degenerate case: `lubinTate O L 0 = 𝔾_a` (for `π_L = 0` the logarithm is `X`). -/
theorem lubinTate_zero : lubinTate O L 0 = additive O O := by
  refine (eq_lubinTate_of_isALogarithm O L 0 (additive O O) ?_).symm
  rw [map_zero, lubinTateLog_zero]
  exact additive_isALogarithm_X O L

variable (AK : Type*) [CommRing AK] [Algebra AK O]

/-- Characterisation: `ι(a) = [a]_F` has linear coefficient `a` (`[a]_F(X) ≡ aX`). -/
theorem lubinTateEmbedding_coeff_one (πL a : O) :
    PowerSeries.coeff 1 (lubinTateEmbedding O L AK πL a).toPowerSeries = a := by
  change PowerSeries.coeff 1 (PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul a)) = a
  rw [PowerSeries.coeff_map, FormalAModule.coeff_one_smul]
  rfl

/-- `a ↦ [a]_F` is injective: an embedding of `A(L)` into `A(K)-End_{A(L)}(F)`. -/
theorem lubinTateEmbedding_injective (πL : O) :
    Function.Injective (lubinTateEmbedding O L AK πL) := fun a b h ↦ by
  rw [← lubinTateEmbedding_coeff_one O L AK πL a, ← lubinTateEmbedding_coeff_one O L AK πL b, h]

/-- `a ↦ [a]_F` is multiplicative for the composition product: `[ab]_F = [a]_F ∘ [b]_F`. -/
theorem lubinTateEmbedding_mul (πL a b : O) :
    lubinTateEmbedding O L AK πL (a * b) =
      lubinTateEmbedding O L AK πL a * lubinTateEmbedding O L AK πL b := by
  apply Hom.ext
  change PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul (a * b)) =
    (PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul a)).subst
      (PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul b))
  rw [FormalAModule.smul_mul]
  exact PowerSeries.map_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero' ((lubinTate O L πL).constantCoeff_smul b)) _

/-- Degenerate case: `ι(1) = [1]_F = X`, the unit of `A(K)-End_{A(L)}(F)`. -/
theorem lubinTateEmbedding_one (πL : O) : lubinTateEmbedding O L AK πL 1 = 1 := by
  apply Hom.ext
  change PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul 1) = PowerSeries.X
  rw [FormalAModule.smul_one, PowerSeries.map_X]

/-- Degenerate case: `ι(0) = [0]_F = 0`, the zero of `A(K)-End_{A(L)}(F)`. -/
theorem lubinTateEmbedding_zero (πL : O) : lubinTateEmbedding O L AK πL 0 = 0 := by
  apply Hom.ext
  change PowerSeries.map (algebraMap O O) ((lubinTate O L πL).smul 0) = 0
  rw [smul_zero_eq, map_zero]

/-- `a ↦ [a]_F` is additive for the sum of the ring: `[a + b]_F = F([a]_F, [b]_F)`. -/
theorem lubinTateEmbedding_add (πL a b : O) :
    lubinTateEmbedding O L AK πL (a + b) =
      lubinTateEmbedding O L AK πL a + lubinTateEmbedding O L AK πL b :=
  Hom.ext (((lubinTate O L πL).map (IsScalarTower.toAlgHom O O O)).smul_add a b)

/-- `a ↦ [a]_F` is a ring homomorphism `A(L) → A(K)-End_{A(L)}(F)`. -/
theorem exists_ringHom_lubinTateEmbedding (πL : O) :
    ∃ f : O →+* (restrictScalars AK (lubinTate O L πL)).End O,
      ⇑f = lubinTateEmbedding O L AK πL :=
  ⟨{ toFun := lubinTateEmbedding O L AK πL
     map_one' := lubinTateEmbedding_one O L AK πL
     map_mul' := lubinTateEmbedding_mul O L AK πL
     map_zero' := lubinTateEmbedding_zero O L AK πL
     map_add' := lubinTateEmbedding_add O L AK πL }, rfl⟩

end LubinTate

section Unramified

variable {B : Type*} [CommRing B] {L : Type*} [Field L] [Algebra B L] {Ω : Type*} [Field Ω]
  [Algebra L Ω] [Algebra B Ω] [IsScalarTower B L Ω]

/-- Characterisation: a finite subextension `E/L` of `Ω` whose ring of integers is unramified
over `B` lies in `L_nr`. -/
theorem le_maximalUnramifiedExtension (E : IntermediateField L Ω) [FiniteDimensional L E]
    [Algebra.FormallyUnramified B (integralClosure B E)] :
    E ≤ maximalUnramifiedExtension B L Ω :=
  le_iSup_of_le E <| le_iSup_of_le inferInstance <| le_iSup_of_le inferInstance le_rfl

/-- Non-instance: `π⁻¹ ∉ B_nr` for a uniformiser `π` of `B` (`B_nr` is a ring of integers, not
the field `L_nr`). -/
theorem inv_notMem_maximalUnramifiedIntegers [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B L] {π : B} (hπ : Irreducible π) :
    (algebraMap B (maximalUnramifiedExtension B L Ω) π)⁻¹ ∉ maximalUnramifiedIntegers B L Ω := by
  intro h
  have h0 : IsIntegral B (algebraMap B (maximalUnramifiedExtension B L Ω) π)⁻¹ :=
    (mem_integralClosure_iff B (maximalUnramifiedExtension B L Ω)).1 h
  rw [IsScalarTower.algebraMap_apply B L (maximalUnramifiedExtension B L Ω), ← map_inv₀] at h0
  have h1 : IsIntegral B (algebraMap B L π)⁻¹ :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom B L (maximalUnramifiedExtension B L Ω))
      (algebraMap L (maximalUnramifiedExtension B L Ω)).injective).1 h0
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 h1
  have hπ0 : algebraMap B L π ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
  refine hπ.not_isUnit (IsUnit.of_mul_eq_one b (IsFractionRing.injective B L ?_))
  rw [map_mul, hb, map_one, mul_inv_cancel₀ hπ0]

/-- Degenerate case excluded: `B̂_nr` is not the zero ring (`𝔪_B B_nr ≠ B_nr`). -/
theorem completedMaximalUnramifiedIntegers_nontrivial [IsDomain B] [IsDiscreteValuationRing B]
    [IsFractionRing B L] : Nontrivial (completedMaximalUnramifiedIntegers B L Ω) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hI : (IsLocalRing.maximalIdeal B).map
      (algebraMap B (maximalUnramifiedIntegers B L Ω)) ≠ ⊤ := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.map_span,
      Set.image_singleton, Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have hv' : (v : maximalUnramifiedExtension B L Ω) *
        algebraMap B (maximalUnramifiedExtension B L Ω) π = 1 := by
      simpa using congrArg Subtype.val hv
    apply inv_notMem_maximalUnramifiedIntegers (L := L) (Ω := Ω) hπ
    rw [inv_eq_of_mul_eq_one_left hv']
    exact v.2
  have : Nontrivial (maximalUnramifiedIntegers B L Ω ⧸ (IsLocalRing.maximalIdeal B).map
      (algebraMap B (maximalUnramifiedIntegers B L Ω)) ^ 1) := by
    rw [pow_one]
    exact Ideal.Quotient.nontrivial_iff.2 hI
  exact (AdicCompletion.evalₐ _ 1).toRingHom.domain_nontrivial

/-- Characterisation: `B̂_nr` is `𝔪_B B_nr`-adically complete (`B` Noetherian local, so `𝔪_B B_nr`
is finitely generated). -/
theorem isAdicComplete_completedMaximalUnramifiedIntegers [IsLocalRing B] [IsNoetherianRing B] :
    IsAdicComplete ((IsLocalRing.maximalIdeal B).map
      (algebraMap B (maximalUnramifiedIntegers B L Ω)))
      (completedMaximalUnramifiedIntegers B L Ω) :=
  AdicCompletion.isAdicComplete (Ideal.FG.map (IsNoetherian.noetherian _) _)

end Unramified

section UnramifiedField

/-- For `B = L` a field, `L_nr` is contained in the separable closure of `L` in `Ω`: a finite
`E/L` with `𝒪_E = E` formally unramified over `L` is separable. -/
theorem maximalUnramifiedExtension_le_separableClosure (L Ω : Type*) [Field L] [Field Ω]
    [Algebra L Ω] : maximalUnramifiedExtension L L Ω ≤ separableClosure L Ω := by
  refine iSup_le fun E ↦ iSup_le fun hE ↦ iSup_le fun hU ↦ ?_
  have e : integralClosure L E ≃ₐ[L] E :=
    (Subalgebra.equivOfEq _ _ (integralClosure_eq_top_iff.2 inferInstance)).trans
      Subalgebra.topEquiv
  have : Algebra.FormallyUnramified L E := .of_equiv e
  have : Algebra.IsSeparable L E := Algebra.FormallyUnramified.isSeparable L E
  exact le_separableClosure L Ω E

/-- `𝔽₂(t)` as an algebra over itself along the Frobenius `x ↦ x²`, so that `t = (t²)^{1/2}` is a
purely inseparable element over the image `𝔽₂(t²)`. -/
def FrobTwist : Type := RatFunc (ZMod 2)

instance : Field FrobTwist := inferInstanceAs (Field (RatFunc (ZMod 2)))

instance : Algebra (RatFunc (ZMod 2)) FrobTwist := (frobenius (RatFunc (ZMod 2)) 2).toAlgebra

/-- Non-instance: the purely inseparable square root of `t` over `𝔽₂(t)` is not in `L_nr`
(`B = L = 𝔽₂(t)`): `L_nr` excludes inseparable elements, so `L_nr ≠ ⊤`. -/
theorem X_notMem_maximalUnramifiedExtension :
    (show FrobTwist from RatFunc.X) ∉
      maximalUnramifiedExtension (RatFunc (ZMod 2)) (RatFunc (ZMod 2)) FrobTwist := by
  intro h
  have hs := maximalUnramifiedExtension_le_separableClosure _ _ h
  have hp : (show FrobTwist from RatFunc.X) ∈ perfectClosure (RatFunc (ZMod 2)) FrobTwist :=
    (mem_perfectClosure_iff_pow_mem 2).2 ⟨1, RatFunc.X, by
      change RatFunc.X ^ 2 = (RatFunc.X : RatFunc (ZMod 2)) ^ 2 ^ 1
      rw [pow_one]⟩
  have hb : (show FrobTwist from RatFunc.X) ∈
      (⊥ : IntermediateField (RatFunc (ZMod 2)) FrobTwist) :=
    separableClosure_inf_perfectClosure (RatFunc (ZMod 2)) FrobTwist ▸ ⟨hs, hp⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hb
  change y ^ 2 = RatFunc.X at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by rw [← hy, zero_pow two_ne_zero])
  have hd := RatFunc.intDegree_mul hy0 hy0
  rw [← sq, hy, RatFunc.intDegree_X] at hd
  omega

/-- Degenerate case: for `B = L` a field, `B_nr` is all of `L_nr` (`L_nr ⊂ L^sep` is algebraic over
`L`). -/
theorem maximalUnramifiedIntegers_self (L Ω : Type*) [Field L] [Field Ω] [Algebra L Ω] :
    maximalUnramifiedIntegers L L Ω = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ (mem_integralClosure_iff L _).2 ?_
  have hx : (x : Ω) ∈ separableClosure L Ω :=
    maximalUnramifiedExtension_le_separableClosure L Ω x.2
  exact IntermediateField.isIntegral_iff.2 (mem_separableClosure_iff.1 hx).isIntegral

end UnramifiedField

section Drinfeld

variable (K C : Type*) [Field K] [Field C] [Algebra K C]

/-- Degenerate case: `Ω^0 = ℙ^0`, the whole (one-point) projective space. -/
theorem drinfeldUpperHalfSpace_zero : drinfeldUpperHalfSpace K C 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [drinfeldUpperHalfSpace, Set.mem_ofPred_eq]
  intro a ha
  have hx : x.rep 0 ≠ 0 := fun h ↦ x.rep_nonzero (funext fun i ↦ by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact h)
  have ha0 : a 0 ≠ 0 := fun h ↦ ha (funext fun i ↦ by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact h)
  rw [Fin.sum_univ_one]
  exact mul_ne_zero ((map_ne_zero _).2 ha0) hx

/-- Non-instance: the `K`-rational point `[1 : 0]` lies on the hyperplane `x₁ = 0`, so it is not
in `Ω^1`. -/
theorem single_zero_notMem :
    Projectivization.mk C (Pi.single 0 1 : Fin 2 → C) (Function.ne_iff.2 ⟨0, by simp⟩) ∉
      drinfeldUpperHalfSpace K C 1 := by
  intro h
  rw [drinfeldUpperHalfSpace, Set.mem_ofPred_eq] at h
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff C _ _ (Projectivization.rep_nonzero _)
    (Function.ne_iff.2 ⟨0, by simp⟩)).1 (Projectivization.mk_rep
      (Projectivization.mk C (Pi.single 0 1 : Fin 2 → C) (Function.ne_iff.2 ⟨0, by simp⟩)))
  apply h (Pi.single 1 1) (Function.ne_iff.2 ⟨1, by simp⟩)
  rw [← ht, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp

/-- Instance: `[1 : √2]` lies on no `ℚ`-rational line, so it is in `Ω^1` over `ℚ ⊂ ℝ` (it lies on
the `ℝ`-rational line `√2 x₀ - x₁ = 0`). -/
theorem sqrt_two_mem :
    Projectivization.mk ℝ (![1, √2] : Fin 2 → ℝ) (Function.ne_iff.2 ⟨0, by simp⟩) ∈
      drinfeldUpperHalfSpace ℚ ℝ 1 := by
  rw [drinfeldUpperHalfSpace, Set.mem_ofPred_eq]
  intro a ha
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℝ _ _ (Projectivization.rep_nonzero _)
    (Function.ne_iff.2 ⟨0, by simp⟩)).1 (Projectivization.mk_rep
      (Projectivization.mk ℝ (![1, √2] : Fin 2 → ℝ) (Function.ne_iff.2 ⟨0, by simp⟩)))
  rw [← ht, Fin.sum_univ_succ, Fin.sum_univ_one]
  show algebraMap ℚ ℝ (a 0) * ((t : ℝ) * 1) + algebraMap ℚ ℝ (a 1) * ((t : ℝ) * √2) ≠ 0
  have ht0 : (t : ℝ) ≠ 0 := t.ne_zero
  intro h
  by_cases h1 : a 1 = 0
  · have h0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
    rw [h1, map_zero, zero_mul, add_zero, mul_one] at h
    exact mul_ne_zero ((map_ne_zero _).2 h0) ht0 h
  · have h1' : algebraMap ℚ ℝ (a 1) ≠ 0 := (map_ne_zero _).2 h1
    have h2 : algebraMap ℚ ℝ (a 0) + algebraMap ℚ ℝ (a 1) * √2 = 0 :=
      (mul_eq_zero.1 (show (t : ℝ) * (algebraMap ℚ ℝ (a 0) + algebraMap ℚ ℝ (a 1) * √2) = 0 by
        linear_combination h)).resolve_left ht0
    have hs : algebraMap ℚ ℝ (-a 0 / a 1) = √2 := by
      rw [map_div₀, map_neg, div_eq_iff h1']
      linear_combination -h2
    exact irrational_sqrt_two ⟨-a 0 / a 1, hs⟩

/-- `Ω^d(K) = ∅` for `d ≥ 1`: every `K`-point lies on a `K`-rational hyperplane. -/
theorem drinfeldUpperHalfSpace_self_eq_empty {d : ℕ} (hd : 1 ≤ d) :
    drinfeldUpperHalfSpace K K d = ∅ := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  rw [drinfeldUpperHalfSpace, Set.mem_ofPred_eq] at hx
  by_cases h0 : x.rep 0 = 0
  · refine hx (Pi.single 0 1) (Function.ne_iff.2 ⟨0, by simp⟩) ?_
    simp [Pi.single_apply, h0]
  · refine hx (Pi.single 0 (x.rep 1) - Pi.single 1 (x.rep 0))
      (Function.ne_iff.2 ⟨1, by simpa using h0⟩) ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

open scoped LinearAlgebra.Projectivization in
/-- `Ω^1(C) = ℙ^1(C) − ℙ^1(K)`: `x` is in `Ω^1` iff its representative is not a `C`-multiple
of the image of a nonzero vector of `K^2`. -/
theorem mem_drinfeldUpperHalfSpace_one_iff (x : ℙ C (Fin 2 → C)) :
    x ∈ drinfeldUpperHalfSpace K C 1 ↔
      ¬ ∃ (v : Fin 2 → K) (_ : v ≠ 0) (t : C), x.rep = t • fun i ↦ algebraMap K C (v i) := by
  show (∀ a : Fin 2 → K, a ≠ 0 → ∑ i : Fin 2, algebraMap K C (a i) * x.rep i ≠ 0) ↔ _
  simp only [Fin.sum_univ_two]
  constructor
  · rintro hx ⟨v, hv, t, ht⟩
    have hv' : ![v 1, -v 0] ≠ 0 := fun h ↦ hv (funext fun i ↦ by
      fin_cases i
      · simpa using congrFun h 1
      · simpa using congrFun h 0)
    refine hx ![v 1, -v 0] hv' ?_
    rw [ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
      map_neg]
    ring
  · intro hx
    by_contra hne
    push Not at hne
    obtain ⟨a, ha, hsum⟩ := hne
    apply hx
    have hv : ![a 1, -a 0] ≠ 0 := fun h ↦ ha (funext fun i ↦ by
      fin_cases i
      · simpa using congrFun h 1
      · simpa using congrFun h 0)
    by_cases h1 : a 1 = 0
    · have h0 : algebraMap K C (a 0) ≠ 0 := (map_ne_zero _).2 fun h0 ↦ ha (funext fun i ↦ by
        fin_cases i
        · exact h0
        · exact h1)
      rw [h1, map_zero, zero_mul, add_zero] at hsum
      have hx0 : x.rep 0 = 0 := (mul_eq_zero.1 hsum).resolve_left h0
      refine ⟨_, hv, -x.rep 1 / algebraMap K C (a 0), funext fun i ↦ ?_⟩
      fin_cases i
      · simp [hx0, h1]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
          smul_eq_mul, map_neg]
        field_simp
    · have h1' : algebraMap K C (a 1) ≠ 0 := (map_ne_zero _).2 h1
      refine ⟨_, hv, x.rep 0 / algebraMap K C (a 1), funext fun i ↦ ?_⟩
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
        field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
          smul_eq_mul, map_neg]
        field_simp
        linear_combination hsum

end Drinfeld

end FormalAModule.EndomorphismSanity
