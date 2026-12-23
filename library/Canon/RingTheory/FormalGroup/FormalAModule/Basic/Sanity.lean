import Canon.RingTheory.FormalGroup.FormalAModule.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

universe u

namespace FormalAModule.BasicSanity

open FormalGroup

section Helpers

variable {B : Type*} [CommRing B]

/-- `(cX)(f) = c f` for a substitutable `f`. -/
lemma smul_X_subst (c : B) {σ : Type} {f : MvPowerSeries σ B} (hf : PowerSeries.HasSubst f) :
    (c • PowerSeries.X : PowerSeries B).subst f = c • f := by
  rw [PowerSeries.subst_smul hf, PowerSeries.subst_X hf]

/-- `cX` has no constant term. -/
lemma constantCoeff_smul_X (c : B) : (c • PowerSeries.X : PowerSeries B).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_X, smul_zero]

/-- `cX` is an endomorphism of `𝔾_a`. -/
lemma smul_X_map_add (c : B) : (c • PowerSeries.X : PowerSeries B).subst
    (𝔾ₐ (R := B)).toPowerSeries = (𝔾ₐ (R := B)).toPowerSeries.subst
      fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) := by
  have hs : MvPowerSeries.HasSubst
      fun i : Fin 2 ↦ c • (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ PowerSeries.HasSubst.smul_X c i
  have hf : (fun i ↦ (c • PowerSeries.X : PowerSeries B).subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)) = fun i ↦ c • MvPowerSeries.X i :=
    funext fun i ↦ smul_X_subst c (PowerSeries.HasSubst.X i)
  rw [hf, smul_X_subst c (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₐ.zero_constantCoeff),
    𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
    MvPowerSeries.subst_X hs, _root_.smul_add]

variable (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B]

/-- The additive formal `A`-module `𝔾_a(X, Y) = X + Y`, `[a](X) = aX`, over `B`. -/
def additive : FormalAModule A B where
  law := { toFormalGroup := 𝔾ₐ }
  smul a := algebraMap A B a • PowerSeries.X
  constantCoeff_smul a := constantCoeff_smul_X _
  smul_map_add a := smul_X_map_add _
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![algebraMap A B a • (PowerSeries.X : PowerSeries B),
        algebraMap A B b • PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        exacts [PowerSeries.HasSubst.smul_X' _, PowerSeries.HasSubst.smul_X' _]
    show _ = (𝔾ₐ (R := B)).toPowerSeries.subst _
    rw [𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_X hs,
      MvPowerSeries.subst_X hs, map_add, add_smul]
    rfl
  smul_mul a b := by
    rw [smul_X_subst _ (PowerSeries.HasSubst.smul_X' _), map_mul, mul_smul]
  smul_one := by rw [map_one, one_smul]
  coeff_one_smul a := by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one]

lemma additive_smul (a : A) : (additive A B).smul a = algebraMap A B a • PowerSeries.X := rfl

end Helpers

/-- `𝔾_a(X, Y) = X + Y` with `[a](X) = aX` is a formal `A`-module for any `A`, `B`. -/
theorem exists_additive (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B] :
    ∃ M : FormalAModule A B, M.law.toFormalGroup = 𝔾ₐ ∧
      ∀ a, M.smul a = algebraMap A B a • PowerSeries.X :=
  ⟨additive A B, rfl, fun _ ↦ rfl⟩

/-- Test (`A = ℤ`, `[n]_F` is iterated formal addition): on `𝔾_m(X, Y) = X + Y + XY` every
formal `ℤ`-module has `[2](X) = F(X, X) = 2X + X²`. -/
theorem smul_two_of_law_eq_𝔾ₘ {B : Type*} [CommRing B] (M : FormalAModule ℤ B)
    (h : M.law.toFormalGroup = 𝔾ₘ) : M.smul 2 = 2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries B) := PowerSeries.HasSubst.X'
  have hs : MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries B), PowerSeries.X] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
      fin_cases i
      exacts [hX, hX]
  rw [show (2 : ℤ) = 1 + 1 from rfl, M.smul_add, M.smul_one, h, 𝔾ₘ_toPowerSeries,
    MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
    MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
  change PowerSeries.X + PowerSeries.X + PowerSeries.X * PowerSeries.X = _
  ring

/-- Non-instance: `[a](X) = swap(a) X` on `𝔾_a` over `ℤ × ℤ` is not a formal `ℤ × ℤ`-module:
the linear term of `[a]` must be `a`, not another ring endomorphism of `a`. -/
theorem not_exists_swap :
    ¬ ∃ M : FormalAModule (ℤ × ℤ) (ℤ × ℤ), ∀ a, M.smul a = a.swap • PowerSeries.X := by
  rintro ⟨M, hM⟩
  have h := M.coeff_one_smul (1, 0)
  rw [hM, PowerSeries.coeff_smul, PowerSeries.coeff_one_X, smul_eq_mul, mul_one] at h
  exact absurd (congrArg Prod.fst h) (by decide)

/-- Multiplication by any `c ∈ A`, `α(X) = cX`, is an endomorphism of the additive formal
`A`-module over `A`. -/
theorem exists_hom_smul_X (A : Type*) [CommRing A] (c : A) :
    ∃ f : (additive A A).Hom (additive A A), f.toPowerSeries = c • PowerSeries.X :=
  ⟨{ toPowerSeries := c • PowerSeries.X
     constantCoeff_eq_zero := constantCoeff_smul_X c
     map_add := smul_X_map_add c
     map_smul := fun a ↦ by
       rw [additive_smul, smul_X_subst _ (PowerSeries.HasSubst.smul_X' _),
         smul_X_subst _ (PowerSeries.HasSubst.smul_X' _), smul_smul, smul_smul, mul_comm] }, rfl⟩

/-- Non-instance: `α(X) = X²` is an endomorphism of `𝔾_a` over `𝔽₂[T]`, but not of the additive
formal `𝔽₂[T]`-module: `α([T](X)) = T²X² ≠ TX² = [T](α(X))`. -/
theorem not_exists_hom_X_sq :
    ¬ ∃ f : (additive (Polynomial (ZMod 2)) (Polynomial (ZMod 2))).Hom (additive _ _),
      f.toPowerSeries = PowerSeries.X ^ 2 := by
  rintro ⟨f, hf⟩
  have h := f.map_smul Polynomial.X
  have h2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries (Polynomial (ZMod 2))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      simp only [map_pow, PowerSeries.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow])
  rw [hf, additive_smul, PowerSeries.subst_pow (PowerSeries.HasSubst.smul_X' _),
    PowerSeries.subst_X (PowerSeries.HasSubst.smul_X' _), smul_X_subst _ h2,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul] at h
  have e : ∀ c : Polynomial (ZMod 2), (PowerSeries.C c * PowerSeries.X) ^ 2 =
      PowerSeries.C (c ^ 2) * PowerSeries.X ^ 2 := fun c ↦ by rw [map_pow]; ring
  rw [e] at h
  have h3 := congrArg (PowerSeries.coeff 2) h
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl,
    mul_one, mul_one] at h3
  have h4 := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 2) h3
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coeff_X_pow, ↓reduceIte,
    Polynomial.coeff_X, OfNat.one_ne_ofNat, one_ne_zero] at h4

/-- Non-instance: no formal `ℤ`-module over the zero ring is universal (there is no ring map from
the zero ring to `ℤ`, which carries the additive formal `ℤ`-module). -/
theorem not_isUniversal_punit (M : FormalAModule ℤ PUnit.{1}) : ¬ M.IsUniversal := by
  intro hM
  obtain ⟨φ, -, -⟩ := hM ℤ (additive ℤ ℤ)
  exact one_ne_zero ((map_one φ).symm.trans (map_zero φ))

/-- Uniqueness: an `A`-algebra endomorphism of `L` fixing a universal `M` is the identity. -/
theorem isUniversal_algHom_eq_id {A : Type*} [CommRing A] {L : Type u} [CommRing L] [Algebra A L]
    {M : FormalAModule A L} (hM : M.IsUniversal) (ψ : L →ₐ[A] L)
    (h1 : M.law.toFormalGroup.map (ψ : L →+* L) = M.law.toFormalGroup)
    (h2 : ∀ a, PowerSeries.map (ψ : L →+* L) (M.smul a) = M.smul a) : ψ = AlgHom.id A L :=
  (hM L M).unique ⟨h1, h2⟩
    ⟨FormalGroup.ext (by
      ext n
      simp only [AlgHom.id_toRingHom, map_toPowerSeries, MvPowerSeries.map_id, RingHom.id_apply]),
    fun a ↦ by
      ext n
      simp only [AlgHom.id_toRingHom, PowerSeries.map_id, id_eq]⟩

section Uniformizer

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma one_notMem_maximalIdeal' : (1 : R) ∉ IsLocalRing.maximalIdeal R := fun h ↦
  (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal 1).mp h)) isUnit_one

lemma card_residue_ne_one : Nat.card (R ⧸ IsLocalRing.maximalIdeal R) ≠ 1 := by
  intro h
  obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.mp h
  apply one_notMem_maximalIdeal' (R := R)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact @Subsingleton.elim _ hs _ _

/-- `π(F)` lies in the maximal ideal (it is `0` or has `[π(F)](X) ≡ X^q`, `q ≠ 1`, mod `𝔪`). -/
theorem uniformizer_mem_maximalIdeal (M : FormalAModule R R) :
    M.uniformizer ∈ IsLocalRing.maximalIdeal R := by
  unfold FormalAModule.uniformizer
  split_ifs with h
  · have h1 := h.choose_spec 1
    rw [M.coeff_one_smul, PowerSeries.coeff_X_pow, if_neg (Ne.symm card_residue_ne_one),
      sub_zero] at h1
    exact h1
  · exact zero_mem _

/-- Degenerate: the additive formal module (not of height `1`) has no Frobenius lift, so its
`π(F)` is the decided value `0`. -/
theorem uniformizer_additive : (additive R R).uniformizer = 0 := by
  unfold FormalAModule.uniformizer
  rw [dif_neg]
  rintro ⟨ϖ, h⟩
  have h1 := h (Nat.card (R ⧸ IsLocalRing.maximalIdeal R))
  rw [additive_smul, PowerSeries.coeff_X_pow, if_pos rfl, PowerSeries.coeff_smul,
    PowerSeries.coeff_X, if_neg card_residue_ne_one, smul_zero, zero_sub, neg_mem_iff] at h1
  exact one_notMem_maximalIdeal' h1

/-- Characterisation: if `ϖ` is the only Frobenius lift of `F`, then `π(F) = ϖ`. -/
theorem uniformizer_eq_of_isFrobeniusLift (M : FormalAModule R R) {ϖ : R}
    (h : M.IsFrobeniusLift ϖ) (hu : ∀ ϖ', M.IsFrobeniusLift ϖ' → ϖ' = ϖ) :
    M.uniformizer = ϖ := by
  have he : ∃ ϖ, M.IsFrobeniusLift ϖ := ⟨ϖ, h⟩
  rw [FormalAModule.uniformizer, dif_pos he]
  exact hu _ he.choose_spec

end Uniformizer

lemma card_quot_int (p : ℕ) : Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma card_quot_two : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := card_quot_int 2

/-- `ϖX + X^q ∈ ℰ_π` whenever `q = #(A/(ϖ)) ≥ 2` (the source's setting). -/
theorem lubinTateSeries_test {A : Type*} [CommRing A] (ϖ : A)
    (hq : 2 ≤ Nat.card (A ⧸ Ideal.span {ϖ})) :
    ϖ • PowerSeries.X + PowerSeries.X ^ Nat.card (A ⧸ Ideal.span {ϖ}) ∈
      PowerSeries.lubinTateSeries ϖ := by
  have h0 : 0 ≠ Nat.card (A ⧸ Ideal.span {ϖ}) := by omega
  have h1 : 1 ≠ Nat.card (A ⧸ Ideal.span {ϖ}) := by omega
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_zero_X, PowerSeries.coeff_X_pow, if_neg h0, smul_zero, _root_.add_zero]
  · rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow,
      if_neg h1, smul_eq_mul, mul_one, _root_.add_zero]
  · rw [map_add, add_sub_cancel_right, PowerSeries.coeff_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Degenerate (`q = #(A/(ϖ)) = 0` when `A/(ϖ)` is infinite): `ℰ_0` over `ℤ` is empty, since
`e ≡ X⁰ = 1` modulo `0` contradicts `e(0) = 0`. -/
theorem lubinTateSeries_int_zero : PowerSeries.lubinTateSeries (0 : ℤ) = ∅ := by
  have h0 : Nat.card (ℤ ⧸ Ideal.span {(0 : ℤ)}) = 0 := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl,
      Nat.card_congr (RingEquiv.quotientBot ℤ).toEquiv, Nat.card_eq_zero_of_infinite]
  refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq, h0, pow_zero] at he
  obtain ⟨hc, -, h⟩ := he
  have h1 := h 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc, PowerSeries.coeff_zero_one, zero_sub,
    neg_mem_iff, Ideal.mem_span_singleton, zero_dvd_iff] at h1
  exact one_ne_zero h1

/-- Non-instance: `X²` is not in `ℰ_2` over `ℤ` (its linear coefficient is `0`, not `2`). -/
theorem X_sq_notMem_lubinTateSeries :
    (PowerSeries.X ^ 2 : PowerSeries ℤ) ∉ PowerSeries.lubinTateSeries (2 : ℤ) := by
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq]
  rintro ⟨-, h, -⟩
  rw [PowerSeries.coeff_X_pow, if_neg (by decide)] at h
  exact absurd h (by decide)

/-- Non-instance: for a non-unit `ϖ` with `q = #(A/(ϖ)) ≥ 2`, `ϖX ∉ ℰ_π` (it is not `≡ X^q`
modulo `ϖ`). -/
theorem smul_X_notMem_lubinTateSeries {A : Type*} [CommRing A] (ϖ : A) (hϖ : ¬ IsUnit ϖ)
    (hq : 2 ≤ Nat.card (A ⧸ Ideal.span {ϖ})) :
    ϖ • PowerSeries.X ∉ PowerSeries.lubinTateSeries ϖ := by
  rw [PowerSeries.lubinTateSeries, Set.mem_ofPred_eq]
  rintro ⟨-, -, h⟩
  have h2 := h (Nat.card (A ⧸ Ideal.span {ϖ}))
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_X, if_neg (by omega), PowerSeries.coeff_X_pow,
    if_pos rfl, smul_zero, zero_sub, neg_mem_iff, Ideal.mem_span_singleton] at h2
  exact hϖ (isUnit_of_dvd_one h2)

/-- For `M = ϖ · 1`, `r ≥ 1` and `q = #(A/(ϖ)) ≥ 2`, the tuple
`d_i(X) = ϖX_i + X_i^{q^r}` lies in `E_{M,r}`. -/
theorem lubinTateTuples_test {A : Type*} [CommRing A] {m : ℕ} (ϖ : A) (r : ℕ)
    (hq : 2 ≤ Nat.card (A ⧸ Ideal.span {ϖ})) (hr : 1 ≤ r) :
    (fun i : Fin m ↦ ϖ • MvPowerSeries.X i + MvPowerSeries.X i ^ Nat.card (A ⧸ Ideal.span {ϖ}) ^ r)
      ∈ MvPowerSeries.lubinTateTuples ϖ (ϖ • (1 : Matrix (Fin m) (Fin m) A)) r := by
  classical
  have hk : 2 ≤ Nat.card (A ⧸ Ideal.span {ϖ}) ^ r :=
    hq.trans (le_self_pow (by omega) (by omega))
  rw [MvPowerSeries.lubinTateTuples, Set.mem_ofPred_eq]
  intro i
  refine ⟨?_, fun j ↦ ?_, fun n ↦ ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, MvPowerSeries.coeff_smul,
      MvPowerSeries.coeff_zero_X, MvPowerSeries.coeff_X_pow,
      if_neg (Finsupp.single_ne_zero.mpr (by omega)).symm, mul_zero, _root_.add_zero]
  · have h2 : Finsupp.single j 1 ≠ Finsupp.single i (Nat.card (A ⧸ Ideal.span {ϖ}) ^ r) := by
      rw [Ne, Finsupp.single_eq_single_iff]
      rintro (⟨-, h⟩ | ⟨h, -⟩) <;> omega
    rw [map_add, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X_pow,
      if_neg h2, _root_.add_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Finsupp.single_left_inj one_ne_zero]
    rcases eq_or_ne j i with rfl | hij
    · simp only [↓reduceIte, mul_one]
    · simp only [hij, ↓reduceIte, mul_zero, Ne.symm hij]
  · rw [map_add, add_sub_cancel_right, MvPowerSeries.coeff_smul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- Non-instance: over `ℤ` with `ϖ = 2`, `m = r = 1`, `M = (2)`, the pure power `X^{q^r} = X²`
is not in `E_{M,r}` (its linear term is `0`, not `MX = 2X`). -/
theorem pow_notMem_lubinTateTuples :
    (fun i : Fin 1 ↦ (MvPowerSeries.X i : MvPowerSeries (Fin 1) ℤ) ^
      Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) ^ 1) ∉
      MvPowerSeries.lubinTateTuples (2 : ℤ) ((2 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 := by
  classical
  rw [MvPowerSeries.lubinTateTuples, Set.mem_ofPred_eq]
  intro h
  have h1 := (h 0).2.1 0
  rw [card_quot_two, MvPowerSeries.coeff_X_pow, if_neg (by
    rw [Finsupp.single_eq_single_iff]; omega), Matrix.smul_apply, Matrix.one_apply_eq] at h1
  exact absurd h1 (by decide)

/-- Degenerate (`m = 0`): `E_{M,r}` is the whole (one-point) set of empty tuples. -/
theorem lubinTateTuples_fin_zero {A : Type*} [CommRing A] (ϖ : A)
    (M : Matrix (Fin 0) (Fin 0) A) (r : ℕ) : MvPowerSeries.lubinTateTuples ϖ M r = Set.univ :=
  Set.eq_univ_of_forall fun _ i ↦ i.elim0

section Drinfeld

variable (p : ℕ) [Fact p.Prime]

/-- The Frobenius twist of `𝔽_p{τ}` (the one fixed by `DrinfeldModule`). -/
local instance frobAction : MulSemiringAction (Multiplicative ℕ) (ZMod p) :=
  MulSemiringAction.compHom (ZMod p) (powersHom (ZMod p →+* ZMod p) (frobenius (ZMod p) p))

/-- `𝔽_p` as an `𝔽_p[T]`-field through `T ↦ 0`. -/
abbrev evalZeroAlgebra : Algebra (Polynomial (ZMod p)) (ZMod p) :=
  Polynomial.constantCoeff.toAlgebra

lemma frob_smul (a : ZMod p) : (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a := by
  show (powersHom (ZMod p →+* ZMod p) (frobenius (ZMod p) p)) (Multiplicative.ofAdd 1) a = a
  rw [powersHom_apply, toAdd_ofAdd, pow_one, frobenius_def, ZMod.pow_card]

/-- The ring map `f ↦ f(τ)`, `𝔽_p[T] → 𝔽_p{τ}` (constants commute with `τ` over `𝔽_p`). -/
def carlitzZero : Polynomial (ZMod p) →+* SkewPolynomial (ZMod p) :=
  Polynomial.eval₂RingHom' SkewPolynomial.CRingHom SkewPolynomial.X fun a ↦ by
    show SkewPolynomial.C a * SkewPolynomial.X = SkewPolynomial.X * SkewPolynomial.monomial 0 a
    rw [SkewPolynomial.C_mul_X_eq_monomial, SkewPolynomial.X_mul_monomial,
      MulSemiringAction.toRingHom_apply, frob_smul]

lemma coeff_carlitzZero (f : Polynomial (ZMod p)) (n : ℕ) :
    (carlitzZero p f).coeff n = f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, SkewPolynomial.coeff_add, hf, hg, Polynomial.coeff_add]
  | monomial k a =>
    show (Polynomial.eval₂ SkewPolynomial.CRingHom SkewPolynomial.X
      (Polynomial.monomial k a)).coeff n = _
    rw [Polynomial.eval₂_monomial, SkewPolynomial.CRingHom_eq_C,
      SkewPolynomial.C_mul_X_pow_eq_monomial, SkewPolynomial.coeff_monomial,
      Polynomial.coeff_monomial]

/-- Degenerate: there is no Drinfeld module of the finite field `𝔽_p` over itself; every ring
map `𝔽_p → 𝔽_p{τ}` lands in the constants. -/
theorem isEmpty_drinfeldModule_zmod : IsEmpty (DrinfeldModule (ZMod p) (ZMod p) p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨a, n, hn, h⟩ := φ.nontrivial
  rw [← ZMod.natCast_zmod_val a, map_natCast, SkewPolynomial.coeff_natCast_ite, if_neg hn] at h
  simp only [Nat.cast_zero, ne_eq, not_true_eq_false] at h

/-- Instance: `T ↦ τ` is a Drinfeld module `𝔽_p[T] → 𝔽_p{τ}` over `𝔽_p` (via `T ↦ 0`). -/
theorem nonempty_drinfeldModule_polynomial :
    letI := evalZeroAlgebra p
    Nonempty (DrinfeldModule (Polynomial (ZMod p)) (ZMod p) p) := by
  let _ : Algebra (Polynomial (ZMod p)) (ZMod p) := evalZeroAlgebra p
  exact ⟨{ toRingHom := carlitzZero p
           injective := fun f g h ↦ Polynomial.ext fun n ↦ by
             rw [← coeff_carlitzZero, ← coeff_carlitzZero, h]
           coeff_zero := fun f ↦ by rw [coeff_carlitzZero]; rfl
           nontrivial := ⟨Polynomial.X, 1, one_ne_zero, by
             rw [coeff_carlitzZero, Polynomial.coeff_X_one]; exact one_ne_zero⟩ }⟩

end Drinfeld

namespace PrepWitness

variable (R : Type*) [CommRing R]

/-- The unit `1 + X` of `R[[X]]`. -/
def onePlusX : (PowerSeries R)ˣ :=
  IsUnit.unit (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries R)).mpr
    (by rw [map_add, map_one, PowerSeries.constantCoeff_X, _root_.add_zero]; exact isUnit_one))

variable {R}

/-- Substitution of `g` as a monoid map (for `Units.map`). -/
abbrev substHom {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    PowerSeries R →* MvPowerSeries τ R :=
  ((PowerSeries.substAlgHom hg : PowerSeries R →ₐ[R] MvPowerSeries τ R) :
    PowerSeries R →+* MvPowerSeries τ R)

theorem val_onePlusX : (onePlusX R : PowerSeries R) = 1 + PowerSeries.X := rfl

theorem constantCoeff_onePlusX_zpow (a : ℤ) :
    (↑(onePlusX R ^ a) : PowerSeries R).constantCoeff = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R) (onePlusX R) = 1 :=
    Units.ext (by simp [val_onePlusX])
  have h' := Units.coe_map (PowerSeries.constantCoeff (R := R) : PowerSeries R →* R)
    (onePlusX R ^ a)
  rw [map_zpow, h, one_zpow, Units.val_one] at h'
  exact h'.symm

theorem coeff_one_onePlusX_zpow_add_one (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX R ^ (a + 1)) : PowerSeries R) =
      PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) + 1 := by
  rw [zpow_add_one, Units.val_mul, val_onePlusX, mul_add, mul_one, map_add,
    PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_onePlusX_zpow]

theorem coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 (↑(onePlusX R ^ a) : PowerSeries R) = a := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih => rw [coeff_one_onePlusX_zpow_add_one, ih]; push_cast; rfl
  | pred n ih =>
    have h := coeff_one_onePlusX_zpow_add_one (R := R) (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    push_cast at h ⊢
    linear_combination -h

theorem subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (↑(onePlusX R ^ a) : PowerSeries R).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) := by
  rw [← map_zpow, Units.coe_map, ← PowerSeries.coe_substAlgHom hg]
  rfl

theorem val_map_onePlusX {τ : Type} {g : MvPowerSeries τ R} (hg : PowerSeries.HasSubst g) :
    (↑(Units.map (substHom hg) (onePlusX R)) : MvPowerSeries τ R) = 1 + g := by
  rw [Units.coe_map, val_onePlusX]
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

theorem constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).constantCoeff = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

theorem hasSubst_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.HasSubst ((↑(onePlusX R ^ a) : PowerSeries R) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

theorem subst_onePlusX_zpow_sub_one {τ : Type} {g : MvPowerSeries τ R}
    (hg : PowerSeries.HasSubst g) (a : ℤ) :
    ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst g =
      ↑(Units.map (substHom hg) (onePlusX R) ^ a) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, PowerSeries.coe_substAlgHom,
    subst_onePlusX_zpow hg]

variable (R) in
/-- The multiplicative formal `ℤ`-module `𝔾̂_m` over `R`: law `X + Y + XY`,
`[a](X) = (1 + X)^a - 1` for `a ∈ ℤ`, `(1 + X)^a` taken in the unit group of `R[[X]]`. -/
def multiplicative : _root_.FormalAModule ℤ R where
  law := { toFormalGroup := 𝔾ₘ }
  smul a := ↑(onePlusX R ^ a) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₘ (R := R)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        ((↑(onePlusX R ^ a) : PowerSeries R) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    have hw : Units.map (substHom hG) (onePlusX R) =
        Units.map (substHom (PowerSeries.HasSubst.X (0 : Fin 2))) (onePlusX R) *
        Units.map (substHom (PowerSeries.HasSubst.X (1 : Fin 2))) (onePlusX R) := by
      ext1
      rw [Units.val_mul, val_map_onePlusX, val_map_onePlusX, val_map_onePlusX,
        𝔾ₘ_toPowerSeries]
      ring
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [subst_onePlusX_zpow_sub_one hG, hw, mul_zpow, Units.val_mul, 𝔾ₘ_toPowerSeries,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 0),
      subst_onePlusX_zpow_sub_one (PowerSeries.HasSubst.X 1)]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst ![(↑(onePlusX R ^ a) : PowerSeries R) - 1,
        (↑(onePlusX R ^ b) : PowerSeries R) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (𝔾ₘ (R := R)).toPowerSeries.subst _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs,
      zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    have h : Units.map (substHom (hasSubst_onePlusX_zpow_sub_one (R := R) b)) (onePlusX R) =
        onePlusX R ^ b := by
      ext1
      rw [val_map_onePlusX, add_sub_cancel]
    rw [subst_onePlusX_zpow_sub_one (hasSubst_onePlusX_zpow_sub_one b), h, ← zpow_mul,
      mul_comm]
  smul_one := by rw [zpow_one, val_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      algebraMap_int_eq, eq_intCast]

/-- `[c]_F` is an endomorphism of the formal `A`-module `F` (`A` is commutative). -/
def smulEnd {A : Type*} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
    (M : _root_.FormalAModule A B) (c : A) : M.Hom M where
  toPowerSeries := M.smul c
  constantCoeff_eq_zero := M.constantCoeff_smul c
  map_add := M.smul_map_add c
  map_smul a := by rw [← M.smul_mul, ← M.smul_mul, mul_comm]

end PrepWitness

/-- `𝔾̂_m` over `ℤ`, the multiplicative formal `ℤ`-module `X + Y + XY`,
`[a](X) = (1 + X)^a - 1`. -/
def multiplicativeInt_prepWitness : FormalAModule ℤ ℤ := PrepWitness.multiplicative ℤ

/-- Inhabitant: the endomorphism `[2](X) = (1 + X)² - 1 = 2X + X²` of the formal `ℤ`-module
`𝔾̂_m` over `ℤ` (law `X + Y + XY`), a homomorphism of formal `ℤ`-modules that is neither the
identity nor zero.
Catalogue: ht-def-homomorphism-of-formal-a-modules. -/
def multiplicativeIntTwo_prepWitness :
    FormalAModule.Hom multiplicativeInt_prepWitness multiplicativeInt_prepWitness :=
  PrepWitness.smulEnd _ 2

end FormalAModule.BasicSanity

