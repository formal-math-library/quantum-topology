import Canon.RingTheory.FormalGroup.Height.Field
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open IsLocalRing

namespace FormalGroup.HeightFieldSanity

open FormalGroup

/-- Laws in `fgl(R)` are equal when their underlying formal group laws are. -/
theorem fgl_ext {R : Type*} [CommRing R] {Γ Δ : FGL R} (h : Γ.toFormalGroup = Δ.toFormalGroup) :
    Γ = Δ := by
  cases Γ; cases Δ; cases h; rfl

/-- Base change along the identity is the identity on objects. -/
theorem baseChange_id_obj {R : Type*} [CommRing R] (Γ : FGL R) :
    (FGL.baseChange (RingHom.id R)).obj Γ = Γ :=
  fgl_ext (FormalGroup.ext (by
    show MvPowerSeries.map (RingHom.id R) Γ.toFormalGroup.toPowerSeries = _
    rw [MvPowerSeries.map_id]; rfl))

/-- A supremum `⨆ r, ⨆ (_ : P r), r` in `ℕ∞` over a predicate true of every `r` is `⊤`. -/
theorem iSup_eq_top_of_forall {P : ℕ → Prop} (h : ∀ r, P r) :
    ⨆ (r : ℕ) (_ : P r), (r : ℕ∞) = ⊤ :=
  ENat.eq_top_iff_forall_ge.mpr fun m ↦ le_iSup₂_of_le m (h m) le_rfl

section HomHeight

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The zero homomorphism `α(X) = 0 : F → G`. -/
def zeroHom (F G : FormalGroup k) : F.Hom G where
  toPowerSeries := 0
  constantCoeff_eq_zero := map_zero _
  map_add := by
    have h0 (a : MvPowerSeries (Fin 2) k) (ha : a.constantCoeff = 0) :
        (0 : PowerSeries k).subst a = 0 := by
      rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero ha), map_zero]
    have h1 : (fun i : Fin 2 ↦ (0 : PowerSeries k).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) k)) = 0 :=
      funext fun i ↦ h0 _ (MvPowerSeries.constantCoeff_X i)
    rw [h0 _ F.zero_constantCoeff, h1,
      MvPowerSeries.subst_zero_of_constantCoeff_zero G.zero_constantCoeff]

/-- The Frobenius endomorphism `X ↦ X ^ p` of `𝔾ₐ` in characteristic `p`. -/
def frobeniusHom : (𝔾ₐ : FormalGroup k).Hom 𝔾ₐ where
  toPowerSeries := PowerSeries.X ^ p
  constantCoeff_eq_zero := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hp.out.ne_zero]
  map_add := by
    have : CharP (MvPowerSeries (Fin 2) k) p :=
      charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin 2) (R := k)) p
    have hX (a : MvPowerSeries (Fin 2) k) (h : a.constantCoeff = 0) :
        (PowerSeries.X ^ p : PowerSeries k).subst a = a ^ p := by
      rw [PowerSeries.subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero h),
        PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero h)]
    have e : (fun i : Fin 2 ↦ (PowerSeries.X ^ p : PowerSeries k).subst
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) k)) = fun i ↦ MvPowerSeries.X i ^ p :=
      funext fun i ↦ hX _ (MvPowerSeries.constantCoeff_X i)
    have ha : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) k) ^ p :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow hp.out.ne_zero]
    rw [e, hX _ (FormalGroup.zero_constantCoeff _), 𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add ha,
      MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha, add_pow_char]

/-- Test (Hazewinkel (18.3.2); Rezk §3.5): the identity homomorphism has height `0`: `X` is
not `β(X^{p^r})` for `r ≥ 1`, since its coefficient of `X` is `1`. -/
theorem height_id (F : FormalGroup k) : (Hom.id F).height p = 0 := by
  refine le_antisymm (iSup₂_le fun r ⟨β, hβ⟩ ↦ ?_) zero_le
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, le_refl]
  · exfalso
    have hndvd : ¬ p ^ r ∣ 1 := fun h ↦
      (one_lt_pow₀ hp.out.one_lt hr.ne').ne' (Nat.dvd_one.mp h)
    have h := congrArg (PowerSeries.coeff 1) hβ
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd] at h
    exact one_ne_zero (PowerSeries.coeff_one_X.symm.trans h)

/-- Test (Hazewinkel (18.3.2); Rezk §3.5): the zero homomorphism has height `∞`. -/
theorem height_zeroHom (F G : FormalGroup k) : (zeroHom F G).height p = ⊤ := by
  unfold Hom.height
  exact iSup_eq_top_of_forall fun r ↦ ⟨0, (map_zero _).symm⟩

/-- Characterisation (Hazewinkel (18.3.2)): the Frobenius `X ↦ X ^ p` of `𝔾ₐ` has height exactly
`1`: `X ^ p = β(X ^ p)` with `β = X`, but `X ^ p ≠ β(X^{p²})`, whose `X ^ p`-coefficient is `0`. -/
theorem height_frobeniusHom : (frobeniusHom (k := k) p).height p = 1 := by
  refine le_antisymm (iSup₂_le fun r ⟨β, hβ⟩ ↦ ?_)
    (le_iSup₂_of_le 1 ⟨PowerSeries.X, ?_⟩ (by simp only [Nat.cast_one, le_refl]))
  · by_contra hr
    have h1 : 1 < r := by
      by_contra h
      exact hr (by exact_mod_cast (not_lt.mp h))
    have hndvd : ¬ p ^ r ∣ p := fun h ↦ by
      have h3 : p ^ 2 ≤ p ^ r := (pow_le_pow_iff_right₀ hp.out.one_lt).mpr h1
      have h4 : p ^ 1 < p ^ 2 := pow_lt_pow_right₀ hp.out.one_lt one_lt_two
      rw [pow_one] at h4
      exact absurd (h3.trans (Nat.le_of_dvd hp.out.pos h)) (not_le.mpr h4)
    have h := congrArg (PowerSeries.coeff p) hβ
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hndvd] at h
    exact one_ne_zero ((PowerSeries.coeff_X_pow_self p).symm.trans h)
  · show PowerSeries.X ^ p = _
    rw [PowerSeries.expand_X, pow_one]

end HomHeight

section FieldHeight

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- The `n`-series has no constant term. -/
theorem constantCoeff_nSeries {R : Type*} [CommRing R] (F : FormalGroup R) (n : ℕ) :
    PowerSeries.constantCoeff (F.nSeries n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X)
      (fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X) F.zero_constantCoeff

/-- A `HasSubst` for `![a, X]`, `a` without constant term. -/
theorem hasSubst_pair (a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    MvPowerSeries.HasSubst ![a, PowerSeries.X] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    fin_cases s
    · exact ha
    · exact PowerSeries.constantCoeff_X

/-- `1 + [n]_{𝔾ₘ}(X) = (1 + X) ^ n`. -/
theorem one_add_nSeries_gm (n : ℕ) :
    1 + (𝔾ₘ : FormalGroup k).nSeries n = (1 + PowerSeries.X) ^ n := by
  induction n with
  | zero => simp only [nSeries, _root_.add_zero, pow_zero]
  | succ n ih =>
    have ha := hasSubst_pair _ (constantCoeff_nSeries (𝔾ₘ : FormalGroup k) n)
    have e : (𝔾ₘ : FormalGroup k).nSeries (n + 1) = (𝔾ₘ : FormalGroup k).nSeries n +
        PowerSeries.X + (𝔾ₘ : FormalGroup k).nSeries n * PowerSeries.X := by
      show MvPowerSeries.subst _ (𝔾ₘ : FormalGroup k).toPowerSeries = _
      rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha,
        MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
      rfl
    rw [e, pow_succ, ← ih]
    ring

/-- `[n]_{𝔾ₐ}(X) = n X`. -/
theorem nSeries_ga (n : ℕ) :
    (𝔾ₐ : FormalGroup k).nSeries n = (n : PowerSeries k) * PowerSeries.X := by
  induction n with
  | zero => simp only [nSeries, Nat.cast_zero, zero_mul]
  | succ n ih =>
    have ha := hasSubst_pair _ (constantCoeff_nSeries (𝔾ₐ : FormalGroup k) n)
    show MvPowerSeries.subst _ (𝔾ₐ : FormalGroup k).toPowerSeries = _
    rw [𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha,
      MvPowerSeries.subst_X ha]
    show (𝔾ₐ : FormalGroup k).nSeries n + PowerSeries.X = _
    rw [ih]
    push_cast
    ring

/-- Test (Hazewinkel Example 3.7; Rezk §3.5): the multiplicative law `X + Y + XY` has height `1`
over a field of characteristic `p`: `[p](X) = (1 + X) ^ p - 1 = X ^ p`. -/
theorem height_gm : (𝔾ₘ : FormalGroup k).height p = 1 := by
  have : CharP (PowerSeries k) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have hX : (𝔾ₘ : FormalGroup k).nSeries p = PowerSeries.X ^ p := by
    have h := one_add_nSeries_gm (k := k) p
    rw [add_pow_char, one_pow] at h
    exact add_left_cancel h
  have ho : ((𝔾ₘ : FormalGroup k).nSeries p).order = p := by
    rw [hX, PowerSeries.order_X_pow]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_)
    (le_iSup₂_of_le 1 ?_ (by simp only [Nat.cast_one, le_refl]))
  · rw [ho, Nat.cast_le] at hr
    have : r ≤ 1 := (pow_le_pow_iff_right₀ hp.out.one_lt).mp (by rwa [pow_one])
    exact_mod_cast this
  · rw [ho]
    simp only [pow_one, le_refl]

/-- Test (Hazewinkel Example 3.7; Rezk §3.5): the additive law `X + Y` has height `∞` over a
field of characteristic `p`: `[p](X) = pX = 0`. -/
theorem height_ga : (𝔾ₐ : FormalGroup k).height p = ⊤ := by
  have : CharP (PowerSeries k) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have h0 : (𝔾ₐ : FormalGroup k).nSeries p = 0 := by
    rw [nSeries_ga, CharP.cast_eq_zero, zero_mul]
  unfold FormalGroup.height
  rw [h0, PowerSeries.order_zero]
  exact iSup_eq_top_of_forall fun _ ↦ le_top

end FieldHeight

section MvHeight

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

/-- Degenerate (dimension zero): every `0`-dimensional law has finite height `0`; `k[[∅]] = k`
is free of rank `1 = p ^ 0` over `k[[H(X)]] = k`. -/
theorem height_dim_zero (F : MvFormalGroup k 0) : F.height p = 0 := by
  have hH : MvPowerSeries.HasSubst (F.nsmulSeries p) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ i.elim0
  have hmem (f : MvPowerSeries (Fin 0) k) : f ∈ F.pSeriesSubalgebra p := by
    rw [MvFormalGroup.pSeriesSubalgebra, dif_pos hH]
    refine (AlgHom.mem_range _).mpr ⟨algebraMap k _ (MvPowerSeries.constantCoeff f), ?_⟩
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    ext d
    obtain rfl : d = 0 := Subsingleton.elim _ _
    rw [MvPowerSeries.coeff_zero_C, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  let S := F.pSeriesSubalgebra p
  have hbij : Function.Bijective (Algebra.linearMap S (MvPowerSeries (Fin 0) k)) :=
    ⟨fun a b h ↦ Subtype.val_injective h, fun f ↦ ⟨⟨f, hmem f⟩, rfl⟩⟩
  let e := LinearEquiv.ofBijective _ hbij
  have hfin : F.IsFiniteHeight p := Module.Finite.equiv e
  rw [MvFormalGroup.height, if_pos hfin, ← e.finrank_eq, Module.finrank_self]
  simp only [Nat.log_one_right, Nat.cast_zero]

/-- `G_a^n(a, b) = a + b`. -/
theorem subst₂_additive {n : ℕ} {τ : Type} (a b : Fin n → MvPowerSeries τ k) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive k n).toFun a b = a + b := by
  funext i
  have e : (MvFormalGroup.additive k n).toFun i =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin n) k) :
        MvPowerSeries (Fin 2 × Fin n) k) := by
    show (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) : MvPowerSeries (Fin 2 × Fin n) k) = _
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [MvFormalGroup.subst₂]
  rw [e, MvPowerSeries.subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- `[m + 1]_{G_a^n}(X) = (m + 1) X`. -/
theorem nsmulSeries_additive (n m : ℕ) :
    (MvFormalGroup.additive k n).nsmulSeries (m + 1) = (m + 1) • MvPowerSeries.X := by
  induction m with
  | zero =>
    show MvPowerSeries.X = (0 + 1) • MvPowerSeries.X
    rw [_root_.zero_add, one_smul]
  | succ m ih =>
    show MvFormalGroup.subst₂ (MvFormalGroup.additive k n).toFun MvPowerSeries.X
      ((MvFormalGroup.additive k n).nsmulSeries (m + 1)) = _
    rw [subst₂_additive, ih, succ_nsmul' _ (m + 1)]

/-- Over a field of characteristic `p`, `[p]_{G_a^n}(X) = 0`. -/
theorem nsmulSeries_additive_p (n : ℕ) : (MvFormalGroup.additive k n).nsmulSeries p = 0 := by
  have : CharP (MvPowerSeries (Fin n) k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin n) (R := k)) p
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  rw [hm, nsmulSeries_additive, ← hm]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, Pi.zero_apply]

/-- Every element of `k[[H(X)]]` for `G_a^n` in characteristic `p` is a constant. -/
theorem mem_pSeriesSubalgebra_additive {n : ℕ} {s : MvPowerSeries (Fin n) k}
    (hs : s ∈ (MvFormalGroup.additive k n).pSeriesSubalgebra p) :
    ∃ c : k, s = algebraMap k _ c := by
  rw [MvFormalGroup.pSeriesSubalgebra] at hs
  split_ifs at hs with h
  · obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).mp hs
    refine ⟨MvPowerSeries.constantCoeff f, ?_⟩
    rw [MvPowerSeries.coe_substAlgHom, nsmulSeries_additive_p,
      MvPowerSeries.subst_zero_eq_C_constantCoeff, MvPowerSeries.map_C,
      MvPowerSeries.algebraMap_apply]
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hs
    exact ⟨c, hc.symm⟩

/-- Non-instance (Hazewinkel (18.3.8)): the `1`-dimensional additive law is not of finite height:
`[p](X) = 0`, so `k[[H(X)]] = k`, over which `k[[X]]` is not finitely generated. -/
theorem not_isFiniteHeight_additive : ¬ (MvFormalGroup.additive k 1).IsFiniteHeight p := by
  intro hfin
  let S := (MvFormalGroup.additive k 1).pSeriesSubalgebra p
  have : Module.Finite k S := Module.Finite.of_surjective (Algebra.linearMap k S) fun s ↦ by
    obtain ⟨c, hc⟩ := mem_pSeriesSubalgebra_additive p s.2
    exact ⟨c, Subtype.ext hc.symm⟩
  have : Module.Finite S (MvPowerSeries (Fin 1) k) := hfin
  have : Module.Finite k (MvPowerSeries (Fin 1) k) := Module.Finite.trans S _
  refine Module.Finite.not_linearIndependent_of_infinite (R := k)
    (fun m : ℕ ↦ (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) k) ^ m) ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 i)) hg
  simp only [map_sum, map_smul, MvPowerSeries.coeff_X_pow, (Finsupp.single_injective _).eq_iff,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, map_zero] at h
  rwa [if_pos hi] at h

/-- Test (Hazewinkel (18.3.8)): the `1`-dimensional additive law has height `∞`. -/
theorem height_additive : (MvFormalGroup.additive k 1).height p = ⊤ := by
  rw [MvFormalGroup.height, if_neg (not_isFiniteHeight_additive p)]

variable (A : Type*) [CommRing A] [IsLocalRing A] [CharZero A] [CharP (ResidueField A) p]

/-- Characterisation (Hazewinkel (18.3.10)): over a characteristic-zero local ring with residue
characteristic `p`, the additive law reduces to the additive law, so has height `∞`. -/
theorem heightOfReduction_additive : (MvFormalGroup.additive A 1).heightOfReduction p = ⊤ := by
  refine le_antisymm le_top (le_iInf₂ fun G hG ↦ le_of_eq ?_)
  have hGeq : G = MvFormalGroup.additive (ResidueField A) 1 :=
    MvFormalGroup.ext (funext fun i ↦ by
      rw [hG]
      show MvPowerSeries.map (residue A) (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i)) = _
      rw [map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
      rfl)
  rw [hGeq, height_additive]

/-- Degenerate (dimension zero, Hazewinkel (18.3.10)): every `0`-dimensional law over such a
local ring has height `0` by reduction. -/
theorem heightOfReduction_dim_zero (F : MvFormalGroup A 0) : F.heightOfReduction p = 0 :=
  le_antisymm (iInf₂_le_of_le (MvFormalGroup.additive (ResidueField A) 0) (fun i ↦ i.elim0)
    (height_dim_zero p _).le) zero_le

end MvHeight

section MvMultiplicative

open MvPowerSeries

/-- The `1`-dimensional multiplicative law `X + Y + XY` as an `MvFormalGroup`. -/
def multiplicativeOne (A : Type*) [CommRing A] : MvFormalGroup A 1 where
  toFun i := X (0, i) + X (1, i) + X (0, i) * X (1, i)
  truncTotal_two i := by
    rw [map_add _ (X (0, i) + X (1, i)), add_eq_left]
    ext x
    rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero, X, X, monomial_mul_monomial, one_mul,
      coeff_monomial]
    split_ifs with h1 h2 <;> try rfl
    subst h2
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at h1
    exact absurd h1 (lt_irrefl 2)
  assoc := by
    have h {τ : Type} (a b : Fin 1 → MvPowerSeries τ A) :
        MvFormalGroup.subst₂ (fun i ↦ X (0, i) + X (1, i) + X (0, i) * X (1, i)) a b =
          a + b + a * b := by
      funext i
      have e : (X (0, i) + X (1, i) + X (0, i) * X (1, i) : MvPowerSeries (Fin 2 × Fin 1) A) =
          ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
            MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin 1) A) :
            MvPowerSeries (Fin 2 × Fin 1) A) := by
        rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
          MvPolynomial.coe_X]
      simp only [MvFormalGroup.subst₂]
      rw [e, subst_coe]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_mul,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.add_apply, Pi.mul_apply]
    simp only [h]
    ring

/-- `G_m(a, b) = a + b + ab` for the `1`-dimensional multiplicative law. -/
theorem subst₂_multiplicativeOne {A : Type*} [CommRing A] {τ : Type}
    (a b : Fin 1 → MvPowerSeries τ A) :
    MvFormalGroup.subst₂ (multiplicativeOne A).toFun a b = a + b + a * b := by
  funext i
  have e : (X (0, i) + X (1, i) + X (0, i) * X (1, i) : MvPowerSeries (Fin 2 × Fin 1) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
        MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin 1) A) :
        MvPowerSeries (Fin 2 × Fin 1) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
      MvPolynomial.coe_X]
  simp only [MvFormalGroup.subst₂]
  rw [show (multiplicativeOne A).toFun i = _ from e, subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, map_mul,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Pi.add_apply, Pi.mul_apply]

/-- `1 + [m + 1]_{G_m}(X) = (1 + X) ^ (m + 1)`. -/
theorem one_add_nsmulSeries_multiplicativeOne {A : Type*} [CommRing A] (m : ℕ) :
    1 + (multiplicativeOne A).nsmulSeries (m + 1) = (1 + X) ^ (m + 1) := by
  induction m with
  | zero =>
    show 1 + X = (1 + X) ^ (0 + 1)
    rw [pow_one]
  | succ m ih =>
    show 1 + MvFormalGroup.subst₂ (multiplicativeOne A).toFun X
      ((multiplicativeOne A).nsmulSeries (m + 1)) = _
    rw [subst₂_multiplicativeOne, pow_succ, ← ih]
    ring

variable {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]

/-- The coefficient of `X ^ d` in `g(X ^ p) X ^ j`, `j < p`. -/
theorem coeff_expand_mul_X_pow (g : MvPowerSeries (Fin 1) k) {j : ℕ} (hj : j < p)
    (d : Fin 1 →₀ ℕ) :
    coeff d (expand p hp.out.ne_zero g * X 0 ^ j) =
      if d 0 % p = j then coeff (Finsupp.single 0 (d 0 / p)) g else 0 := by
  have hd : d = Finsupp.single 0 (d 0) :=
    Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  by_cases hjd : j ≤ d 0
  · have hle : Finsupp.single 0 j ≤ d := Finsupp.single_le_iff.mpr hjd
    have hsub : d - Finsupp.single 0 j = Finsupp.single 0 (d 0 - j) :=
      Finsupp.ext fun i ↦ by
        rw [Subsingleton.elim i 0, Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_same]
    rw [if_pos hle, hsub]
    split_ifs with hm
    · have e : d 0 - j = p * (d 0 / p) := by
        have := Nat.div_add_mod (d 0) p
        omega
      rw [e, ← smul_eq_mul, ← Finsupp.smul_single, coeff_expand_smul]
    · refine coeff_expand_of_not_dvd p hp.out.ne_zero g (i := 0) fun ⟨c, hc⟩ ↦ hm ?_
      rw [Finsupp.single_eq_same] at hc
      have e : d 0 = j + p * c := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  · rw [if_neg fun hle ↦ hjd (Finsupp.single_le_iff.mp hle), if_neg]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The coefficient of `X ^ {p m + j}` in `Σ_l g_l(X ^ p) X ^ l` is that of `X ^ m` in
`g_j`. -/
theorem coeff_sum_expand_mul_X_pow (g : Fin p → MvPowerSeries (Fin 1) k) (j : Fin p) (m : ℕ) :
    coeff (Finsupp.single 0 (p * m + j))
        (∑ l : Fin p, expand p hp.out.ne_zero (g l) * X 0 ^ (l : ℕ)) =
      coeff (Finsupp.single 0 m) (g j) := by
  have e1 : (p * m + j) % p = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  have e2 : (p * m + j) / p = m := by
    rw [Nat.mul_add_div hp.out.pos, Nat.div_eq_of_lt j.2, _root_.add_zero]
  rw [map_sum, Finset.sum_eq_single j]
  · rw [coeff_expand_mul_X_pow p _ j.2, Finsupp.single_eq_same, e1, e2, if_pos rfl]
  · intro l _ hl
    rw [coeff_expand_mul_X_pow p _ l.2, Finsupp.single_eq_same, e1,
      if_neg fun h ↦ hl (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- `1, X, …, X ^ {p - 1}` are linearly independent over `k[[X ^ p]]`. -/
theorem linearIndependent_X_pow :
    LinearIndependent (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range
      fun j : Fin p ↦ (X 0 : MvPowerSeries (Fin 1) k) ^ (j : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose g hg using fun j ↦ (AlgHom.mem_range _).mp (c j).2
  have hsum : ∑ j, expand p hp.out.ne_zero (g j) * X 0 ^ (j : ℕ) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hg j]
    rfl
  have hgi : g i = 0 := by
    ext m
    have hm : Finsupp.single 0 (m 0) = m :=
      Finsupp.ext fun l ↦ by rw [Subsingleton.elim l 0, Finsupp.single_eq_same]
    have h := congrArg (coeff (Finsupp.single 0 (p * m 0 + i))) hsum
    rw [coeff_sum_expand_mul_X_pow, hm] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
  exact Subtype.ext ((hg i).symm.trans (by rw [hgi, map_zero]; rfl))

/-- `1, X, …, X ^ {p - 1}` span `k[[X]]` over `k[[X ^ p]]`. -/
theorem span_X_pow :
    ⊤ ≤ Submodule.span (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range
      (Set.range fun j : Fin p ↦ (X 0 : MvPowerSeries (Fin 1) k) ^ (j : ℕ)) := by
  intro f _
  let g : Fin p → MvPowerSeries (Fin 1) k := fun j m ↦ coeff (Finsupp.single 0 (p * m 0 + j)) f
  have hg (j : Fin p) (m : Fin 1 →₀ ℕ) :
      coeff m (g j) = coeff (Finsupp.single 0 (p * m 0 + j)) f := rfl
  have hf : f = ∑ j, expand p hp.out.ne_zero (g j) * X 0 ^ (j : ℕ) := by
    ext d
    have hd : d = Finsupp.single 0 (p * (d 0 / p) +
        ((⟨d 0 % p, Nat.mod_lt _ hp.out.pos⟩ : Fin p) : ℕ)) := by
      rw [Nat.div_add_mod]
      exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
    rw [hd, coeff_sum_expand_mul_X_pow, hg, Finsupp.single_eq_same]
  rw [hf]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have e : expand p hp.out.ne_zero (g j) * X 0 ^ (j : ℕ) =
      (⟨_, AlgHom.mem_range_self _ (g j)⟩ :
        (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range) •
        (X 0 : MvPowerSeries (Fin 1) k) ^ (j : ℕ) := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The basis `1, X, …, X ^ {p - 1}` of `k[[X]]` over `k[[X ^ p]]`. -/
def basisX_pow :
    Module.Basis (Fin p) (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range
      (MvPowerSeries (Fin 1) k) :=
  Module.Basis.mk (linearIndependent_X_pow p) (span_X_pow p)

variable [CharP k p]

/-- Over a field of characteristic `p`, `[p]_{G_m}(X) = X ^ p`. -/
theorem nsmulSeries_multiplicativeOne_p :
    (multiplicativeOne k).nsmulSeries p = fun i ↦ X i ^ p := by
  have : CharP (MvPowerSeries (Fin 1) k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin 1) (R := k)) p
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  funext i
  have h := congrFun (one_add_nsmulSeries_multiplicativeOne (A := k) m) i
  rw [← hm, Pi.add_apply, Pi.one_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply,
    add_pow_char, one_pow] at h
  exact add_left_cancel h

/-- `k[[H(X)]] = k[[X ^ p]]` for the `1`-dimensional multiplicative law. -/
theorem pSeriesSubalgebra_multiplicativeOne :
    (multiplicativeOne k).pSeriesSubalgebra p =
      (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range := by
  have key (a : Fin 1 → MvPowerSeries (Fin 1) k) (h : HasSubst a) (ha : a = fun i ↦ X i ^ p) :
      (substAlgHom h).range =
        (expand p hp.out.ne_zero : MvPowerSeries (Fin 1) k →ₐ[k] _).range := by
    subst ha
    rfl
  have hH : HasSubst ((multiplicativeOne k).nsmulSeries p) := by
    rw [nsmulSeries_multiplicativeOne_p]
    exact HasSubst.X_pow hp.out.ne_zero
  rw [MvFormalGroup.pSeriesSubalgebra, dif_pos hH]
  exact key _ hH (nsmulSeries_multiplicativeOne_p p)

/-- Characterisation (Hazewinkel (18.3.8)): the `1`-dimensional multiplicative law `X + Y + XY` is
of finite height over a field of characteristic `p`: `[p](X) = X ^ p`, and `k[[X]]` is free over
`k[[X ^ p]]` on `1, X, …, X ^ {p - 1}`. -/
theorem isFiniteHeight_multiplicativeOne : (multiplicativeOne k).IsFiniteHeight p := by
  rw [MvFormalGroup.IsFiniteHeight, pSeriesSubalgebra_multiplicativeOne]
  exact Module.Finite.of_basis (basisX_pow p)

/-- Characterisation (Hazewinkel (18.3.8)): the `1`-dimensional multiplicative law has height `1`,
`k[[X]]` being free of rank `p = p ^ 1` over `k[[X ^ p]]`. -/
theorem height_multiplicativeOne : (multiplicativeOne k).height p = 1 := by
  rw [MvFormalGroup.height, if_pos (isFiniteHeight_multiplicativeOne p),
    pSeriesSubalgebra_multiplicativeOne, Module.finrank_eq_card_basis (basisX_pow p),
    Fintype.card_fin, (congrArg (Nat.log p) (pow_one p)).symm.trans (Nat.log_pow hp.out.one_lt 1),
    Nat.cast_one]

end MvMultiplicative

section Lift

/-- Characterisation (Hazewinkel (18.5.14)): a lift `F` of `Γ` reduces to `Γ`, `F̄ = Γ`. -/
theorem lift_reduction_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] {Γ : FGL (ResidueField R)} (X : Lift R Γ) :
    (FGL.baseChange (residue R)).obj X.obj.G = Γ := by
  rw [← X.obj.reduction, X.property, baseChange_id_obj]

/-- `𝔾ₘ` is preserved by every base change. -/
theorem gm_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    (𝔾ₘ : FormalGroup R).map φ = 𝔾ₘ :=
  FormalGroup.ext (by
    rw [FormalGroup.map_toPowerSeries, 𝔾ₘ_toPowerSeries, 𝔾ₘ_toPowerSeries, map_add, map_add,
      map_mul, MvPowerSeries.map_X, MvPowerSeries.map_X])

/-- Test (Hazewinkel (18.5.14)): `𝔾ₘ` over `ℤ_p` is a lift of `𝔾ₘ` over its residue field. -/
theorem exists_lift_gm (p : ℕ) [Fact p.Prime] :
    ∃ X : Lift (PadicInt p) (⟨𝔾ₘ⟩ : FGL (ResidueField (PadicInt p))), X.obj.G = ⟨𝔾ₘ⟩ :=
  ⟨⟨⟨⟨𝔾ₘ⟩, RingHom.id _, fgl_ext ((gm_map _).trans (gm_map _).symm)⟩, rfl⟩, rfl⟩

end Lift

section LubinTate

/-- The Lubin–Tate logarithm has no constant term. -/
theorem constantCoeff_lubinTateLog {K : Type*} [Field K] (ϖ : K) (q : ℕ) :
    PowerSeries.constantCoeff (lubinTateLog ϖ q) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, lubinTateLog, PowerSeries.coeff_mk,
    Nat.log_zero_right, pow_zero, if_neg one_ne_zero]

/-- The Lubin–Tate logarithm is `X` modulo degree `2`. -/
theorem coeff_one_lubinTateLog {K : Type*} [Field K] (ϖ : K) (q : ℕ) :
    PowerSeries.coeff 1 (lubinTateLog ϖ q) = 1 := by
  rw [lubinTateLog, PowerSeries.coeff_mk, Nat.log_one_right, pow_zero, pow_zero, if_pos rfl]

/-- Characterisation (Hazewinkel (1.6.8)): the coefficient of `X^{qⁱ}` in
`f(X) = Σ π^{-i} X^{qⁱ}` is `π^{-i}` (the sign of the exponent is negative). -/
theorem coeff_lubinTateLog_pow {K : Type*} [Field K] (ϖ : K) {q : ℕ} (hq : 1 < q) (i : ℕ) :
    PowerSeries.coeff (q ^ i) (lubinTateLog ϖ q) = ϖ⁻¹ ^ i := by
  rw [lubinTateLog, PowerSeries.coeff_mk, Nat.log_pow hq, if_pos rfl]

/-- `f` is a logarithm of `f⁻¹(f(X) + f(Y))`. -/
theorem isLogarithm_ofLogarithm {B : Type*} [CommRing B] (f : PowerSeries B)
    (h0 : f.constantCoeff = 0) (h1 : PowerSeries.coeff 1 f = 1) :
    IsLogarithm (FGL.ofLogarithm f h0 h1).toFormalGroup f := by
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have hG := PowerSeries.HasSubst.substInvOfIsUnit f hu
  have hinv (hg : IsUnit (PowerSeries.coeff 1 (f.substInvOfIsUnit hu))) :
      (f.substInvOfIsUnit hu).substInvOfIsUnit hg = f := by
    have hH := PowerSeries.HasSubst.substInvOfIsUnit _ hg
    calc _ = PowerSeries.subst ((f.substInvOfIsUnit hu).substInvOfIsUnit hg) PowerSeries.X :=
          (PowerSeries.subst_X hH).symm
      _ = PowerSeries.subst ((f.substInvOfIsUnit hu).substInvOfIsUnit hg)
          (PowerSeries.subst (f.substInvOfIsUnit hu) f) := by
          rw [PowerSeries.subst_substInvOfIsUnit_right f h0 hu]
      _ = f := by
          rw [PowerSeries.subst_comp_subst_apply hG hH, PowerSeries.subst_substInvOfIsUnit_right _
            (PowerSeries.constantCoeff_substInvOfIsUnit f hu) hg, PowerSeries.X_subst]
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      f.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) B) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) f h0
  have hS : PowerSeries.HasSubst (f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) B) +
      f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) B)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      rw [map_add, PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 0) f h0,
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X 1) f h0,
        _root_.add_zero])
  have hF : (FGL.ofLogarithm f h0 h1).toFormalGroup.toPowerSeries = (f.substInvOfIsUnit hu).subst
      (f.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) B) +
        f.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) B)) := by
    show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) B)
        (PowerSeries.substInvOfIsUnit (f.substInvOfIsUnit hu) _))
        (𝔾ₐ (R := B)).toPowerSeries) (f.substInvOfIsUnit hu) = _
    rw [hinv, 𝔾ₐ_toPowerSeries, MvPowerSeries.subst_add hv, MvPowerSeries.subst_X hv,
      MvPowerSeries.subst_X hv]
  refine ⟨h0, h1, ?_⟩
  rw [hF, ← PowerSeries.subst_comp_subst_apply hG hS,
    PowerSeries.subst_substInvOfIsUnit_right f h0 hu, PowerSeries.subst_X hS]

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
  {π : A} (hπ : Irreducible π)

/-- Characterisation (Hazewinkel (1.6.8)): `f = lubinTateLog π q` is a logarithm of the
Lubin–Tate law, `F(X, Y) = f⁻¹(f(X) + f(Y))`. -/
theorem isLogarithm_lubinTate :
    IsLogarithm (FGL.lubinTate A K π hπ).toFormalGroup
      (lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A))) :=
  isLogarithm_ofLogarithm _ _ _

/-- Characterisation (Hazewinkel (1.6.8)): `f([a]_F(X)) = a f(X)` (not `f(aX)`). -/
theorem lubinTateLog_subst_lubinTateSMul (a : A) :
    (lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A))).subst
        (FGL.lubinTateSMul A K π hπ a) =
      PowerSeries.C (algebraMap A K a) *
        lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A)) := by
  have h0 := constantCoeff_lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A))
  have hu : IsUnit (PowerSeries.coeff 1
      (lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A)))) := by
    rw [coeff_one_lubinTateLog]; exact isUnit_one
  have hS : PowerSeries.HasSubst (PowerSeries.C (algebraMap A K a) *
      lubinTateLog (algebraMap A K π) (Nat.card (ResidueField A))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_mul, h0, mul_zero])
  show PowerSeries.subst (PowerSeries.subst _ (PowerSeries.substInvOfIsUnit _ hu)) _ = _
  rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit _ hu) hS,
    PowerSeries.subst_substInvOfIsUnit_right _ h0 hu, PowerSeries.subst_X hS]

/-- Helper instance: the residue field of `ℤ_p` is finite (it is `𝔽_p`). -/
instance finite_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    Finite (ResidueField (PadicInt p)) :=
  Finite.of_equiv _ PadicInt.residueField.symm.toEquiv

/-- Test (Hazewinkel (1.6.8), `A = ℤ_p`, `q = p`, `π = p`): the logarithm of the Lubin–Tate
law of `ℤ_p` is `X + X^p / p + ⋯`, i.e. it has `X^p`-coefficient `1/p`. -/
theorem lubinTate_padicInt (p : ℕ) [hp : Fact p.Prime] :
    ∃ f, IsLogarithm (FGL.lubinTate (PadicInt p) (Padic p) (p : PadicInt p)
      PadicInt.irreducible_p).toFormalGroup f ∧ PowerSeries.coeff p f = (p : Padic p)⁻¹ := by
  refine ⟨_, isLogarithm_lubinTate _ _ _, ?_⟩
  have hcard : Nat.card (ResidueField (PadicInt p)) = p :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)
  rw [hcard, map_natCast]
  have h := coeff_lubinTateLog_pow (p : Padic p) hp.out.one_lt 1
  rwa [pow_one, pow_one] at h

end LubinTate

section Specialization

variable (p : ℕ) [Fact p.Prime]

/-- Degenerate (generic point, Hazewinkel §22.1): `F_v` for `v = V` over `ℤ[V]` is `F_V`. -/
theorem hazewinkelVAt_X :
    FGL.hazewinkelVAt p (MvPolynomial.X : ℕ+ → MvPolynomial ℕ+ ℤ) = FGL.hazewinkelV p := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ℕ+ ℤ)) MvPolynomial.X =
      RingHom.id _ :=
    MvPolynomial.ringHom_ext
      (fun n ↦ by simp only [MvPolynomial.eval₂Hom_eq_bind₂, eq_intCast, map_intCast])
      (fun i ↦ by
        simp only [MvPolynomial.eval₂Hom_eq_bind₂, MvPolynomial.bind₂_X_right, RingHom.id_apply])
  rw [FGL.hazewinkelVAt, h, baseChange_id_obj]

/-- Characterisation (Hazewinkel §22.1): `F_{φ ∘ v} = φ_* F_v` for a ring map `φ : B → B'`. -/
theorem hazewinkelVAt_comp {B B' : Type*} [CommRing B] [CommRing B'] (φ : B →+* B')
    (v : ℕ+ → B) :
    FGL.hazewinkelVAt p (φ ∘ v) = (FGL.baseChange φ).obj (FGL.hazewinkelVAt p v) := by
  have h : φ.comp (MvPolynomial.eval₂Hom (Int.castRingHom B) v) =
      MvPolynomial.eval₂Hom (Int.castRingHom B') (φ ∘ v) :=
    MvPolynomial.ringHom_ext
      (fun n ↦ by simp only [MvPolynomial.comp_eval₂Hom, eq_intCast, map_intCast])
      (fun i ↦ by
        simp only [MvPolynomial.comp_eval₂Hom, MvPolynomial.eval₂Hom_X', Function.comp_apply])
  refine fgl_ext (FormalGroup.ext ?_)
  show MvPowerSeries.map (MvPolynomial.eval₂Hom (Int.castRingHom B') (φ ∘ v))
      (FGL.hazewinkelV p).toFormalGroup.toPowerSeries =
    MvPowerSeries.map φ (MvPowerSeries.map (MvPolynomial.eval₂Hom (Int.castRingHom B) v)
      (FGL.hazewinkelV p).toFormalGroup.toPowerSeries)
  rw [MvPowerSeries.map_map, h]

end Specialization

end FormalGroup.HeightFieldSanity
