import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

noncomputable section

universe u

open Polynomial SphericalVariety

namespace SphericalVariety.Sanity

lemma int_linearMap_apply (f : ℤ →ₗ[ℤ] ℤ) (y : ℤ) : f y = y * f 1 := by
  simpa using f.map_smul y 1

instance isPerfPair_mul : (LinearMap.mul ℤ ℤ).IsPerfPair := by
  refine ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩,
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1, fun f => ⟨f 1, ?_⟩⟩⟩
  · ext; simp
  · ext; simp

/-- The embedding `b ↦ ±a` of `Bool` into `ℤ`, `a ≠ 0`. -/
def pm (a : ℤ) (ha : a ≠ 0) : Bool ↪ ℤ :=
  ⟨fun b => cond b a (-a), by intro x y hxy; cases x <;> cases y <;> simp at hxy ⊢ <;> omega⟩

@[simp] lemma pm_apply (a : ℤ) (ha : a ≠ 0) (b : Bool) : pm a ha b = cond b a (-a) := rfl

lemma left_ne_zero_of_mul_eq_two {a c : ℤ} (h : a * c = 2) : a ≠ 0 := by rintro rfl; simp at h

lemma right_ne_zero_of_mul_eq_two {a c : ℤ} (h : a * c = 2) : c ≠ 0 := by rintro rfl; simp at h

/-- The rank-one root datum with roots `±a ∈ X^*(T) = ℤ` and coroots `±c ∈ X_*(T) = ℤ`, `ac = 2`:
`SL_2` is `(a, c) = (2, 1)` and `PGL_2` is `(1, 2)`. -/
def rankOne (a c : ℤ) (h : a * c = 2) : RootPairing Bool ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := pm a (left_ne_zero_of_mul_eq_two h)
  coroot := pm c (right_ne_zero_of_mul_eq_two h)
  root_coroot_two i := by cases i <;> simp [h]
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;>
      simp only [LinearMap.mul_apply', smul_eq_mul, pm_apply, cond_true, cond_false,
        Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination a * h | linear_combination (-a) * h
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;>
      simp only [LinearMap.mul_apply', smul_eq_mul, pm_apply, cond_true, cond_false,
        Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      first | linear_combination c * h | linear_combination (-c) * h

/-- The base `{a}` of `rankOne a c h`. -/
def rankOneBase (a c : ℤ) (h : a * c = 2) : (rankOne a c h).Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by simpa [rankOne] using left_ne_zero_of_mul_eq_two h)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (by simpa [rankOne] using right_ne_zero_of_mul_eq_two h)
  root_mem_or_neg_mem i := by
    cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨true, by simp, by simp [rankOne]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩)
  coroot_mem_or_neg_mem i := by
    cases i
    · exact Or.inr (AddSubmonoid.subset_closure ⟨true, by simp, by simp [rankOne]⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, by simp, rfl⟩)

lemma natAbs_generator_range (f : ℤ →ₗ[ℤ] ℤ) :
    (Submodule.IsPrincipal.generator (LinearMap.range f)).natAbs = (f 1).natAbs := by
  have hS : LinearMap.range f = Ideal.span {f 1} := by
    ext x
    simp only [LinearMap.mem_range, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, (int_linearMap_apply f y).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, int_linearMap_apply f y⟩
  exact Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp
    ((Submodule.IsPrincipal.span_singleton_generator _).trans hS))

/-- `ε_{α,SL_2} = 2`: `⟨α, X_*(T)⟩ = 2ℤ` for `SL_2`. -/
theorem rootIndex_sl2 : (rankOne 2 1 (by norm_num)).rootIndex true = 2 := by
  rw [RootPairing.rootIndex, natAbs_generator_range]; simp [rankOne, RootPairing.root']

/-- `ε^∨_{α,SL_2} = ε_{α^∨,PGL_2} = 1`. -/
theorem dualRootIndex_sl2 : (rankOne 2 1 (by norm_num)).dualRootIndex true = 1 := by
  rw [RootPairing.dualRootIndex, RootPairing.rootIndex, natAbs_generator_range]
  simp [rankOne, RootPairing.root']

/-- `ε_{α,PGL_2} = 1` and `ε^∨_{α,PGL_2} = 2`. -/
theorem rootIndex_pgl2 : (rankOne 1 2 (by norm_num)).rootIndex true = 1 ∧
    (rankOne 1 2 (by norm_num)).dualRootIndex true = 2 := by
  simp only [RootPairing.dualRootIndex, RootPairing.rootIndex, natAbs_generator_range]
  simp [rankOne, RootPairing.root']

/-- `G_m\PGL_2` (restriction `X_*(T) = X_*(A_X)`, valuation cone `v ≤ 0`) is wavefront. -/
theorem isWavefront_pgl2_torusQuotient :
    IsWavefront (rankOne 1 2 (by norm_num)) (rankOneBase 1 2 (by norm_num)) LinearMap.id
      {v : ℤ | v ≤ 0} := by
  intro v
  simp only [rankOneBase, rankOne, RootPairing.root', Finset.mem_singleton, forall_eq,
    LinearMap.id_apply, pm_apply, cond_true, LinearMap.mul_apply', one_mul]
  change v ≤ 0 ↔ _
  constructor
  · intro hv; exact ⟨1, one_pos, v, hv, by simp⟩
  · rintro ⟨n, hn, y, hy, rfl⟩
    rw [nsmul_eq_mul] at hy
    have : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith

/-- `U\PGL_2` (valuation cone all of `X_*(A_X)`) is not wavefront: `v = 1` is not a multiple of an
antidominant cocharacter. -/
theorem not_isWavefront_pgl2_horospherical :
    ¬ IsWavefront (rankOne 1 2 (by norm_num)) (rankOneBase 1 2 (by norm_num)) LinearMap.id
      (Set.univ : Set ℤ) := by
  intro hw
  obtain ⟨n, hn, y, hy, hyv⟩ := (hw 1).mp trivial
  have h := hy true (by simp [rankOneBase])
  simp only [rankOne, RootPairing.root', pm_apply, cond_true, LinearMap.mul_apply',
    one_mul] at h
  simp only [LinearMap.id_apply, nsmul_eq_mul, mul_one] at hyv
  omega

variable (k : Type) [Field k]

/-- The trivial group, as a group of `k`-automorphisms of `k(x)`. -/
abbrev TrivialGroup : Type := ↥(⊥ : Subgroup (RatFunc k ≃ₐ[k] RatFunc k))

lemma smul_trivial (g : TrivialGroup k) (f : RatFunc k) : g • f = f := by
  rw [Subgroup.smul_def, Subgroup.mem_bot.mp g.2, one_smul]

/-- The coordinate `x`, a `B`-eigenfunction. -/
def xEigen : eigenfunctions k (RatFunc k) (⊤ : Subgroup (TrivialGroup k)) :=
  ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, ⟨1, fun b => by simp [smul_trivial]⟩⟩

/-- The `x`-adic valuation of `k(x)`. -/
abbrev valX : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) :=
  (idealX k).valuation (RatFunc k)

lemma isPrimeDivisorValuation_valX : IsPrimeDivisorValuation k[X] (valX k) := by
  have := (idealX k).isPrime
  refine ⟨(idealX k).valuation_surjective (RatFunc k),
    fun r => (idealX k).valuation_le_one (K := RatFunc k) r, (idealX k).asIdeal, (idealX k).isPrime,
    le_antisymm ?_ ?_, fun r => (idealX k).valuation_lt_one_iff_mem (K := RatFunc k) r⟩
  · exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _
      (by rw [Ideal.minimalPrimes_eq_subsingleton_self (I := (idealX k).asIdeal)]
          exact Set.mem_singleton _)
  · exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero X_ne_zero)

/-- `v_X` restricted to the units, as a hom to `Multiplicative ℤ`. -/
abbrev valXUnits : (RatFunc k)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map ((valX k : RatFunc k →* WithZero (Multiplicative ℤ))))

section Generic

variable {G : Type*} [Group G] [MulSemiringAction G (RatFunc k)] {B : Subgroup G}

lemma valXUnits_const :
    (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)).range.subgroupOf
      (eigenfunctions k (RatFunc k) B) ≤
    ((valXUnits k).comp (eigenfunctions k (RatFunc k) B).subtype).ker := by
  rintro ⟨f, hf⟩ ⟨u, hu⟩
  simp only [Subgroup.coe_subtype] at hu
  subst hu
  have key : valX k (algebraMap k (RatFunc k) (u : k)) = 1 := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
      IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem, idealX_span,
      Ideal.mem_span_singleton, X_dvd_iff, coeff_C_zero]
    exact u.ne_zero
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.map_eq_one_iff, ← Units.val_eq_one,
    Units.coe_map]
  exact key

/-- The order of vanishing at `0`, as an element of `X_*(A_X)`. -/
def ordX : CocharacterLattice k (RatFunc k) B :=
  -MonoidHom.toAdditiveLeft (QuotientGroup.lift _ _ (valXUnits_const k))

lemma ordX_apply (f : eigenfunctions k (RatFunc k) B) :
    ordX k (B := B) (Additive.ofMul ↑f) = -Multiplicative.toAdd (valXUnits k f) :=
  rfl

lemma ordX_eq_one (f : eigenfunctions k (RatFunc k) B)
    (hf : ((f : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X) :
    ordX k (B := B) (Additive.ofMul ↑f) = 1 := by
  rw [ordX_apply]
  have h1 : ((valXUnits k f : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-1) := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]
    rw [hf]
    exact valuation_X_eq_neg_one k
  rw [WithZero.coe_injective h1]
  rfl

end Generic

lemma ordX_mem : ordX k (B := ⊤) ∈ invariantDivisorValuations k (RatFunc k) k[X]
    (⊤ : Subgroup (TrivialGroup k)) := by
  refine ⟨valX k, isPrimeDivisorValuation_valX k, fun g f => by rw [smul_trivial], fun f => ?_⟩
  rw [ordX_apply, neg_neg, WithZero.exp]
  simp only [ofAdd_toAdd, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]

/-- Example 4.4.4 (`r = 1`, trivial group): `D^G(𝔸¹)` contains the cocharacter with value `1` on
the coordinate `x` (the order of vanishing along `{0}`). -/
theorem exists_mem_invariantDivisorValuations_affineLine :
    ∃ φ ∈ invariantDivisorValuations k (RatFunc k) k[X] (⊤ : Subgroup (TrivialGroup k)),
      φ (Additive.ofMul ↑(xEigen k)) = 1 := by
  refine ⟨ordX k, ordX_mem k, ?_⟩
  rw [ordX_apply]
  have h1 : ((valXUnits k (xEigen k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (-1) := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]
    exact valuation_X_eq_neg_one k
  rw [WithZero.coe_injective h1]
  rfl

/-- Every element of `D^G(𝔸¹)` is `≥ 0` on the regular function `x` (divisor valuations are
orders of vanishing, nonnegative on `A`). -/
theorem nonneg_of_mem_invariantDivisorValuations_affineLine
    (φ : CocharacterLattice k (RatFunc k) (⊤ : Subgroup (TrivialGroup k)))
    (hφ : φ ∈ invariantDivisorValuations k (RatFunc k) k[X] (⊤ : Subgroup (TrivialGroup k))) :
    0 ≤ φ (Additive.ofMul ↑(xEigen k)) := by
  obtain ⟨v, ⟨-, hle, -⟩, -, hv⟩ := hφ
  have hx := hle X
  rw [RatFunc.algebraMap_X] at hx
  change v ((xEigen k : (RatFunc k)ˣ) : RatFunc k) ≤ 1 at hx
  rw [hv, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  omega

/-- The translation `x ↦ x + 1`, a `k`-automorphism of `k(x)`. -/
def translate : RatFunc k ≃ₐ[k] RatFunc k :=
  IsFractionRing.algEquivOfAlgEquiv (algEquivAevalXAddC (1 : k))

lemma translate_X : translate k RatFunc.X = RatFunc.X + 1 := by
  rw [← RatFunc.algebraMap_X, translate, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    algEquivAevalXAddC_apply, aeval_X, map_add, map_one, RatFunc.algebraMap_X, map_one]

/-- The group generated by the translation `x ↦ x + 1`, acting on `k(x)`. -/
abbrev TranslationGroup : Type := ↥(Subgroup.zpowers (translate k))

/-- The coordinate `x`, an eigenfunction for the trivial subgroup `B = ⊥` of `TranslationGroup`. -/
def xEigenBot : eigenfunctions k (RatFunc k) (⊥ : Subgroup (TranslationGroup k)) :=
  ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, ⟨1, fun b => by
    obtain ⟨b, hb⟩ := b
    rw [Subgroup.mem_bot] at hb
    subst hb
    simp only [one_smul, MonoidHom.one_apply, Units.val_one]⟩⟩

/-- Under `G = ⟨x ↦ x + 1⟩` no element of `D^G(𝔸¹)` takes the value `1` on `x`: a
translation-invariant valuation with `v(x) < 1` has `v(x + 1) < 1`, hence `v(1) < 1`. -/
theorem ne_one_of_mem_invariantDivisorValuations_translate
    (φ : CocharacterLattice k (RatFunc k) (⊥ : Subgroup (TranslationGroup k)))
    (hφ : φ ∈ invariantDivisorValuations k (RatFunc k) k[X] (⊥ : Subgroup (TranslationGroup k))) :
    φ (Additive.ofMul ↑(xEigenBot k)) ≠ 1 := by
  intro h1
  obtain ⟨v, -, hinv, hv⟩ := hφ
  have hx : v RatFunc.X = WithZero.exp (-1) := by
    have := hv (xEigenBot k)
    rw [h1] at this
    exact this
  have hx1 : v (RatFunc.X + 1) = WithZero.exp (-1) := by
    rw [← hx, ← translate_X]
    exact hinv ⟨translate k, Subgroup.mem_zpowers _⟩ RatFunc.X
  have hle := v.map_sub (RatFunc.X + 1) RatFunc.X
  rw [add_sub_cancel_left, v.map_one, hx1, hx, max_self, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at hle
  omega

/-- `G = ⟨x ↦ x + 1⟩` acting on `k(x)`, `B = ⊥`: the order of vanishing at `0` is not in
`D^G(𝔸¹)`, because the divisor `{0}` is not translation-stable. The `G`-invariance clause
decides this: `v_X` meets every other clause. -/
theorem ordX_not_mem_invariantDivisorValuations_translate :
    ordX k ∉ invariantDivisorValuations k (RatFunc k) k[X] (⊥ : Subgroup (TranslationGroup k)) :=
  fun h => ne_one_of_mem_invariantDivisorValuations_translate k _ h (ordX_eq_one k _ rfl)

lemma valX_algebraMap_eq_one {b : k[X]} (hb : ¬ X ∣ b) :
    valX k (algebraMap k[X] (RatFunc k) b) = 1 := by
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem, idealX_span,
    Ideal.mem_span_singleton]
  exact hb

lemma valuation_algebraMap_of_ne_zero (w : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
    (hw : ∀ b : k[X], ¬ X ∣ b → w (algebraMap k[X] (RatFunc k) b) = 1) {a : k[X]} (ha : a ≠ 0) :
    w (algebraMap k[X] (RatFunc k) a) = w RatFunc.X ^ a.rootMultiplicity 0 := by
  obtain ⟨q, hq, hndvd⟩ := a.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ha 0
  rw [C_0, sub_zero] at hq hndvd
  generalize a.rootMultiplicity 0 = n at hq ⊢
  rw [hq, map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X, hw q hndvd, mul_one]

lemma eq_valX (w : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)))
    (hw : ∀ b : k[X], ¬ X ∣ b → w (algebraMap k[X] (RatFunc k) b) = 1)
    (hX : w RatFunc.X = WithZero.exp (-1)) : w = valX k := by
  have hpoly (a : k[X]) : w (algebraMap k[X] (RatFunc k) a) =
      valX k (algebraMap k[X] (RatFunc k) a) := by
    by_cases ha : a = 0
    · simp [ha]
    rw [valuation_algebraMap_of_ne_zero k w hw ha,
      valuation_algebraMap_of_ne_zero k (valX k) (fun b => valX_algebraMap_eq_one k) ha, hX,
      valuation_X_eq_neg_one]
  ext f
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, hpoly, hpoly]

/-- A prime-divisor valuation of `k[x]` with `v(x) < 1` is `v_X`. -/
lemma eq_valX_of_lt_one {v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))}
    (hv : IsPrimeDivisorValuation k[X] v) (hX : v RatFunc.X < 1) : v = valX k := by
  obtain ⟨hsurj, hle, p, hp, -, hcent⟩ := hv
  have hXp : X ∈ p := (hcent X).mp (by rwa [RatFunc.algebraMap_X])
  have hw (b : k[X]) (hb : ¬ X ∣ b) : v (algebraMap k[X] (RatFunc k) b) = 1 := by
    refine le_antisymm (hle b) (not_lt.mp fun hlt => hp.ne_top ?_)
    obtain ⟨u, w, huw⟩ := (irreducible_X.coprime_iff_not_dvd).mpr hb
    rw [Ideal.eq_top_iff_one, ← huw]
    exact p.add_mem (p.mul_mem_left u hXp) (p.mul_mem_left w ((hcent b).mp hlt))
  have hX0 : v RatFunc.X ≠ 0 := by simp [RatFunc.X_ne_zero]
  set m := WithZero.log (v RatFunc.X) with hm
  have hvX : v RatFunc.X = WithZero.exp m := (WithZero.exp_log hX0).symm
  have hmneg : m < 0 := by
    rw [hvX, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hX
    exact hX
  obtain ⟨f, hf⟩ := hsurj (WithZero.exp (-1))
  have hnum : f.num ≠ 0 := by
    intro h
    rw [RatFunc.num_eq_zero_iff.mp h, map_zero] at hf
    exact WithZero.exp_ne_zero hf.symm
  rw [← RatFunc.num_div_denom f, map_div₀, valuation_algebraMap_of_ne_zero k v hw hnum,
    valuation_algebraMap_of_ne_zero k v hw (RatFunc.denom_ne_zero f), hvX, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_inj] at hf
  have hmul : m * ((f.denom.rootMultiplicity 0 : ℤ) - f.num.rootMultiplicity 0) = 1 := by
    simp only [nsmul_eq_mul] at hf
    linear_combination -hf
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h
  · rw [h] at hmneg; exact absurd hmneg (by decide)
  · exact eq_valX k v hw (by rw [hvX, h])

/-- The scaling `x ↦ t x`, a `k`-automorphism of `k(x)`. -/
def scale (t : kˣ) : RatFunc k ≃ₐ[k] RatFunc k :=
  letI : Invertible (t : k) := t.invertible
  IsFractionRing.algEquivOfAlgEquiv (algEquivCMulXAddC (t : k) 0)

lemma scale_algebraMap (t : kˣ) (a : k[X]) :
    scale k t (algebraMap k[X] (RatFunc k) a) =
      algebraMap k[X] (RatFunc k) (a.comp (C (t : k) * X + C 0)) := by
  rw [scale, IsFractionRing.algEquivOfAlgEquiv_algebraMap, algEquivCMulXAddC_apply,
    comp_eq_aeval]

/-- `G_m`, as the group generated by the scalings of `k(x)`. -/
abbrev Gm : Type := ↥(Subgroup.closure (Set.range (scale k)))

lemma not_X_dvd_comp {b : k[X]} (hb : ¬ X ∣ b) (t : kˣ) : ¬ X ∣ b.comp (C (t : k) * X + C 0) := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_comp] at *
  simpa using hb

lemma valX_scale (t : kˣ) (f : RatFunc k) : valX k (scale k t f) = valX k f := by
  have h := eq_valX k ((valX k).comap (scale k t : RatFunc k →+* RatFunc k))
    (fun b hb => by
      simp only [Valuation.comap_apply, RingHom.coe_coe, scale_algebraMap]
      exact valX_algebraMap_eq_one k (not_X_dvd_comp k hb t))
    (by
      simp only [Valuation.comap_apply, RingHom.coe_coe]
      rw [← RatFunc.algebraMap_X, scale_algebraMap, X_comp, C_0, add_zero, map_mul,
        map_mul, RatFunc.algebraMap_X, valX_algebraMap_eq_one k (b := C (t : k)), one_mul,
        valuation_X_eq_neg_one]
      rw [X_dvd_iff, coeff_C_zero]
      exact t.ne_zero)
  exact congrArg (fun w : Valuation (RatFunc k) (WithZero (Multiplicative ℤ)) => w f) h

lemma valX_smul (g : Gm k) (f : RatFunc k) : valX k (g • f) = valX k f := by
  obtain ⟨g, hg⟩ := g
  change valX k (g f) = valX k f
  induction hg using Subgroup.closure_induction generalizing f with
  | mem g hg => obtain ⟨t, rfl⟩ := hg; exact valX_scale k t f
  | one => rfl
  | mul g h _ _ hg hh => exact (hg (h f)).trans (hh f)
  | inv g _ hg => rw [← hg (g⁻¹ f)]; simp

/-- A scaling-invariant prime divisor of `𝔸¹` is `{0}`: its valuation has `v(x) < 1`. -/
lemma lt_one_of_scale_invariant [IsAlgClosed k]
    {v : Valuation (RatFunc k) (WithZero (Multiplicative ℤ))} (hv : IsPrimeDivisorValuation k[X] v)
    (hinv : ∀ (t : kˣ) (f : RatFunc k), v (scale k t f) = v f) : v RatFunc.X < 1 := by
  obtain ⟨-, hle, p, hp, hh, hcent⟩ := hv
  have hne : p ≠ ⊥ := fun h => by
    rw [h, Ideal.height_eq_zero_iff_eq_bot.mpr rfl] at hh
    exact zero_ne_one hh
  have hpr := Submodule.IsPrincipal.prime_generator_of_isPrime p hne
  set f := Submodule.IsPrincipal.generator p
  have hf := eq_X_add_C_of_degree_eq_one
    (IsAlgClosed.degree_eq_one_of_irreducible k hpr.irreducible)
  have hfp : f ∈ p := Submodule.IsPrincipal.generator_mem p
  have hcomp (t : kˣ) : f.comp (C (t : k) * X + C 0) ∈ p := by
    rw [← hcent, ← scale_algebraMap, hinv, hcent]
    exact hfp
  set c := f.leadingCoeff
  set b := f.coeff 0
  have hb : b = 0 := by
    classical
    by_contra hb
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have hc : C ((t - 1) * b) ∈ p := by
      have := p.sub_mem (p.mul_mem_left (C t) hfp) (hcomp (Units.mk0 t ht.1))
      convert this using 1
      rw [hf]
      simp only [Units.val_mk0, add_comp, mul_comp, C_comp, X_comp, C_0, add_zero, map_mul,
        map_sub, map_one]
      ring
    exact hp.ne_top (p.eq_top_of_isUnit_mem hc (isUnit_C.mpr (IsUnit.mk0 _
      (mul_ne_zero (sub_ne_zero.mpr ht.2) hb))))
  have hXp : X ∈ p := by
    have hlc : c ≠ 0 := leadingCoeff_ne_zero.mpr hpr.ne_zero
    have := p.mul_mem_left (C c⁻¹) hfp
    rw [hf, hb, C_0, add_zero, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul] at this
    exact this
  rw [← RatFunc.algebraMap_X]
  exact (hcent X).mpr hXp

lemma valX_eq_exp_ordX {G : Type*} [Group G] [MulSemiringAction G (RatFunc k)] {B : Subgroup G}
    (f : eigenfunctions k (RatFunc k) B) :
    valX k ((f : (RatFunc k)ˣ) : RatFunc k) =
      WithZero.exp (-ordX k (B := B) (Additive.ofMul ↑f)) := by
  rw [ordX_apply, neg_neg, WithZero.exp]
  simp only [ofAdd_toAdd, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, WithZero.coe_unitsWithZeroEquiv_eq_units_val, Units.coe_map]

/-- Example 4.4.4 (`r = 1`): for `k` algebraically closed and `G = G_m` acting on `𝔸¹` by scaling,
`B = G`, `D^G(𝔸¹)` is the single cocharacter `ord_0` (value `1` on the eigenfunction `x`). -/
theorem invariantDivisorValuations_gm_affineLine [IsAlgClosed k] :
    invariantDivisorValuations k (RatFunc k) k[X] (⊤ : Subgroup (Gm k)) = {ordX k} := by
  ext φ
  constructor
  · rintro ⟨v, hv, hinv, hφ⟩
    have hvX : v = valX k := eq_valX_of_lt_one k hv (lt_one_of_scale_invariant k hv
      fun t f => hinv ⟨scale k t, Subgroup.subset_closure ⟨t, rfl⟩⟩ f)
    subst hvX
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    rw [← ofMul_toMul x, ← hf]
    have := (hφ f).symm.trans (valX_eq_exp_ordX k f)
    rwa [WithZero.exp_inj, neg_inj] at this
  · rintro rfl
    exact ⟨valX k, isPrimeDivisorValuation_valX k, valX_smul k, valX_eq_exp_ordX k⟩

lemma linearEquiv_int (w : ℤ ≃ₗ[ℤ] ℤ) (θ : ℤ) : w θ = θ ∨ w θ = -θ := by
  have hθ : w θ = θ * w 1 := by simpa using w.map_smul θ 1
  have h1 : w 1 * w.symm 1 = 1 := by
    have := w.map_smul (w.symm 1) 1
    simp only [smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply] at this
    rw [mul_comm]; exact this.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> simp [hθ, h]

/-- `X = SO_4\SO_5` (Example 9.3.7, lattice from Example 4.3.13), in `X_*(A_X) = ℤ (γ̌/2)`:
`X^*(A_X) = ℤ γ` with `γ = α + β = e₁`, one color `v̌_D = γ̌/2`, `⟨v̌_D, γ⟩ = 1`, `γ̌ = 2`,
`⟨2ρ̌, γ⟩ = 4`, `⟨v̌_D, 2ρ - 2ρ_{L(X)}⟩ = 3`, `W_X = {±1}`. The index type `Unit` is the one
spherical root `γ` of this rank-one variety. This is the example of the source (ben-zvi-sakellaridis-
venkatesh-relative, Example 9.3.7 with Example 4.3.13). -/
def so5 : VirtualColorDatum Unit ℤ where
  colors := {1}
  weylGroup := ⊤
  root _ := LinearMap.id
  coroot _ := 2
  root_coroot _ := rfl
  twoRhoCheck _ := 4
  shift := LinearMap.mul ℤ ℤ 3
  reflection_mem _ := Subgroup.mem_top _

/-- The expected virtual colors `D^v` of `SO_4\SO_5`: `(2r, θ) ∈ {(3, γ̌/2), (1, γ̌/2)}`,
once each. -/
def so5VirtualMult (p : ℤ × ℤ) : ℕ := if p = (3, 1) ∨ p = (1, 1) then 1 else 0

lemma so5_closed : so5.IsClosed so5VirtualMult := by
  refine ⟨fun θ => ?_, fun i p hp hγ => ?_⟩
  · by_cases h : θ = 1
    · subst h; simp [so5, so5VirtualMult]
    · simp [so5, h]
  · obtain ⟨p1, p2⟩ := p
    simp only [so5, LinearMap.id_apply] at hγ
    simp only [VirtualColorDatum.partner, so5, Module.reflection_apply, LinearMap.id_apply,
      smul_eq_mul, Prod.mk.injEq]
    unfold so5VirtualMult at hp ⊢
    simp only [Prod.mk.injEq] at hp ⊢
    refine ⟨?_, fun h => ?_⟩ <;> split_ifs at hp ⊢ <;> omega

lemma so5_le (m : ℤ × ℤ → ℕ) (hm : so5.IsClosed m) (p : ℤ × ℤ) : so5VirtualMult p ≤ m p := by
  obtain ⟨ha, hb⟩ := hm
  have h31 : 1 ≤ m (3, 1) := by simpa [so5] using ha 1
  have h11 : 1 ≤ m (1, 1) := by
    have := (hb () (3, 1) (by omega) (by simp [so5])).1
    simpa [VirtualColorDatum.partner, so5, Module.reflection_apply] using this
  unfold so5VirtualMult
  split_ifs with h
  · rcases h with rfl | rfl
    · exact h31
    · exact h11
  · exact Nat.zero_le _

/-- Example 9.3.7, read literally: the virtual colors `D^v` of `SO_4\SO_5` are the honest color
`(r, θ) = (3/2, γ̌/2)` and one virtual color `(1/2, γ̌/2)`, each once, and nothing else. -/
theorem virtualColors_so4_so5 (p : ℤ × ℤ) : so5.virtualColors p = so5VirtualMult p :=
  le_antisymm (Nat.sInf_le ⟨so5VirtualMult, so5_closed, rfl⟩)
    (le_csInf ⟨_, so5VirtualMult, so5_closed, rfl⟩ (by rintro _ ⟨m, hm, rfl⟩; exact so5_le m hm p))

/-- The expected weights of `Θ` for `SO_4\SO_5`: `(2r, θ) ∈ {3, 1} × {±γ̌/2}`, once each. -/
def so5Mult (p : ℤ × ℤ) : ℕ := if (p.1 = 3 ∨ p.1 = 1) ∧ (p.2 = 1 ∨ p.2 = -1) then 1 else 0

lemma so5_stable : so5.IsWeylSignStable so5Mult := by
  refine ⟨fun w _ p => ?_, fun p => ?_⟩
  · unfold so5Mult
    rcases linearEquiv_int w p.2 with h | h
    · rw [h]
    · rw [h]; split_ifs <;> omega
  · unfold so5Mult; split_ifs <;> omega

lemma so5_virtualColors_le : so5.virtualColors ≤ so5Mult := by
  rintro ⟨p1, p2⟩
  rw [virtualColors_so4_so5]
  unfold so5VirtualMult so5Mult
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

lemma so5_theta_le (m : ℤ × ℤ → ℕ) (hm : so5.IsWeylSignStable m) (hle : so5.virtualColors ≤ m)
    (p : ℤ × ℤ) : so5Mult p ≤ m p := by
  have h31 : 1 ≤ m (3, 1) := by
    have := hle (3, 1)
    rwa [virtualColors_so4_so5, so5VirtualMult, if_pos (Or.inl rfl)] at this
  have h11 : 1 ≤ m (1, 1) := by
    have := hle (1, 1)
    rwa [virtualColors_so4_so5, so5VirtualMult, if_pos (Or.inr rfl)] at this
  have h3n := hm.2 (3, 1)
  have h1n := hm.2 (1, 1)
  obtain ⟨p1, p2⟩ := p
  unfold so5Mult
  split_ifs with h
  · obtain ⟨h1 | h1, h2 | h2⟩ := h <;> subst h1 h2 <;> simp only at h3n h1n <;> omega
  · exact Nat.zero_le _

/-- Example 9.3.7: the weights of `Θ` for `SO_4\SO_5` are the virtual colors `(3/2, γ̌/2)` and
`(1/2, γ̌/2)` with their negatives, each once, and nothing else. -/
theorem thetaWeights_so4_so5 (p : ℤ × ℤ) : so5.thetaWeights p = so5Mult p :=
  le_antisymm (Nat.sInf_le ⟨so5Mult, ⟨so5_stable, so5_virtualColors_le⟩, rfl⟩)
    (le_csInf ⟨_, so5Mult, ⟨so5_stable, so5_virtualColors_le⟩, rfl⟩
      (by rintro _ ⟨m, ⟨hm, hle⟩, rfl⟩; exact so5_theta_le m hm hle p))

/-- Colors of type `T` for `PGL_2` (`X = G_m\PGL_2`), in `X_*(A_X) = ℤ (α̌/2)`: colors `s`,
`⟨α̌/2, α⟩ = 1`, `α̌ = 2`, `⟨2ρ̌, α⟩ = 2`, `⟨α̌/2, 2ρ⟩ = 1`. -/
def typeT (s : Multiset ℤ) : VirtualColorDatum Unit ℤ where
  colors := s
  weylGroup := ⊤
  root _ := LinearMap.id
  coroot _ := 2
  root_coroot _ := rfl
  twoRhoCheck _ := 2
  shift := LinearMap.id
  reflection_mem _ := Subgroup.mem_top _

/-- Multiplicity `2` on `(1, ±α̌/2)`. -/
def typeTMult (p : ℤ × ℤ) : ℕ := if p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = -1) then 2 else 0

lemma typeT_closed (s : Multiset ℤ) (hs : ∀ θ, s.count θ ≤ if θ = 1 then 2 else 0) :
    (typeT s).IsClosed typeTMult := by
  refine ⟨fun θ => ?_, fun i p hp hγ => ?_⟩
  · have := hs θ
    simp only [typeT, LinearMap.id_apply]
    unfold typeTMult
    split_ifs at this ⊢ <;> omega
  · obtain ⟨p1, p2⟩ := p
    simp only [typeT, LinearMap.id_apply] at hγ
    simp only [VirtualColorDatum.partner, typeT, Module.reflection_apply, LinearMap.id_apply,
      smul_eq_mul, Prod.mk.injEq]
    unfold typeTMult at hp ⊢
    refine ⟨?_, fun h => ?_⟩ <;> split_ifs at hp ⊢ <;> omega

/-- Two colors of type `T` with the same valuation (`G_m\PGL_2`, Remark 4.3.8): the pair
`(1/2, α̌/2)` occurs twice. -/
theorem virtualColors_typeT_two : (typeT {1, 1}).virtualColors (1, 1) = 2 := by
  have hs : ∀ θ : ℤ, ({1, 1} : Multiset ℤ).count θ ≤ if θ = 1 then 2 else 0 := by
    intro θ; by_cases h : θ = 1 <;> simp [h]
  have hup : (typeT {1, 1}).virtualColors (1, 1) ≤ typeTMult (1, 1) :=
    Nat.sInf_le ⟨typeTMult, typeT_closed _ hs, rfl⟩
  refine le_antisymm (hup.trans (by simp [typeTMult]))
    (le_csInf ⟨_, typeTMult, typeT_closed _ hs, rfl⟩ ?_)
  rintro _ ⟨m, ⟨ha, -⟩, rfl⟩
  simpa [typeT, Multiset.count_cons] using ha 1

/-- A lone color whose partner under (b) is itself acquires a virtual second copy. -/
theorem virtualColors_typeT_one : (typeT {1}).virtualColors (1, 1) = 2 := by
  have hs : ∀ θ : ℤ, ({1} : Multiset ℤ).count θ ≤ if θ = 1 then 2 else 0 := by
    intro θ; by_cases h : θ = 1 <;> simp [h]
  have hup : (typeT {1}).virtualColors (1, 1) ≤ typeTMult (1, 1) :=
    Nat.sInf_le ⟨typeTMult, typeT_closed _ hs, rfl⟩
  refine le_antisymm (hup.trans (by simp [typeTMult]))
    (le_csInf ⟨_, typeTMult, typeT_closed _ hs, rfl⟩ ?_)
  rintro _ ⟨m, ⟨ha, hb⟩, rfl⟩
  have h1 : 1 ≤ m (1, 1) := by simpa [typeT] using ha 1
  exact (hb () (1, 1) (by omega) (by simp [typeT])).2
    (by simp [VirtualColorDatum.partner, typeT, Module.reflection_apply])

end SphericalVariety.Sanity

namespace HopfAlgebra.SplitReductiveGroup.Sanity

open AlgebraicGeometry

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι Λ Λv : Type*} [Finite ι] [AddCommGroup Λ] [AddCommGroup Λv] [Module.Finite ℤ Λ]
  [Module.Finite ℤ Λv] (G : SplitReductiveGroup k H ι Λ Λv)

/-- For `X = 𝔸¹` (dimension `1`), `dim G + γ - dim X = dim G + γ - 1`. -/
theorem betaInvariant_affineLine (F : Type u) [Field F] (γ : ℤ) :
    G.betaInvariant (Spec (.of F[X])) γ = G.dim + γ - 1 := by
  have h : topologicalKrullDim (Spec (.of F[X])) = 1 := by
    change topologicalKrullDim (PrimeSpectrum F[X]) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  simp only [betaInvariant, h]
  rfl

/-- Genus `0`: `β_X = -(dim G + γ_X - dim X)`. -/
theorem globalBetaInvariant_genus_zero (X : Scheme.{u}) (γ : ℤ) :
    G.globalBetaInvariant 0 X γ = -G.betaInvariant X γ := by
  simp [globalBetaInvariant]

/-- Genus `1`: `β_X = 0`. -/
theorem globalBetaInvariant_genus_one (X : Scheme.{u}) (γ : ℤ) :
    G.globalBetaInvariant 1 X γ = 0 := by
  simp [globalBetaInvariant]

end HopfAlgebra.SplitReductiveGroup.Sanity
