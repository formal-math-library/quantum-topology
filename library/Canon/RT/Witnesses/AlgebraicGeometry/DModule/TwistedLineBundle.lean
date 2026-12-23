import Canon.AlgebraicGeometry.DModule.TwistedLineBundle
import Canon.AlgebraicGeometry.DModule.TwistedLineBundle.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open CategoryTheory MonoidalCategory Polynomial

open scoped Manifold ContDiff

universe u

namespace RT.Witnesses.AlgebraicGeometry.DModule.TwistedLineBundle

/-- The structure sheaf `O_X` of `X = colim Spec A_n`, a line bundle: `L_n = A_n`. -/
def trivialIndLineBundle (A : ℕ → CommRingCat.{u}) (f : ∀ n, A (n + 1) ⟶ A n) :
    AlgebraicGeometry.IndLineBundle A f where
  L n := 𝟙_ (ModuleCat (A n))
  invertible n := inferInstanceAs (Module.Invertible (A n) (A n))
  transition n := (Functor.Monoidal.εIso (ModuleCat.extendScalars (f n).hom)).symm

/-- `A_n = ℚ[x]/(x^{n+1})`, the `n`-th infinitesimal neighbourhood of `0 ∈ 𝔸¹_ℚ`. -/
abbrev formalDiscRing (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (ℚ[X] ⧸ Ideal.span {(X : ℚ[X]) ^ (n + 1)})

/-- The closed embedding `Spec ℚ[x]/(x^{n+1}) → Spec ℚ[x]/(x^{n+2})`. -/
def formalDiscMap (n : ℕ) : formalDiscRing (n + 1) ⟶ formalDiscRing n :=
  CommRingCat.ofHom <| Ideal.Quotient.factor <| Ideal.span_singleton_le_span_singleton.2 <|
    pow_dvd_pow X (Nat.le_succ _)

/-- The structure sheaf of the formal disc `Spf ℚ[[x]] = colim Spec ℚ[x]/(x^{n+1})`, a line
bundle on this ind-affine ind-scheme: `L_n = ℚ[x]/(x^{n+1})`, transitions `A_n ⊗ A_{n+1} ≅ A_n`. -/
def formalDiscStructureSheaf : AlgebraicGeometry.IndLineBundle formalDiscRing formalDiscMap :=
  trivialIndLineBundle formalDiscRing formalDiscMap

section NegFive

open Submodule

/-- `ℤ[√-5]`. -/
abbrev ZSqrtNegFive := ℤ√(-5)

/-- `ℤ[√-5]` has no zero divisors (its norm `a² + 5b²` vanishes only at `0`). -/
instance : NoZeroDivisors ZSqrtNegFive where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn := congr_arg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at hn
    have key (z : ZSqrtNegFive) (hz : z.norm = 0) : z = 0 := by
      rw [Zsqrtd.norm_def] at hz
      have h1 : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
      have h2 : z.re = 0 := by rw [h1] at hz; nlinarith [mul_self_nonneg z.re]
      exact Zsqrtd.ext h2 h1
    exact hn.imp (key x) (key y)

/-- `ℤ[√-5]` is a domain. -/
instance : IsDomain ZSqrtNegFive := NoZeroDivisors.to_isDomain _

/-- The fraction field `ℚ(√-5)`. -/
abbrev ZSqrtNegFiveFrac := FractionRing ZSqrtNegFive

/-- `ℤ[√-5] → ℚ(√-5)`. -/
local notation "ι₅" => algebraMap ZSqrtNegFive ZSqrtNegFiveFrac

/-- The ideal `(2, 1 + √-5)`, as a fractional ideal. -/
noncomputable def negFiveIdeal : Submodule ZSqrtNegFive ZSqrtNegFiveFrac :=
  span ZSqrtNegFive {ι₅ 2, ι₅ ⟨1, 1⟩}

/-- `(2, 1 + √-5)² = (2)`. -/
theorem negFiveIdeal_mul_self :
    negFiveIdeal * negFiveIdeal = span ZSqrtNegFive {ι₅ 2} := by
  have h2 : ι₅ 2 ∈ negFiveIdeal := subset_span (by simp)
  have h1 : ι₅ ⟨1, 1⟩ ∈ negFiveIdeal := subset_span (by simp)
  apply le_antisymm
  · rw [negFiveIdeal, span_mul_span, span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [SetLike.mem_coe, mem_span_singleton]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨2, by dsimp only; rw [Algebra.smul_def]⟩
    · exact ⟨⟨1, 1⟩, by dsimp only; rw [Algebra.smul_def, mul_comm]⟩
    · exact ⟨⟨1, 1⟩, by dsimp only; rw [Algebra.smul_def]⟩
    · exact ⟨⟨-2, 1⟩, by
        dsimp only
        rw [Algebra.smul_def, ← map_mul, ← map_mul]
        congr 1⟩
  · rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have : ι₅ 2 = ι₅ 2 * ι₅ ⟨1, 1⟩ -
        ι₅ ⟨1, 1⟩ * ι₅ ⟨1, 1⟩ -
        ι₅ 2 * ι₅ 2 := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
      congr 1
    rw [this]
    exact sub_mem (sub_mem (mul_mem_mul h2 h1) (mul_mem_mul h1 h1)) (mul_mem_mul h2 h2)

/-- `(2, 1 + √-5)` is an invertible fractional ideal. -/
theorem isUnit_negFiveIdeal : IsUnit negFiveIdeal := by
  have h2 : IsUnit (span ZSqrtNegFive {ι₅ 2}) := by
    have hne : ι₅ 2 ≠ 0 := by
      rw [← map_zero (ι₅)]
      exact (IsFractionRing.injective ZSqrtNegFive ZSqrtNegFiveFrac).ne (by decide)
    refine isUnit_iff_exists_inv.2 ⟨span ZSqrtNegFive {(ι₅ 2)⁻¹}, ?_⟩
    rw [span_mul_span, Set.singleton_mul_singleton, mul_inv_cancel₀ hne, ← one_eq_span]
  rw [← negFiveIdeal_mul_self] at h2
  exact isUnit_of_mul_isUnit_left h2

/-- `(2, 1 + √-5)` is not principal: it is not isomorphic to `ℤ[√-5]`. -/
theorem isEmpty_negFiveIdeal_linearEquiv :
    IsEmpty (negFiveIdeal ≃ₗ[ZSqrtNegFive] ZSqrtNegFive) := by
  refine ⟨fun e => ?_⟩
  set x : negFiveIdeal := e.symm 1
  have key (m : negFiveIdeal) : (m : ZSqrtNegFiveFrac) = e m • (x : ZSqrtNegFiveFrac) := by
    rw [← Submodule.coe_smul, ← LinearEquiv.map_smul, smul_eq_mul, mul_one,
      LinearEquiv.symm_apply_apply]
  obtain ⟨a, b, hab⟩ := mem_span_pair.1 x.2
  set y : ZSqrtNegFive := a * 2 + b * ⟨1, 1⟩ with hy
  have hx : (x : ZSqrtNegFiveFrac) = ι₅ y := by
    rw [← hab, hy, map_add, map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
  have inj := IsFractionRing.injective ZSqrtNegFive ZSqrtNegFiveFrac
  have e2 := key ⟨_, subset_span (by simp : ι₅ 2 ∈ _)⟩
  have e1 := key ⟨_, subset_span (by simp : ι₅ ⟨1, 1⟩ ∈ _)⟩
  rw [hx, Algebra.smul_def, ← map_mul] at e2 e1
  have n2 := congr_arg Zsqrtd.norm (inj e2)
  have n1 := congr_arg Zsqrtd.norm (inj e1)
  have hpar : y.re - y.im = 2 * (a.re - a.im - 3 * b.im) := by
    rw [hy]
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat]
    ring
  clear_value y
  rw [Zsqrtd.norm_mul] at n2 n1
  have h4 : Zsqrtd.norm (2 : ZSqrtNegFive) = 4 := rfl
  have h6 : Zsqrtd.norm (⟨1, 1⟩ : ZSqrtNegFive) = 6 := rfl
  change Zsqrtd.norm (2 : ZSqrtNegFive) = _ at n2
  rw [h4] at n2
  change Zsqrtd.norm (⟨1, 1⟩ : ZSqrtNegFive) = _ at n1
  rw [h6] at n1
  have hNy := Zsqrtd.norm_nonneg (by norm_num) y
  have hd : y.norm ∣ 2 := by
    have d4 : y.norm ∣ 4 := Dvd.intro_left _ n2.symm
    have d6 : y.norm ∣ 6 := Dvd.intro_left _ n1.symm
    simpa using dvd_sub d6 d4
  have hpos : 0 < y.norm := by
    rcases hNy.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at n2
      norm_num at n2
  have hle : y.norm ≤ 2 := Int.le_of_dvd (by norm_num) hd
  rw [Zsqrtd.norm_def] at hpos hle
  have hv2 : y.im * y.im = 0 := by nlinarith [mul_self_nonneg y.re, mul_self_nonneg y.im]
  have hv : y.im = 0 := mul_self_eq_zero.1 hv2
  rw [hv, sub_zero] at hpar
  rw [hpar, hv] at hle hpos
  generalize a.re - a.im - 3 * b.im = t at hle hpos
  have ht : t * t = 0 := by nlinarith [mul_self_nonneg t]
  rw [mul_self_eq_zero.1 ht] at hpos
  norm_num at hpos

end NegFive

/-- The line bundle on `X = Spec ℤ[√-5]` (constant tower) of the invertible ideal
`(2, 1 + √-5)`; a non-trivial element of `Pic ℤ[√-5]`. -/
def zsqrtdNegFiveIdealBundle :
    AlgebraicGeometry.IndLineBundle
      (AlgebraicGeometry.IndLineBundle.constTower (CommRingCat.of ZSqrtNegFive))
      (AlgebraicGeometry.IndLineBundle.constMaps (CommRingCat.of ZSqrtNegFive)) :=
  AlgebraicGeometry.IndLineBundle.const (CommRingCat.of ZSqrtNegFive)
    (ModuleCat.of (CommRingCat.of ZSqrtNegFive) ↥(isUnit_negFiveIdeal.unit :
      Submodule ZSqrtNegFive ZSqrtNegFiveFrac))

/-- Non-degeneracy: `zsqrtdNegFiveIdealBundle` is not isomorphic to the structure sheaf `O`. -/
theorem isEmpty_zsqrtdNegFiveIdealBundle_iso :
    IsEmpty (zsqrtdNegFiveIdealBundle.L 0 ≅
      ModuleCat.of (CommRingCat.of ZSqrtNegFive) (CommRingCat.of ZSqrtNegFive)) :=
  ⟨fun i => isEmpty_negFiveIdeal_linearEquiv.false i.toLinearEquiv⟩

/-- The line bundle on `X = colim Spec A_n` pulled back from `Spec R` along compatible maps
`g_n : R → A_n` (`g_{n+1} ≫ f_n = g_n`): `L_n = A_n ⊗_R M`, with the canonical base-change
isomorphisms `A_n ⊗_{A_{n+1}} (A_{n+1} ⊗_R M) ≅ A_n ⊗_R M`. -/
def baseChangeIndLineBundle {A : ℕ → CommRingCat.{u}} (f : ∀ n, A (n + 1) ⟶ A n)
    {R : CommRingCat.{u}} (g : ∀ n, R ⟶ A n) (hg : ∀ n, g (n + 1) ≫ f n = g n)
    (M : ModuleCat.{u} R) [Module.Invertible R M] : AlgebraicGeometry.IndLineBundle A f where
  L n := (ModuleCat.extendScalars (g n).hom).obj M
  invertible n := by
    let := (g n).hom.toAlgebra
    exact (inferInstance : Module.Invertible (A n) (TensorProduct R (A n) M))
  transition n := ((ModuleCat.extendScalarsComp (g (n + 1)).hom (f n).hom).app M).symm ≪≫
    eqToIso (by rw [← CommRingCat.hom_comp, hg])

/-- `A_n = ℤ[√-5][x]/(x^{n+1})`, the `n`-th infinitesimal neighbourhood of `x = 0` in
`𝔸¹_{ℤ[√-5]}`. -/
abbrev negFiveTruncRing (n : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (ZSqrtNegFive[X] ⧸ Ideal.span {(X : ZSqrtNegFive[X]) ^ (n + 1)})

/-- The closed embedding `Spec A_n → Spec A_{n+1}`. -/
def negFiveTruncMap (n : ℕ) : negFiveTruncRing (n + 1) ⟶ negFiveTruncRing n :=
  CommRingCat.ofHom <| Ideal.Quotient.factor <| Ideal.span_singleton_le_span_singleton.2 <|
    pow_dvd_pow X (Nat.le_succ _)

/-- The projection `Spec A_n → Spec ℤ[√-5]`, i.e. `ℤ[√-5] → A_n`. -/
def negFiveTruncUnit (n : ℕ) : CommRingCat.of ZSqrtNegFive ⟶ negFiveTruncRing n :=
  CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)

theorem negFiveTruncUnit_comp (n : ℕ) :
    negFiveTruncUnit (n + 1) ≫ negFiveTruncMap n = negFiveTruncUnit n :=
  rfl

/-- Non-degeneracy of the tower: the transition `A_{n+1} → A_n` is not injective (it kills
`x^{n+1}`), so it is not an identity. -/
theorem not_injective_negFiveTruncMap (n : ℕ) : ¬ Function.Injective (negFiveTruncMap n).hom := by
  intro h
  have h1 : (negFiveTruncMap n).hom (Ideal.Quotient.mk _ (X ^ (n + 1))) =
      (negFiveTruncMap n).hom 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h2 := Ideal.Quotient.eq_zero_iff_mem.1 (h h1)
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  simpa using h2 (n + 1) (by omega)

/-- The line bundle of the ideal `(2, 1 + √-5)` on the ind-scheme
`colim Spec ℤ[√-5][x]/(x^{n+1})`: `L_n = A_n ⊗ (2, 1 + √-5)`, with the canonical base-change
transitions. -/
def negFiveTruncBundle : AlgebraicGeometry.IndLineBundle negFiveTruncRing negFiveTruncMap :=
  baseChangeIndLineBundle negFiveTruncMap negFiveTruncUnit negFiveTruncUnit_comp
    (ModuleCat.of (CommRingCat.of ZSqrtNegFive) ↥(isUnit_negFiveIdeal.unit :
      Submodule ZSqrtNegFive ZSqrtNegFiveFrac))

/-- Non-degeneracy: no `L_n` of `negFiveTruncBundle` is isomorphic to `O = A_n` (base change
along `x ↦ 0` would make `(2, 1 + √-5)` principal). -/
theorem isEmpty_negFiveTruncBundle_iso (n : ℕ) :
    IsEmpty (negFiveTruncBundle.L n ≅ ModuleCat.of (negFiveTruncRing n) (negFiveTruncRing n)) := by
  refine ⟨fun i => ?_⟩
  let ev : negFiveTruncRing n ⟶ CommRingCat.of ZSqrtNegFive :=
    CommRingCat.ofHom <| Ideal.Quotient.lift _ constantCoeff fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp
  have hev : ev.hom.comp (negFiveTruncUnit n).hom = RingHom.id _ :=
    RingHom.ext fun a => by simp [ev, negFiveTruncUnit]
  let F := ModuleCat.extendScalars ev.hom
  let e1 : F.obj (negFiveTruncBundle.L n) ≅ ModuleCat.of (CommRingCat.of ZSqrtNegFive)
      ↥(isUnit_negFiveIdeal.unit : Submodule ZSqrtNegFive ZSqrtNegFiveFrac) :=
    ((ModuleCat.extendScalarsComp (negFiveTruncUnit n).hom ev.hom).app _).symm ≪≫
      eqToIso (by rw [hev]) ≪≫ (ModuleCat.extendScalarsId _).app _
  let e2 : F.obj (ModuleCat.of (negFiveTruncRing n) (negFiveTruncRing n)) ≅
      ModuleCat.of (CommRingCat.of ZSqrtNegFive) (CommRingCat.of ZSqrtNegFive) :=
    (Functor.Monoidal.εIso F).symm
  exact isEmpty_negFiveIdeal_linearEquiv.false (e1.symm ≪≫ F.mapIso i ≪≫ e2).toLinearEquiv

/-- Removing the degree-`(i+1)` term of `p`, of degree `≤ i + 1`, leaves degree `≤ i`. -/
theorem sub_lead_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {i : ℕ} {p : A[X]}
    (hp : p ∈ (degreeLE A ((i + 1 : ℕ) : WithBot ℕ)).restrictScalars R) :
    p - C (p.coeff (i + 1)) * X ^ (i + 1) ∈ (degreeLE A (i : WithBot ℕ)).restrictScalars R := by
  rw [Submodule.restrictScalars_mem, mem_degreeLE] at hp ⊢
  rw [degree_le_iff_coeff_zero] at hp ⊢
  intro m hm
  rw [coeff_sub, coeff_C_mul_X_pow]
  have hm' : i + 1 ≤ m := by exact_mod_cast hm
  rcases hm'.lt_or_eq with h | rfl
  · rw [if_neg h.ne', hp m (by exact_mod_cast h), sub_zero]
  · rw [if_pos rfl, sub_self]

/-- `Sym_A Θ_X = A[ξ]` with the degree filtration, for `Θ_X = A ∂` free of rank one: a ring of
differential operators in Simpson's sense, commutative (`Λ^{Dol}`). -/
def symDiffOpRing (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.DiffOpRing R A A[X] where
  ι := (Algebra.ofId A A[X]).restrictScalars R
  F i := (degreeLE A (i : WithBot ℕ)).restrictScalars R
  mono _ _ h := degreeLE_mono (WithBot.coe_le_coe.2 h)
  mul_le i j := Submodule.mul_le.2 fun p hp q hq => by
    simp only [Submodule.restrictScalars_mem, mem_degreeLE] at hp hq ⊢
    exact (degree_mul_le p q).trans (by push_cast; exact add_le_add hp hq)
  exhaustive p := ⟨p.natDegree, mem_degreeLE.2 degree_le_natDegree⟩
  zero_eq := by
    ext p
    simp only [Submodule.restrictScalars_mem, mem_degreeLE, LinearMap.mem_range,
      AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', Algebra.ofId_apply,
      Polynomial.algebraMap_eq, Nat.cast_zero]
    exact ⟨fun h => ⟨_, (eq_C_of_degree_le_zero h).symm⟩, fun ⟨a, ha⟩ => ha ▸ degree_C_le⟩
  commutator_mem i a x _ := by rw [mul_comm, sub_self]; exact zero_mem _
  fg_gr i := by
    refine ⟨{X ^ (i + 1)}, ?_, fun p hp => ?_⟩
    · simp only [Finset.coe_singleton, Set.singleton_subset_iff]
      exact mem_degreeLE.2 ((degree_X_pow_le (R := A) (i + 1)).trans le_rfl)
    · have h1 : C (p.coeff (i + 1)) * X ^ (i + 1) ∈ Submodule.span R {y | ∃ a, ∃ x ∈
          ({X ^ (i + 1)} : Finset A[X]), y = (Algebra.ofId A A[X]).restrictScalars R a * x} :=
        Submodule.subset_span ⟨p.coeff (i + 1), X ^ (i + 1), Finset.mem_singleton_self _, by simp⟩
      simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)
  gen i p hp := by
    have h1 : X * (C (p.coeff (i + 1)) * X ^ i) ∈
        (degreeLE A ((1 : ℕ) : WithBot ℕ)).restrictScalars R *
          (degreeLE A (i : WithBot ℕ)).restrictScalars R :=
      Submodule.mul_mem_mul (mem_degreeLE.2 (by simpa using degree_X_le))
        (mem_degreeLE.2 ((degree_C_mul_X_pow_le _ _).trans le_rfl))
    have h2 : X * (C (p.coeff (i + 1)) * X ^ i) = C (p.coeff (i + 1)) * X ^ (i + 1) := by ring
    rw [h2] at h1
    simpa using Submodule.add_mem_sup h1 (sub_lead_mem hp)

/-- Simpson's `Λ^{Dol} = Sym Θ_X = ℚ[x][ξ]` on the affine line `X = 𝔸¹_ℚ` over `S = Spec ℚ`. -/
def affineLineSymDiffOpRing : Algebra.DiffOpRing ℚ ℚ[X] ℚ[X][X] :=
  symDiffOpRing ℚ ℚ[X]

/-- Simpson's `Λ^{Dol} = Sym Θ_ℂ = C^ω(ℂ)[ξ]` on the Stein manifold `N = ℂ`: an analytic ring of
differential operators (commutative, degree filtration). -/
def entireSymDiffOpRing :
    Algebra.AnalyticDiffOpRing 𝓘(ℂ, ℂ) ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯[X] :=
  symDiffOpRing ℂ C^ω⟮𝓘(ℂ, ℂ), ℂ; 𝓘(ℂ, ℂ), ℂ⟯

/-- `𝔸¹_ℚ` is smooth over `ℚ`. -/
instance : Algebra.Smooth ℚ ℚ[X] := {}

/-- The pair groupoid `𝔸¹ × 𝔸¹ ⇉ 𝔸¹` over `ℚ`, presenting `Y = Spec ℚ`. -/
def affineLinePair : Algebra.AffineReflexiveGraph ℚ ℚ[X] (TensorProduct ℚ ℚ[X] ℚ[X]) :=
  Algebra.AffineReflexiveGraph.pair ℚ ℚ[X]

/-- `∂/∂x₁` along the diagonal of `𝔸¹ × 𝔸¹ ⇉ 𝔸¹`, vertical for `src`: the `src`-vertical tangent
field along the unit whose `ξ_δ = δ ∘ t^*` is `d/dx` (see `affineLinePairVertical_comp_t`). -/
def affineLinePairVertical : affineLinePair.VerticalDerivation :=
  Classical.choose (Algebra.AffineReflexiveGraph.mem_relTangent_pair ℚ ℚ[X] (derivative' (R := ℚ)))

/-- Non-degeneracy: `ξ_δ = δ ∘ t^*` is the vector field `d/dx` on `𝔸¹`. -/
theorem affineLinePairVertical_comp_t :
    affineLinePairVertical.toLinearMap ∘ₗ affineLinePair.t.toLinearMap =
      ((derivative' (R := ℚ) : Derivation ℚ ℚ[X] ℚ[X]) : Module.End ℚ ℚ[X]) :=
  (Classical.choose_spec
    (Algebra.AffineReflexiveGraph.mem_relTangent_pair ℚ ℚ[X] (derivative' (R := ℚ)))).symm

/-- The commutator with `x`, `c(P) = P ∘ x - x ∘ P`. -/
def commX : Module.End ℚ (Module.End ℚ ℚ[X]) :=
  LinearMap.mulRight ℚ (LinearMap.mulLeft ℚ X) - LinearMap.mulLeft ℚ (LinearMap.mulLeft ℚ X)

theorem commX_apply (P : Module.End ℚ ℚ[X]) :
    commX P = P * LinearMap.mulLeft ℚ X - LinearMap.mulLeft ℚ X * P := rfl

theorem commX_mul (P Q : Module.End ℚ ℚ[X]) : commX (P * Q) = P * commX Q + commX P * Q := by
  simp only [commX_apply, mul_sub, sub_mul, mul_assoc]; abel

theorem commX_pow_succ (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    (commX ^ (n + 1)) P = (commX ^ n) (commX P) := by
  rw [pow_succ, Module.End.mul_apply]

theorem commX_pow_succ' (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    (commX ^ (n + 1)) P = commX ((commX ^ n) P) := by
  rw [pow_succ', Module.End.mul_apply]

/-- An operator commuting with `x` is the multiplication by its value at `1`. -/
theorem eq_mulLeft_of_commX_eq_zero {P : Module.End ℚ ℚ[X]} (h : commX P = 0) :
    P = LinearMap.mulLeft ℚ (P 1) := by
  have hX (f : ℚ[X]) : P (X * f) = X * P f := by
    have := LinearMap.congr_fun h f
    simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  refine LinearMap.ext fun f => ?_
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hX, ih]; simp [mul_left_comm]

/-- Leibniz: `c^{m+n}(PQ) = (m+n choose m) cᵐP cⁿQ` when `c^{m+1} P = 0 = c^{n+1} Q`. -/
theorem commX_pow_mul (m : ℕ) : ∀ (n : ℕ) (P Q : Module.End ℚ ℚ[X]),
    (commX ^ (m + 1)) P = 0 → (commX ^ (n + 1)) Q = 0 →
    (commX ^ (m + n)) (P * Q) = ((m + n).choose m : ℚ) • ((commX ^ m) P * (commX ^ n) Q) := by
  induction m with
  | zero =>
    intro n
    induction n with
    | zero => intro P Q _ _; simp
    | succ n ih =>
      intro P Q hP hQ
      rw [zero_add, pow_one] at hP
      have ih' := ih P (commX Q) (by rw [zero_add, pow_one, hP]) (by rwa [← commX_pow_succ])
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul, pow_zero,
        Module.End.one_apply] at ih' ⊢
      rw [commX_pow_succ, commX_mul, hP, zero_mul, add_zero, ih', ← commX_pow_succ]
  | succ m ihm =>
    intro n
    induction n with
    | zero =>
      intro P Q hP hQ
      rw [zero_add, pow_one] at hQ
      have ih' := ihm 0 (commX P) Q (by rwa [← commX_pow_succ]) (by rw [zero_add, pow_one, hQ])
      simp only [add_zero, Nat.choose_self, Nat.cast_one, one_smul, pow_zero,
        Module.End.one_apply] at ih' ⊢
      rw [commX_pow_succ, commX_mul, hQ, mul_zero, zero_add, ih', ← commX_pow_succ]
    | succ n ihn =>
      intro P Q hP hQ
      have h1 := ihn P (commX Q) hP (by rwa [← commX_pow_succ])
      have h2 := ihm (n + 1) (commX P) Q (by rwa [← commX_pow_succ]) hQ
      rw [← commX_pow_succ] at h1
      rw [← commX_pow_succ, show m + (n + 1) = m + 1 + n by omega] at h2
      rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega, commX_pow_succ, commX_mul, map_add,
        h1, h2, ← add_smul]
      congr 1
      rw [show m + 1 + n + 1 = (m + 1 + n) + 1 by omega, show m + 1 + n = m + (n + 1) by omega,
        Nat.choose_succ_succ', Nat.cast_add, add_comm]

theorem commX_pow_mul_eq_zero {m n : ℕ} {P Q : Module.End ℚ ℚ[X]}
    (hP : (commX ^ (m + 1)) P = 0) (hQ : (commX ^ (n + 1)) Q = 0) :
    (commX ^ (m + n + 1)) (P * Q) = 0 := by
  rw [commX_pow_succ', commX_pow_mul m n P Q hP hQ, map_smul, commX_mul, ← commX_pow_succ',
    ← commX_pow_succ', hP, hQ, mul_zero, zero_mul, add_zero, smul_zero]

theorem commX_pow_eq_zero_mono {m n : ℕ} (h : m ≤ n) {P : Module.End ℚ ℚ[X]}
    (hP : (commX ^ m) P = 0) : (commX ^ n) P = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, hP, map_zero]

theorem commX_mulLeft (a : ℚ[X]) : commX (LinearMap.mulLeft ℚ a) = 0 :=
  LinearMap.ext fun f => by simp [commX_apply, mul_left_comm]

/-- `D_{𝔸¹}`: the `ℚ`-linear operators on `ℚ[x]` killed by a power of `[·, x]`. -/
def weylOps : Subalgebra ℚ (Module.End ℚ ℚ[X]) where
  carrier := {P | ∃ n, (commX ^ n) P = 0}
  mul_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨m + n + 1, commX_pow_mul_eq_zero (commX_pow_eq_zero_mono m.le_succ hP)
      (commX_pow_eq_zero_mono n.le_succ hQ)⟩
  add_mem' := by
    rintro P Q ⟨m, hP⟩ ⟨n, hQ⟩
    exact ⟨max m n, by rw [map_add, commX_pow_eq_zero_mono (le_max_left m n) hP,
      commX_pow_eq_zero_mono (le_max_right m n) hQ, add_zero]⟩
  algebraMap_mem' r := ⟨1, by
    rw [pow_one, commX_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one, sub_self]⟩

/-- `O_X → D_X`, multiplication. -/
def weylι : ℚ[X] →ₐ[ℚ] weylOps :=
  (Algebra.lmul ℚ ℚ[X]).codRestrict weylOps fun a => ⟨1, by rw [pow_one]; exact commX_mulLeft a⟩

theorem weylι_coe (a : ℚ[X]) : (weylι a : Module.End ℚ ℚ[X]) = LinearMap.mulLeft ℚ a := rfl

/-- The order filtration: `Λ_n = {P | c^{n+1} P = 0}`. -/
def weylFil (n : ℕ) : AddSubgroup weylOps where
  carrier := {P | (commX ^ (n + 1)) (P : Module.End ℚ ℚ[X]) = 0}
  add_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at hP hQ ⊢; rw [hP, hQ, add_zero]
  zero_mem' := by simp
  neg_mem' {P} hP := by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_neg, map_neg] at hP ⊢; rw [hP, neg_zero]

/-- `d/dx` as a vector field on `𝔸¹`. -/
abbrev ddx : Derivation ℚ ℚ[X] ℚ[X] := derivative'

theorem derivation_eq_smul_ddx (ξ : Derivation ℚ ℚ[X] ℚ[X]) : ξ = ξ X • ddx :=
  derivation_ext (by simp)

/-- `Θ_{𝔸¹} ≅ O`, `ξ ↦ ξ(x)`. -/
def derivationEquiv : Derivation ℚ ℚ[X] ℚ[X] ≃ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := a • ddx
  left_inv ξ := (derivation_eq_smul_ddx ξ).symm
  right_inv a := by simp

instance : Module.Free ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) := .of_equiv derivationEquiv.symm
instance : Module.Finite ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) := .equiv derivationEquiv.symm

/-- `Sym Θ_{𝔸¹} → O[T]`, `ξ ↦ ξ(x) T`. -/
def symEval : SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) →ₐ[ℚ[X]] ℚ[X][X] :=
  SymmetricAlgebra.lift ((LinearMap.toSpanSingleton ℚ[X] ℚ[X][X] X) ∘ₗ derivationEquiv.toLinearMap)

theorem symEval_smul_pow (a : ℚ[X]) (n : ℕ) :
    symEval (a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n) = C a * X ^ n := by
  simp [symEval, derivationEquiv, smul_eq_C_mul]

theorem smul_pow_injective (n : ℕ) {a b : ℚ[X]}
    (h : a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n = b • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n) :
    a = b := by
  have h' := congr_arg symEval h
  rw [symEval_smul_pow, symEval_smul_pow] at h'
  simpa using congr_arg (coeff · n) h'

/-- `cⁿP` is the multiplication by `(cⁿP)(1)` when `c^{n+1} P = 0`. -/
theorem commX_pow_eq_mulLeft {n : ℕ} {P : Module.End ℚ ℚ[X]} (h : (commX ^ (n + 1)) P = 0) :
    (commX ^ n) P = LinearMap.mulLeft ℚ ((commX ^ n) P 1) :=
  eq_mulLeft_of_commX_eq_zero (by rwa [← commX_pow_succ'])

/-- An operator of order `≤ 1`: `[P, a] = (cP)(1) · a'`. -/
theorem apply_mul_of_commX_commX {P : Module.End ℚ ℚ[X]} (hP : commX (commX P) = 0)
    (a f : ℚ[X]) : P (a * f) = a * P f + commX P 1 * derivative a * f := by
  have hX (f : ℚ[X]) : P (X * f) = X * P f + commX P 1 * f := by
    have := LinearMap.congr_fun (eq_mulLeft_of_commX_eq_zero hP) f
    simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.mulLeft_apply] at this
    have h1 : (commX P) 1 = P (X * 1) - X * P 1 := by
      simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [h1, ← this]; ring
  induction a using Polynomial.induction_on generalizing f with
  | C r => simp [← smul_eq_C_mul]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, derivative_add]; ring
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, mul_assoc, ih, hX]
    simp only [derivative_mul, derivative_X, derivative_C, derivative_X_pow]
    ring

/-- `c(∂^{j+1}) = (j+1) ∂^j`. -/
theorem commX_derivative_pow (j : ℕ) :
    commX ((derivative : Module.End ℚ ℚ[X]) ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • derivative ^ j := by
  refine LinearMap.ext fun f => ?_
  simp only [commX_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    Module.End.pow_apply, LinearMap.smul_apply]
  rw [mul_comm X f, iterate_derivative_mul_X, mul_comm, add_sub_cancel_left, Nat.add_sub_cancel,
    Nat.cast_smul_eq_nsmul]

theorem commX_mulLeft_mul (a : ℚ[X]) (Q : Module.End ℚ ℚ[X]) :
    commX (LinearMap.mulLeft ℚ a * Q) = LinearMap.mulLeft ℚ a * commX Q := by
  rw [commX_mul, commX_mulLeft, zero_mul, add_zero]

/-- `cⁿ(a ∂ⁿ) = n! a`. -/
theorem commX_pow_mulLeft_derivative_pow (a : ℚ[X]) (n : ℕ) :
    (commX ^ n) (LinearMap.mulLeft ℚ a * derivative ^ n) =
      (n.factorial : ℚ) • LinearMap.mulLeft ℚ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [commX_pow_succ, commX_mulLeft_mul, commX_derivative_pow, mul_smul_comm, map_smul, ih,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]

/-- The coefficient `(cⁿP)(1)/n!` of `∂ⁿ`. -/
def leadCoeff (n : ℕ) : Module.End ℚ ℚ[X] →ₗ[ℚ] ℚ[X] :=
  (n.factorial : ℚ)⁻¹ • (LinearMap.applyₗ (1 : ℚ[X])) ∘ₗ commX ^ n

theorem leadCoeff_apply (n : ℕ) (P : Module.End ℚ ℚ[X]) :
    leadCoeff n P = (n.factorial : ℚ)⁻¹ • (commX ^ n) P 1 := rfl

theorem leadCoeff_eq_zero_iff {n : ℕ} {P : Module.End ℚ ℚ[X]} (h : (commX ^ (n + 1)) P = 0) :
    leadCoeff n P = 0 ↔ (commX ^ n) P = 0 := by
  rw [leadCoeff_apply, smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
  simp only [Nat.factorial_ne_zero, false_or]
  exact ⟨fun h0 => by rw [commX_pow_eq_mulLeft h, h0, LinearMap.mulLeft_zero_eq_zero],
    fun h0 => by rw [h0, LinearMap.zero_apply]⟩

theorem leadCoeff_mul {m n : ℕ} {P Q : Module.End ℚ ℚ[X]} (hP : (commX ^ (m + 1)) P = 0)
    (hQ : (commX ^ (n + 1)) Q = 0) :
    leadCoeff (m + n) (P * Q) = leadCoeff m P * leadCoeff n Q := by
  have key := LinearMap.congr_fun (commX_pow_eq_mulLeft hP) ((commX ^ n) Q 1)
  rw [LinearMap.mulLeft_apply] at key
  simp only [leadCoeff_apply, commX_pow_mul m n P Q hP hQ, LinearMap.smul_apply,
    Module.End.mul_apply, key, smul_smul, smul_mul_smul_comm]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial m n
  rw [← Nat.choose_symm_add] at h
  have h' : ((m + n).factorial : ℚ) = (m + n).choose m * m.factorial * n.factorial := by
    exact_mod_cast h.symm
  have hc : ((m + n).choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [h']
  field_simp

theorem range_ι_pow (n : ℕ) (s : SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) :
    s ∈ LinearMap.range (SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) ^ n ↔
      ∃ a : ℚ[X], a • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n = s := by
  have hr : LinearMap.range (SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X])) =
      Submodule.span ℚ[X] {SymmetricAlgebra.ι ℚ[X] _ ddx} := by
    ext t
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ξ, rfl⟩
      exact ⟨ξ X, by rw [← map_smul, ← derivation_eq_smul_ddx]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • ddx, map_smul _ _ _⟩
  rw [hr, Submodule.span_pow, Set.singleton_pow, Submodule.mem_span_singleton]

/-- The principal symbol `σ_n(P) = (cⁿP)(1)/n! · ∂ⁿ ∈ Sym^n Θ_{𝔸¹}`. -/
def weylSymbol (n : ℕ) : weylFil n →+ SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  AddMonoidHom.mk' (fun P => leadCoeff n (P : weylOps) • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n)
    fun P Q => by simp only [AddSubgroup.coe_add, Subalgebra.coe_add, map_add, add_smul]

/-- The ring `D_X` of differential operators on `X = 𝔸¹_ℚ` as a tdo (the untwisted case `Λ = D_X`
of BD §7.11.11): order filtration, `Gr D_X ≅ Sym Θ_X` by the principal symbol, and the anchor
`[P, a] = σ_1(P)(a)`. Non-commutative: `[∂, x] = 1`. -/
def weylTwistedDiffOp : Algebra.TwistedDiffOp ℚ ℚ[X] weylOps where
  ι := weylι
  F := weylFil
  mono m n h P hP := commX_pow_eq_zero_mono (Nat.succ_le_succ h) hP
  mul_mem {m n} P Q hP hQ := by
    change (commX ^ (m + n + 1)) ((P : Module.End ℚ ℚ[X]) * Q) = 0
    exact commX_pow_mul_eq_zero hP hQ
  exhaustive P := by
    obtain ⟨n, hn⟩ := P.2
    exact ⟨n, commX_pow_eq_zero_mono n.le_succ hn⟩
  mem_zero_iff P := by
    change (commX ^ (0 + 1)) (P : Module.End ℚ ℚ[X]) = 0 ↔ _
    rw [zero_add, pow_one]
    refine ⟨fun h => ⟨(P : Module.End ℚ ℚ[X]) 1, Subtype.ext ?_⟩, ?_⟩
    · exact (eq_mulLeft_of_commX_eq_zero h).symm
    · rintro ⟨a, rfl⟩
      rw [weylι_coe, commX_mulLeft]
  symbol := weylSymbol
  symbol_ι a := by
    simp [weylSymbol, leadCoeff_apply, weylι_coe, Algebra.algebraMap_eq_smul_one]
  symbol_mul {m n} P Q := by
    simp only [weylSymbol, AddMonoidHom.mk'_apply, Subalgebra.coe_mul]
    rw [leadCoeff_mul P.2 Q.2, pow_add, smul_mul_smul_comm]
  symbol_eq_zero_iff n P := by
    have hP : (commX ^ (n + 1)) (P : Module.End ℚ ℚ[X]) = 0 := P.2
    simp only [weylSymbol, AddMonoidHom.mk'_apply]
    rw [show (0 : SymmetricAlgebra ℚ[X] _) = (0 : ℚ[X]) • SymmetricAlgebra.ι ℚ[X] _ ddx ^ n by
      rw [zero_smul]]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 := (leadCoeff_eq_zero_iff hP).1 (smul_pow_injective n h)
      rcases n with _ | m
      · left; exact Subtype.ext (by simpa using h0)
      · exact Or.inr ⟨m, m.lt_succ_self, h0⟩
    · congr 1
      refine (leadCoeff_eq_zero_iff hP).2 ?_
      rcases h with h | ⟨m, hm, h⟩
      · rw [h, ZeroMemClass.coe_zero, map_zero]
      · exact commX_pow_eq_zero_mono hm h
  mem_pow_iff n s := by
    rw [range_ι_pow]
    constructor
    · rintro ⟨a, rfl⟩
      have h1 : (commX ^ (n + 1)) (LinearMap.mulLeft ℚ a * derivative ^ n) = 0 := by
        rw [commX_pow_succ', commX_pow_mulLeft_derivative_pow, map_smul, commX_mulLeft,
          smul_zero]
      refine ⟨⟨⟨LinearMap.mulLeft ℚ a * derivative ^ n, n + 1, h1⟩, h1⟩, ?_⟩
      simp only [weylSymbol, AddMonoidHom.mk'_apply]
      congr 1
      rw [leadCoeff_apply, commX_pow_mulLeft_derivative_pow, LinearMap.smul_apply, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_smul,
        LinearMap.mulLeft_apply, mul_one]
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  commutator_ι x ξ a hx := by
    have hx2 : commX (commX (x : Module.End ℚ ℚ[X])) = 0 := by
      have h : (commX ^ (1 + 1)) (x : Module.End ℚ ℚ[X]) = 0 := x.2
      rwa [commX_pow_succ', pow_one] at h
    have hξ : leadCoeff 1 (x : Module.End ℚ ℚ[X]) = ξ X := by
      refine smul_pow_injective 1 ?_
      simp only [weylSymbol, AddMonoidHom.mk'_apply] at hx
      rw [hx, pow_one, ← map_smul, ← derivation_eq_smul_ddx]
    rw [leadCoeff_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at hξ
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, weylι_coe, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.mulLeft_apply]
    rw [apply_mul_of_commX_commX hx2, hξ, derivation_eq_smul_ddx ξ]
    simp only [Derivation.smul_apply, smul_eq_mul, derivative'_apply, derivative_X, mul_one]
    ring

end RT.Witnesses.AlgebraicGeometry.DModule.TwistedLineBundle
