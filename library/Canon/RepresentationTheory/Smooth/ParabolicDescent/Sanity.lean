import Canon.RepresentationTheory.Smooth.ParabolicDescent
import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Mathlib.Tactic.Group

noncomputable section

open MeasureTheory TopologicalSpace

namespace ParabolicDescentSanity

/-- `haarMeasure ⊤` on a compact group has mass `1`. -/
theorem haarMeasure_top_real_univ {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H] :
    (Measure.haarMeasure (⊤ : PositiveCompacts H)).real Set.univ = 1 := by
  rw [measureReal_def, ← PositiveCompacts.coe_top (α := H), Measure.haarMeasure_self,
    ENNReal.toReal_one]

/-- If right translation by `p` scales a left Haar measure by `c`, then `Δ(p) = c`. -/
theorem modularCharacter_eq_of_map_mul {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure] [μ.InnerRegular] (p : H) (c : NNReal)
    (h : Measure.map (· * p) μ = c • μ) : Measure.modularCharacter p = c := by
  have h1 := Measure.map_right_mul_eq_modularCharacterFun_smul μ p
  rw [h] at h1
  obtain ⟨K₀⟩ := (inferInstance : Nonempty (PositiveCompacts H))
  have hpos : μ K₀ ≠ 0 := (Measure.measure_pos_of_nonempty_interior μ K₀.interior_nonempty).ne'
  have hfin : μ K₀ ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have h2 := congrArg (fun ν : Measure H => ν (K₀ : Set H)) h1
  simp only [Measure.smul_apply, Measure.nnreal_smul_coe_apply] at h2
  exact (ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hfin).mp h2)).symm

/-- Elements of the trivial subgroup are `1`. -/
theorem coe_bot_eq_one {H : Type*} [Group H] (x : (⊥ : Subgroup H)) : (x : H) = 1 :=
  Subgroup.mem_bot.mp x.2

/-- Elements of the trivial additive subgroup are `0`. -/
theorem coe_addBot_eq_zero {H : Type*} [AddGroup H] (x : (⊥ : AddSubgroup H)) : (x : H) = 0 :=
  AddSubgroup.mem_bot.mp x.2

/-- `V = 𝔽₂²`. -/
abbrev V := Fin 2 × Fin 2

/-- `𝔪 = 𝔽₂ × 0`. -/
def mAx : AddSubgroup V := (⊤ : AddSubgroup (Fin 2)).prod ⊥

/-- `𝔲 = 0 × 𝔽₂`. -/
def uAx : AddSubgroup V := (⊥ : AddSubgroup (Fin 2)).prod ⊤

theorem mem_uAx (a : Fin 2) : ((0, a) : V) ∈ uAx :=
  AddSubgroup.mem_prod.mpr ⟨AddSubgroup.zero_mem _, AddSubgroup.mem_top a⟩

/-- Counting measure on `𝔲 = {0, (0,1)}`. -/
def dZ : Measure uAx := Measure.dirac 0 + Measure.dirac ⟨(0, 1), mem_uAx 1⟩

theorem integral_dZ (F : uAx → ℂ) : ∫ Z, F Z ∂dZ = F 0 + F ⟨(0, 1), mem_uAx 1⟩ := by
  have h₁ : Integrable F (Measure.dirac (0 : uAx)) := Integrable.of_finite
  have h₂ : Integrable F (Measure.dirac (⟨(0, 1), mem_uAx 1⟩ : uAx)) := Integrable.of_finite
  rw [dZ, integral_add_measure h₁ h₂, integral_dirac, integral_dirac]

/-- `f₀₁ = 1_{(0,1)}`. -/
def f01 : V → ℂ := fun X => if X = (0, 1) then 1 else 0

/-- `g₁₀ = 1_{(1,0)}`. -/
def g10 : V → ℂ := fun X => if X = (1, 0) then 1 else 0

/-- `h = 1_{X₁ = 0}`. -/
def hPer : V → ℂ := fun X => if X.1 = 0 then 1 else 0

theorem f01_zero : f01 0 = 0 := if_neg (by decide)

theorem f01_01 : f01 (0, 1) = 1 := if_pos rfl

theorem g10_10 : g10 (1, 0) = 1 := if_pos rfl

theorem g10_11 : g10 (1, 1) = 0 := if_neg (by decide)

theorem mem_smoothCompactSupport_V (φ : V → ℂ) : φ ∈ smoothCompactSupport V :=
  ⟨IsLocallyConstant.of_discrete _, HasCompactSupport.of_compactSpace _⟩

/-- Evaluation at `0` on `C_c^∞(𝔪)`. -/
def evalZero : Module.Dual ℂ (smoothCompactSupport mAx) :=
  (LinearMap.proj (0 : mAx) : (mAx → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (smoothCompactSupport mAx).subtype

/-- Evaluation at `0` on `C_c^∞(V)`. -/
def evalV : Module.Dual ℂ (smoothCompactSupport V) :=
  (LinearMap.proj (0 : V) : (V → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (smoothCompactSupport V).subtype

/-- Evaluation at `X` on `C_c^∞(V)`. -/
def evalAt (X : V) : Module.Dual ℂ (smoothCompactSupport V) :=
  (LinearMap.proj X : (V → ℂ) →ₗ[ℂ] ℂ) ∘ₗ (smoothCompactSupport V).subtype

/-- `D₀ f (Y) = f(Y) + f(Y + (0,1))`, a linear map `C_c^∞(V) → C_c^∞(𝔪)`. -/
def D0 : smoothCompactSupport V →ₗ[ℂ] smoothCompactSupport mAx where
  toFun φ := ⟨fun Y => (φ : V → ℂ) Y + (φ : V → ℂ) ((Y : V) + (0, 1)),
    IsLocallyConstant.of_discrete _, HasCompactSupport.of_compactSpace _⟩
  map_add' φ ψ := by apply Subtype.ext; funext Y; simp; ring
  map_smul' c φ := by apply Subtype.ext; funext Y; simp; ring

/-- `C₃ = ℤ/3` written multiplicatively. -/
abbrev C3 := Multiplicative (ZMod 3)

/-- The generator `w₃` of `C₃`. -/
def w3 : C3 := Multiplicative.ofAdd 1

theorem w3_mul_w3 : w3 * w3 ≠ 1 := by decide

theorem w3_inv : w3⁻¹ ≠ w3 := by decide

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

omit [MeasurableSpace G] [BorelSpace G] in
/-- For `P = 1` (`δ_P = 1`) the constant `1` is quasi-invariant.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem one_mem_bot [LocallyCompactSpace (⊥ : Subgroup G)] :
    (fun _ : G => (1 : ℂ)) ∈ (⊥ : Subgroup G).quasiInvariantFunctions :=
  ⟨IsLocallyConstant.const 1, fun p g => by simp [Subsingleton.elim p 1]⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- Non-instance: `1_{1}` is not quasi-invariant under `P ∋ p ≠ 1`: `1_{1}(p·1) = 0` but
`δ_P(p) 1_{1}(1) = δ_P(p) > 0`.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem indicator_one_not_mem [DecidableEq G] (P : Subgroup G) [LocallyCompactSpace P] (p : P)
    (hp : (p : G) ≠ 1) :
    (fun g : G => if g = 1 then (1 : ℂ) else 0) ∉ P.quasiInvariantFunctions := by
  rintro ⟨-, h⟩
  have h1 : (if (p : G) * 1 = 1 then (1 : ℂ) else 0) =
      (Measure.modularCharacter p : ℝ) * (if (1 : G) = 1 then (1 : ℂ) else 0) := h p 1
  rw [mul_one, if_neg hp, if_pos rfl, mul_one] at h1
  have h2 : (Measure.modularCharacter p : ℝ) = 0 := Complex.ofReal_eq_zero.mp h1.symm
  exact (Measure.modularCharacterFun_pos p).ne' (NNReal.coe_eq_zero.mp h2)

/-- Characterisation (convention of `δ_P`): if right translation by `p` scales a left Haar
measure of `P` by `c`, then every quasi-invariant `ψ` has `ψ(pg) = c ψ(g)`.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem quasiInvariant_of_map_mul (P : Subgroup G) [LocallyCompactSpace P] (ψ : G → ℂ)
    (hψ : ψ ∈ P.quasiInvariantFunctions) (μ : Measure P) [μ.IsHaarMeasure] [μ.InnerRegular]
    (p : P) (c : NNReal) (h : Measure.map (· * p) μ = c • μ) (g : G) :
    ψ (p * g) = (c : ℝ) * ψ g := by
  rw [hψ.2 p g, modularCharacter_eq_of_map_mul μ p c h]

/-- Test (normalisation `vol(K) = 1`): for `P = 1`, `∫_{P\G} 1 = 1`.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem quotientIntegral_bot_one [LocallyCompactSpace (⊥ : Subgroup G)] (K : Subgroup G)
    [CompactSpace K] : (⊥ : Subgroup G).quotientIntegral K ⟨fun _ => 1, one_mem_bot⟩ = 1 := by
  simp [Subgroup.quotientIntegral, haarMeasure_top_real_univ]

/-- Test (degenerate case `K = 1`, any `P`): `∫_{P\G} ψ = ψ(1)` for every quasi-invariant `ψ`.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem quotientIntegral_bot_right (P : Subgroup G) [LocallyCompactSpace P]
    [CompactSpace (⊥ : Subgroup G)] (ψ : P.quasiInvariantFunctions) :
    P.quotientIntegral ⊥ ψ = (ψ : G → ℂ) 1 := by
  rw [Subgroup.quotientIntegral, LinearMap.coe_mk, AddHom.coe_mk, integral_unique,
    haarMeasure_top_real_univ, one_smul]
  exact congrArg (ψ : G → ℂ) (coe_bot_eq_one _)

/-- Characterisation (invariance, for a central `x ∈ K`): `∫_{P\G} ψ(· x) = ∫_{P\G} ψ`.
Catalogue: nt-con-quasi-invariant-measure-on-a-non-unimodular-homogeneous-spac. -/
theorem quotientIntegral_mul_central (P K : Subgroup G) [LocallyCompactSpace P] [CompactSpace K]
    (ψ : P.quasiInvariantFunctions) (x : G) (hxK : x ∈ K) (hx : ∀ g : G, g * x = x * g)
    (hψx : (fun g => (ψ : G → ℂ) (g * x)) ∈ P.quasiInvariantFunctions) :
    P.quotientIntegral K ⟨fun g => (ψ : G → ℂ) (g * x), hψx⟩ = P.quotientIntegral K ψ := by
  rw [Subgroup.quotientIntegral, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [hx]
  exact integral_mul_left_eq_self (fun k : K => (ψ : G → ℂ) k) ⟨x, hxK⟩

/-- Characterisation (the `δ_P^{1/2}` convention): if right translation by `m` scales a left Haar
measure of `P` by `c`, then `f^(P)(m) = c^{1/2} ∫_U f̃(mu) du`.
Catalogue: nt-con-group-level-analog-of-parabolic-descent-f-f-p-on-g. -/
theorem groupParabolicDescent_of_map_mul (P M U K : Subgroup G) (hMP : M ≤ P)
    [LocallyCompactSpace P] [CompactSpace K] (du : Measure U) (f : G → ℂ) (m : M) (μ : Measure P)
    [μ.IsHaarMeasure] [μ.InnerRegular] (c : NNReal)
    (h : Measure.map (· * Subgroup.inclusion hMP m) μ = c • μ) :
    Subgroup.parabolicDescent P M U K hMP du f m = (NNReal.sqrt c : ℝ) *
      ∫ u : U, ∫ k : K, f ((k : G)⁻¹ * ((m : G) * u) * k)
        ∂Measure.haarMeasure (⊤ : PositiveCompacts K) ∂du := by
  rw [Subgroup.parabolicDescent, modularCharacter_eq_of_map_mul μ _ c h]

/-- Degenerate case `K = U = 1`, `du = δ₁`: `f^(P)(m) = δ_P(m)^{1/2} f(m)`.
Catalogue: nt-con-group-level-analog-of-parabolic-descent-f-f-p-on-g. -/
theorem groupParabolicDescent_bot (P M : Subgroup G) (hMP : M ≤ P) [LocallyCompactSpace P]
    (f : G → ℂ) (m : M) :
    Subgroup.parabolicDescent P M ⊥ ⊥ hMP (Measure.dirac 1) f m =
      (NNReal.sqrt (Measure.modularCharacter (Subgroup.inclusion hMP m)) : ℝ) * f m := by
  rw [Subgroup.parabolicDescent, integral_unique, integral_unique]
  simp [coe_bot_eq_one, haarMeasure_top_real_univ]

/-- `K = U = 1`, `f = 1`: `f^(P)(1) = 1`.
Catalogue: nt-con-group-level-analog-of-parabolic-descent-f-f-p-on-g. -/
theorem groupParabolicDescent_bot_one (P M : Subgroup G) (hMP : M ≤ P) [LocallyCompactSpace P] :
    Subgroup.parabolicDescent P M ⊥ ⊥ hMP (Measure.dirac 1) (fun _ => 1) 1 = 1 := by
  rw [groupParabolicDescent_bot]; simp

end Quotient

section Lie

variable {𝔤 G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G 𝔤]

/-- Characterisation: `f̃` is `Ad(K)`-invariant, `f̃(k₀X) = f̃(X)`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem conjAverage_smul (K : Subgroup G) [CompactSpace K] (f : 𝔤 → ℂ) (k₀ : K) (X : 𝔤) :
    LieAlgebra.conjAverage K f ((k₀ : G) • X) = LieAlgebra.conjAverage K f X := by
  have h := integral_mul_left_eq_self (μ := Measure.haarMeasure (⊤ : PositiveCompacts K))
    (fun k : K => f ((k : G)⁻¹ • X)) k₀⁻¹
  unfold LieAlgebra.conjAverage
  rw [← h]
  congr 1
  funext k
  simp [mul_smul]

/-- Test (normalisation `vol(K) = 1`): the `K`-average of `1` is `1`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem conjAverage_one (K : Subgroup G) [CompactSpace K] (X : 𝔤) :
    LieAlgebra.conjAverage K (fun _ => (1 : ℂ)) X = 1 := by
  rw [LieAlgebra.conjAverage, integral_const, haarMeasure_top_real_univ, one_smul]

/-- Degenerate case `K = 1`: `f̃ = f`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem conjAverage_bot (f : 𝔤 → ℂ) (X : 𝔤) :
    LieAlgebra.conjAverage (⊥ : Subgroup G) f X = f X := by
  rw [LieAlgebra.conjAverage, integral_unique]
  simp [coe_bot_eq_one, haarMeasure_top_real_univ]

/-- Characterisation: averaging is idempotent, `(f̃)~ = f̃`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem conjAverage_conjAverage (K : Subgroup G) [CompactSpace K] (f : 𝔤 → ℂ) (X : 𝔤) :
    LieAlgebra.conjAverage K (LieAlgebra.conjAverage K f) X = LieAlgebra.conjAverage K f X := by
  have h : ∀ k : K, LieAlgebra.conjAverage K f ((k : G)⁻¹ • X) = LieAlgebra.conjAverage K f X :=
    fun k => conjAverage_smul K f k⁻¹ X
  show ∫ k : K, LieAlgebra.conjAverage K f ((k : G)⁻¹ • X)
    ∂Measure.haarMeasure (⊤ : PositiveCompacts K) = _
  simp only [h, integral_const, haarMeasure_top_real_univ, one_smul]

/-- Characterisation: `f^(P)` only sees `f̃`: `(f̃)^(P) = f^(P)`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem averagedParabolicDescent_conjAverage [AddCommGroup 𝔤] [MeasurableSpace 𝔤] (K : Subgroup G)
    [CompactSpace K] (m u : AddSubgroup 𝔤) (dZ : Measure u) (f : 𝔤 → ℂ) :
    LieAlgebra.averagedParabolicDescent K m u dZ (LieAlgebra.conjAverage K f) =
      LieAlgebra.averagedParabolicDescent K m u dZ f := by
  have h : LieAlgebra.conjAverage K (LieAlgebra.conjAverage K f) = LieAlgebra.conjAverage K f :=
    funext (conjAverage_conjAverage K f)
  unfold LieAlgebra.averagedParabolicDescent
  rw [h]

/-- Degenerate case `𝔲 = 0` (`P = G`), `dZ = δ₀`: `f^P(Y) = f(Y)`.
Catalogue: nt-def-parabolic-descent-harish-chandra. -/
theorem parabolicDescent_bot [AddCommGroup 𝔤] [MeasurableSpace 𝔤] (m : AddSubgroup 𝔤) (f : 𝔤 → ℂ)
    (Y : m) :
    LieAlgebra.parabolicDescent m ⊥ (Measure.dirac 0) f Y = f Y := by
  rw [LieAlgebra.parabolicDescent, integral_unique]
  simp [coe_addBot_eq_zero]

/-- Characterisation: `i^G_P(T)(f)` only depends on `f̃`.
Catalogue: nt-def-parabolic-induction-of-invariant-distributions. -/
theorem parabolicInduction_eq_of_conjAverage_eq [AddCommGroup 𝔤] [MeasurableSpace 𝔤]
    [TopologicalSpace 𝔤] (K : Subgroup G) [CompactSpace K] (m u : AddSubgroup 𝔤) (dZ : Measure u)
    (D : smoothCompactSupport 𝔤 →ₗ[ℂ] smoothCompactSupport m)
    (hD : ∀ f : smoothCompactSupport 𝔤,
      (D f : m → ℂ) = LieAlgebra.averagedParabolicDescent K m u dZ f)
    (T : Module.Dual ℂ (smoothCompactSupport m)) (f g : smoothCompactSupport 𝔤)
    (hfg : LieAlgebra.conjAverage K (f : 𝔤 → ℂ) = LieAlgebra.conjAverage K (g : 𝔤 → ℂ)) :
    LieAlgebra.parabolicInduction K m u dZ D hD T f =
      LieAlgebra.parabolicInduction K m u dZ D hD T g := by
  have h : D f = D g := Subtype.ext (by
    rw [hD f, hD g]
    unfold LieAlgebra.averagedParabolicDescent
    rw [hfg])
  rw [LieAlgebra.parabolicInduction, LinearMap.comp_apply, LinearMap.comp_apply, h]

end Lie

section Example

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [MulAction G V]

/-- `f^P(0) = f(0,0) + f(0,1) = 1` for `f = 1_{(0,1)}`, `𝔲 = 0 × 𝔽₂` with counting measure.
Catalogue: nt-def-parabolic-descent-harish-chandra. -/
theorem parabolicDescent_f01 : LieAlgebra.parabolicDescent mAx uAx dZ f01 0 = 1 := by
  rw [LieAlgebra.parabolicDescent, integral_dZ]
  simp [f01_zero, f01_01]

/-- Degenerate case `K = 1`: `f^(P)(Y) = f(Y) + f(Y + (0,1))` on the example.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem averagedParabolicDescent_bot_eq (φ : V → ℂ) (Y : mAx) :
    LieAlgebra.averagedParabolicDescent (⊥ : Subgroup G) mAx uAx dZ φ Y =
      φ Y + φ ((Y : V) + (0, 1)) := by
  rw [LieAlgebra.averagedParabolicDescent, LieAlgebra.parabolicDescent, integral_dZ]
  simp [conjAverage_bot]

/-- `K = 1`, `f = 1_{(0,1)}`: `f^(P)(0) = 1`.
Catalogue: nt-def-the-function-f-p-k-averaging-followed-by-parabolic-descent. -/
theorem averagedParabolicDescent_f01 :
    LieAlgebra.averagedParabolicDescent (⊥ : Subgroup G) mAx uAx dZ f01 0 = 1 := by
  rw [averagedParabolicDescent_bot_eq]; simp [f01_zero, f01_01]

/-- `D₀` is `f ↦ f^(P)` for `K = 1` on the example (so the hypothesis of `i^G_P` is met).
Catalogue: nt-def-parabolic-induction-of-invariant-distributions. -/
theorem hD0 : ∀ φ : smoothCompactSupport V,
    (D0 φ : mAx → ℂ) = LieAlgebra.averagedParabolicDescent (⊥ : Subgroup G) mAx uAx dZ φ :=
  fun φ => funext fun Y => (averagedParabolicDescent_bot_eq (φ : V → ℂ) Y).symm

/-- `i^G_P(δ₀)(1_{(0,1)}) = f^(P)(0) = 1` for `K = 1` on the example.
Catalogue: nt-def-parabolic-induction-of-invariant-distributions. -/
theorem parabolicInduction_f01 :
    LieAlgebra.parabolicInduction (⊥ : Subgroup G) mAx uAx dZ D0 hD0 evalZero
      ⟨f01, mem_smoothCompactSupport_V f01⟩ = 1 := by
  rw [LieAlgebra.parabolicInduction, LinearMap.comp_apply]
  show f01 ((0 : mAx) : V) + f01 (((0 : mAx) : V) + (0, 1)) = 1
  simp [f01_zero, f01_01]

/-- `1_{X₁ = 0}` is `𝔲`-periodic, an element of `C_c(V/𝔲)`.
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
theorem hPer_mem : (⟨hPer, mem_smoothCompactSupport_V hPer⟩ : smoothCompactSupport V) ∈
    LieAlgebra.latticeInvariantFunctions uAx := by
  intro ℓ hℓ X
  have h0 : ℓ.1 = 0 := AddSubgroup.mem_bot.mp (AddSubgroup.mem_prod.mp hℓ).1
  simp [hPer, h0]

/-- Non-instance: `1_{(1,0)}` is not `𝔲`-periodic (`1_{(1,0)}((1,0) + (0,1)) = 0 ≠ 1`), although
it agrees with its value at `0` on all of `𝔲`.
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
theorem g10_not_mem : (⟨g10, mem_smoothCompactSupport_V g10⟩ : smoothCompactSupport V) ∉
    LieAlgebra.latticeInvariantFunctions uAx := by
  intro h
  have h1 : g10 (((1, 0) : V) + (0, 1)) = g10 (1, 0) := h (0, 1) (mem_uAx 1) (1, 0)
  have h2 : ((1, 0) : V) + (0, 1) = (1, 1) := by decide
  rw [h2, g10_11, g10_10] at h1
  exact zero_ne_one h1

/-- Restricting `δ₀` to `C_c(V/𝔲)` and evaluating at `1_{X₁ = 0}` gives `1`.
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
theorem latticeRestriction_hPer :
    LieAlgebra.latticeRestriction uAx evalV ⟨⟨hPer, mem_smoothCompactSupport_V hPer⟩, hPer_mem⟩
      = 1 := by
  rw [LieAlgebra.latticeRestriction, LinearMap.dualMap_apply]
  show hPer 0 = 1
  exact if_pos rfl

/-- Characterisation (restriction forgets): `δ₀ - δ_{(0,1)}` is nonzero on `C_c^∞(V)` but restricts
to `0` on `C_c(V/𝔲)`, so the restriction map is not injective.
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
theorem latticeRestriction_not_injective :
    LieAlgebra.latticeRestriction uAx (evalV - evalAt (0, 1)) = 0 ∧
      evalV - evalAt (0, 1) ≠ 0 := by
  refine ⟨LinearMap.ext fun φ => ?_, fun h => ?_⟩
  · rw [LieAlgebra.latticeRestriction, LinearMap.dualMap_apply]
    have hφ : ((φ : smoothCompactSupport V) : V → ℂ) (0 + (0, 1)) =
        ((φ : smoothCompactSupport V) : V → ℂ) 0 := φ.2 (0, 1) (mem_uAx 1) 0
    rw [zero_add] at hφ
    show ((φ : smoothCompactSupport V) : V → ℂ) 0 -
      ((φ : smoothCompactSupport V) : V → ℂ) (0, 1) = 0
    rw [hφ, sub_self]
  · have h1 := LinearMap.congr_fun h ⟨f01, mem_smoothCompactSupport_V f01⟩
    change f01 0 - f01 (0, 1) = 0 at h1
    rw [f01_zero, f01_01, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1

end Example

/-- Agreement: the restriction map is Mathlib's `LinearMap.dualMap` of the inclusion.
Catalogue: nt-def-c-c-g-l-and-the-restriction-map-d-g-c-c-g-l. -/
theorem latticeRestriction_eq_dualMap {𝔤 : Type*} [AddCommGroup 𝔤] [TopologicalSpace 𝔤]
    (L : AddSubgroup 𝔤) : LieAlgebra.latticeRestriction L =
      LinearMap.dualMap (LieAlgebra.latticeInvariantFunctions L).subtype := rfl

section Cosets

variable {G : Type*} [Group G]

/-- Characterisation: the point `Pw⁻¹` lies in `Z(w)`.
Catalogue: nt-def-labelling-q-orbits-on-p-g-by-w-p-n. -/
theorem mk_inv_mem_doubleCosetOrbit (P Q : Subgroup G) (w : G) :
    Quotient.mk _ w⁻¹ ∈ Subgroup.doubleCosetOrbit P Q w :=
  ⟨1, Q.one_mem, by rw [mul_one]⟩

/-- Characterisation: `Z(w)` is the image in `P\G` of the double coset `Pw⁻¹Q`.
Catalogue: nt-def-labelling-q-orbits-on-p-g-by-w-p-n. -/
theorem mem_doubleCosetOrbit_iff (P Q : Subgroup G) (w : G)
    (x : Quotient (QuotientGroup.rightRel P)) : x ∈ Subgroup.doubleCosetOrbit P Q w ↔
      ∃ g ∈ DoubleCoset.doubleCoset w⁻¹ (P : Set G) Q, Quotient.mk _ g = x := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨w⁻¹ * q, DoubleCoset.mem_doubleCoset.mpr ⟨1, P.one_mem, q, hq, by rw [one_mul]⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
    have hp' : p ∈ P := hp
    refine ⟨q, hq, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    convert hp' using 1
    group

/-- Non-instance: in `C₃` with `P = Q = 1`, `Z(w₃) = {w₃⁻¹}` does not contain `w₃`.
Catalogue: nt-def-labelling-q-orbits-on-p-g-by-w-p-n. -/
theorem mk_not_mem_doubleCosetOrbit_C3 :
    (Quotient.mk _ w3 : Quotient (QuotientGroup.rightRel (⊥ : Subgroup C3))) ∉
      Subgroup.doubleCosetOrbit ⊥ ⊥ w3 := by
  rintro ⟨q, hq, h⟩
  rw [Subgroup.mem_bot] at hq
  subst hq
  rw [mul_one] at h
  have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [inv_inv, Subgroup.mem_bot] at h'
  exact w3_mul_w3 h'

/-- Characterisation: `inv(g x₀, x₀) = KgK`.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
theorem relativePosition_mk_one (K : Subgroup G) (g : G) :
    Subgroup.relativePosition K (g : G ⧸ K) ((1 : G) : G ⧸ K) = DoubleCoset.mk K K g := by
  show DoubleCoset.mk K K (1⁻¹ * g) = _
  rw [inv_one, one_mul]

/-- Characterisation: `inv` is `G`-invariant, `inv(hx₁, hx₂) = inv(x₁, x₂)`.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
theorem relativePosition_mul (K : Subgroup G) (h g₁ g₂ : G) :
    Subgroup.relativePosition K ((h * g₁ : G) : G ⧸ K) ((h * g₂ : G) : G ⧸ K) =
      Subgroup.relativePosition K (g₁ : G ⧸ K) (g₂ : G ⧸ K) := by
  show DoubleCoset.mk K K ((h * g₂)⁻¹ * (h * g₁)) = DoubleCoset.mk K K (g₂⁻¹ * g₁)
  congr 1
  group

/-- Agreement: `inv` is the map induced by `(g₁, g₂) ↦ K g₂⁻¹ g₁ K` through `Quotient.lift₂`.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
theorem relativePosition_eq_lift₂ (K : Subgroup G)
    (c : ∀ a₁ b₁ a₂ b₂ : G, (QuotientGroup.leftRel K).r a₁ a₂ → (QuotientGroup.leftRel K).r b₁ b₂ →
      DoubleCoset.mk K K (b₁⁻¹ * a₁) = DoubleCoset.mk K K (b₂⁻¹ * a₂)) :
    Subgroup.relativePosition K = Quotient.lift₂ (s₁ := QuotientGroup.leftRel K)
      (s₂ := QuotientGroup.leftRel K) (fun g₁ g₂ => DoubleCoset.mk K K (g₂⁻¹ * g₁)) c := rfl

/-- Agreement: `inv(x₁, x₂)` is the library's `FlagVariety.relativePosition x₂ x₁` (catalogue
`rt-def-flag-variety-3`), with the arguments swapped; `Subgroup.relativePosition` is choice-free.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
theorem relativePosition_eq_flagVariety (K : Subgroup G) (x₁ x₂ : G ⧸ K) :
    Subgroup.relativePosition K x₁ x₂ = FlagVariety.relativePosition (B := K) x₂ x₁ := by
  induction x₁ using QuotientGroup.induction_on with | H g₁ =>
  induction x₂ using QuotientGroup.induction_on with | H g₂ =>
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g₁
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K g₂
  show DoubleCoset.mk K K (g₂⁻¹ * g₁) = _
  rw [FlagVariety.relativePosition, ha, hb, DoubleCoset.eq]
  exact ⟨(b : G)⁻¹, inv_mem b.2, (a : G), a.2, by group⟩

/-- In `C₃` with `K = 1`, `inv(w₃x₀, x₀) = w₃ ≠ w₃⁻¹ = inv(x₀, w₃x₀)`.
Catalogue: nt-def-the-invariant-inv-x1-x2-of-two-points-of-g-k. -/
theorem relativePosition_C3_asymm :
    Subgroup.relativePosition (⊥ : Subgroup C3) (w3 : C3 ⧸ ⊥) ((1 : C3) : C3 ⧸ ⊥) ≠
      Subgroup.relativePosition ⊥ ((1 : C3) : C3 ⧸ ⊥) (w3 : C3 ⧸ ⊥) := by
  intro h
  change DoubleCoset.mk ⊥ ⊥ (1⁻¹ * w3) = DoubleCoset.mk ⊥ ⊥ (w3⁻¹ * 1) at h
  obtain ⟨x, hx, y, hy, hxy⟩ := (DoubleCoset.eq _ _ _ _).mp h
  rw [Subgroup.mem_bot] at hx hy
  subst hx hy
  simp only [inv_one, one_mul, mul_one] at hxy
  exact w3_inv hxy

end Cosets

end ParabolicDescentSanity
