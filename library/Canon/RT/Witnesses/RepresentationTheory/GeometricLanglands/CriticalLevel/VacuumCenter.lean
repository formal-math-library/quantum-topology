import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Ideal.Cotangent

open LieAlgebra FormalAffineKacMoody MvPolynomial

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter

section ZeroMode

/-- `𝔰𝔩₂` over `ℚ`. -/
abbrev sl2 : Type := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

/-- The level `e = 1`: `κ = Killing`. -/
abbrev levelOne : ℚ := 1

/-- `κ = e·Killing` at `e = 1`. -/
abbrev kappaOne : LinearMap.BilinForm ℚ sl2 := levelOne • killingForm ℚ sl2

theorem kappaOne_lieInvariant : kappaOne.lieInvariant sl2 := fun x y z => by
  simp only [kappaOne, LinearMap.smul_apply, LieModule.traceForm_lieInvariant ℚ sl2 sl2 x y z,
    smul_neg]

theorem kappaOne_isSymm : kappaOne.IsSymm := ⟨fun x y => by
  simp only [kappaOne, LinearMap.smul_apply]
  rw [LieModule.traceForm_comm]⟩

open TrivSqZeroExt in
/-- Leibniz rule for `Der O` acting on `U_κ(ĝ)`. -/
theorem envelopingDerivation_mul' {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (κ : LinearMap.BilinForm ℚ g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
    (ξ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)) (a b : Enveloping ℚ g κ hκ hκs) :
    envelopingDerivation ℚ g κ hκ hκs ξ (a * b) =
      a * envelopingDerivation ℚ g κ hκ hκs ξ b + envelopingDerivation ℚ g κ hκ hκs ξ a * b := by
  have hfst (a : Enveloping ℚ g κ hκ hκs) : (derivationLift ℚ g κ hκ hκs ξ a).fst = a := by
    have : (fstHom ℚ (Enveloping ℚ g κ hκ hκs) (Enveloping ℚ g κ hκ hκs)).comp
        (derivationLift ℚ g κ hκ hκs ξ) = AlgHom.id ℚ _ := by
      refine RingQuot.ringQuot_ext' ℚ _ _
        (UniversalEnvelopingAlgebra.hom_ext ℚ (LieHom.ext fun x ↦ ?_))
      have := derivationLift_ofLie ℚ g κ hκ hκs ξ x
      simp only [ofLie, LieHom.comp_apply, AlgHom.coe_toLieHom,
        NormalizedEnvelopingAlgebra.mk] at this
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.coe_comp,
        this, fstHom_apply, fst_add, fst_inl, fst_inr, add_zero, AlgHom.id_apply]
    exact congr($this a)
  simp only [envelopingDerivation_apply, envelopingDerivationAux, LinearMap.coe_mk,
    AddHom.coe_mk, map_mul, snd_mul, hfst, smul_eq_mul, op_smul_eq_mul]

/-- `Der O` on `U_κ(ĝ)` extends its action on loops. -/
theorem envelopingDerivation_loop' {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (κ : LinearMap.BilinForm ℚ g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
    (ξ : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ)) (u : formalLoopAlgebra ℚ g) :
    envelopingDerivation ℚ g κ hκ hκs ξ (loop ℚ g κ hκ hκs u) =
      loop ℚ g κ hκ hκs ((LaurentSeries.vectorFieldDerivation ℚ ξ).toLinearMap.rTensor g u) := by
  rw [envelopingDerivation_apply]
  simp only [envelopingDerivationAux, LinearMap.coe_mk, AddHom.coe_mk, loop]
  exact (congrArg TrivSqZeroExt.snd (derivationLift_ofLie ℚ g κ hκ hκs ξ _)).trans
    (by rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]; rfl)

/-- The Euler vector field `t∂_t ∈ Der O`. -/
abbrev euler : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  (PowerSeries.X : PowerSeries ℚ) • PowerSeries.derivative ℚ

/-- `[t∂_t, ρ(u)] = ρ(t∂_t u)` on any vacuum module `V_κ(𝔤)`. -/
theorem vacuumDerivation_commutator {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (κ : LinearMap.BilinForm ℚ g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)
    (u : formalLoopAlgebra ℚ g) :
    vacuumDerivation ℚ g κ hκ hκs euler * loopAction ℚ g κ hκ hκs (VacuumModule ℚ g κ hκ hκs) u -
        loopAction ℚ g κ hκ hκs (VacuumModule ℚ g κ hκ hκs) u *
          vacuumDerivation ℚ g κ hκ hκs euler =
      loopAction ℚ g κ hκ hκs (VacuumModule ℚ g κ hκ hκs)
        ((LaurentSeries.vectorFieldDerivation ℚ euler).toLinearMap.rTensor g u) := by
  refine LinearMap.ext fun v ↦ Submodule.Quotient.induction_on _ v fun a ↦ ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, loopAction,
    DistribSMul.toLinearMap_apply, ← Submodule.Quotient.mk_smul, vacuumDerivation_mk,
    smul_eq_mul, envelopingDerivation_mul', envelopingDerivation_loop',
    Submodule.Quotient.mk_add]
  rw [add_comm, add_sub_cancel_right]

/-- The Sugawara action on `V_κ(𝔤)` at level `e` (`κ = e·Killing`): `L̃₀ = -(e + ½)·(t∂_t)`. -/
def vacuumSugawara {g : Type} [LieRing g] [LieAlgebra ℚ g]
    (κ : LinearMap.BilinForm ℚ g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) (e : ℚ) :
    SugawaraZeroMode e (loopAction ℚ g κ hκ hκs (VacuumModule ℚ g κ hκ hκs)) where
  toEnd := -(e + 2⁻¹) • vacuumDerivation ℚ g κ hκ hκs euler
  commutator_eq u := by
    have h := vacuumDerivation_commutator κ hκ hκs u
    refine LinearMap.ext fun v ↦ ?_
    have hv := LinearMap.congr_fun h v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul] at hv ⊢
    rw [← smul_sub, hv]

/-- The genuine instance: the Sugawara zero mode `L̃₀` on the vacuum module `V_κ(𝔰𝔩₂)` over `ℚ`, at
`κ = e·Killing` with `e = 1`: `L̃₀ = -(3/2)·(t∂_t)`, i.e. `Δ = L₀ = -t∂_t`, the grading of `V_κ`
(Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §7.15.13, formulas (87),
(390)–(391)). Catalogue: rt-con-sugawara-type-operators-n-v-n. -/
def sugawaraSl2 :
    SugawaraZeroMode levelOne
      (loopAction ℚ sl2 kappaOne kappaOne_lieInvariant kappaOne_isSymm
        (VacuumModule ℚ sl2 kappaOne kappaOne_lieInvariant kappaOne_isSymm)) :=
  vacuumSugawara kappaOne kappaOne_lieInvariant kappaOne_isSymm levelOne

end ZeroMode

section Morphism

/-- `ℚ[x, y]`, `x = X 0`, `y = X 1`. -/
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ

/-- Mixed partial derivatives commute. -/
theorem pderiv_comm' {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The Darboux bracket `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg`. -/
def darbouxFun (f g : R2) : R2 :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The Darboux Poisson algebra `ℚ[x, y]`, `{x, y} = 1`: functions on `T*𝔸¹`. -/
def darboux : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul, map_sub, LinearMap.sub_apply,
      pderiv_comm' (σ := Fin 2) 1 0]
    ring

theorem darboux_bracket (f g : R2) :
    darboux.bracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

/-- The zero section `I = (y)` of `T*𝔸¹`. -/
def zeroSection : Ideal R2 := Ideal.span {X 1}

theorem mul_y_mem (p : R2) : p * X 1 ∈ zeroSection :=
  Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

@[simp] theorem pderiv0_x : pderiv 0 (X 0 : R2) = 1 := pderiv_X_self _
@[simp] theorem pderiv1_y : pderiv 1 (X 1 : R2) = 1 := pderiv_X_self _
@[simp] theorem pderiv0_y : pderiv 0 (X 1 : R2) = 0 := pderiv_X_of_ne (by decide)
@[simp] theorem pderiv1_x : pderiv 1 (X 0 : R2) = 0 := pderiv_X_of_ne (by decide)

theorem pderiv0_xpow (n : ℕ) : pderiv 0 ((X 0 : R2) ^ (n + 1)) = (n + 1 : R2) * X 0 ^ n := by
  rw [Derivation.leibniz_pow, pderiv0_x, add_tsub_cancel_right, smul_eq_mul, mul_one,
    nsmul_eq_mul]
  push_cast; ring

theorem pderiv1_xpow (n : ℕ) : pderiv 1 ((X 0 : R2) ^ n) = 0 := by
  rw [Derivation.leibniz_pow, pderiv1_x, smul_zero, smul_zero]

/-- `{I, I} ⊆ I`: the zero section is coisotropic (here, Poisson). -/
theorem zeroSection_bracket (a b : R2) (ha : a ∈ zeroSection) (hb : b ∈ zeroSection) :
    darboux.bracket a b ∈ zeroSection := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have : darboux.bracket (a * X 1) (b * X 1) = (X 1 * pderiv 0 a * pderiv 1 b + pderiv 0 a * b -
      X 1 * pderiv 1 a * pderiv 0 b - a * pderiv 0 b) * X 1 := by
    simp only [darboux_bracket, pderiv_mul, pderiv0_y, pderiv1_y]
    ring
  rw [this]
  exact mul_y_mem _

/-- `L_n = x^{n+1}y` for `n ≥ -1` (the symbol of `-t^{n+1}∂_t`), `0` otherwise. -/
def sugawaraSymbol (n : ℤ) : R2 :=
  if -1 ≤ n then X 0 ^ (n + 1).toNat * X 1 else 0

theorem sugawaraSymbol_of_le {n : ℤ} (h : -1 ≤ n) :
    sugawaraSymbol n = X 0 ^ (n + 1).toNat * X 1 := if_pos h

theorem sugawaraSymbol_mem (n : ℤ) (h : -1 ≤ n) : sugawaraSymbol n ∈ zeroSection := by
  rw [sugawaraSymbol_of_le h]; exact mul_y_mem _

theorem bracket_xpow_y (a b : ℕ) :
    darboux.bracket (X 0 ^ a * X 1) (X 0 ^ b * X 1) =
      ((a : R2) - (b : R2)) * X 0 ^ (a + b - 1) * X 1 := by
  rcases a with _ | a <;> rcases b with _ | b
  · rw [darboux.bracket_self]; simp
  · rw [show 0 + (b + 1) - 1 = b by omega]
    simp only [darboux_bracket, pderiv_mul, pderiv0_xpow, pderiv1_xpow, pderiv0_y, pderiv1_y,
      pow_zero, Derivation.map_one_eq_zero]
    push_cast; ring
  · rw [show a + 1 + 0 - 1 = a by omega]
    simp only [darboux_bracket, pderiv_mul, pderiv0_xpow, pderiv1_xpow, pderiv0_y, pderiv1_y,
      pow_zero, Derivation.map_one_eq_zero]
    push_cast; ring
  · rw [show a + 1 + (b + 1) - 1 = a + b + 1 by omega]
    simp only [darboux_bracket, pderiv_mul, pderiv0_xpow, pderiv1_xpow, pderiv0_y, pderiv1_y]
    push_cast; ring

theorem sugawaraSymbol_bracket (m n : ℤ) (hm : -1 ≤ m) (hn : -1 ≤ n) :
    darboux.bracket (sugawaraSymbol m) (sugawaraSymbol n) = (m - n) • sugawaraSymbol (m + n) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a - 1 := ⟨(m + 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = b - 1 := ⟨(n + 1).toNat, by omega⟩
  rw [sugawaraSymbol_of_le hm, sugawaraSymbol_of_le hn, show ((a : ℤ) - 1 + 1).toNat = a by omega,
    show ((b : ℤ) - 1 + 1).toNat = b by omega, bracket_xpow_y, zsmul_eq_mul]
  by_cases h : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp
  · rw [sugawaraSymbol_of_le (by omega), show ((a : ℤ) - 1 + (b - 1) + 1).toNat = a + b - 1 by
      omega]
    push_cast; ring

/-- `Der(ℚ[t]) → I`, `f∂_t ↦ -f(x)y`. -/
def derivationSymbol : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) →ₗ[ℚ] zeroSection where
  toFun D := ⟨-(Polynomial.aeval (X 0 : R2) (D Polynomial.X)) * X 1, mul_y_mem _⟩
  map_add' D D' := by
    apply Subtype.ext
    simp only [Derivation.add_apply, map_add, Submodule.coe_add]
    ring
  map_smul' c D := by
    apply Subtype.ext
    change _ = c • (_ : R2)
    simp only [Derivation.smul_apply, map_smul, smul_eq_C_mul]
    ring

/-- The data and laws of a Sugawara-type morphism `k[t]∂_t → I/I²`, `-t^{n+1}∂_t ↦ [L_n]`
(`n ≥ -1`), for a Poisson algebra `Z` and an ideal `I` with `{I, I} ⊆ I`; stated here for the
Darboux model below. -/
structure SugawaraMorphism (k : Type*) [CommRing k] {Z : Type*} [CommRing Z] [Algebra k Z]
    (P : PoissonAlgebra k Z) (I : Ideal Z) where
  /-- `{I, I} ⊆ I`. -/
  bracket_mem : ∀ x ∈ I, ∀ y ∈ I, P.bracket x y ∈ I
  /-- The Sugawara elements `L_n ∈ Z`. -/
  sugawara : ℤ → Z
  /-- `L_n ∈ I` for `n ≥ -1`. -/
  sugawara_mem : ∀ n : ℤ, -1 ≤ n → sugawara n ∈ I
  /-- The Lie law: `{L_m, L_n} = (m - n)L_{m+n}` for `m, n ≥ -1`. -/
  bracket_sugawara : ∀ m n : ℤ, -1 ≤ m → -1 ≤ n →
    P.bracket (sugawara m) (sugawara n) = (m - n) • sugawara (m + n)
  /-- The morphism `k[t]∂_t → I/I²`. -/
  toLinearMap : Derivation k (Polynomial k) (Polynomial k) →ₗ[k] I.Cotangent
  /-- `-t^{n}∂_t = L_{n-1} ↦ [L_{n-1}]`. -/
  map_virasoro : ∀ n : ℕ,
    toLinearMap (-((Polynomial.X : Polynomial k) ^ n • Polynomial.derivative')) =
      I.toCotangent ⟨sugawara ((n : ℤ) - 1), sugawara_mem _ (by omega)⟩

/-- The genuine instance: the Sugawara-type morphism `k[t]∂_t → I/I²` for the Darboux plane
`Z = ℚ[x, y]` (`{x, y} = 1`, functions on `T*𝔸¹`), `I = (y)` the zero section, and
`L_n = x^{n+1}y` (`n ≥ -1`), the symbols of `-t^{n+1}∂_t`, with `{L_m, L_n} = (m - n)L_{m+n}`
(Beilinson–Drinfeld, Quantization of Hitchin's integrable system, §3.6.16, law (92) without the
Virasoro term). Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
def darbouxModel : SugawaraMorphism ℚ darboux zeroSection where
  bracket_mem a ha b hb := zeroSection_bracket a b ha hb
  sugawara := sugawaraSymbol
  sugawara_mem := sugawaraSymbol_mem
  bracket_sugawara := sugawaraSymbol_bracket
  toLinearMap := (zeroSection.toCotangent.restrictScalars ℚ) ∘ₗ derivationSymbol
  map_virasoro n := by
    change zeroSection.toCotangent _ = zeroSection.toCotangent _
    congr 1
    apply Subtype.ext
    change -(Polynomial.aeval (X 0 : R2) (-((Polynomial.X : Polynomial ℚ) ^ n •
      Polynomial.derivative') Polynomial.X)) * X 1 = sugawaraSymbol ((n : ℤ) - 1)
    rw [sugawaraSymbol_of_le (by omega), show ((n : ℤ) - 1 + 1).toNat = n by omega]
    simp

/-- Nondegenerate: each class `[L_n] ∈ I/I²`, `n ≥ -1`, is nonzero (`x^{n+1}y ∉ (y²)`). -/
theorem darbouxModel_class_ne_zero (n : ℤ) (hn : -1 ≤ n) :
    zeroSection.toCotangent ⟨darbouxModel.sugawara n,
      darbouxModel.sugawara_mem n hn⟩ ≠ 0 := by
  rw [Ne, Ideal.toCotangent_eq_zero]
  change sugawaraSymbol n ∈ zeroSection ^ 2 → False
  rw [zeroSection, Ideal.span_singleton_pow, sugawaraSymbol_of_le hn]
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have := congrArg (fun p : R2 => Polynomial.coeff
    (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X) p)
      1) hc
  simp only [map_mul, map_pow, MvPolynomial.aeval_X,
    if_neg (show (1 : Fin 2) ≠ 0 by decide)] at this
  rw [Polynomial.coeff_mul_X_pow', if_neg (by norm_num)] at this
  simp at this

end Morphism

end RT.Witnesses.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter
