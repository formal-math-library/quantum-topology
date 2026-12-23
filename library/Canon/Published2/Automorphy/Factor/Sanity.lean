/-
Tests of automorphy factors, automorphic maps, the slash action and Poincaré series.
-/
import Canon.Lemmas.Links2.Automorphy.Cosets
import Canon.Published2.Automorphy.Factor
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.NumberTheory.ModularForms.SlashInvariantForms

/-!
# Automorphy factors: tests

* An automorphy factor is the identity at the identity, its value at the inverse is the inverse,
  and it is determined by its values at one point if the action is transitive (`one_apply`,
  `inv_apply_smul`, `eq_of_eq_at_point`).
* A factor that does not depend on the point is a representation (`isFactor_const_iff`).  The
  quotients `φ (g x) / φ x` are a factor exactly when they are smooth
  (`isFactor_quotientFactor_iff`), as for `φ x = exp x` and the change of sign
  (`isFactor_expFactor`), but not for `φ x = 1 + |x|` and the translations
  (`not_isFactor_one_add_abs`).
* The factor `(c z + d) ^ k` of the modular group (`isFactor_modular`) is unitary for `k = 0` alone
  (`isUnitaryFactor_modular_iff`).  Its automorphic maps and its slash action are those of Mathlib
  (`isAutomorphic_modular_iff`, `slash_modular`), so that Eisenstein series are automorphic
  (`isAutomorphic_eisensteinSeries`).
* The slash action is an action on the right whose fixed points are the automorphic maps
  (`slash_one`, `slash_mul`, `isAutomorphic_iff_slash`).
* The norm of a map that is automorphic for a unitary factor is invariant (`norm_smul_eq`).
* The terms of a Poincaré series do not depend on the elements of the cosets
  (`slash_eq_of_rightRel`), and the series is automorphic (`isAutomorphic_poincareSeries`).
* For the trivial subgroup it is the sum over the whole group (`poincareSeries_bot`).  For the
  change of sign on the line this sum is twice the even part of a function and, with the sign
  character, twice its odd part (`poincareSeries_even`, `poincareSeries_odd`); see also
  `poincareSeries_expFactor`.
* For the whole group the series gives back an automorphic map (`poincareSeries_top`).
-/

noncomputable section

namespace Published2.Automorphy.FactorTests

open scoped Manifold ContDiff MatrixGroups ModularForm UpperHalfPlane

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  {G : Type*} [Group G] [MulAction G D]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {J : G → D → V ≃L[𝕜] V}

/-- An automorphy factor is the identity operator at the identity of the group. -/
theorem one_apply (hJ : IsFactor I J) (x : D) (v : V) : J 1 x v = v := by
  have h := hJ.2 1 1 x v
  rw [mul_one, one_smul] at h
  exact ((J 1 x).injective h).symm

/-- The value of an automorphy factor at the inverse of `g` and the point `g x` is inverse to its
value at `g` and `x`. -/
theorem inv_apply_smul (hJ : IsFactor I J) (g : G) (x : D) (v : V) :
    J g⁻¹ (g • x) v = (J g x).symm v := by
  have h := hJ.2 g⁻¹ g x ((J g x).symm v)
  rw [inv_mul_cancel, one_apply hJ, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Two automorphy factors that agree at one point agree at all points of its orbit. -/
theorem eq_of_eq_at_point {J' : G → D → V ≃L[𝕜] V} (hJ : IsFactor I J) (hJ' : IsFactor I J')
    {x₀ : D} (h₀ : ∀ g, J g x₀ = J' g x₀) (g h : G) : J g (h • x₀) = J' g (h • x₀) := by
  ext v
  obtain ⟨w, rfl⟩ := (J h x₀).surjective v
  rw [← hJ.2, h₀, h₀, hJ'.2]

/-- A function that does not depend on the point is an automorphy factor exactly when it is a
representation of the group. -/
theorem isFactor_const_iff [Nonempty D] (A : G → V ≃L[𝕜] V) :
    IsFactor I (fun g (_ : D) => A g) ↔ ∀ g h v, A (g * h) v = A g (A h v) :=
  ⟨fun h g g' v => h.2 g g' (Classical.arbitrary D) v,
    fun h => ⟨fun _ => contMDiff_const, fun g g' _ v => h g g' v⟩⟩

/-- The slash action of the identity is trivial. -/
theorem slash_one (hJ : IsFactor I J) (r : D → V) : slash J 1 r = r := by
  funext x
  rw [slash, one_smul, ContinuousLinearEquiv.symm_apply_eq, one_apply hJ]

/-- The slash action is an action on the right. -/
theorem slash_mul (hJ : IsFactor I J) (g h : G) (r : D → V) :
    slash J (g * h) r = slash J h (slash J g r) := by
  funext x
  simp only [slash]
  rw [ContinuousLinearEquiv.symm_apply_eq, hJ.2, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, mul_smul]

omit [TopologicalSpace D] in
/-- The automorphic maps are the fixed points of the slash action. -/
theorem isAutomorphic_iff_slash (r : D → V) : IsAutomorphic J r ↔ ∀ g, slash J g r = r := by
  refine forall_congr' fun g => ?_
  rw [funext_iff]
  refine forall_congr' fun x => ?_
  rw [slash, ContinuousLinearEquiv.symm_apply_eq]

/-- The norm of a map that is automorphic for a unitary factor is invariant under the group. -/
theorem norm_smul_eq (hJ : IsUnitaryFactor I J) {r : D → V} (hr : IsAutomorphic J r) (g : G)
    (x : D) : ‖r (g • x)‖ = ‖r x‖ := by
  rw [hr, hJ.2]

/-- If the slash action of a subgroup fixes the map `h`, then any element of a coset gives the same
term of the Poincaré series. -/
theorem slash_eq_of_rightRel (hJ : IsFactor I J) {G₀ : Subgroup G} {h : D → V}
    (h₀ : ∀ g ∈ G₀, slash J g h = h) {g g' : G} (hg : QuotientGroup.rightRel G₀ g g') :
    slash J g' h = slash J g h := by
  have h1 : g' = g' * g⁻¹ * g := by group
  rw [h1, slash_mul hJ, h₀ _ (QuotientGroup.rightRel_apply.1 hg)]

/-- A Poincaré series is automorphic. -/
theorem isAutomorphic_poincareSeries (hJ : IsFactor I J) {G₀ : Subgroup G} {h : D → V}
    (h₀ : ∀ g ∈ G₀, slash J g h = h) : IsAutomorphic J (poincareSeries J G₀ h) := by
  intro g x
  let e : Quotient (QuotientGroup.rightRel G₀) ≃ Quotient (QuotientGroup.rightRel G₀) :=
    Quotient.congr (Equiv.mulRight g) fun a b => by
      simp [QuotientGroup.rightRel_apply, mul_assoc]
  have key : ∀ q : Quotient (QuotientGroup.rightRel G₀),
      slash J q.out h (g • x) = J g x (slash J (e q).out h x) := fun q => by
    have h1 : e q = Quotient.mk _ (q.out * g) :=
      congrArg e q.out_eq.symm
    have h2 : QuotientGroup.rightRel G₀ (q.out * g) (e q).out :=
      (QuotientGroup.rightRel G₀).symm (h1 ▸ Quotient.mk_out (q.out * g))
    rw [slash_eq_of_rightRel hJ h₀ h2, slash_mul hJ]
    simp only [slash]
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [poincareSeries, key]
  rw [← ContinuousLinearEquiv.map_tsum]
  exact congrArg _ (e.tsum_eq fun q => slash J q.out h x)

omit [TopologicalSpace D] in
/-- For the trivial subgroup the Poincaré series is the sum over the whole group. -/
theorem poincareSeries_bot (h : D → V) (x : D) :
    poincareSeries J ⊥ h x = ∑' g, slash J g h x :=
  tsum_out_rightRel_bot fun g => slash J g h x

omit [TopologicalSpace D] in
/-- The Poincaré series of an automorphic map for the whole group is the map itself. -/
theorem poincareSeries_top {r : D → V} (hr : IsAutomorphic J r) : poincareSeries J ⊤ r = r := by
  funext x
  have h1 : Subsingleton (Quotient (QuotientGroup.rightRel (⊤ : Subgroup G))) :=
    ⟨Quotient.ind₂ fun a b => Quotient.sound (QuotientGroup.rightRel_apply.2 (Subgroup.mem_top _))⟩
  rw [poincareSeries, tsum_eq_single (Quotient.mk _ 1)
    fun q hq => absurd (Subsingleton.elim _ _) hq, (isAutomorphic_iff_slash r).1 hr]

end General

/-! ### Quotients of a function on the line -/

section Line

section Quotients

variable {G : Type*} [Group G] [MulAction G ℝ] (φ : ℝ → ℝ) (hφ : ∀ x, φ x ≠ 0)

/-- The quotients `φ (g x) / φ x` of a function `φ` without zeros on the line. -/
def quotientFactor (g : G) (x : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (φ (g • x) / φ x) (div_ne_zero (hφ _) (hφ _)))

/-- The function `φ` is automorphic for its quotients. -/
theorem isAutomorphic_quotientFactor : IsAutomorphic (quotientFactor (G := G) φ hφ) φ :=
    fun g x => by
  have h1 := hφ x
  simp only [quotientFactor, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  field_simp

/-- The quotients of a function are an automorphy factor exactly when they are smooth. -/
theorem isFactor_quotientFactor_iff :
    IsFactor 𝓘(ℝ) (quotientFactor (G := G) φ hφ) ↔
      ∀ g : G, ContDiff ℝ ∞ fun x => φ (g • x) / φ x := by
  have h1 : ∀ g : G, (fun x => (quotientFactor φ hφ g x : ℝ →L[ℝ] ℝ)) =
      fun x => (φ (g • x) / φ x) • ContinuousLinearMap.id ℝ ℝ := fun g => by
    funext x
    ext
    simp [quotientFactor]
  constructor
  · rintro ⟨h, -⟩ g
    have h2 := (h g).contDiff.clm_apply (contDiff_const (c := (1 : ℝ)))
    simpa [quotientFactor] using h2
  · refine fun h => ⟨fun g => ?_, fun g g' x v => ?_⟩
    · rw [h1]
      exact ((h g).smul contDiff_const).contMDiff
    · have h2 := hφ x
      have h3 := hφ (g' • x)
      simp only [quotientFactor, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, mul_smul]
      field_simp

end Quotients

/-- The quotients of the exponential function for the change of sign: `exp (-2 x)` at `-1`. -/
def expFactor : ℤˣ → ℝ → ℝ ≃L[ℝ] ℝ := quotientFactor Real.exp Real.exp_ne_zero

/-- The quotients of the exponential function are an automorphy factor that depends on the point. -/
theorem isFactor_expFactor : IsFactor 𝓘(ℝ) expFactor := by
  refine (isFactor_quotientFactor_iff _ _).2 fun ε => ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using contDiff_const
  · have h := (Real.contDiff_exp.comp contDiff_neg).div (n := ∞) Real.contDiff_exp Real.exp_ne_zero
    have h1 : (fun x : ℝ => Real.exp ((-1 : ℤˣ) • x) / Real.exp x) =
        (Real.exp ∘ fun x => -x) / Real.exp := by
      funext x
      simp
    rwa [h1]

/-- The exponential function is automorphic for `expFactor`. -/
theorem isAutomorphic_expFactor : IsAutomorphic expFactor Real.exp :=
  isAutomorphic_quotientFactor _ _

/-- The slash action of `-1` for `expFactor`. -/
theorem slash_expFactor (r : ℝ → ℝ) (x : ℝ) :
    slash expFactor (-1) r x = Real.exp (2 * x) * r (-x) := by
  rw [slash, ContinuousLinearEquiv.symm_apply_eq]
  simp only [expFactor, quotientFactor, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
    Units.neg_smul, one_smul]
  rw [← Real.exp_sub, mul_right_comm, ← Real.exp_add]
  ring_nf
  simp

/-- The Poincaré series for `expFactor`. -/
theorem poincareSeries_expFactor (h : ℝ → ℝ) (x : ℝ) :
    poincareSeries expFactor ⊥ h x = h x + Real.exp (2 * x) * h (-x) := by
  rw [poincareSeries_bot, tsum_fintype, ← slash_expFactor]
  simp [slash_one isFactor_expFactor]

/-- The quotients of `1 + |x|` for the translations of the line satisfy the cocycle condition but
are not smooth, so that they are no automorphy factor. -/
theorem not_isFactor_one_add_abs :
    ¬ IsFactor 𝓘(ℝ) (quotientFactor (G := Multiplicative ℝ) (fun x => 1 + |x|)
      fun x => by positivity) := by
  rw [isFactor_quotientFactor_iff]
  intro h
  have h1 : DifferentiableAt ℝ (fun x : ℝ => (1 + |1 + x|) / (1 + |x|)) 0 :=
    (h (Multiplicative.ofAdd 1)).differentiable (by simp) 0
  refine not_differentiableAt_abs_zero ?_
  have h2 : DifferentiableAt ℝ (fun x : ℝ => (2 + x) / ((1 + |1 + x|) / (1 + |x|)) - 1) 0 :=
    ((((differentiableAt_const 2).add differentiableAt_id).div h1 (by positivity)).sub
      (differentiableAt_const 1))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
  have h3 : |1 + x| = 1 + x := abs_of_pos (by linarith)
  rw [h3, div_div_eq_mul_div, ← add_assoc, one_add_one_eq_two,
    mul_div_cancel_left₀ _ (by linarith : (2 : ℝ) + x ≠ 0)]
  ring

end Line

/-! ### The factor of automorphy of modular forms -/

section Modular

/-- The factor `(c z + d) ^ k` of the modular group on the upper half-plane. -/
def modular (k : ℤ) (γ : SL(2, ℤ)) (z : ℍ) : ℂ ≃L[ℂ] ℂ :=
  ContinuousLinearEquiv.unitsEquivAut ℂ
    (Units.mk0 (UpperHalfPlane.denom γ z ^ k) (zpow_ne_zero k (UpperHalfPlane.denom_ne_zero γ z)))

/-- The factor `(c z + d) ^ k` of the modular group is a holomorphic automorphy factor. -/
theorem isFactor_modular (k : ℤ) : IsFactor 𝓘(ℂ) (modular k) := by
  constructor
  · intro γ
    have h : (fun z => (modular k γ z : ℂ →L[ℂ] ℂ)) =
        fun z : ℍ => (UpperHalfPlane.denom γ z ^ k) • ContinuousLinearMap.id ℂ ℂ := by
      funext z
      ext
      simp [modular]
    rw [h]
    exact ContMDiff.smul (UpperHalfPlane.contMDiff_denom_zpow γ k) contMDiff_const
  · intro γ δ z v
    have h : UpperHalfPlane.denom ((γ * δ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
        UpperHalfPlane.denom γ ↑(δ • z) * UpperHalfPlane.denom δ z := by
      rw [map_mul, map_mul, UpperHalfPlane.denom_cocycle_σ]
      simp [UpperHalfPlane.σ]
    simp only [modular, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0, h, mul_zpow]
    ring

/-- The slash action for the factor `(c z + d) ^ k` is Mathlib's slash action of weight `k`. -/
theorem slash_modular (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) : slash (modular k) γ f = f ∣[k] γ := by
  funext z
  rw [ModularForm.SL_slash_apply, slash, modular, ContinuousLinearEquiv.unitsEquivAut_apply_symm,
    Units.val_inv_eq_inv_val, Units.val_mk0, zpow_neg]

/-- The automorphic maps for the factor `(c z + d) ^ k` are the functions that are invariant under
Mathlib's slash action of weight `k`. -/
theorem isAutomorphic_modular_iff (k : ℤ) (f : ℍ → ℂ) :
    IsAutomorphic (modular k) f ↔ ∀ γ : SL(2, ℤ), f ∣[k] γ = f := by
  simp only [isAutomorphic_iff_slash, slash_modular]

/-- Eisenstein series are automorphic for the factor `(c z + d) ^ k`. -/
theorem isAutomorphic_eisensteinSeries (k : ℤ) :
    IsAutomorphic (modular k) (eisensteinSeries (N := 1) 0 k) := by
  rw [isAutomorphic_modular_iff]
  intro γ
  rw [EisensteinSeries.eisensteinSeries_slash_apply]
  simp

/-- The factor `(c z + d) ^ k` is unitary for `k = 0` alone. -/
theorem isUnitaryFactor_modular_iff (k : ℤ) : IsUnitaryFactor 𝓘(ℂ) (modular k) ↔ k = 0 := by
  constructor
  · intro h
    let z : ℍ := ⟨2 * Complex.I, by simp⟩
    have h1 : ‖(2 * Complex.I) ^ k‖ = 1 := by
      have h2 := h.2 ModularGroup.S z 1
      rwa [modular, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0,
        ModularGroup.denom_S, one_mul, norm_one] at h2
    rw [norm_zpow, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat] at h1
    exact (zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 h1
  · rintro rfl
    refine ⟨isFactor_modular 0, fun γ z v => ?_⟩
    simp [modular]

end Modular

/-! ### Poincaré series for the change of sign -/

section Sign

/-- The character `ε ^ n` of the group of signs, as an automorphy factor on the line. -/
def signFactor (n : ℕ) (ε : ℤˣ) (_ : ℝ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.map (Int.castRingHom ℝ).toMonoidHom (ε ^ n))

/-- The powers of the sign are unitary automorphy factors. -/
theorem isUnitaryFactor_signFactor (n : ℕ) : IsUnitaryFactor 𝓘(ℝ) (signFactor n) := by
  refine ⟨(isFactor_const_iff fun ε => signFactor n ε 0).2 fun ε δ v => ?_, fun ε x v => ?_⟩
  · simp [signFactor, mul_pow]
    ring
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signFactor]

/-- The constant `-1` preserves the norm, but it is no automorphy factor. -/
theorem not_isUnitaryFactor_neg :
    ¬ IsUnitaryFactor 𝓘(ℝ) fun (_ : ℤˣ) (_ : ℝ) => ContinuousLinearEquiv.neg ℝ (M := ℝ) := by
  rintro ⟨⟨-, h⟩, -⟩
  have h1 := h 1 1 0 1
  simp only [ContinuousLinearEquiv.neg_apply] at h1
  norm_num at h1

/-- A map is automorphic for the trivial factor when it is even. -/
theorem isAutomorphic_signFactor_zero_iff (r : ℝ → ℝ) :
    IsAutomorphic (signFactor 0) r ↔ ∀ x, r (-x) = r x := by
  refine ⟨fun h x => by simpa [signFactor] using h (-1) x, fun h ε x => ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signFactor, h x]

/-- A map is automorphic for the sign when it is odd. -/
theorem isAutomorphic_signFactor_one_iff (r : ℝ → ℝ) :
    IsAutomorphic (signFactor 1) r ↔ ∀ x, r (-x) = -r x := by
  refine ⟨fun h x => by simpa [signFactor] using h (-1) x, fun h ε x => ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [signFactor, h x]

/-- The Poincaré series of a function for the trivial factor is twice its even part. -/
theorem poincareSeries_even (h : ℝ → ℝ) (x : ℝ) :
    poincareSeries (signFactor 0) ⊥ h x = h x + h (-x) := by
  simp [poincareSeries_bot, tsum_fintype, slash, signFactor]

/-- The Poincaré series of a function for the sign is twice its odd part. -/
theorem poincareSeries_odd (h : ℝ → ℝ) (x : ℝ) :
    poincareSeries (signFactor 1) ⊥ h x = h x - h (-x) := by
  simp [poincareSeries_bot, tsum_fintype, slash, signFactor, sub_eq_add_neg]

end Sign

end Published2.Automorphy.FactorTests

end
