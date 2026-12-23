import Canon.Topology.VectorBundle.Classical.Examples
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Bundle Topology ComplexConjugate Projectivization Real
open scoped LinearAlgebra.Projectivization InnerProductSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

namespace Bundle

/-- The fibre of the Möbius bundle over `1 ∈ S¹` is the real axis.
Catalogue: ht-def-m-bius-bundle. -/
theorem mem_mobiusLine_one (w : ℂ) : w ∈ mobiusLine 1 ↔ w.im = 0 := by
  change w = ((1 : Circle) : ℂ) * conj w ↔ _
  rw [Circle.coe_one, one_mul, eq_comm, Complex.conj_eq_iff_im]

/-- The fibre of the Möbius bundle over `−1 = e^{iπ} ∈ S¹` is the imaginary axis: the fibre turns
by a quarter turn while the base point goes half way round.
Catalogue: ht-def-m-bius-bundle. -/
theorem mem_mobiusLine_exp_pi (w : ℂ) : w ∈ mobiusLine (Circle.exp π) ↔ w.re = 0 := by
  change w = ((Circle.exp π : Circle) : ℂ) * conj w ↔ _
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

/-- The Möbius bundle has no nowhere-vanishing continuous section (so it is not the trivial line
bundle `S¹ × ℝ`, and the complement of its zero section is connected).
Catalogue: ht-def-m-bius-bundle. -/
theorem mobius_not_exists_nonvanishing_section :
    ¬ ∃ s : Circle → ℂ, Continuous s ∧ ∀ z, s z ∈ mobiusLine z ∧ s z ≠ 0 := by
  rintro ⟨s, hs, hsec⟩
  have hfix : ∀ z, s z = z * conj (s z) := fun z => (hsec z).1
  let q : ℝ → ℂ := fun t =>
    s (Circle.exp (2 * π * t)) * Complex.exp (-((π * t : ℝ) : ℂ) * Complex.I)
  have hq : Continuous q := by fun_prop
  have hreal : ∀ t, (q t).im = 0 := by
    intro t
    rw [← Complex.conj_eq_iff_im]
    have h1 : conj (Complex.exp (-((π * t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((π * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]; congr 1; simp
    have h2 : ((Circle.exp (2 * π * t) : Circle) : ℂ) *
        Complex.exp (-((π * t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((π * t : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    show conj (s (Circle.exp (2 * π * t)) * Complex.exp (-((π * t : ℝ) : ℂ) * Complex.I)) =
      s (Circle.exp (2 * π * t)) * Complex.exp (-((π * t : ℝ) : ℂ) * Complex.I)
    rw [map_mul, h1]
    conv_rhs => rw [hfix (Circle.exp (2 * π * t))]
    rw [mul_comm ((Circle.exp (2 * π * t) : Circle) : ℂ),
      mul_assoc (conj (s (Circle.exp (2 * π * t)))), h2]
  have hre : ∀ t, (q t).re ≠ 0 := fun t h =>
    mul_ne_zero (hsec _).2 (Complex.exp_ne_zero _)
      (Complex.ext (h.trans Complex.zero_re.symm) ((hreal t).trans Complex.zero_im.symm))
  have h0 : q 0 = s 1 := by simp [q]
  have h1 : q 1 = -s 1 := by
    show s (Circle.exp (2 * π * 1)) * Complex.exp (-((π * 1 : ℝ) : ℂ) * Complex.I) = -s 1
    rw [mul_one, mul_one, Circle.exp_two_pi, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have hr : Continuous fun t => (q t).re := Complex.continuous_re.comp hq
  have hr1 : (q 1).re = -(q 0).re := by rw [h0, h1, Complex.neg_re]
  rcases le_total (q 0).re 0 with h | h
  · obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hr ⟨h, by show 0 ≤ (q 1).re; linarith⟩
    exact hre t ht
  · obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hr ⟨by show (q 1).re ≤ 0; linarith, h⟩
    exact hre t ht

/-- `x ↦ ix`, i.e. `(x₀, x₁) ↦ (−x₁, x₀)`, is a continuous nowhere-zero section of `TS¹`.
Catalogue: ht-def-tangent-bundle. -/
theorem sphereTangent_one_exists_nonvanishing_section :
    ∃ s : 𝕊 1 → 𝔼 2, Continuous s ∧ ∀ x, s x ∈ sphereTangentSpace 1 x ∧ s x ≠ 0 := by
  refine ⟨fun x => WithLp.toLp 2 ![-(x : 𝔼 2) 1, (x : 𝔼 2) 0], by fun_prop, fun x => ⟨?_, ?_⟩⟩
  · change _ ∈ (ℝ ∙ (x : 𝔼 2))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro h
    have h0 := congrArg (fun v : 𝔼 2 => v 0) h
    have h1 := congrArg (fun v : 𝔼 2 => v 1) h
    simp at h0 h1
    refine ne_zero_of_mem_unit_sphere x (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [h0, h1]

/-- The fibres of `TSⁿ` have dimension `n` (so `TS⁰` is the zero bundle).
Catalogue: ht-def-tangent-bundle. -/
theorem finrank_sphereTangentSpace (n : ℕ) (x : 𝕊 n) :
    Module.finrank ℝ (sphereTangentSpace n x) = n := by
  have : Fact (Module.finrank ℝ (𝔼 (n + 1)) = n + 1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere x)

/-- `NSⁿ ≅ Sⁿ × ℝ` by `(x, tx) ↦ (x, t)`: `v` lies in the fibre over `x` iff
`v = ⟪x, v⟫ x`, so `v ↦ ⟪x, v⟫` and `t ↦ tx` are inverse.
Catalogue: ht-def-normal-bundle. -/
theorem mem_sphereNormalSpace_iff (n : ℕ) (x : 𝕊 n) (v : 𝔼 (n + 1)) :
    v ∈ sphereNormalSpace n x ↔ v = ⟪(x : 𝔼 (n + 1)), v⟫_ℝ • (x : 𝔼 (n + 1)) := by
  constructor
  · intro hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
    simp
  · intro hv
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The fibres of `NSⁿ` are lines.
Catalogue: ht-def-normal-bundle. -/
theorem finrank_sphereNormalSpace (n : ℕ) (x : 𝕊 n) :
    Module.finrank ℝ (sphereNormalSpace n x) = 1 :=
  finrank_span_singleton (ne_zero_of_mem_unit_sphere x)

theorem projectiveTangent_mk_eq {n : ℕ} {L L' : ℙ ℝ (𝔼 (n + 1))} (h : L = L')
    (f : ProjectiveTangent n L) (g : ProjectiveTangent n L')
    (hfg : (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) = g) :
    (⟨L, f⟩ : TotalSpace (𝔼 n) (ProjectiveTangent n)) = ⟨L', g⟩ := by
  subst h
  rw [Subtype.ext hfg]

/-- `TSⁿ → TRPⁿ` identifies the antipodal tangent vectors `(x, v)` and `(−x, −v)`.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem sphereTangentToProjective_neg (n : ℕ) (x : 𝕊 n) (v : 𝔼 (n + 1))
    (hv : v ∈ sphereTangentSpace n x) (hv' : -v ∈ sphereTangentSpace n (-x)) :
    sphereTangentToProjective n ⟨-x, (⟨-v, hv'⟩ : ↥(sphereTangentSpace n (-x)))⟩ =
      sphereTangentToProjective n ⟨x, (⟨v, hv⟩ : ↥(sphereTangentSpace n x))⟩ := by
  have h0 : ⟪(x : 𝔼 (n + 1)), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
  apply projectiveTangent_mk_eq
  · exact (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨-1, by simp⟩
  · refine LinearMap.ext fun w => ?_
    simp [VectorSubbundle.inclusion, h0]

/-- The quotient map `TSⁿ → TRPⁿ` is continuous.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem continuous_sphereTangentToProjective (n : ℕ) :
    Continuous (sphereTangentToProjective n) :=
  continuous_coinduced_rng

/-- A tangent vector `f` of `RPⁿ` at `[x]` takes `x` into `x⊥`.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem inner_apply_self_of_mem_tangentSpace (n : ℕ) (x : 𝕊 n) (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1))
    (hf : f ∈ tangentSpace (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x))) :
    ⟪(x : 𝔼 (n + 1)), f x⟫_ℝ = 0 := by
  have h := (hf x).1
  rw [submodule_mk, Submodule.mem_orthogonal_singleton_iff_inner_right] at h
  exact h

/-- Every tangent vector of `RPⁿ` at `[x]` is determined by its value at `x`: the fibre of
`TRPⁿ` is `Hom(L, L⊥)`, of dimension `n`, and `TSⁿ → TRPⁿ` is onto on each fibre.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem eq_smulRight_of_mem_tangentSpace (n : ℕ) (x : 𝕊 n) (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1))
    (hf : f ∈ tangentSpace (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x))) :
    f = (innerₛₗ ℝ (x : 𝔼 (n + 1))).smulRight (f x) := by
  refine LinearMap.ext fun w => ?_
  have hperp : w - ⟪(x : 𝔼 (n + 1)), w⟫_ℝ • (x : 𝔼 (n + 1)) ∈
      (mk ℝ (x : 𝔼 (n + 1)) (ne_zero_of_mem_unit_sphere x)).submoduleᗮ := by
    rw [submodule_mk, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x]
    ring
  have h0 := (hf _).2 hperp
  rw [map_sub, map_smul, sub_eq_zero] at h0
  simpa [LinearMap.smulRight_apply, innerₛₗ_apply_apply] using h0

/-- The converse of `sphereTangentToProjective_neg`: `TSⁿ → TRPⁿ` identifies `(x, v)` only with
itself and with `(−x, −v)`.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem eq_or_eq_neg_of_sphereTangentToProjective_eq (n : ℕ) (x y : 𝕊 n) (v u : 𝔼 (n + 1))
    (hv : v ∈ sphereTangentSpace n x) (hu : u ∈ sphereTangentSpace n y)
    (h : sphereTangentToProjective n ⟨x, (⟨v, hv⟩ : ↥(sphereTangentSpace n x))⟩ =
      sphereTangentToProjective n ⟨y, (⟨u, hu⟩ : ↥(sphereTangentSpace n y))⟩) :
    ((y : 𝔼 (n + 1)) = x ∧ u = v) ∨ ((y : 𝔼 (n + 1)) = -x ∧ u = -v) := by
  have hxv : ⟪(x : 𝔼 (n + 1)), v⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
  have hyu : ⟪(y : 𝔼 (n + 1)), u⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu
  have hxx : ⟪(x : 𝔼 (n + 1)), (x : 𝔼 (n + 1))⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ _ _ (ne_zero_of_mem_unit_sphere y)
    (ne_zero_of_mem_unit_sphere x)).1 (congrArg TotalSpace.proj h).symm
  have hf := LinearMap.congr_fun (congrArg
    (fun p : TotalSpace (𝔼 n) (ProjectiveTangent n) =>
      ((p.2 : tangentSpace p.proj) : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1))) h) (x : 𝔼 (n + 1))
  simp only [sphereTangentToProjective, VectorSubbundle.inclusion, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, hxv, hyu, zero_smul, sub_zero, hxx, one_smul] at hf
  rw [← ha, inner_smul_left, hxx] at hf
  have ha1 : a = 1 ∨ a = -1 := by
    have hn := norm_eq_of_mem_sphere y
    rw [← ha, norm_smul, norm_eq_of_mem_sphere x, mul_one, Real.norm_eq_abs] at hn
    exact abs_eq (zero_le_one) |>.1 hn
  rcases ha1 with rfl | rfl
  · left
    refine ⟨by rw [← ha, one_smul], ?_⟩
    simpa using hf.symm
  · right
    refine ⟨by rw [← ha, neg_one_smul], ?_⟩
    simp at hf
    rw [hf, neg_neg]

/-- The fibres of `TRPⁿ` have dimension `n`: `f ↦ f(x)` is an isomorphism `Hom(L, L⊥) ≅ L⊥`
(`L = ℝx`). In particular `TRP⁰` is the zero bundle.
Catalogue: ht-def-tangent-bundle-of-rp. -/
theorem finrank_projectiveTangent (n : ℕ) (L : ℙ ℝ (𝔼 (n + 1))) :
    Module.finrank ℝ (ProjectiveTangent n L) = n := by
  set v : 𝔼 (n + 1) := L.rep with hv_def
  have hv : v ≠ 0 := L.rep_nonzero
  have hL : L.submodule = ℝ ∙ v := submodule_eq L
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; positivity
  let φ : ProjectiveTangent n L →ₗ[ℝ] L.submoduleᗮ :=
    { toFun := fun f => ⟨(f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) v, (f.2 v).1⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro f hf
      have hfv : (f : 𝔼 (n + 1) →ₗ[ℝ] 𝔼 (n + 1)) v = 0 := congrArg Subtype.val hf
      refine Subtype.ext (LinearMap.ext fun w => ?_)
      have hperp : w - (⟪v, w⟫_ℝ / ⟪v, v⟫_ℝ) • v ∈ L.submoduleᗮ := by
        rw [hL, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
      have h0 := (f.2 _).2 hperp
      rw [map_sub, map_smul, hfv, smul_zero, sub_zero] at h0
      exact h0
    · intro u
      refine ⟨⟨(innerₛₗ ℝ v).smulRight ((⟪v, v⟫_ℝ)⁻¹ • (u : 𝔼 (n + 1))), fun w => ⟨?_, ?_⟩⟩, ?_⟩
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ u.2)
      · intro hw
        rw [hL, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
        simp only [LinearMap.smulRight_apply, innerₛₗ_apply_apply, hw, zero_smul]
      · refine Subtype.ext ?_
        change ⟪v, v⟫_ℝ • ((⟪v, v⟫_ℝ)⁻¹ • (u : 𝔼 (n + 1))) = u
        rw [smul_smul, mul_inv_cancel₀ hvv, one_smul]
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq]
  have h := Submodule.finrank_add_finrank_orthogonal L.submodule
  rw [finrank_submodule, finrank_euclideanSpace_fin] at h
  omega

end Bundle

namespace RealProjectiveInfinity

/-- The set of lines not contained in `x₀ = 0` is open in `RP∞` (so `RP∞` is not indiscrete).
Catalogue: ht-def-infinite-real-projective-space. -/
theorem isOpen_setOf_rep_ne_zero :
    IsOpen {x : RealProjectiveInfinity | (x : ℙ ℝ RealInfinity).rep 0 ≠ 0} := by
  refine isOpen_iSup_iff.2 fun k => isOpen_coinduced.2 (isOpen_coinduced.2 ?_)
  convert isOpen_induced (isOpen_ne_fun (continuous_apply 0) continuous_const :
    IsOpen {g : ℕ → ℝ | g 0 ≠ 0}) using 1
  ext v
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v.1 v.2.2
  change (mk ℝ v.1 v.2.2 : ℙ ℝ RealInfinity).rep 0 ≠ 0 ↔ (v.1 : RealInfinity) 0 ≠ 0
  rw [← ha]
  change (a : ℝ) * (v.1 : ℕ →₀ ℝ) 0 ≠ 0 ↔ (v.1 : ℕ →₀ ℝ) 0 ≠ 0
  simp [a.ne_zero]

/-- The quotient maps `ℝᵏ ∖ 0 → RPᵏ⁻¹ ⊂ RP∞` are continuous (so `RP∞` is not discrete).
Catalogue: ht-def-infinite-real-projective-space. -/
theorem continuous_mkStage (k : ℕ) :
    Continuous[TopologicalSpace.induced
      (fun v : {v : RealInfinity // v ∈ RealInfinity.stage k ∧ v ≠ 0} => ⇑(v.1 : RealInfinity))
      inferInstance, inferInstance] (mkStage k) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup (fun j => TopologicalSpace.coinduced (Subtype.val : stage j → _)
    (stageTopology j)) k

/-- The stage `RP⁻¹` is empty (`ℝ⁰ ∖ 0 = ∅`).
Catalogue: ht-def-infinite-real-projective-space. -/
theorem stage_zero : stage 0 = ∅ := by
  ext L
  simp only [stage, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨v, hv, hv0⟩, -⟩
  have hv' : ∀ i, 0 ≤ i → v i = 0 := by simpa [RealInfinity.stage] using hv
  exact hv0 (Finsupp.ext fun i => hv' i (Nat.zero_le i))

/-- The stages increase: `RPᵏ⁻¹ ⊆ RPᵏ`.
Catalogue: ht-def-infinite-real-projective-space. -/
theorem stage_mono (k : ℕ) : stage k ⊆ stage (k + 1) := by
  rintro _ ⟨⟨v, hv, hv0⟩, rfl⟩
  have hv' : ∀ i, k ≤ i → v i = 0 := by simpa [RealInfinity.stage] using hv
  have hv'' : ∀ i, k + 1 ≤ i → v i = 0 := fun i hi => hv' i (by omega)
  exact ⟨⟨v, by simpa [RealInfinity.stage] using hv'', hv0⟩, rfl⟩

/-- The stages exhaust `RP∞`: every line of `ℝ^∞` lies in some `ℝᵏ`.
Catalogue: ht-def-infinite-real-projective-space. -/
theorem iUnion_stage : ⋃ k, stage k = Set.univ := by
  refine Set.eq_univ_of_forall fun L => ?_
  let L' : ℙ ℝ RealInfinity := L
  obtain ⟨v, hv, hL⟩ : ∃ v hv, L' = mk ℝ v hv :=
    ⟨L'.rep, L'.rep_nonzero, L'.mk_rep.symm⟩
  have key : ∀ i, v.support.sup id + 1 ≤ i → v i = 0 := by
    intro i hi
    by_contra h
    have : i ≤ v.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    omega
  simp only [Set.mem_iUnion]
  exact ⟨v.support.sup id + 1, ⟨v, by simpa [RealInfinity.stage] using key, hv⟩, hL.symm⟩

theorem proportional_of_stage_one (v w : ℕ →₀ ℝ) (hv : ∀ i, 1 ≤ i → v i = 0)
    (hw : ∀ i, 1 ≤ i → w i = 0) (hw0 : w 0 ≠ 0) : (v 0 / w 0) • w = v := by
  refine Finsupp.ext fun i => ?_
  rcases i with _ | i
  · simp [hw0]
  · simp [hv (i + 1) (by omega), hw (i + 1) (by omega)]

/-- The stage `RP⁰` is a single point (at most one line in `ℝ¹`).
Catalogue: ht-def-infinite-real-projective-space. -/
theorem stage_one_subsingleton : (stage 1).Subsingleton := by
  rintro _ ⟨⟨v, hv, hv0⟩, rfl⟩ _ ⟨⟨w, hw, hw0⟩, rfl⟩
  have hv' : ∀ i, 1 ≤ i → v i = 0 := by simpa [RealInfinity.stage] using hv
  have hw' : ∀ i, 1 ≤ i → w i = 0 := by simpa [RealInfinity.stage] using hw
  have hw00 : w 0 ≠ 0 := fun h => hw0 (Finsupp.ext fun i => by
    rcases i with _ | i
    · exact h
    · exact hw' _ (by omega))
  show mk ℝ v hv0 = mk ℝ w hw0
  rw [mk_eq_mk_iff']
  exact ⟨v 0 / w 0, proportional_of_stage_one v w hv' hw' hw00⟩

theorem exists_smul_eq_of_mem_submodule_mk {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : V) (hv : v ≠ 0) (w : V) (hw : w ∈ (mk ℝ v hv).submodule) : ∃ a : ℝ, a • v = w := by
  rw [submodule_mk] at hw
  exact Submodule.mem_span_singleton.1 hw

/-- The fibre of the canonical line bundle over `[e₀]` is the line `ℝe₀`: its vectors have
vanishing coordinate `1`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem tautological_fiber_single_zero (w : Tautological
    (mk ℝ (Finsupp.single 0 1 : RealInfinity) (Finsupp.single_ne_zero.2 one_ne_zero))) :
    (w : RealInfinity) 1 = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_submodule_mk (Finsupp.single 0 1 : RealInfinity)
    (Finsupp.single_ne_zero.2 one_ne_zero) (w : RealInfinity) w.2
  rw [← ha]
  change a * (Finsupp.single 0 1 : ℕ →₀ ℝ) 1 = 0
  simp

/-- The projection of the canonical line bundle onto `RP∞` is continuous.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem continuous_tautological_proj :
    Continuous (TotalSpace.proj : TotalSpace ℝ Tautological → RealProjectiveInfinity) := by
  refine continuous_iSup_dom.2 fun k => continuous_coinduced_dom.2 ?_
  rw [continuous_iff_le_induced]
  have hval : stageTopology k ≤ TopologicalSpace.induced Subtype.val
      (inferInstance : TopologicalSpace RealProjectiveInfinity) :=
    coinduced_le_iff_le_induced.1 (le_iSup (fun j => TopologicalSpace.coinduced
      (Subtype.val : stage j → _) (stageTopology j)) k)
  have hprod : (@instTopologicalSpaceProd _ (ℕ → ℝ) (stageTopology k) _) ≤
      TopologicalSpace.induced Prod.fst (TopologicalSpace.induced Subtype.val
        (inferInstance : TopologicalSpace RealProjectiveInfinity)) :=
    inf_le_left.trans (induced_mono hval)
  exact (induced_mono hprod).trans (le_of_eq (by rw [induced_compose, induced_compose]; rfl))

/-- The fibres of the canonical line bundle over `RP∞` are lines.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem finrank_tautological (x : RealProjectiveInfinity) :
    Module.finrank ℝ (Tautological x) = 1 :=
  finrank_submodule (x : ℙ ℝ RealInfinity)

/-- Every bundle isomorphic to the tautological line bundle over `RP∞` has line fibres: each
fibre has `finrank` `1`. The statement uses the family instances
`∀ x, Module ℝ (Tautological x)` required by `VectorBundleIso`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem finrank_of_vectorBundleIso {F : Type*} {E : RealProjectiveInfinity → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
    (e : VectorBundleIso ℝ ℝ Tautological F E) (x : RealProjectiveInfinity) :
    Module.finrank ℝ (E x) = 1 :=
  (e.fiberEquiv x).finrank_eq.symm.trans (finrank_tautological x)

/-- The finite stages of the canonical line bundle exhaust its total space: every line of `ℝ^∞` is
spanned by a vector of some `ℝᵏ` (a vector of `ℝ^∞` has finite support).
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem iUnion_tautological_stage : ⋃ k, Tautological.stage k = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  have hp : p.proj ∈ ⋃ k, stage k := by
    rw [iUnion_stage]
    exact Set.mem_univ _
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp
  exact Set.mem_iUnion.2 ⟨k, hk⟩

/-- The stage of the canonical line bundle over the empty stage `RP⁻¹` is empty.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem tautological_stage_zero : Tautological.stage 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have h : p.proj ∈ stage 0 := hp
  rw [stage_zero] at h
  exact h

/-- Every vector of the fibre over `[e₀]` lies in the canonical line bundle of `RP⁰`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem mem_tautological_stage_one (w : Tautological
    (mk ℝ (Finsupp.single 0 1 : RealInfinity) (Finsupp.single_ne_zero.2 one_ne_zero))) :
    (⟨_, w⟩ : TotalSpace ℝ Tautological) ∈ Tautological.stage 1 := by
  refine ⟨⟨Finsupp.single 0 1, fun i hi => ?_, Finsupp.single_ne_zero.2 one_ne_zero⟩, rfl⟩
  change (Finsupp.single 0 1 : ℕ →₀ ℝ) i = 0
  rw [Finsupp.single_apply, if_neg (by omega)]

/-- Over the stage `RPᵏ⁻¹` the lines lie in `ℝᵏ`: for `x` in `RPᵏ⁻¹`, every vector of the line `x`
lies in the stage `ℝᵏ` of `ℝ^∞`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem mem_realInfinity_stage_of_mem_stage {k : ℕ} {x : RealProjectiveInfinity}
    (hx : x ∈ stage k) {v : RealInfinity} (hv : v ∈ (x : ℙ ℝ RealInfinity).submodule) :
    v ∈ RealInfinity.stage k := by
  obtain ⟨⟨w, hw, hw0⟩, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_submodule_mk w hw0 v hv
  have hw' : ∀ i, k ≤ i → (w : ℕ →₀ ℝ) i = 0 := hw
  intro i hi
  change a * (w : ℕ →₀ ℝ) i = 0
  rw [hw' i hi, mul_zero]

/-- The canonical line bundle of `RPᵏ⁻¹` lies in `RPᵏ⁻¹ × ℝᵏ`: a point `(x, v)` of the stage `k`
of the total space has `v ∈ ℝᵏ`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem snd_mem_realInfinity_stage {k : ℕ} (p : TotalSpace ℝ Tautological)
    (hp : p ∈ Tautological.stage k) : (p.2 : RealInfinity) ∈ RealInfinity.stage k :=
  mem_realInfinity_stage_of_mem_stage hp p.2.2

/-- The inclusion of the fibre `Tautological x` into `ℝ^∞` is `ℝ`-linear: the scalar
multiplication of the fibre is that of `ℝ^∞`.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem coe_smul_tautological (x : RealProjectiveInfinity) (c : ℝ) (v : Tautological x) :
    ((c • v : Tautological x) : RealInfinity) = c • (v : RealInfinity) :=
  Submodule.coe_smul c v

/-- The inclusion of the fibre `Tautological x` into `ℝ^∞` is an injective `ℝ`-linear map.
Catalogue: ht-def-tautological-line-bundle-over-rp. -/
theorem exists_injective_linearMap_tautological (x : RealProjectiveInfinity) :
    ∃ f : Tautological x →ₗ[ℝ] RealInfinity,
      Function.Injective f ∧ ∀ v : Tautological x, f v = (v : RealInfinity) :=
  ⟨(x : ℙ ℝ RealInfinity).submodule.subtype, Subtype.val_injective, fun _ => rfl⟩

end RealProjectiveInfinity
