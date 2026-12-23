import Canon.RepresentationTheory.GeometricLanglands.Relative.LFunction
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Polynomial.Quotient

noncomputable section

open Polynomial Module Representation Filter Topology

namespace NonlinearLFunctionSanity

variable {Γ : Type*} [Group Γ]

/-- `1 - x • 1 = (1 - x) • 1` in `End(M)`. -/
theorem one_sub_smul_one (M : Type*) [AddCommGroup M] [Module ℂ M] (x : ℂ) :
    (1 : Module.End ℂ M) - x • 1 = (1 - x) • 1 := by
  rw [sub_smul, one_smul]

/-- Helper (identity theorem): two functions in meromorphic normal form on `ℂ` that agree on a
right half-plane are equal. -/
theorem eq_of_meromorphicNFOn_of_re_gt {f g : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ)
    (hg : MeromorphicNFOn g Set.univ) (σ : ℝ) (hfg : ∀ z : ℂ, σ < z.re → f z = g z) : f = g := by
  have hU : {z : ℂ | σ < z.re} ∈ 𝓝 ((σ + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      rw [Set.mem_ofPred_eq, Complex.ofReal_re]
      linarith)
  have hx : meromorphicOrderAt (f - g) ((σ + 1 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have h0 : ∀ᶠ z in 𝓝 ((σ + 1 : ℝ) : ℂ), (f - g) z = 0 :=
      Filter.mem_of_superset hU fun z hz => sub_eq_zero.2 (hfg z hz)
    exact h0.filter_mono nhdsWithin_le_nhds
  funext y
  have hy : meromorphicOrderAt (f - g) y = ⊤ := by
    by_contra hne
    exact (hf.meromorphicOn.sub hg.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ y) (Set.mem_univ _) hne hx
  rw [meromorphicOrderAt_eq_top_iff] at hy
  have h : f =ᶠ[𝓝[≠] y] g := hy.mono fun z hz => sub_eq_zero.1 hz
  exact ((hf (Set.mem_univ y)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hg (Set.mem_univ y))).1 h |>.eq_of_nhds

/-- `L(s, φ)` is any function in meromorphic normal form on `ℂ` that equals the convergent
Euler product on a right half-plane. -/
theorem lFunction_eq_of {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (D : FrobeniusData Γ) {f : ℂ → ℂ}
    (hf : MeromorphicNFOn f Set.univ) (σ : ℝ)
    (h : ∀ z : ℂ, σ < z.re → Multipliable (fun v => ρ.localLFactor D v z) ∧
      f z = ρ.eulerProduct D z) :
    ρ.lFunction D = f := by
  have hex : ∃ f : ℂ → ℂ, MeromorphicNFOn f Set.univ ∧ ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      Multipliable (fun v => ρ.localLFactor D v z) ∧ f z = ρ.eulerProduct D z :=
    ⟨f, hf, σ, h⟩
  obtain ⟨hc, τ, hτ⟩ := hex.choose_spec
  funext s
  rw [lFunction, dif_pos hex]
  refine congrFun (eq_of_meromorphicNFOn_of_re_gt hc hf (max σ τ) fun z hz => ?_) s
  rw [(hτ z (lt_of_le_of_lt (le_max_right _ _) hz)).2,
    (h z (lt_of_le_of_lt (le_max_left _ _) hz)).2]

/-- `L(s, φ)` depends only on the local factors. -/
theorem lFunction_congr {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρV : Representation ℂ Γ V)
    (ρW : Representation ℂ Γ W) (D : FrobeniusData Γ)
    (h : ρV.localLFactor D = ρW.localLFactor D) : ρV.lFunction D = ρW.lFunction D := by
  have he : ρV.eulerProduct D = ρW.eulerProduct D := by
    funext s
    simp only [eulerProduct, h]
  unfold lFunction
  rw [he, h]

/-- The parameter on a zero space has `L(s, φ) = 1`. -/
theorem lFunction_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Subsingleton V] (ρV : Representation ℂ Γ V) (D : FrobeniusData Γ) :
    ρV.lFunction D = fun _ => 1 := by
  have h : ∀ v z, ρV.localLFactor D v z = 1 := fun v z => by
    have : Subsingleton (invariants (ρV.comp (D.inertia v).subtype)) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [localLFactor, LinearMap.det_eq_one_of_subsingleton, inv_one]
  refine lFunction_eq_of ρV D analyticOnNhd_const.meromorphicNFOn 0 fun z _ => ?_
  simp only [eulerProduct, h, tprod_one]
  exact ⟨multipliable_one, trivial⟩

/-- With trivial inertia, a scalar parameter `γ ↦ μ(γ) • 1` has local factor
`(1 - q_v^{-s} μ(Fr_v))^{-dim V}`. -/
theorem localLFactor_scalar {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρV : Representation ℂ Γ V) (μ : Γ →* ℂˣ) (hρ : ∀ γ, ρV γ = ((μ γ : ℂˣ) : ℂ) • 1)
    (D : FrobeniusData Γ) (hD : ∀ v, D.inertia v = ⊥) (v : D.Place) (s : ℂ) :
    ρV.localLFactor D v s =
      ((1 - (D.card v : ℂ) ^ (-s) * ((μ (D.frob v) : ℂˣ) : ℂ)) ^ finrank ℂ V)⁻¹ := by
  have key : ∀ g ∈ D.inertia v, g = 1 := by
    rw [hD v]
    exact fun g hg => Subgroup.mem_bot.1 hg
  have hinv : invariants (ρV.comp (D.inertia v).subtype) = ⊤ :=
    eq_top_iff.2 fun w _ => (mem_invariants _ w).2 fun i => by
      rw [MonoidHom.comp_apply, Subgroup.coe_subtype, key i i.2, map_one]
      rfl
  have hf : ρV.frobOnInvariants (D.inertia v) (D.frob v) (D.frob_mem_normalizer v) =
      ((μ (D.frob v) : ℂˣ) : ℂ) • 1 := LinearMap.ext fun w => Subtype.ext (by
    change ρV (D.frob v) w = _
    rw [hρ]
    rfl)
  rw [localLFactor, hf, smul_smul, one_sub_smul_one, LinearMap.det_smul, map_one, mul_one,
    (LinearEquiv.ofTop _ hinv).finrank_eq]

/-- The dual of a zero space is zero. -/
theorem dual_subsingleton (M : Type*) [AddCommGroup M] [Module ℂ M] [Subsingleton M] :
    Subsingleton (Dual ℂ M) :=
  ⟨fun f g => LinearMap.ext fun m => by rw [Subsingleton.elim m 0, map_zero, map_zero]⟩

/-- The automorphism `X ↦ u⁻¹ X` of `ℂ[X]`, the action on functions of `y ↦ u y`. -/
def scaleX (u : ℂˣ) : ℂ[X] ≃ₐ[ℂ] ℂ[X] :=
  algEquivOfCompEqX (C ((u⁻¹ : ℂˣ) : ℂ) * X) (C (u : ℂ) * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul])

/-- `scaleX u p = p(u⁻¹ X)`. -/
theorem scaleX_apply (u : ℂˣ) (p : ℂ[X]) : scaleX u p = p.comp (C ((u⁻¹ : ℂˣ) : ℂ) * X) := by
  rw [comp_eq_aeval]
  rfl

/-- `u ↦ scaleX u` is a homomorphism. -/
def scaleHom : ℂˣ →* (ℂ[X] ≃ₐ[ℂ] ℂ[X]) where
  toFun := scaleX
  map_one' := AlgEquiv.ext fun p => by
    rw [scaleX_apply, inv_one, Units.val_one, C_1, one_mul, comp_X]
    rfl
  map_mul' u v := AlgEquiv.ext fun p => by
    rw [AlgEquiv.mul_apply, scaleX_apply, scaleX_apply, scaleX_apply, comp_assoc, mul_comp,
      C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv, Units.val_mul, mul_comm (u⁻¹ : ℂˣ).val]

/-- `Ǧ × G_gr = GL₁ × G_m` acting on `𝔸¹` by `(g, λ) · y = gλ y` (the standard
representation, `G_gr` of weight `1`), on functions by `X ↦ (gλ)⁻¹ X`. -/
def lineAction : ℂˣ × ℂˣ →* (ℂ[X] ≃ₐ[ℂ] ℂ[X]) :=
  scaleHom.comp mulMonoidHom

/-- The character `γ ↦ φ(γ) ω(γ)` by which `φ_E` acts on the line. -/
def weightChar (φ ω : Γ →* ℂˣ) : Γ →* ℂˣ :=
  mulMonoidHom.comp (φ.prod ω)

/-- The one-dimensional representation of `Γ` on `ℂ` by a character. -/
def charRep (μ : Γ →* ℂˣ) : Representation ℂ Γ ℂ where
  toFun γ := ((μ γ : ℂˣ) : ℂ) • 1
  map_one' := by rw [map_one, Units.val_one, one_smul]
  map_mul' γ δ := LinearMap.ext fun z => by
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, Module.End.one_apply,
      Module.End.mul_apply, smul_eq_mul]
    ring

/-- `lineAction` along `φ_E = φ × ω`. -/
theorem lineAction_apply (φ ω : Γ →* ℂˣ) (γ : Γ) (p : ℂ[X]) :
    lineAction ((φ.prod ω) γ) p = p.comp (C (((weightChar φ ω γ)⁻¹ : ℂˣ) : ℂ) * X) :=
  scaleX_apply _ _

/-- The origin of `𝔸¹`, a fixed point of every `φ_E`. -/
abbrev origin (φ ω : Γ →* ℂˣ) : FixedPoint lineAction (φ.prod ω) :=
  ⟨aeval 0, fun γ b => by rw [lineAction_apply, coe_aeval_eq_eval, eval_comp]; simp⟩

/-- If some `φ(γ) ω(γ) ≠ 1`, the origin is the only fixed point. -/
theorem eq_origin (φ ω : Γ →* ℂˣ) (h : ∃ γ, φ γ * ω γ ≠ 1)
    (x : FixedPoint lineAction (φ.prod ω)) : x = origin φ ω := by
  obtain ⟨γ, hγ⟩ := h
  have h1 := x.2 γ X
  rw [lineAction_apply, X_comp, map_mul, show x.1 (C _) = _ from x.1.commutes _] at h1
  have h1' : (((weightChar φ ω γ)⁻¹ : ℂˣ) : ℂ) * x.1 X = x.1 X := h1
  have ha : (((weightChar φ ω γ)⁻¹ : ℂˣ) : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Units.val_eq_one, inv_eq_one]
    exact hγ
  have hX : x.1 X = 0 :=
    (mul_eq_zero.1 (by rw [sub_mul, one_mul, h1', sub_self])).resolve_left ha
  exact Subtype.ext (algHom_ext (by rw [hX]; simp))

/-- The maximal ideal of the origin, `𝔪₀ = ker (p ↦ p(0))`. -/
abbrev maxOrigin : Ideal ℂ[X] := RingHom.ker (aeval (0 : ℂ) : ℂ[X] →ₐ[ℂ] ℂ)

/-- `𝔪₀ = (X)`. -/
theorem mem_maxOrigin {p : ℂ[X]} : p ∈ maxOrigin ↔ X ∣ p := by
  rw [RingHom.mem_ker, coe_aeval_eq_eval, X_dvd_iff, coeff_zero_eq_eval_zero]

/-- The coordinate `p ↦ p'(0)` on `𝔪₀/𝔪₀²`. -/
def originCoord : maxOrigin.Cotangent →ₗ[ℂ] ℂ :=
  Ideal.Cotangent.lift ((lcoeff ℂ 1).comp (maxOrigin.subtype.restrictScalars ℂ)) fun p q => by
    change ((p : ℂ[X]) * (q : ℂ[X])).coeff 1 = 0
    have h : X ^ 2 ∣ (p : ℂ[X]) * (q : ℂ[X]) := by
      rw [pow_two]
      exact mul_dvd_mul (mem_maxOrigin.1 p.2) (mem_maxOrigin.1 q.2)
    exact X_pow_dvd_iff.1 h 1 (by norm_num)

/-- `originCoord [p] = p'(0)`. -/
theorem originCoord_toCotangent (p : maxOrigin) :
    originCoord (maxOrigin.toCotangent p) = (p : ℂ[X]).coeff 1 :=
  rfl

/-- `p ↦ p'(0)` is injective on `𝔪₀/𝔪₀²`. -/
theorem originCoord_injective : Function.Injective originCoord := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨p, rfl⟩ := Ideal.toCotangent_surjective _ m
  rw [originCoord_toCotangent] at hm
  have h0 : (p : ℂ[X]).coeff 0 = 0 := X_dvd_iff.1 (mem_maxOrigin.1 p.2)
  have hsq : maxOrigin ^ 2 = Ideal.span {X ^ 2} := by
    rw [show maxOrigin = Ideal.span {X} from
      Ideal.ext fun q => by rw [mem_maxOrigin, Ideal.mem_span_singleton],
      Ideal.span_singleton_pow]
  rw [Ideal.toCotangent_eq_zero, hsq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · exact h0
  · exact hm

/-- `p ↦ p'(0)` is surjective on `𝔪₀/𝔪₀²`. -/
theorem originCoord_surjective : Function.Surjective originCoord := fun c =>
  ⟨c • maxOrigin.toCotangent ⟨X, mem_maxOrigin.2 dvd_rfl⟩, by
    rw [map_smul, originCoord_toCotangent, coeff_X_one, smul_eq_mul, mul_one]⟩

/-- `T_0 𝔸¹` is one-dimensional. -/
theorem finrank_tangent_origin (φ ω : Γ →* ℂˣ) :
    finrank ℂ (Dual ℂ (RingHom.ker (origin φ ω).1).Cotangent) = 1 := by
  rw [Subspace.dual_finrank_eq]
  exact (LinearEquiv.ofBijective originCoord
    ⟨originCoord_injective, originCoord_surjective⟩).finrank_eq.trans (finrank_self ℂ)

/-- `γ` acts on `𝔪₀/𝔪₀²` by `(φ(γ) ω(γ))⁻¹`, as on the function `X`. -/
theorem cotangent_origin (φ ω : Γ →* ℂˣ) (γ : Γ) (m : maxOrigin.Cotangent) :
    cotangentAtFixedPoint lineAction (φ.prod ω) (origin φ ω) γ m =
      (((weightChar φ ω γ)⁻¹ : ℂˣ) : ℂ) • m := by
  apply originCoord_injective
  obtain ⟨p, rfl⟩ := Ideal.toCotangent_surjective _ m
  rw [map_smul, originCoord_toCotangent]
  show (lineAction ((φ.prod ω) γ) (p : ℂ[X])).coeff 1 = _
  rw [lineAction_apply, comp_C_mul_X_coeff, pow_one, smul_eq_mul, mul_comm]

/-- Characterisation (the linearised action (14.1), its direction): on the tangent line at the
origin of `𝔸¹`, `γ` acts by `φ(γ) ω(γ)`, the scalar by which `φ_E(γ)` moves points, not by its
inverse (the action on the cotangent line).
Catalogue: rt-def-nonlinear-l-function-attached-x. -/
theorem tangentAtFixedPoint_origin (φ ω : Γ →* ℂˣ) (γ : Γ) :
    tangentAtFixedPoint lineAction (φ.prod ω) (origin φ ω) γ = ((φ γ * ω γ : ℂˣ) : ℂ) • 1 := by
  refine LinearMap.ext fun f => LinearMap.ext fun m => ?_
  change f (cotangentAtFixedPoint lineAction (φ.prod ω) (origin φ ω) γ⁻¹ m) = _
  rw [show cotangentAtFixedPoint lineAction (φ.prod ω) (origin φ ω) γ⁻¹ m =
      (((weightChar φ ω γ⁻¹)⁻¹ : ℂˣ) : ℂ) • m from cotangent_origin φ ω γ⁻¹ m,
    map_smul, map_inv, inv_inv]
  rfl

/-- Test (Remark 14.2.4, linear case; Example 14.1.1 (1) for `GL₁`, `n = 1`): for the standard
line of `Ǧ = GL₁` with `G_gr` of weight `1`, when some `φ(γ) ω(γ) ≠ 1` the fixed locus is
discrete (the reduced origin) and the nonlinear L-function is the ordinary L-function of the line
with `Γ` acting through `φ_E`, the character `φ ω` (`L(s + 1/2, φ)` for `ω = ϖ^{1/2}`).
Catalogue: rt-def-nonlinear-l-function-attached-x. -/
theorem nonlinearLFunction_line (φ ω : Γ →* ℂˣ) (D : FrobeniusData Γ)
    (hD : ∀ v, D.inertia v = ⊥) (h : ∃ γ, φ γ * ω γ ≠ 1) :
    IsDiscreteFixedLocus lineAction (φ.prod ω) ∧
      nonlinearLFunction lineAction φ ω D = (charRep (weightChar φ ω)).lFunction D := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ₀, hγ₀⟩ := h
    have hI : fixedLocusIdeal lineAction (φ.prod ω) = Ideal.span {X - C 0} := by
      rw [map_zero, sub_zero]
      refine le_antisymm (Ideal.span_le.2 ?_) ?_
      · rintro _ ⟨γ, b, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff, coeff_sub, lineAction_apply,
          comp_C_mul_X_coeff, pow_zero, mul_one, sub_self]
      · rw [Ideal.span_singleton_le_iff_mem]
        have hmem : lineAction ((φ.prod ω) γ₀) X - X ∈ fixedLocusIdeal lineAction (φ.prod ω) :=
          Ideal.subset_span ⟨γ₀, X, rfl⟩
        rw [lineAction_apply, X_comp] at hmem
        have ha : (((weightChar φ ω γ₀)⁻¹ : ℂˣ) : ℂ) - 1 ≠ 0 := by
          rw [sub_ne_zero, Ne, Units.val_eq_one, inv_eq_one]
          exact hγ₀
        have heq : C ((((weightChar φ ω γ₀)⁻¹ : ℂˣ) : ℂ) - 1)⁻¹ *
            (C (((weightChar φ ω γ₀)⁻¹ : ℂˣ) : ℂ) * X - X) = X := by
          rw [show C (((weightChar φ ω γ₀)⁻¹ : ℂˣ) : ℂ) * X - X =
              C ((((weightChar φ ω γ₀)⁻¹ : ℂˣ) : ℂ) - 1) * X by rw [C_sub, C_1, sub_mul, one_mul],
            ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
        rw [← heq]
        exact Ideal.mul_mem_left _ _ hmem
    let e := quotientSpanXSubCAlgEquiv (0 : ℂ)
    unfold IsDiscreteFixedLocus
    rw [hI]
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, isReduced_of_injective e e.injective⟩
  · funext s
    unfold nonlinearLFunction
    rw [finsum_eq_single _ (origin φ ω) fun x hx => absurd (eq_origin φ ω h x) hx]
    refine congrFun (lFunction_congr _ _ D (funext fun v => funext fun z => ?_)) s
    rw [localLFactor_scalar _ (weightChar φ ω) (tangentAtFixedPoint_origin φ ω) D hD,
      localLFactor_scalar (charRep (weightChar φ ω)) (weightChar φ ω) (fun _ => rfl) D hD,
      finrank_tangent_origin, finrank_self]

open DualNumber in
/-- Non-instance (the discreteness condition requires reducedness): the trivial action on the
fat point `Spec ℂ[ε]` has fixed locus `Spec ℂ[ε]`, finite but not reduced, so it is not discrete.
Catalogue: rt-def-nonlinear-l-function-attached-x. -/
theorem not_isDiscreteFixedLocus_fatPoint :
    ¬ IsDiscreteFixedLocus (1 : Unit × ℂˣ →* (ℂ[ε] ≃ₐ[ℂ] ℂ[ε])) (1 : Γ →* Unit × ℂˣ) := by
  rintro ⟨-, hred⟩
  have hI : fixedLocusIdeal (1 : Unit × ℂˣ →* (ℂ[ε] ≃ₐ[ℂ] ℂ[ε])) (1 : Γ →* Unit × ℂˣ) = ⊥ := by
    rw [fixedLocusIdeal, Ideal.span_eq_bot]
    rintro _ ⟨γ, b, rfl⟩
    simp
  have hnil : IsNilpotent (Ideal.Quotient.mk (fixedLocusIdeal (1 : Unit × ℂˣ →* (ℂ[ε] ≃ₐ[ℂ] ℂ[ε]))
      (1 : Γ →* Unit × ℂˣ)) ε) :=
    ⟨2, by rw [← map_pow, pow_two, eps_mul_eps, map_zero]⟩
  have h0 := hnil.eq_zero
  rw [Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_bot] at h0
  have := congrArg TrivSqZeroExt.snd h0
  rw [snd_eps, TrivSqZeroExt.snd_zero] at this
  exact one_ne_zero this

/-- The `ℂ`-points of `ℂ × ℂ` are the two projections. -/
theorem algHom_prod_eq (x : ℂ × ℂ →ₐ[ℂ] ℂ) :
    x = AlgHom.fst ℂ ℂ ℂ ∨ x = AlgHom.snd ℂ ℂ ℂ := by
  have hsum : x (1, 0) + x (0, 1) = 1 := by
    rw [← map_add, show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp, map_one]
  have hidem : x (1, 0) * x (1, 0) = x (1, 0) := by
    rw [← map_mul, show ((1, 0) : ℂ × ℂ) * (1, 0) = (1, 0) by ext <;> simp]
  have hdecomp : ∀ p : ℂ × ℂ, x p = p.1 * x (1, 0) + p.2 * x (0, 1) := fun p => by
    have hp : p = p.1 • ((1, 0) : ℂ × ℂ) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h01 : x (1, 0) * (x (1, 0) - 1) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
  rcases mul_eq_zero.1 h01 with h | h
  · right
    refine AlgHom.ext fun p => ?_
    rw [hdecomp, h, show x (0, 1) = 1 by linear_combination hsum - h]
    simp
  · left
    rw [sub_eq_zero] at h
    refine AlgHom.ext fun p => ?_
    rw [hdecomp, h, show x (0, 1) = 0 by linear_combination hsum - h]
    simp

/-- At a point of `ℂ × ℂ`, `𝔪/𝔪² = 0` (`𝔪` is generated by an idempotent). -/
theorem cotangent_prod_subsingleton (x : ℂ × ℂ →ₐ[ℂ] ℂ) :
    Subsingleton (RingHom.ker x).Cotangent := by
  suffices h : ∀ m : (RingHom.ker x).Cotangent, m = 0 from
    ⟨fun m m' => by rw [h m, h m']⟩
  intro m
  obtain ⟨p, rfl⟩ := Ideal.toCotangent_surjective _ m
  rw [Ideal.toCotangent_eq_zero, pow_two]
  have hp := RingHom.mem_ker.1 p.2
  obtain ⟨q, hq, hpq⟩ : ∃ q ∈ RingHom.ker x, (p : ℂ × ℂ) * q = p := by
    rcases algHom_prod_eq x with rfl | rfl
    · refine ⟨(0, 1), by simp [RingHom.mem_ker], Prod.ext ?_ ?_⟩
      · simpa using hp.symm
      · simp
    · refine ⟨(1, 0), by simp [RingHom.mem_ker], Prod.ext ?_ ?_⟩
      · simp
      · simpa using hp.symm
  rw [← hpq]
  exact Ideal.mul_mem_mul p.2 hq

/-- Degenerate (a finite reduced `X̌` with the trivial action, each tangent space `0`): for two
reduced points `Spec (ℂ × ℂ)` the nonlinear L-function is `1 + 1 = 2`, the number of fixed
points; a single point (the Whittaker case of Example 14.2.3) would give `1`.
Catalogue: rt-def-nonlinear-l-function-attached-x. -/
theorem nonlinearLFunction_twoPoints (φ : Γ →* Unit) (ω : Γ →* ℂˣ) (D : FrobeniusData Γ)
    (s : ℂ) : nonlinearLFunction (1 : Unit × ℂˣ →* ((ℂ × ℂ) ≃ₐ[ℂ] (ℂ × ℂ))) φ ω D s = 2 := by
  classical
  let p₁ : FixedPoint (1 : Unit × ℂˣ →* ((ℂ × ℂ) ≃ₐ[ℂ] (ℂ × ℂ))) (φ.prod ω) :=
    ⟨AlgHom.fst ℂ ℂ ℂ, fun _ _ => rfl⟩
  let p₂ : FixedPoint (1 : Unit × ℂˣ →* ((ℂ × ℂ) ≃ₐ[ℂ] (ℂ × ℂ))) (φ.prod ω) :=
    ⟨AlgHom.snd ℂ ℂ ℂ, fun _ _ => rfl⟩
  have hne : p₁ ≠ p₂ := fun h => by
    have := congrArg (fun x : FixedPoint _ _ => x.1 (1, 0)) h
    simp [p₁, p₂] at this
  have hone : ∀ x : FixedPoint (1 : Unit × ℂˣ →* ((ℂ × ℂ) ≃ₐ[ℂ] (ℂ × ℂ))) (φ.prod ω),
      (tangentAtFixedPoint 1 (φ.prod ω) x).lFunction D s = 1 := fun x => by
    have := cotangent_prod_subsingleton x.1
    have := dual_subsingleton (RingHom.ker x.1).Cotangent
    exact congrFun (lFunction_eq_one _ D) s
  unfold nonlinearLFunction
  rw [finsum_eq_sum_of_support_subset _ (s := {p₁, p₂}) ?_, Finset.sum_pair hne, hone, hone]
  · norm_num
  · intro x _
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact (algHom_prod_eq x.1).imp Subtype.ext Subtype.ext

end NonlinearLFunctionSanity
