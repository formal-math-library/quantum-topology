import Canon.AlgebraicGeometry.HodgeStructure.NonabelianHodge
import Canon.AlgebraicGeometry.HodgeStructure.NonabelianHodge.Sanity
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section

open TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.HodgeStructure.NonabelianHodge

section Gm

open NonabelianHodgeSanity AddMonoidAlgebra HopfAlgebra

/-- The compact real structure `t ↦ t̄⁻¹` on `𝔾_m = Spec ℂ[ℤ]`: its real form is `U(1)`. -/
def compactGm : RealStructure Gm := conjMap (-AddMonoidHom.id ℤ) fun x => neg_neg x

/-- `t ↦ t̄⁻¹` on a basis vector. -/
theorem compactGm_single (n : ℤ) (a : ℂ) :
    compactGm (single n a) = single (-n) (starRingEnd ℂ a) := by
  show conjMapₛₗ _ (single n a) = _
  rw [conjMapₛₗ_single]
  rfl

/-- A point of `𝔾_m` is determined by its coordinate `z = g(t)`: `g(a tⁿ) = a zⁿ`. -/
theorem algHom_single (g : Gm →ₐ[ℂ] ℂ) (n : ℤ) (a : ℂ) :
    g (single n a) = a * g (single 1 1) ^ n := by
  have h1 : (single n a : Gm) = a • single n 1 := by rw [smul_single, smul_eq_mul, mul_one]
  rw [h1, map_smul, smul_eq_mul]
  congr 1
  let f : Multiplicative ℤ →* ℂ := (g : Gm →* ℂ).comp (AddMonoidAlgebra.of ℂ ℤ)
  have hf : ∀ m : ℤ, f (Multiplicative.ofAdd m) = g (single m 1) := fun m => rfl
  rw [← hf, ← hf, show Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one], map_zpow]

/-- The coordinate of a point of `𝔾_m` is nonzero. -/
theorem algHom_single_one_ne_zero (g : Gm →ₐ[ℂ] ℂ) : g (single 1 1) ≠ 0 := by
  intro h0
  have h1 : (single 1 1 : Gm) * single (-1) 1 = 1 := by
    rw [single_mul_single, add_neg_cancel, mul_one, one_def]
  have h := congrArg g h1
  rw [map_mul, h0, zero_mul, map_one] at h
  exact zero_ne_one h

/-- The point `t ↦ z` of `𝔾_m`, `z ∈ ℂˣ`. -/
def pointC (z : ℂ) (hz : z ≠ 0) : Gm →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ (Units.mk0 z hz)))

/-- `pointC z` on a basis vector. -/
theorem pointC_single (z : ℂ) (hz : z ≠ 0) (n : ℤ) (a : ℂ) :
    pointC z hz (single n a) = a * z ^ n := by
  rw [pointC, lift_single]
  simp

/-- Every point of `𝔾_m` is `pointC` of its coordinate. -/
theorem algHom_eq_pointC (g : Gm →ₐ[ℂ] ℂ) :
    g = pointC (g (single 1 1)) (algHom_single_one_ne_zero g) := by
  refine AlgHom.ext fun h => ?_
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m a => rw [algHom_single, pointC_single]

/-- The coordinates `z ↦ (h ↦ h(z))` of the point `z`, defined for every `z ∈ ℂ`. -/
def evalAt (z : ℂ) (h : Gm) : ℂ := Finsupp.linearCombination ℂ (fun n : ℤ => z ^ n) h.coeff

/-- `evalAt z` is the point `pointC z` for `z ≠ 0`. -/
theorem evalAt_eq (z : ℂ) (hz : z ≠ 0) : ((pointC z hz : Gm →ₐ[ℂ] ℂ) : Gm → ℂ) = evalAt z := by
  funext h
  induction h using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalAt]
  | add x y hx hy => rw [map_add, hx, hy, evalAt, evalAt, evalAt, coeff_add, map_add]
  | single m a =>
    rw [pointC_single, evalAt, coeff_single, Finsupp.linearCombination_single, smul_eq_mul]

/-- Every coordinate `z ↦ h(z)` is continuous on `ℂˣ`. -/
theorem continuousOn_evalAt : ContinuousOn evalAt {0}ᶜ := by
  refine continuousOn_pi.2 fun h => ?_
  simp only [evalAt, Finsupp.linearCombination_apply, Finsupp.sum]
  change ContinuousOn (fun z : ℂ => ∑ n ∈ h.coeff.support, h.coeff n • z ^ n) _
  exact continuousOn_finsetSum _ fun n _ => (continuousOn_zpow₀ n).const_smul (h.coeff n)

/-- The real points of `t ↦ t̄⁻¹`: the points with `|z| = 1`. -/
theorem mem_realPoints_compactGm_iff (g : Gm →ₐ[ℂ] ℂ) :
    g ∈ realPoints (compactGm : Gm → Gm) ↔ ‖g (single 1 1)‖ = 1 := by
  have hz0 : g (single 1 1) ≠ 0 := algHom_single_one_ne_zero g
  simp only [realPoints, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 := h (single 1 1)
    rw [compactGm_single, map_one, algHom_single g (-1) 1] at h1
    simp only [one_mul, zpow_neg, zpow_one] at h1
    have h2 : g (single 1 1) * starRingEnd ℂ (g (single 1 1)) = 1 := by
      rw [← h1, mul_inv_cancel₀ hz0]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h2
    have h3 : ‖g (single 1 1)‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg (g (single 1 1)), sq_nonneg (‖g (single 1 1)‖ - 1)]
  · intro hn h
    have hc : starRingEnd ℂ (g (single 1 1)) = (g (single 1 1))⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    induction h using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single m a =>
      rw [compactGm_single, algHom_single g (-m), algHom_single g m, map_mul, map_zpow₀, hc,
        inv_zpow']

/-- The real points of `U(1) ⊆ 𝔾_m` form the circle: their coordinates are the `evalAt t`,
`|t| = 1`. -/
theorem image_realPoints_compactGm :
    (fun g : Gm →ₐ[ℂ] ℂ => (g : Gm → ℂ)) '' realPoints (compactGm : Gm → Gm) =
      Set.range fun t : Circle => evalAt t := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨(⟨g (single 1 1), mem_sphere_zero_iff_norm.2
      ((mem_realPoints_compactGm_iff g).1 hg)⟩ : Circle), ?_⟩
    have := evalAt_eq _ (algHom_single_one_ne_zero g)
    rw [← algHom_eq_pointC g] at this
    exact this.symm
  · rintro ⟨t, rfl⟩
    refine ⟨pointC t t.coe_ne_zero, ?_, evalAt_eq _ _⟩
    rw [mem_realPoints_compactGm_iff, pointC_single, one_mul, zpow_one]
    exact Circle.norm_coe t

/-- `U(1)` is a compact real form of `𝔾_m`: its points form a compact circle, and `𝔾_m(ℂ) = ℂˣ`
is path-connected. -/
theorem isCompactRealForm_compactGm : IsCompactRealForm (compactGm : Gm → Gm) := by
  unfold IsCompactRealForm IsCompactRealLocus
  refine ⟨?_, fun g => ?_⟩
  · rw [image_realPoints_compactGm]
    exact isCompact_range (continuousOn_evalAt.comp_continuous
      (show Continuous (fun t : Circle => (t : ℂ)) from continuous_subtype_val)
      fun t => t.coe_ne_zero)
  · have hz := algHom_single_one_ne_zero g
    set z := g (single 1 1) with hzdef
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hw : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (by exact_mod_cast hn)
    refine ⟨pointC _ hw, (mem_realPoints_compactGm_iff _).2 (by
      rw [pointC_single, one_mul, zpow_one, norm_div, Complex.norm_real, norm_norm,
        div_self hn]), ?_⟩
    have hpc : IsPathConnected (evalAt '' {0}ᶜ) :=
      (isPathConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) 0).image' continuousOn_evalAt
    refine (hpc.joinedIn _ ⟨z, hz, ?_⟩ _ ⟨_, hw, (evalAt_eq _ hw).symm⟩).mono ?_
    · have := evalAt_eq _ (algHom_single_one_ne_zero g)
      rw [← algHom_eq_pointC g] at this
      exact this.symm
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨pointC w hw, evalAt_eq w hw⟩

/-- `ζ = e^{i}`, a point of `U(1)` of infinite order (`π` is irrational). -/
def zeta : ℂ := Complex.exp Complex.I

/-- `ζ ≠ 0`. -/
theorem zeta_ne_zero : zeta ≠ 0 := Complex.exp_ne_zero _

/-- `|ζ| = 1`. -/
theorem norm_zeta : ‖zeta‖ = 1 := by
  rw [zeta, Complex.norm_exp, Complex.I_re, Real.exp_zero]

/-- `ζ` has infinite order: `ζ^a = ζ^b` forces `a = b`, else `π` would be rational. -/
theorem zeta_pow_injective : Function.Injective fun k : ℕ => zeta ^ k := by
  intro a b hab
  simp only [zeta, ← Complex.exp_nat_mul] at hab
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne (by exact_mod_cast (show (a : ℝ) = b by simpa using him))
  apply irrational_pi
  refine ⟨((a : ℚ) - b) / (2 * n), ?_⟩
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  push_cast
  field_simp
  linarith

/-- The coordinate `γ ↦ γ(t)` of `𝔾_m(ℂ)`, a homomorphism to `ℂ`. -/
def coord : Points ℂ Gm ℂ →* ℂ where
  toFun γ := (γ : WithConv (Gm →ₐ[ℂ] ℂ)).ofConv (single 1 1)
  map_one' := by
    change algebraMap ℂ ℂ (Coalgebra.counit (single (1 : ℤ) (1 : ℂ))) = 1
    simp
  map_mul' γ δ := by
    change ((γ : WithConv (Gm →ₐ[ℂ] ℂ)) * δ).ofConv (single 1 1) = _
    rw [AlgHom.convMul_apply]
    simp

/-- Every point of `𝔾_m` acts on `ℂ[ℤ]` as evaluation at its coordinate. -/
theorem ofConv_eq_evalAt (γ : Points ℂ Gm ℂ) :
    ⇑(γ : WithConv (Gm →ₐ[ℂ] ℂ)).ofConv = evalAt (coord γ) := by
  have := evalAt_eq _ (algHom_single_one_ne_zero (γ : WithConv (Gm →ₐ[ℂ] ℂ)).ofConv)
  rw [← algHom_eq_pointC] at this
  exact this

/-- The point `γ₀ = ζ = e^{i}` of `U(1) ⊆ 𝔾_m(ℂ)`. -/
def gammaGen : Points ℂ Gm ℂ := Points.ofAlgHom ℂ Gm (pointC zeta zeta_ne_zero)

/-- The coordinate of `γ₀` is `ζ`. -/
theorem coord_gammaGen : coord gammaGen = zeta := by
  change pointC zeta zeta_ne_zero (single 1 1) = zeta
  rw [pointC_single, one_mul, zpow_one]

/-- Evaluation at `z ≠ 0` of the image of a polynomial is the value of the polynomial. -/
theorem pointC_toLaurent (z : ℂ) (hz : z ≠ 0) (f : Polynomial ℂ) :
    pointC z hz (Polynomial.toLaurent f) = Polynomial.aeval z f := by
  have : (pointC z hz).comp Polynomial.toLaurentAlg = Polynomial.aeval z :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X,
        Polynomial.aeval_X]
      exact (pointC_single z hz 1 1).trans (by rw [one_mul, zpow_one]))
  rw [← this, AlgHom.comp_apply, Polynomial.toLaurentAlg_apply]

/-- A Laurent polynomial vanishing at every `ζᵏ`, `k ∈ ℕ`, is zero. -/
theorem eq_zero_of_evalAt_zeta_pow (h : Gm) (hk : ∀ k : ℕ, evalAt (zeta ^ k) h = 0) : h = 0 := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow h
  have hroot : ∀ k : ℕ, (zeta ^ k) ∈ {x | Polynomial.IsRoot f x} := fun k => by
    have hz : zeta ^ k ≠ 0 := pow_ne_zero k zeta_ne_zero
    have h1 := pointC_toLaurent (zeta ^ k) hz f
    rw [hf, map_mul, show pointC (zeta ^ k) hz h = 0 by rw [evalAt_eq]; exact hk k,
      zero_mul, Polynomial.coe_aeval_eq_eval] at h1
    exact h1.symm
  have hf0 := Polynomial.eq_zero_of_infinite_isRoot f
    (Set.infinite_of_injective_forall_mem zeta_pow_injective hroot)
  rw [hf0, map_zero] at hf
  exact (LaurentPolynomial.isUnit_T n).mul_left_eq_zero.1 hf.symm

/-- The unitary pure nonabelian Hodge structure on `𝔾_m`: the compact real form `U(1)`
(`t ↦ t̄⁻¹`), `Γ = ⟨e^{i}⟩ ≅ ℤ` (Zariski dense, as `e^{i}` has infinite order), and the trivial
`U(1)`-action (the only one on `𝔾_m`, where every action has `C = 1`), so that `C = 1` is a Cartan
involution of the compact form. It is the Hodge structure of the unitary rank-one local system of
`ℤ` with monodromy `e^{i}` (Higgs field zero). -/
def unitaryGmHodgeStructure : PureNonabelianHodgeStructure Gm where
  σ := compactGm
  Γ := Subgroup.zpowers gammaGen
  fg := ⟨{gammaGen}, by rw [Finset.coe_singleton, Subgroup.zpowers_eq_closure]⟩
  real_mem γ hγ := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
    rw [mem_realPoints_compactGm_iff]
    change ‖coord (gammaGen ^ k)‖ = 1
    rw [map_zpow, coord_gammaGen, norm_zpow, norm_zeta, one_zpow]
  act _ := BialgEquiv.refl ℂ Gm
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_comm _ _ := rfl
  zariskiDense h hh := eq_zero_of_evalAt_zeta_pow h fun k => by
    have h1 := hh (gammaGen ^ k) (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k)
    rw [ofConv_eq_evalAt, map_pow, coord_gammaGen] at h1
    exact h1
  continuous_act _ _ := @continuous_const _ _ _ (proAnalyticTopology ℂ Gm) _
  isCartanInvolution := ⟨fun _ => rfl, fun _ => rfl, isCompactRealForm_compactGm⟩

/-- `Γ = ⟨e^{i}⟩` is infinite: the structure is not the trivial one. -/
theorem unitaryGmHodgeStructure_gamma_infinite :
    (unitaryGmHodgeStructure.Γ : Set (Points ℂ Gm ℂ)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => gammaGen ^ k) (fun a b hab => ?_)
    fun k => Subgroup.pow_mem _ (Subgroup.mem_zpowers _) k
  have := congrArg coord hab
  simp only [map_pow, coord_gammaGen] at this
  exact zeta_pow_injective this

end Gm

end RT.Witnesses.AlgebraicGeometry.HodgeStructure.NonabelianHodge
