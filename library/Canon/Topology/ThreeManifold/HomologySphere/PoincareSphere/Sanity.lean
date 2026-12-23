import Canon.Topology.ThreeManifold.HomologySphere.PoincareSphere

open scoped Manifold ContDiff

noncomputable section

open Polynomial Set Complex

namespace PoincareSphereSanity

variable {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (J : UnifiedWRTInvariant o)
  (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})

/-- `ev_ζ` on the image of a polynomial is its value at `ζ`. -/
theorem evalRootOfUnity_poly (ζ : CommGroup.torsion ℂˣ) (f : ℤ[X]) :
    (HabiroRing.evalRootOfUnity ζ (toCyclotomicCompletion ℤ f) : ℂ) = aeval ((ζ : ℂˣ) : ℂ) f := by
  show ((aeval (⟨((ζ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
    Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) f : Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)}) : ℂ) = _
  rw [aeval_subalgebra_coe]

/-- The unit `q`. -/
theorem coe_qUnit : (HabiroRing.qUnit : HabiroRing) = toCyclotomicCompletion ℤ X :=
  IsUnit.unit_spec _

/-- `λ_{1,k}` of a polynomial is its `k`-th Hasse derivative at `1`. -/
theorem evalOne_hasseDeriv_poly (k : ℕ) (p : ℤ[X]) :
    HabiroRing.evalOne (HabiroRing.hasseDeriv k (toCyclotomicCompletion ℤ p)) =
      (Polynomial.hasseDeriv k p).eval 1 :=
  rfl

/-- `ζ_4 = exp(2πi/4) = i`. -/
theorem exp_two_pi_div_four : exp (2 * Real.pi * I / ((((4 : ℕ+) : ℕ) : ℂ))) = I := by
  rw [show 2 * (Real.pi : ℂ) * I / ((((4 : ℕ+) : ℕ) : ℂ)) = Real.pi / 2 * I by
    rw [show (((4 : ℕ+) : ℕ) : ℂ) = ((4 : ℕ) : ℂ) from rfl]
    push_cast
    ring]
  exact exp_pi_div_two_mul_I

/-- `J̃ = 1` for `J = q^k` (`λ_1 = k`). -/
theorem ohtsukiNormalize_q_pow (k : ℕ) :
    HabiroRing.ohtsukiNormalize (toCyclotomicCompletion ℤ (X ^ k)) = 1 := by
  have hk : HabiroRing.evalOne (HabiroRing.hasseDeriv 1 (toCyclotomicCompletion ℤ (X ^ k))) =
      k := by
    rw [evalOne_hasseDeriv_poly, hasseDeriv_one', derivative_X_pow]
    simp
  rw [HabiroRing.ohtsukiNormalize, hk, map_pow, ← coe_qUnit, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one]

/-- `-1` as a root of unity. -/
def negOne : CommGroup.torsion ℂˣ :=
  ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by simp⟩⟩

/-- `i` as a root of unity. -/
def iRoot : CommGroup.torsion ℂˣ :=
  ⟨Units.mk0 I I_ne_zero, isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by
    ext; simp [I_pow_four]⟩⟩

/-- `W(1) = 0`: the factor is `ζ - 1`, which vanishes at `ζ = 1`, where `τ_1(M) = 1`. -/
theorem lawrenceZagierWRT_one (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})
    (A : {A : ℂˣ // A ^ 4 = ((1 : CommGroup.torsion ℂˣ) : ℂˣ) ∧
      IsPrimitiveRoot (A : ℂ) (4 * orderOf ((1 : CommGroup.torsion ℂˣ) : ℂˣ))}) :
    FramedLink.lawrenceZagierWRT L o Λ 1 A = 0 := by
  simp [FramedLink.lawrenceZagierWRT]

/-- Unification: `ev_ζ(W(q)) = W(ζ)` at every root of unity `ζ` and every `ζ^{1/4}`. -/
theorem evalRootOfUnity_lawrenceZagierUnified (Λ : {Λ // (L.1.sublink univ).IsLinkingMatrix Λ})
    (ζ : CommGroup.torsion ℂˣ)
    (A : {A : ℂˣ // A ^ 4 = (ζ : ℂˣ) ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ))}) :
    (HabiroRing.evalRootOfUnity ζ (J.lawrenceZagierUnified L) : ℂ) =
      FramedLink.lawrenceZagierWRT L o Λ ζ A := by
  rw [UnifiedWRTInvariant.lawrenceZagierUnified, map_mul, Subalgebra.coe_mul,
    evalRootOfUnity_poly, J.eval_eq L Λ ζ A, FramedLink.lawrenceZagierWRT]
  simp

/-- Test (16.2) at `q = -1`: if `ev_{-1}(J_M) = 1`, the value of (16.1), then `ev_{-1}(B)`
equals `Σ_{n ≤ 2} (-1)^n ∏_{j < n} (1 - (-1)^{n+j}) = -1`; the terms with `n ≥ 2` vanish. -/
theorem evalRootOfUnity_lawrenceZagierB_negOne
    (hJ : (HabiroRing.evalRootOfUnity negOne (J.toFun L) : ℂ) = 1) :
    (HabiroRing.evalRootOfUnity negOne (J.lawrenceZagierB L) : ℂ) =
      ∑ n ∈ Finset.range 3, (-1 : ℂ) ^ n * ∏ j ∈ Finset.range n, (1 - (-1 : ℂ) ^ (n + j)) := by
  rw [UnifiedWRTInvariant.lawrenceZagierB, UnifiedWRTInvariant.lawrenceZagierUnified, map_sub,
    map_one, map_mul, Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul,
    evalRootOfUnity_poly, hJ]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, negOne]
  norm_num

/-- Test (16.2) at `q = i`: if `ev_i(J_M) = -1`, the value of (16.1), then `ev_i(B)` equals
`Σ_{n ≤ 2} i^n ∏_{j < n} (1 - i^{n+j}) = -i`; the terms with `n ≥ 3` vanish. -/
theorem evalRootOfUnity_lawrenceZagierB_i
    (hJ : (HabiroRing.evalRootOfUnity iRoot (J.toFun L) : ℂ) = -1) :
    (HabiroRing.evalRootOfUnity iRoot (J.lawrenceZagierB L) : ℂ) =
      ∑ n ∈ Finset.range 3, I ^ n * ∏ j ∈ Finset.range n, (1 - I ^ (n + j)) := by
  rw [UnifiedWRTInvariant.lawrenceZagierB, UnifiedWRTInvariant.lawrenceZagierUnified, map_sub,
    map_one, map_mul, Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul,
    evalRootOfUnity_poly, hJ]
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, iRoot, Units.val_mk0, map_mul, map_sub, map_one, aeval_X]
  linear_combination (-I ^ 5 + 2 * I ^ 3 + I ^ 2 - 2 * I) * I_sq

/-- `ev_1(B(q)) = 1` for every `M`: `W(q)` vanishes at `q = 1`. -/
theorem evalRootOfUnity_lawrenceZagierB_one :
    (HabiroRing.evalRootOfUnity 1 (J.lawrenceZagierB L) : ℂ) = 1 := by
  rw [UnifiedWRTInvariant.lawrenceZagierB, UnifiedWRTInvariant.lawrenceZagierUnified, map_sub,
    map_one, map_mul, Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul,
    evalRootOfUnity_poly]
  simp

end PoincareSphereSanity
