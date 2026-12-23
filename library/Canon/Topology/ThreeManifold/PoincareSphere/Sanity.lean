import Canon.Topology.ThreeManifold.PoincareSphere
import Mathlib.Algebra.Pointwise.Stabilizer

noncomputable section

open Metric Quaternion Pointwise Polynomial Real
open scoped goldenRatio

namespace PoincareDodecahedralSanity

/-- `i`. -/
def iq : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
@[simp] lemma iq_re : iq.re = 0 := rfl
@[simp] lemma iq_imI : iq.imI = 1 := rfl
@[simp] lemma iq_imJ : iq.imJ = 0 := rfl
@[simp] lemma iq_imK : iq.imK = 0 := rfl

/-- `j`. -/
def jq : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
@[simp] lemma jq_re : jq.re = 0 := rfl
@[simp] lemma jq_imI : jq.imI = 0 := rfl
@[simp] lemma jq_imJ : jq.imJ = 1 := rfl
@[simp] lemma jq_imK : jq.imK = 0 := rfl

/-- `i ∈ SU(2)`. -/
def iU : unitary ℍ[ℝ] :=
  ⟨iq, Unitary.mem_iff.mpr ⟨by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul],
    by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul]⟩⟩

/-- `j ∈ SU(2)`. -/
def jU : unitary ℍ[ℝ] :=
  ⟨jq, Unitary.mem_iff.mpr ⟨by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul],
    by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul]⟩⟩

lemma coe_iU_pow (m : ℕ) : ((iU ^ m : unitary ℍ[ℝ]) : ℍ[ℝ]) = iq ^ m := rfl

lemma iq_sq : iq ^ 2 = -1 := by
  ext <;> simp [sq, re_mul, imI_mul, imJ_mul, imK_mul]

/-- The center of `SU(2) = unitary ℍ[ℝ]` is `{±1}`. -/
lemma mem_center_iff (u : unitary ℍ[ℝ]) :
    u ∈ Subgroup.center (unitary ℍ[ℝ]) ↔ (u : ℍ[ℝ]) = 1 ∨ (u : ℍ[ℝ]) = -1 := by
  constructor
  · intro hu
    rw [Subgroup.mem_center_iff] at hu
    have hi : iq * (u : ℍ[ℝ]) = u * iq := congrArg Subtype.val (hu iU)
    have hj : jq * (u : ℍ[ℝ]) = u * jq := congrArg Subtype.val (hu jU)
    have hn : star (u : ℍ[ℝ]) * u = 1 := Unitary.star_mul_self_of_mem u.2
    have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hi
    have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) hi
    have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hj
    have h4 := congrArg (fun q : ℍ[ℝ] => q.re) hn
    simp [imJ_mul, imK_mul] at h1 h2 h3
    simp only [re_mul, re_star, imI_star, imJ_star, imK_star, Quaternion.re_one] at h4
    have hb : (u : ℍ[ℝ]).imI = 0 := by linarith
    have hc : (u : ℍ[ℝ]).imJ = 0 := by linarith
    have hd : (u : ℍ[ℝ]).imK = 0 := by linarith
    have ha : (u : ℍ[ℝ]).re * (u : ℍ[ℝ]).re = 1 := by
      rw [hb, hc, hd] at h4
      linarith
    rcases mul_self_eq_one_iff.mp ha with ha | ha
    · left; ext <;> simp [ha, hb, hc, hd]
    · right; ext <;> simp [ha, hb, hc, hd]
  · rintro (h | h) <;> rw [Subgroup.mem_center_iff] <;> intro g <;> apply Subtype.ext <;>
      change (g : ℍ[ℝ]) * u = u * g <;> simp [h]

/-- The point of `S³` given by a quaternion of norm square `1`. -/
def ofNormSq (q : ℍ[ℝ]) (h : normSq q = 1) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨q, by
    have h1 := normSq_eq_norm_mul_self q
    have h0 := norm_nonneg q
    rw [mem_sphere_zero_iff_norm]
    nlinarith⟩

/-- `-1 ∈ S³`. -/
def negOneS : sphere (0 : ℍ[ℝ]) 1 := ofNormSq (-1) (by simp only [normSq_neg, map_one])

@[simp] lemma coe_negOneS : (negOneS : ℍ[ℝ]) = -1 := rfl

/-- `(1 + i)/√2`, the quarter-turn about `i`. -/
def qq : ℍ[ℝ] := ⟨1 / √2, 1 / √2, 0, 0⟩
@[simp] lemma qq_re : qq.re = 1 / √2 := rfl
@[simp] lemma qq_imI : qq.imI = 1 / √2 := rfl
@[simp] lemma qq_imJ : qq.imJ = 0 := rfl
@[simp] lemma qq_imK : qq.imK = 0 := rfl

lemma one_div_sqrt_two_sq : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `(1 + i)/√2 ∈ S³`. -/
def quarterS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq qq (by
    simp only [normSq_def', qq_re, qq_imI, qq_imJ, qq_imK]
    nlinarith [one_div_sqrt_two_sq])

@[simp] lemma coe_quarterS : (quarterS : ℍ[ℝ]) = qq := rfl

/-- `g = (φ + φ⁻¹ j + k)/2`, the fifth-turn (rotation by `72°`) about the vertex `j + φk`,
written with `φ⁻¹ = φ - 1`. -/
def fq : ℍ[ℝ] := ⟨φ / 2, 0, (φ - 1) / 2, 1 / 2⟩
@[simp] lemma fq_re : fq.re = φ / 2 := rfl
@[simp] lemma fq_imI : fq.imI = 0 := rfl
@[simp] lemma fq_imJ : fq.imJ = (φ - 1) / 2 := rfl
@[simp] lemma fq_imK : fq.imK = 1 / 2 := rfl

lemma inv_goldenRatio_eq : φ⁻¹ = φ - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination goldenRatio_sq)

lemma fq_eq : fq = ⟨φ / 2, 0, φ⁻¹ / 2, 1 / 2⟩ := by
  rw [inv_goldenRatio_eq]; rfl

/-- `(φ + φ⁻¹ j + k)/2 ∈ S³`. -/
def fifthS : sphere (0 : ℍ[ℝ]) 1 :=
  ofNormSq fq (by
    simp only [normSq_def', fq_re, fq_imI, fq_imJ, fq_imK]
    linear_combination (1 / 2 : ℝ) * goldenRatio_sq)

@[simp] lemma coe_fifthS : (fifthS : ℍ[ℝ]) = fq := rfl

lemma conj_smul (u : sphere (0 : ℍ[ℝ]) 1) (b : ℍ[ℝ]) :
    ConjAct.toConjAct (unitSphereToUnits ℍ[ℝ] u) • b = (u : ℍ[ℝ]) * b * star (u : ℍ[ℝ]) := by
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.val_inv_eq_inv_val,
    unitSphereToUnits_apply_coe]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [self_mul_star, normSq_eq_norm_mul_self, norm_eq_of_mem_sphere u]
  simp only [mul_one, Quaternion.coe_one]

lemma mem_rotationPreimage_iff {V : Set ℍ[ℝ]} (hV : V.Finite) (u : sphere (0 : ℍ[ℝ]) 1) :
    u ∈ rotationPreimage V ↔ ∀ ⦃b⦄, b ∈ V → (u : ℍ[ℝ]) * b * star (u : ℍ[ℝ]) ∈ V := by
  change ConjAct.toConjAct (unitSphereToUnits ℍ[ℝ] u) ∈ MulAction.stabilizer _ V ↔ _
  rw [MulAction.mem_stabilizer_set' hV]
  simp only [conj_smul]

local macro "finite_tac" : tactic =>
  `(tactic| repeat (first | exact Set.finite_singleton _ | refine Set.Finite.insert _ ?_))

lemma icosahedronVertices_finite : icosahedronVertices.Finite := by
  unfold icosahedronVertices; finite_tac

lemma conj_quarter (v : ℍ[ℝ]) : qq * v * star qq = ⟨v.re, v.imI, -v.imK, v.imJ⟩ := by
  have h := one_div_sqrt_two_sq
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    qq_re, qq_imI, qq_imJ, qq_imK]
  · linear_combination (2 * v.re) * h
  · linear_combination (2 * v.imI) * h
  · linear_combination (-2 * v.imK) * h
  · linear_combination (2 * v.imJ) * h

lemma negOneS_mem : negOneS ∈ binaryIcosahedralGroup := by
  rw [binaryIcosahedralGroup, mem_rotationPreimage_iff icosahedronVertices_finite]
  intro b hb
  simpa only [coe_negOneS, neg_mul, one_mul, star_neg, star_one, mul_neg, mul_one, neg_neg]
    using hb

lemma quarterS_not_mem : quarterS ∉ binaryIcosahedralGroup := by
  rw [binaryIcosahedralGroup, mem_rotationPreimage_iff icosahedronVertices_finite]
  simp only [coe_quarterS, conj_quarter]
  intro h
  have := h (b := ⟨0, 0, 1, φ⟩) (by unfold icosahedronVertices; exact Or.inl rfl)
  have hφ : (1 : ℝ) < φ := Real.one_lt_goldenRatio
  unfold icosahedronVertices at this
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h <;>
    injection h with _ h2 h3 h4 <;> dsimp only at h2 h3 h4 <;> linarith

/-- Conjugation by `g` is the rotation by `72°` about `j + φk`. `φ` is generalised to a real `p`
with `p ^ 2 = p + 1`, since `ring` would otherwise unfold `φ = (1 + √5)/2`. -/
lemma conj_fifth (v : ℍ[ℝ]) : fq * v * star fq =
    ⟨v.re, ((φ - 1) * v.imI - φ * v.imJ + v.imK) / 2, (φ * v.imI + v.imJ + (φ - 1) * v.imK) / 2,
      (-v.imI + (φ - 1) * v.imJ + φ * v.imK) / 2⟩ := by
  have h := goldenRatio_sq
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    fq_re, fq_imI, fq_imJ, fq_imK] <;> generalize φ = p at h ⊢ <;> ring_nf <;> rw [h] <;> ring

local macro "real_phi" : tactic =>
  `(tactic| first | ring1 | (ring_nf; rw [‹_ ^ 2 = _›]; ring1))

/-- Proves an equation of explicit quaternions whose entries are polynomials in `p`,
`p ^ 2 = p + 1`. -/
local macro "quat_eq" : tactic =>
  `(tactic| (apply QuaternionAlgebra.ext <;> dsimp only <;> real_phi))

local macro "vertex_tac" : tactic =>
  `(tactic| ((repeat (first | (apply Or.inl; quat_eq) | apply Or.inr)) <;> quat_eq))

/-- The fifth-turn `g` permutes the twelve vertices of the icosahedron, so `g ∈ I*`. -/
lemma fifthS_mem : fifthS ∈ binaryIcosahedralGroup := by
  rw [binaryIcosahedralGroup, mem_rotationPreimage_iff icosahedronVertices_finite]
  intro b hb
  rw [coe_fifthS, conj_fifth]
  have h := goldenRatio_sq
  unfold icosahedronVertices at hb ⊢
  generalize φ = p at h hb ⊢
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    vertex_tac

/-- Degenerate case `Γ = 1`: the binary group of the trivial subgroup of `SO(3)` is the kernel
`{±1}` of `SU(2) → SO(3)`. Catches a lift that is a section rather than a preimage (missing `-1`),
or a cover with the wrong kernel. Catalogue: qt-def-binary-polyhedral-group. -/
theorem mem_binaryGroup_bot (u : unitary ℍ[ℝ]) :
    u ∈ binaryGroup ⊥ ↔ (u : ℍ[ℝ]) = 1 ∨ (u : ℍ[ℝ]) = -1 := by
  rw [binaryGroup, Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_center_iff]

/-- Test, `N = 2`: the binary group of `ℤ₂ ⊂ SO(3)`, generated by the half-turn `[i]` about the
`i`-axis, is the cyclic group `⟨i⟩ ⊂ SU(2)`. Catches a preimage along a map other than the double
cover. Catalogue: qt-def-binary-polyhedral-group. -/
theorem binaryGroup_zpowers_i :
    binaryGroup (Subgroup.zpowers
      (QuotientGroup.mk iU : unitary ℍ[ℝ] ⧸ Subgroup.center (unitary ℍ[ℝ]))) =
      Subgroup.zpowers iU := by
  apply le_antisymm
  · intro u hu
    rw [binaryGroup, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      Subgroup.mem_zpowers_iff] at hu
    obtain ⟨n, hn⟩ := hu
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
    rcases (mem_center_iff _).1 hn with h | h
    · have h' : (iU ^ n)⁻¹ * u = 1 := Subtype.ext h
      exact ⟨n, (inv_mul_eq_one.mp h')⟩
    · have h2 : iU ^ ((2 : ℕ) : ℤ) = (iU ^ n)⁻¹ * u := by
        rw [zpow_natCast]
        exact Subtype.ext (by rw [coe_iU_pow, iq_sq, h])
      refine ⟨n + 2, ?_⟩
      change iU ^ (n + ((2 : ℕ) : ℤ)) = u
      rw [zpow_add, h2, mul_inv_cancel_left]
  · rw [Subgroup.zpowers_le, binaryGroup, Subgroup.mem_comap, QuotientGroup.mk'_apply]
    exact Subgroup.mem_zpowers _

/-- Test, `N = 2`, continued: the generator `i` of the binary group of `ℤ₂` has order `4 = 2N`.
Catalogue: qt-def-binary-polyhedral-group. -/
theorem orderOf_iU : orderOf iU = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Subtype.ext ?_, fun m hm h0 h => ?_⟩
  · change iq ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, iq_sq]
    norm_num
  · have h' : iq ^ m = 1 := congrArg Subtype.val h
    interval_cases m
    · have := congrArg (fun q : ℍ[ℝ] => q.imI) h'; simp at this
    · rw [iq_sq] at h'; have := congrArg (fun q : ℍ[ℝ] => q.re) h'; norm_num at this
    · rw [pow_succ, iq_sq] at h'; have := congrArg (fun q : ℍ[ℝ] => q.imI) h'; simp at this

/-- Antipodal points of `S³` have the same image in the Poincaré sphere, since `-1 ∈ I*`. Catches
`S³` itself (the quotient by the trivial group) or a quotient by a group without `-1` (the
icosahedral rotation group acting on `S³` instead of its preimage).
Catalogue: qt-def-poincar-homology-sphere. -/
theorem mk_antipode (x y : sphere (0 : ℍ[ℝ]) 1) (h : (y : ℍ[ℝ]) = -(x : ℍ[ℝ])) :
    (Quotient.mk'' y : PoincareHomologySphere) = Quotient.mk'' x := by
  apply Quotient.sound'
  refine ⟨⟨negOneS, negOneS_mem⟩, Subtype.ext ?_⟩
  rw [h]
  change (-1 : ℍ[ℝ]) * x = -x
  rw [neg_mul, one_mul]

/-- Non-instance: the quarter-turn `(1 + i)/√2` (an element of the binary octahedral group) does
not identify `1` with itself in the Poincaré sphere. Catches a quotient by the binary octahedral
group, or by all of `S³` (a point). Catalogue: qt-def-poincar-homology-sphere. -/
theorem mk_one_ne_mk_quarterS :
    (Quotient.mk'' 1 : PoincareHomologySphere) ≠ Quotient.mk'' quarterS := by
  intro h
  obtain ⟨g, hg⟩ := Quotient.eq''.mp h
  have hg' : (g : sphere (0 : ℍ[ℝ]) 1) * quarterS = 1 := hg
  apply quarterS_not_mem
  rw [eq_inv_of_mul_eq_one_right hg']
  exact inv_mem g.2

/-- Positive identification only `I*` gives: `1` and the fifth-turn `g = (φ + φ⁻¹ j + k)/2` (the
rotation by `72°` about the vertex `j + φk` of the icosahedron) have the same image in the
Poincaré sphere. `g` has real part `φ/2 = cos 36°`, so it lies in none of `{±1}`, `Q₈`, `T*`, `O*`.
Catches a quotient by any of these (`RP³`, `S³/Q₈`, `S³/T*`, `S³/O*`) or by the trivial group,
all of which satisfy `mk_antipode` and `mk_one_ne_mk_quarterS` or fail only one of them.
Catalogue: qt-def-poincar-homology-sphere. -/
theorem mk_one_eq_mk_fifthS :
    (Quotient.mk'' 1 : PoincareHomologySphere) = Quotient.mk'' fifthS := by
  apply Quotient.sound'
  exact ⟨⟨fifthS⁻¹, inv_mem fifthS_mem⟩, inv_mul_cancel fifthS⟩

/-- Test (freeness): `I*` acts freely on `S³`, i.e. `g • x = x` forces `g = 1`. Catches an
action other than multiplication in the group `S³` (for instance conjugation, which fixes `±1`).
Catalogue: qt-def-poincar-homology-sphere. -/
theorem eq_one_of_smul_eq_self (g : binaryIcosahedralGroup) (x : sphere (0 : ℍ[ℝ]) 1)
    (h : g • x = x) : g = 1 :=
  Subtype.ext (mul_eq_right.mp h)

/-- The Poincaré sphere is compact, as a quotient of `S³`. Catches a carrier without the quotient
topology. Catalogue: qt-def-poincar-homology-sphere. -/
theorem compactSpace_poincareHomologySphere : CompactSpace PoincareHomologySphere :=
  inferInstance

/-- `∂F/∂ξ = (ξ - k) + t · (1/2π) · Q'(πξ/h)`, evaluated at any `ξ ∈ ℝ⟦t⟧`. Catches a wrong
normalisation of either term of `F` (the `½`, the `h/2π²` or the `π/h`) or a sign flip.
Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
theorem eval_derivative_wittenPotential (Q : Polynomial ℝ) (h : ℝˣ) (k : ℕ+)
    (ξ : PowerSeries ℝ) :
    (derivative (ChernSimons.wittenPotential Q h k)).eval ξ =
      ξ - PowerSeries.C ((k : ℕ) : ℝ) + PowerSeries.X * PowerSeries.C (1 / (2 * π)) *
        ((derivative Q).map PowerSeries.C).eval (PowerSeries.C (π / (h : ℝ)) * ξ) := by
  have e1 : PowerSeries.C (1 / 2 : ℝ) * 2 = 1 := by
    rw [show (2 : PowerSeries ℝ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  have e2 : PowerSeries.C ((h : ℝ) / (2 * π ^ 2)) * PowerSeries.C (π / (h : ℝ)) =
      PowerSeries.C (1 / (2 * π)) := by
    rw [← map_mul]
    congr 1
    have := h.ne_zero
    field_simp
  simp only [ChernSimons.wittenPotential, derivative_add, derivative_mul, derivative_C,
    derivative_sq, derivative_sub, derivative_X, derivative_comp, derivative_map, zero_mul,
    zero_add, sub_zero, mul_one, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_comp]
  linear_combination (ξ - PowerSeries.C ((k : ℕ) : ℝ)) * e1 +
    (PowerSeries.X * ((derivative Q).map PowerSeries.C).eval (PowerSeries.C (π / (h : ℝ)) * ξ)) * e2

lemma step_eq (Q : Polynomial ℝ) (h : ℝˣ) (k : ℕ+) (ξ : PowerSeries ℝ) :
    ξ - (derivative (ChernSimons.wittenPotential Q h k)).eval ξ =
      PowerSeries.C ((k : ℕ) : ℝ) - PowerSeries.X * PowerSeries.C (1 / (2 * π)) *
        ((derivative Q).map PowerSeries.C).eval (PowerSeries.C (π / (h : ℝ)) * ξ) := by
  rw [eval_derivative_wittenPotential]
  ring

/-- The degenerate value `ξ(k, 0) = k`: the constant term of the series is `k`, for every `Q`.
Catches an expansion around a point other than the minimum of `½(ξ - k)²`, or a `t`-term without
`t`. Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
theorem constantCoeff_wittenCriticalPoint (Q : Polynomial ℝ) (h : ℝˣ) (k : ℕ+) :
    PowerSeries.constantCoeff (ChernSimons.wittenCriticalPoint Q h k) = ((k : ℕ) : ℝ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ChernSimons.wittenCriticalPoint,
    PowerSeries.coeff_mk, Function.iterate_succ_apply', Function.iterate_zero_apply, step_eq]
  simp [mul_assoc]

/-- `Q = X`: `∂F/∂ξ = ξ - k + t/2π`, so `ξ(k, t) = k - t/2π`. Catches a sign error in the
iteration (`ξ + ∂F/∂ξ` instead of `ξ - ∂F/∂ξ`) and a wrong normalisation of the `t`-term.
Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
theorem wittenCriticalPoint_X (h : ℝˣ) (k : ℕ+) :
    ChernSimons.wittenCriticalPoint X h k =
      PowerSeries.C ((k : ℕ) : ℝ) - PowerSeries.C (1 / (2 * π)) * PowerSeries.X := by
  have hs : ∀ ξ : PowerSeries ℝ, ξ - (derivative (ChernSimons.wittenPotential X h k)).eval ξ =
      PowerSeries.C ((k : ℕ) : ℝ) - PowerSeries.C (1 / (2 * π)) * PowerSeries.X := by
    intro ξ
    rw [step_eq]
    simp only [derivative_X, Polynomial.map_one, eval_one, mul_one]
    ring
  ext n
  rw [ChernSimons.wittenCriticalPoint, PowerSeries.coeff_mk, Function.iterate_succ_apply', hs]

/-- Closed form, `Q = X²`: `∂F/∂ξ = ξ - k + tξ/h`, so `ξ(k, t) = k/(1 + t/h)`, with
`t^n`-coefficient `k(-1/h)^n`. Catches reading the coefficients off too few iterates (the series
is then correct only to low order), and a wrong power of `h` in `F`.
Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
theorem wittenCriticalPoint_X_sq (h : ℝˣ) (k : ℕ+) :
    ChernSimons.wittenCriticalPoint (X ^ 2) h k =
      PowerSeries.mk fun n => ((k : ℕ) : ℝ) * (-1 / (h : ℝ)) ^ n := by
  have e3 : PowerSeries.C (1 / (2 * π)) * PowerSeries.C 2 * PowerSeries.C (π / (h : ℝ)) =
      PowerSeries.C (1 / (h : ℝ)) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have := h.ne_zero
    have := Real.pi_pos.ne'
    field_simp
  set f := fun ξ : PowerSeries ℝ =>
    ξ - (derivative (ChernSimons.wittenPotential (X ^ 2) h k)).eval ξ with hf
  have hs : ∀ ξ, f ξ = PowerSeries.C ((k : ℕ) : ℝ) - PowerSeries.X *
      (PowerSeries.C (1 / (h : ℝ)) * ξ) := by
    intro ξ
    simp only [hf]
    rw [step_eq]
    simp only [derivative_sq, derivative_X, mul_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, eval_mul, eval_C, eval_X]
    linear_combination (-(PowerSeries.X * ξ)) * e3
  have key : ∀ m n, n ≤ m →
      PowerSeries.coeff n (f^[m] (PowerSeries.C ((k : ℕ) : ℝ))) =
        ((k : ℕ) : ℝ) * (-1 / (h : ℝ)) ^ n := by
    intro m
    induction m with
    | zero =>
      intro n hn
      obtain rfl := Nat.le_zero.mp hn
      simp
    | succ m ih =>
      intro n hn
      rw [Function.iterate_succ_apply', hs]
      cases n with
      | zero => simp
      | succ n =>
        rw [map_sub, PowerSeries.coeff_C, if_neg (Nat.add_one_ne_zero n),
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih n (by omega)]
        ring
  ext n
  rw [ChernSimons.wittenCriticalPoint, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact key (n + 1) n (by omega)

end PoincareDodecahedralSanity
