/-
Tests of the Hermitian holomorphic line bundles on a complex manifold.
-/
import Canon.Lemmas.Links3.Complex.GaussianMetric
import Canon.Lemmas.Links3.Complex.HermitianLineBundle
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Published3.Complex.HermitianLineBundle
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Tests of the Hermitian holomorphic line bundles
-/

namespace Published3.HermitianLineBundle

open Filter Set
open scoped ComplexConjugate Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {N : Type*}
  [TopologicalSpace N] [ChartedSpace F N]

/-- The length of a vector does not depend on the trivialisation in which it is computed. -/
theorem length_eq (L : HermitianLineBundle E M) {i j : L.Index} {x : M} (hi : x ∈ L.core.baseSet i)
    (hj : x ∈ L.core.baseSet j) (v : ℂ) :
    ‖v‖ ^ 2 * L.normSq i x = ‖L.core.coordChange i j x v‖ ^ 2 * L.normSq j x := by
  rw [coordChange_eq, norm_mul, L.normSq_eq i j x ⟨hi, hj⟩]
  change _ * (‖L.transition i j x‖ ^ 2 * _) = _
  ring

/-- Every bundle is isometric to itself. -/
theorem isIsometric_refl (L : HermitianLineBundle E M) : IsIsometric L L :=
  ⟨L.transition, L.contMDiffOn_transition, fun i i' j j' x hx => by
    rw [L.transition_mul hx.1.1.1 hx.1.2 hx.2, L.transition_mul hx.1.1.1 hx.1.1.2 hx.2],
    L.normSq_eq⟩

/-- An isometry can be inverted. -/
theorem isIsometric_symm {L L' : HermitianLineBundle E M} (h : IsIsometric L L') :
    IsIsometric L' L := by
  obtain ⟨u, hu, hc, hn⟩ := h
  have h0 : ∀ i j, ∀ x ∈ L.core.baseSet i ∩ L'.core.baseSet j, u i j x ≠ 0 := fun i j x hx h0 => by
    have h1 := L.normSq_pos i x hx.1
    rw [hn i j x hx, h0] at h1
    simp at h1
  refine ⟨fun j i x => (u i j x)⁻¹, fun j i => ?_, fun j j' i i' x hx => ?_, fun j i x hx => ?_⟩
  · rw [inter_comm]
    exact (hu i j).inv₀ (h0 i j)
  · have h1 := hc i i' j j' x ⟨⟨⟨hx.1.2, hx.2⟩, hx.1.1.1⟩, hx.1.1.2⟩
    have h2 := h0 i j x ⟨hx.1.2, hx.1.1.1⟩
    have h3 := h0 i' j' x ⟨hx.2, hx.1.1.2⟩
    field_simp
    linear_combination -h1
  · have h2 := h0 i j x ⟨hx.2, hx.1⟩
    have h3 : ‖u i j x‖ ≠ 0 := norm_ne_zero_iff.2 h2
    rw [hn i j x ⟨hx.2, hx.1⟩, norm_inv]
    field_simp

/-- Isometries can be composed. -/
theorem isIsometric_trans {L L' L'' : HermitianLineBundle E M} (h : IsIsometric L L')
    (h' : IsIsometric L' L'') : IsIsometric L L'' := by
  obtain ⟨u, hu, hc, hn⟩ := h
  obtain ⟨v, hv, hc', hn'⟩ := h'
  have key : ∀ i j j' k, ∀ x ∈ L.core.baseSet i ∩ L'.core.baseSet j ∩ L'.core.baseSet j' ∩
      L''.core.baseSet k, u i j x * v j k x = u i j' x * v j' k x := fun i j j' k x hx => by
    have h1 := hc i i j j' x ⟨⟨⟨hx.1.1.1, hx.1.1.1⟩, hx.1.1.2⟩, hx.1.2⟩
    have h2 := hc' j j' k k x ⟨⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩, hx.2⟩
    rw [L.transition_self hx.1.1.1, one_mul] at h1
    rw [L''.transition_self hx.2, mul_one] at h2
    rw [← h1, h2, mul_assoc]
  refine ⟨fun i k x => u i (L'.core.indexAt x) x * v (L'.core.indexAt x) k x, fun i k x₀ hx₀ => ?_,
    fun i i' k k' x hx => ?_, fun i k x hx => ?_⟩
  · set j := L'.core.indexAt x₀ with hj
    have hxj : x₀ ∈ L'.core.baseSet j := L'.core.mem_baseSet_at x₀
    have hi := (L.core.isOpen_baseSet i).mem_nhds hx₀.1
    have hk := (L''.core.isOpen_baseSet k).mem_nhds hx₀.2
    have hj' := (L'.core.isOpen_baseSet j).mem_nhds hxj
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq
      (((hu i j).contMDiffAt (inter_mem hi hj')).mul ((hv j k).contMDiffAt (inter_mem hj' hk))) ?_)
    filter_upwards [hi, hj', hk] with x h1 h2 h3
    exact key i _ _ k x ⟨⟨⟨h1, L'.core.mem_baseSet_at x⟩, h2⟩, h3⟩
  · have hj := L'.core.mem_baseSet_at x
    have h1 := hc i i' (L'.core.indexAt x) (L'.core.indexAt x) x ⟨⟨hx.1.1, hj⟩, hj⟩
    have h2 := hc' (L'.core.indexAt x) (L'.core.indexAt x) k k' x ⟨⟨⟨hj, hj⟩, hx.1.2⟩, hx.2⟩
    rw [L'.transition_self hj, mul_one] at h1
    rw [L'.transition_self hj, one_mul] at h2
    rw [mul_assoc, h2, h1, mul_assoc]
  · have hj := L'.core.mem_baseSet_at x
    rw [hn i _ x ⟨hx.1, hj⟩, hn' _ k x ⟨hj, hx.2⟩, norm_mul]
    ring

/-- Trivial bundles with the metrics `h` and `h'` are isometric exactly when `h = |u|² h'` for a
holomorphic function `u`. -/
theorem isIsometric_trivial_iff {h h' : M → ℝ} (h₀ : ∀ x, 0 < h x) (h₀' : ∀ x, 0 < h' x)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) (hh' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h') :
    IsIsometric (trivial h h₀ hh) (trivial h' h₀' hh') ↔
      ∃ u : M → ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ω u ∧ ∀ x, h x = ‖u x‖ ^ 2 * h' x := by
  constructor
  · rintro ⟨u, hu, -, hn⟩
    exact ⟨u () (), fun x => (hu () ()).contMDiffAt (inter_mem univ_mem univ_mem),
      fun x => hn () () x ⟨mem_univ x, mem_univ x⟩⟩
  · rintro ⟨u, hu, hn⟩
    refine ⟨fun _ _ => u, fun _ _ => hu.contMDiffOn, fun i i' j j' x _ => ?_, fun _ _ x _ => hn x⟩
    change u x * (1 * 1) = 1 * 1 * u x
    ring

/-- The trivial bundles with the metrics `1` and `e^{|z|²}` on the plane are not isometric. -/
theorem not_isIsometric_gaussian {h h' : ℂ → ℝ} (h₀ : ∀ z, 0 < h z) (h₀' : ∀ z, 0 < h' z)
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) (hh' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h') (h1 : ∀ z, h z = 1)
    (he : ∀ z, h' z = Real.exp (‖z‖ ^ 2)) :
    ¬ IsIsometric (trivial h h₀ hh) (trivial h' h₀' hh') := by
  rw [isIsometric_trivial_iff]
  rintro ⟨u, hu, hn⟩
  refine not_norm_sq_mul_exp_eq_one (hu.contDiff.differentiable (by simp)) fun z => ?_
  rw [← he, ← hn, h1]

/-- The function `1 + |z|` is not the squared length of a frame on the plane: it is not smooth. -/
theorem normSq_ne (L : HermitianLineBundle ℂ ℂ) (i : L.Index) (hi : L.core.baseSet i = univ) :
    L.normSq i ≠ fun z => 1 + ‖z‖ := fun h => by
  have h1 := L.contMDiffOn_normSq i
  rw [h, hi, contMDiffOn_univ] at h1
  have h2 : DifferentiableAt ℝ (fun z : ℂ => 1 + ‖z‖) 0 := h1.contDiff.differentiable (by simp) 0
  exact not_differentiableAt_norm_zero ℂ (by simpa using h2.sub_const 1)

/-- The function `e^{z̄}` is not a transition function on the plane: it is not holomorphic. -/
theorem transition_ne (L : HermitianLineBundle ℂ ℂ) (i j : L.Index) (hi : L.core.baseSet i = univ)
    (hj : L.core.baseSet j = univ) : L.transition i j ≠ fun z => Complex.exp (conj z) := fun h => by
  have h1 := L.contMDiffOn_transition i j
  rw [h, hi, hj, univ_inter, contMDiffOn_univ] at h1
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (conj z)) 0 :=
    h1.contDiff.differentiable (by simp) 0
  have h3 : HasFDerivAt (fun z : ℂ => Complex.exp (conj z)) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 := by
    have h4 := ((Complex.hasDerivAt_exp (conj 0)).hasFDerivAt.restrictScalars ℝ).comp (0 : ℂ)
      Complex.conjCLE.hasFDerivAt
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have h5 := h3.unique (h2.hasFDerivAt.restrictScalars ℝ)
  have h6 : conj Complex.I = fderiv ℂ (fun z : ℂ => Complex.exp (conj z)) 0 (Complex.I • 1) := by
    rw [smul_eq_mul, mul_one]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) h5
  have h7 : conj 1 = fderiv ℂ (fun z : ℂ => Complex.exp (conj z)) 0 1 :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h5
  rw [map_smul, ← h7] at h6
  norm_num [Complex.ext_iff] at h6

/-- A tensor product of trivial bundles is trivial, with the product of the metrics. -/
theorem isIsometric_tensor_trivial {κ : Type*} [Fintype κ] {h : κ → M → ℝ} {h' : M → ℝ}
    (h₀ : ∀ k x, 0 < h k x) (h₀' : ∀ x, 0 < h' x) (hh : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (h k))
    (hh' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h') (he : ∀ x, h' x = ∏ k, h k x) :
    IsIsometric (tensor fun k => trivial (h k) (h₀ k) (hh k)) (trivial h' h₀' hh') := by
  refine ⟨fun _ _ _ => 1, fun _ _ => contMDiffOn_const, fun i i' j j' x _ => ?_, fun i j x _ => ?_⟩
  · refine congrArg₂ (· * ·) rfl (transition_trivial ..) |>.trans ?_
    exact congrArg (· * (1 : ℂ)) ((transition_tensor _ i i' x).trans
      (Finset.prod_eq_one fun k _ => transition_trivial ..)).symm
  · rw [norm_one, one_pow, one_mul]
    exact (he x).symm

/-- The tensor product of a bundle and its dual is trivial. -/
theorem isIsometric_tensor_dual (L : HermitianLineBundle E M) {h : M → ℝ} (h₀ : ∀ x, 0 < h x)
    (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) (he : ∀ x, h x = 1) :
    IsIsometric (tensor fun b : Bool => cond b L.dual L) (trivial h h₀ hh) := by
  have hb : ∀ (i : ∀ b : Bool, (cond b L.dual L).Index) (x : M),
      x ∈ (tensor fun b : Bool => cond b L.dual L).core.baseSet i →
        x ∈ L.core.baseSet (i false) ∧ x ∈ L.core.baseSet (i true) := fun i x hx =>
    ⟨mem_iInter.1 hx false, mem_iInter.1 hx true⟩
  refine ⟨fun i _ x => L.transition (i false) (i true) x, fun i _ => ?_, fun i i' j j' x hx => ?_,
    fun i j x hx => ?_⟩
  · exact (L.contMDiffOn_transition (i false) (i true)).mono fun x hx => hb i x hx.1
  · obtain ⟨h1, h2⟩ := hb i x hx.1.1.1
    obtain ⟨h3, h4⟩ := hb i' x hx.1.1.2
    have h5 : (tensor fun b : Bool => cond b L.dual L).transition i i' x =
        (L.transition (i true) (i' true) x)⁻¹ * L.transition (i false) (i' false) x :=
      (transition_tensor _ i i' x).trans ((Fintype.prod_bool _).trans
        (congrArg (· * _) (transition_dual L _ _ x)))
    refine (congrArg₂ (· * ·) rfl (transition_trivial ..)).trans ?_
    rw [h5]
    change L.transition (i false) (i true) x * 1 = _ * _ * L.transition (i' false) (i' true) x
    rw [mul_one, mul_assoc, L.transition_mul h1 h3 h4, ← L.transition_mul h1 h2 h4, mul_comm,
      mul_assoc, mul_inv_cancel₀ (L.transition_ne_zero h2 h4), mul_one]
  · obtain ⟨h1, h2⟩ := hb i x hx.1
    change (∏ b, (cond b L.dual L).normSq (i b) x) = _ * h x
    rw [he, mul_one, Fintype.prod_bool]
    change (L.normSq (i true) x)⁻¹ * L.normSq (i false) x = _
    rw [L.normSq_eq _ _ x ⟨h1, h2⟩, inv_mul_eq_iff_eq_mul₀ (L.normSq_pos _ x h2).ne', mul_comm]
    rfl

/-- The tensor product respects isometries. -/
theorem isIsometric_tensor {κ : Type*} [Fintype κ] {L L' : κ → HermitianLineBundle E M}
    (h : ∀ k, IsIsometric (L k) (L' k)) : IsIsometric (tensor L) (tensor L') := by
  choose u hu hc hn using h
  refine ⟨fun i j x => ∏ k, u k (i k) (j k) x, fun i j => ?_, fun i i' j j' x hx => ?_,
    fun i j x hx => ?_⟩
  · exact contMDiffOn_finsetProd fun k _ => (hu k (i k) (j k)).mono fun x hx =>
      ⟨mem_iInter.1 hx.1 k, mem_iInter.1 hx.2 k⟩
  · rw [transition_tensor, transition_tensor, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hc k _ _ _ _ x ⟨⟨⟨mem_iInter.1 hx.1.1.1 k,
      mem_iInter.1 hx.1.1.2 k⟩, mem_iInter.1 hx.1.2 k⟩, mem_iInter.1 hx.2 k⟩
  · rw [norm_prod, ← Finset.prod_pow]
    exact (Finset.prod_congr rfl fun k _ => hn k (i k) (j k) x
      ⟨mem_iInter.1 hx.1 k, mem_iInter.1 hx.2 k⟩).trans Finset.prod_mul_distrib

/-- The pullback of a trivial bundle is trivial. -/
theorem isIsometric_pullback_trivial {h : M → ℝ} {h' : N → ℝ} (h₀ : ∀ x, 0 < h x)
    (h₀' : ∀ y, 0 < h' y) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) (hh' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ h')
    (f : N → M) (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ω f) (he : ∀ y, h' y = h (f y)) :
    IsIsometric ((trivial h h₀ hh).pullback f hf) (trivial h' h₀' hh') := by
  refine ⟨fun _ _ _ => 1, fun _ _ => contMDiffOn_const, fun i i' j j' y _ => ?_, fun i j y _ => ?_⟩
  · refine (congrArg₂ (· * ·) rfl (transition_trivial ..)).trans ?_
    exact congrArg (· * (1 : ℂ)) ((transition_pullback _ f hf i i' y).trans
      (transition_trivial ..)).symm
  · rw [norm_one, one_pow, one_mul]
    exact (he y).symm

section Sphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- The coordinate `z` of the sphere is holomorphic. -/
private theorem contMDiffOn_chartZero : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω chartZero chartZero.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas chartZero_mem_atlas)

/-- The coordinate `1 / z` of the sphere is holomorphic. -/
private theorem contMDiffOn_chartInfty : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω chartInfty chartInfty.source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas chartInfty_mem_atlas)

/-- The two coordinates are inverse to each other. -/
private theorem chartZero_mul_chartInfty {x : OnePoint ℂ} (h0 : x ∈ chartZero.source)
    (h1 : x ∈ chartInfty.source) : chartZero x * chartInfty x = 1 := by
  rw [chartZero_source] at h0
  rw [chartInfty_source] at h1
  obtain ⟨z, rfl⟩ := h0
  obtain ⟨hz, h⟩ := chartZero_sphereInv h1
  rw [chartZero_coe, chartInfty_apply, h, mul_inv_cancel₀ hz]

/-- The tautological bundle of the Riemann sphere.  Its line at `z` is spanned by the vector
`(1, z)`, or by `(1 / z, 1)`, of `ℂ²`. -/
noncomputable def tautological : HermitianLineBundle ℂ (OnePoint ℂ) :=
  ofTransition (ι := Bool) (fun b => cond b chartInfty.source chartZero.source)
    (fun b => by cases b <;> exact OpenPartialHomeomorph.open_source _)
    (fun x => x.elim true fun _ => false)
    (fun x => by
      induction x using OnePoint.rec with
      | infty => simp [chartInfty_source]
      | coe z => simp [chartZero_source])
    (fun a b x => if a = b then 1 else cond a (chartInfty x) (chartZero x))
    (fun a b => by
      rcases a <;> rcases b
      · exact contMDiffOn_const
      · exact contMDiffOn_chartZero.mono inter_subset_left
      · exact contMDiffOn_chartInfty.mono inter_subset_left
      · exact contMDiffOn_const)
    (fun a x _ => if_pos rfl)
    (fun a b c x hx => by
      rcases a <;> rcases b <;> rcases c <;> simp
      · exact chartZero_mul_chartInfty hx.1.1 hx.1.2
      · exact (mul_comm _ _).trans (chartZero_mul_chartInfty hx.1.2 hx.1.1))
    (fun b x => 1 + ‖cond b (chartInfty x) (chartZero x)‖ ^ 2)
    (fun b x _ => by positivity)
    (fun b => by
      have h : ContDiff ℝ ∞ fun w : ℂ => 1 + ‖w‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
      rcases b
      · exact h.contMDiff.comp_contMDiffOn fun x hx =>
          contMDiffWithinAt_real (contMDiffOn_chartZero x hx)
      · exact h.contMDiff.comp_contMDiffOn fun x hx =>
          contMDiffWithinAt_real (contMDiffOn_chartInfty x hx))
    (fun a b x hx => by
      rcases a <;> rcases b <;> simp
      · have h := congrArg (fun w : ℂ => ‖w‖ ^ 2) (chartZero_mul_chartInfty hx.1 hx.2)
        simp only [norm_mul, norm_one, one_pow, mul_pow] at h
        linear_combination -h
      · have h := congrArg (fun w : ℂ => ‖w‖ ^ 2) (chartZero_mul_chartInfty hx.2 hx.1)
        simp only [norm_mul, norm_one, one_pow, mul_pow] at h
        linear_combination -h)

/-- The tautological bundle has no global frame. -/
theorem tautological_nontrivial (L : HermitianLineBundle ℂ (OnePoint ℂ)) (j : L.Index)
    (hj : L.core.baseSet j = univ) : ¬ IsIsometric tautological L := by
  rintro ⟨u, hu, hc, hn⟩
  have hu0 : ∀ (b : Bool), ∀ x ∈ tautological.core.baseSet b, u b j x ≠ 0 := fun b x hx h0 => by
    have h1 := tautological.normSq_pos b x hx
    rw [hn b j x ⟨hx, hj ▸ mem_univ x⟩, h0] at h1
    simp at h1
  have hz : ∀ z : ℂ, (z : OnePoint ℂ) ∈ chartZero.source := fun z => by simp [chartZero_source]
  have hzi : ∀ z : ℂ, z ≠ 0 → (z : OnePoint ℂ) ∈ chartInfty.source := fun z h0 => by
    simp [chartInfty_source, sphereInv_coe_of_ne h0]
  have h1 : ∀ z : ℂ, z ≠ 0 → u false j z = z * u true j z := fun z h0 => by
    have h := hc false true j j (z : OnePoint ℂ)
      ⟨⟨⟨hz z, hzi z h0⟩, hj ▸ mem_univ _⟩, hj ▸ mem_univ _⟩
    rw [L.transition_self (hj ▸ mem_univ _), mul_one] at h
    refine h.trans ?_
    congr 1
    change chartZero (z : OnePoint ℂ) * 1 = z
    rw [chartZero_coe, mul_one]
  have h2 : Differentiable ℂ fun z : ℂ => (u false j z)⁻¹ := by
    have h5 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω chartZero.symm univ := by
      rw [← chartZero_target]
      exact contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas chartZero_mem_atlas)
    have h6 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ => u false j z) univ :=
      (hu false j).comp h5 fun z _ => ⟨hz z, hj ▸ mem_univ _⟩
    exact fun z => ((contMDiffOn_univ.1 h6).contDiff.differentiable (by simp) z).inv
      (hu0 false _ (hz z))
  have h3 : Tendsto (fun z : ℂ => (u false j z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have h5 : (OnePoint.infty : OnePoint ℂ) ∈ chartInfty.source := by simp [chartInfty_source]
    have h6 : ContinuousAt (u true j) OnePoint.infty := ((hu true j).contMDiffAt
      (inter_mem (chartInfty.open_source.mem_nhds h5) (hj ▸ univ_mem))).continuousAt
    have h7 : Tendsto (fun z : ℂ => u true j z) (cocompact ℂ) (𝓝 (u true j OnePoint.infty)) := by
      rw [← coclosedCompact_eq_cocompact]
      exact h6.tendsto.comp OnePoint.tendsto_coe_infty
    have h8 : Tendsto (fun z : ℂ => z⁻¹ * (u true j z)⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← zero_mul (u true j OnePoint.infty)⁻¹, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.mul
        ((Metric.cobounded_eq_cocompact (α := ℂ) ▸ h7).inv₀ (hu0 true _ h5))
    refine h8.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z h0
    rw [h1 z h0, mul_inv]
  have h4 := congrFun (h2.eq_const_of_tendsto_cocompact h3) 0
  exact inv_ne_zero (hu0 false ((0 : ℂ) : OnePoint ℂ) (hz 0)) h4

end Sphere

end Published3.HermitianLineBundle
