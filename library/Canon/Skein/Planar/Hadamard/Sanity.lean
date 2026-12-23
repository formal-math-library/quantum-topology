import Canon.Skein.Planar.Hadamard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

open ComplexConjugate

noncomputable section

namespace Matrix

def halfRootTwo : ℂ := (((√2 : ℝ))⁻¹ : ℝ)

theorem halfRootTwo_mul_self : halfRootTwo * halfRootTwo = 1 / 2 := by
  rw [halfRootTwo, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem star_halfRootTwo : star halfRootTwo = halfRootTwo :=
  show (starRingEnd ℂ) _ = _ from Complex.conj_ofReal _

theorem conj_halfRootTwo : conj halfRootTwo = halfRootTwo := Complex.conj_ofReal _

theorem norm_halfRootTwo : ‖halfRootTwo‖ = (√2)⁻¹ := by
  rw [halfRootTwo, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

def sylvesterTwo : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

def fourierTwo : Matrix (Fin 2) (Fin 2) ℂ := !![halfRootTwo, halfRootTwo; halfRootTwo, -halfRootTwo]

def flatTwo : Matrix (Fin 2) (Fin 2) ℂ := of fun _ _ => halfRootTwo

theorem isGeneralizedHadamard_fourierTwo : fourierTwo.IsGeneralizedHadamard := by
  refine ⟨?_, fun a b => ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fourierTwo, mul_apply, Fin.sum_univ_two, star_apply, conj_halfRootTwo] <;>
      linear_combination 2 * halfRootTwo_mul_self
  · rw [Fintype.card_fin]
    fin_cases a <;> fin_cases b <;> simp [fourierTwo, norm_halfRootTwo]

theorem not_isGeneralizedHadamard_one : ¬(1 : Matrix (Fin 2) (Fin 2) ℂ).IsGeneralizedHadamard := by
  rintro ⟨-, h⟩
  have h01 := h 0 1
  rw [one_apply_ne (by decide), norm_zero, Fintype.card_fin] at h01
  have : (0 : ℝ) < (√((2 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

theorem not_isGeneralizedHadamard_flatTwo : ¬flatTwo.IsGeneralizedHadamard := by
  rintro ⟨h, -⟩
  rw [mem_unitaryGroup_iff] at h
  have h01 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, star_apply, flatTwo, of_apply, star_halfRootTwo] at h01
  rw [one_apply_ne (by decide)] at h01
  have : (1 : ℂ) = 0 := by linear_combination h01 - 2 * halfRootTwo_mul_self
  exact one_ne_zero this

theorem isGeneralizedHadamard_empty (u : Matrix (Fin 0) (Fin 0) ℂ) : u.IsGeneralizedHadamard :=
  ⟨by rw [mem_unitaryGroup_iff]; ext i; exact Fin.elim0 i, fun a => Fin.elim0 a⟩

theorem sylvesterTwo_isHadamard : sylvesterTwo.IsHadamard ∧
    sylvesterTwo.map (fun r : ℝ => (((√2)⁻¹ * r : ℝ) : ℂ)) = fourierTwo ∧
    fourierTwo.IsGeneralizedHadamard := by
  refine ⟨⟨fun i j => ?_, ?_, ?_⟩, ?_, isGeneralizedHadamard_fourierTwo⟩
  · fin_cases i <;> fin_cases j <;>
      exact Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (by simp [sylvesterTwo])
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp [sylvesterTwo, fourierTwo, halfRootTwo, mul_apply, Fin.sum_univ_two] <;> norm_num

theorem not_isHadamard_ones : ¬(!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
  intro h
  have := congrFun (congrFun h.mul_conjTranspose 0) 1
  simp [mul_apply, Fin.sum_univ_two] at this

theorem isHadamard_empty (H : Matrix (Fin 0) (Fin 0) ℝ) : H.IsHadamard :=
  ⟨fun i => Fin.elim0 i, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩

theorem hadamardEquivalent_colSwap :
    HadamardEquivalent (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![0, 1; 0, 0] := by
  refine ⟨1, Equiv.swap 0 1, fun _ => 1, fun _ => 1, by simp, by simp, fun a b => ?_⟩
  fin_cases a <;> fin_cases b <;> simp

theorem hadamardEquivalent_one_I :
    HadamardEquivalent (of fun _ _ => (1 : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)
      (of fun _ _ => Complex.I) :=
  ⟨1, 1, fun _ => Complex.I, fun _ => 1, by simp, by simp, by simp⟩

theorem not_hadamardEquivalent_one_two :
    ¬HadamardEquivalent (of fun _ _ => (1 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) (of fun _ _ => 2) := by
  rintro ⟨σ, τ, r, c, hr, hc, h⟩
  have h2 := congrArg norm (h 0 0)
  simp [norm_mul, hr, hc] at h2

variable {ι : Type*} [Fintype ι]

theorem profile_diag [DecidableEq ι] {u : Matrix ι ι ℂ} (hu : u.IsGeneralizedHadamard) (a b : ι) :
    u.profile (a, b) (a, b) = (Fintype.card ι : ℂ)⁻¹ := by
  have : Nonempty ι := ⟨a⟩
  have hQ : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∀ x y, u x y * conj (u x y) = (Fintype.card ι : ℂ)⁻¹ := by
    intro x y
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu.2, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  calc u.profile (a, b) (a, b) = ∑ x, (u x a * conj (u x a)) * (u x b * conj (u x b)) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by
      simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hQ, one_mul]

theorem profile_swap (u : Matrix ι ι ℂ) (p q : ι × ι) : u.profile q p = conj (u.profile p q) := by
  simp only [profile, map_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem profile_fourierTwo :
    fourierTwo.profile (0, 1) (0, 0) = 0 ∧ fourierTwo.profile (0, 1) (1, 0) = 1 / 2 := by
  refine ⟨by simp [profile, Fin.sum_univ_two, fourierTwo, conj_halfRootTwo], ?_⟩
  simp [profile, Fin.sum_univ_two, fourierTwo, conj_halfRootTwo]
  linear_combination (2 * halfRootTwo * halfRootTwo + 1) * halfRootTwo_mul_self

theorem profileDigraph_adj_self [DecidableEq ι] {u : Matrix ι ι ℂ}
    (hu : u.IsGeneralizedHadamard) (p : ι × ι) : u.profileDigraph.Adj p p := by
  obtain ⟨a, b⟩ := p
  have : Nonempty ι := ⟨a⟩
  change u.profile (a, b) (a, b) ≠ 0
  rw [profile_diag hu]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem profileDigraph_symm (u : Matrix ι ι ℂ) {p q : ι × ι} (h : u.profileDigraph.Adj p q) :
    u.profileDigraph.Adj q p := by
  change u.profile q p ≠ 0
  rw [profile_swap]
  exact (map_ne_zero _).mpr h

theorem profileDigraph_fourierTwo : ¬fourierTwo.profileDigraph.Adj (0, 1) (0, 0) ∧
    fourierTwo.profileDigraph.Adj (0, 1) (1, 0) := by
  refine ⟨fun h => h profile_fourierTwo.1, ?_⟩
  change fourierTwo.profile (0, 1) (1, 0) ≠ 0
  rw [profile_fourierTwo.2]
  norm_num

theorem norm_standardHadamard {G : Type*} [AddCommGroup G] [Fintype G] (χ : G ≃+ AddChar G ℂ)
    (h g : G) : ‖standardHadamard χ h g‖ = (√(Fintype.card G : ℝ))⁻¹ := by
  simp only [standardHadamard, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_nonneg (by positivity)

theorem standardHadamard_isGeneralizedHadamard {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (χ : G ≃+ AddChar G ℂ) : (standardHadamard χ).IsGeneralizedHadamard := by
  have hQ : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  set s := √(Fintype.card G : ℝ) with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hQ
  have hss : s⁻¹ * s⁻¹ * (Fintype.card G : ℝ) = 1 := by
    rw [← mul_inv, hsdef, Real.mul_self_sqrt hQ.le, inv_mul_cancel₀ hQ.ne']
  have he : ∀ h g, standardHadamard χ h g = ((s⁻¹ : ℝ) : ℂ) * χ h g := fun _ _ => rfl
  refine ⟨?_, fun h g => ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext h h'
    simp only [mul_apply, star_apply, one_apply, he]
    calc _ = ∑ g, ((s⁻¹ * s⁻¹ : ℝ) : ℂ) * χ (h - h') g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_sub, AddChar.sub_apply', star_mul', Complex.star_def,
            Complex.conj_ofReal, ← AddChar.inv_apply_eq_conj]
          push_cast
          ring
      _ = _ := by
          rw [← Finset.mul_sum, AddChar.sum_eq_ite]
          by_cases hh : h = h'
          · subst hh
            simp only [sub_self, map_zero, if_true]
            exact_mod_cast hss
          · have hne : χ (h - h') ≠ 0 :=
              (map_ne_zero_iff χ χ.injective).2 (sub_ne_zero.2 hh)
            rw [if_neg hne, if_neg hh, mul_zero]
  · rw [he, norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le)]

theorem standardHadamard_punit (χ : PUnit ≃+ AddChar PUnit ℂ) : standardHadamard χ = 1 := by
  ext i j
  have h0 : χ i = 0 := map_zero χ
  have he : standardHadamard χ i j = (((√(Fintype.card PUnit : ℝ))⁻¹ : ℝ) : ℂ) * χ i j := rfl
  simp [he, h0]

theorem standardHadamard_zmod (Q : ℕ) [NeZero Q] (x y : ℤ) :
    standardHadamard (AddChar.zmodAddEquiv (n := Q)) (x : ZMod Q) (y : ZMod Q) =
      (√(Q : ℝ))⁻¹ * Complex.exp (2 * Real.pi * Complex.I * x * y / Q) := by
  simp only [standardHadamard, ZMod.card, AddChar.zmodAddEquiv_apply]
  congr 1
  change ((AddChar.zmod Q x (y : ZMod Q) : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem isHadamard_iff_exists_isGeneralizedHadamard [DecidableEq ι] (H : Matrix ι ι ℝ) :
    H.IsHadamard ↔ ∃ u : Matrix ι ι ℂ, u.IsGeneralizedHadamard ∧ (∀ a b, (u a b).im = 0) ∧
      H.map ((↑) : ℝ → ℂ) = ((√(Fintype.card ι : ℝ) : ℝ) : ℂ) • u := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ => ⟨0, ⟨?_, fun a => isEmptyElim a⟩, fun a => isEmptyElim a, ?_⟩, fun _ => ?_⟩
    · rw [mem_unitaryGroup_iff]; ext i; exact isEmptyElim i
    · ext i; exact isEmptyElim i
    · exact ⟨fun i => isEmptyElim i, by ext i; exact isEmptyElim i, by ext i; exact isEmptyElim i⟩
  have hQ : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hmap : H.map ((↑) : ℝ → ℂ) * star (H.map ((↑) : ℝ → ℂ)) = (H * Hᴴ).map (↑) := by
    ext i j; simp [mul_apply]
  have hmap' : star (H.map ((↑) : ℝ → ℂ)) * H.map ((↑) : ℝ → ℂ) = (Hᴴ * H).map (↑) := by
    ext i j; simp [mul_apply]
  have hQc : ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)).map ((↑) : ℝ → ℂ) =
      ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have key : ∀ (c : ℝ) (M : Matrix ι ι ℂ), star ((c : ℂ) • M) = (c : ℂ) • star M := fun c M => by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  set s := √(Fintype.card ι : ℝ) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hQ
  have hss : s * s = Fintype.card ι := Real.mul_self_sqrt hQ.le
  constructor
  · intro hH
    have hprod : ∀ M N : Matrix ι ι ℂ, ((s⁻¹ : ℝ) : ℂ) • M * (((s⁻¹ : ℝ) : ℂ) • N) =
        ((s⁻¹ * s⁻¹ : ℝ) : ℂ) • (M * N) := fun M N => by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hunit : ((s⁻¹ * s⁻¹ : ℝ) : ℂ) • ((Fintype.card ι : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = 1 := by
      rw [smul_smul, ← Complex.ofReal_mul, ← hss, ← mul_inv, inv_mul_cancel₀ (by positivity),
        Complex.ofReal_one, one_smul]
    refine ⟨((s⁻¹ : ℝ) : ℂ) • H.map ((↑) : ℝ → ℂ), ⟨?_, fun a b => ?_⟩, fun a b => by simp, ?_⟩
    · rw [mem_unitaryGroup_iff, key, hprod, hmap, hH.mul_conjTranspose, hQc, hunit]
    · rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a b) with h | h <;>
        simp [h, abs_of_pos hs] <;> exact hs_def
    · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  · rintro ⟨u, ⟨hu, hn⟩, -, he⟩
    have hprod : ((s : ℝ) : ℂ) • u * star (((s : ℝ) : ℂ) • u) =
        ((s * s : ℝ) : ℂ) • (u * star u) := by
      rw [key, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hprod' : star (((s : ℝ) : ℂ) • u) * (((s : ℝ) : ℂ) • u) =
        ((s * s : ℝ) : ℂ) • (star u * u) := by
      rw [key, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have hij := congrArg norm (congrFun (congrFun he i) j)
      simp only [map_apply, smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, hn, ← hs_def, mul_inv_cancel₀ hs.ne'] at hij
      refine Unitary.mem_iff_eq_one_or_eq_neg_one.mpr ?_
      rcases abs_eq zero_le_one |>.1 hij with h | h
      · exact Or.inl h
      · exact Or.inr h
    · apply Matrix.map_injective Complex.ofReal_injective
      change (H * Hᴴ).map (↑) = ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)).map ((↑) : ℝ → ℂ)
      rw [← hmap, hQc, he, hprod, (mem_unitaryGroup_iff).1 hu, hss]
    · apply Matrix.map_injective Complex.ofReal_injective
      change (Hᴴ * H).map (↑) = ((Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ)).map ((↑) : ℝ → ℂ)
      rw [← hmap', hQc, he, hprod', (mem_unitaryGroup_iff').1 hu, hss]

end Matrix

namespace PlanarAlgebra

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

theorem isSigmaShift_zero_iff (P : PlanarAlgebra K V) (u u' v v' : V (.pos 1))
    (x : V (Colour.ofNat 0)) (y : V (Colour.ofNat 1)) :
    P.IsSigmaShift u u' 0 x y ↔ P.IsSigmaShift v v' 0 x y := by
  constructor <;> rintro ⟨T, z, hT, hz, hZ⟩ <;>
    refine ⟨T, z, hT, fun i => ⟨(hz i).1, fun hi => absurd ?_ hi⟩, hZ⟩ <;>
    · have h1 := hT.1
      have h2 := i.isLt
      omega

theorem isSigmaShift_one_labels (P : PlanarAlgebra K V) (u u' : V (.pos 1))
    (x : V (Colour.ofNat 1)) (y : V (Colour.ofNat 2)) (h : P.IsSigmaShift u u' 1 x y) :
    ∃ (T : PlanarTangle) (z : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
      T.IsSigmaTangle 1 ∧ (∀ i : Fin T.diagram.n, (i : ℕ) = 1 → z i ≍ u) ∧
      (∀ i : Fin T.diagram.n, (i : ℕ) = 2 → z i ≍ u') ∧ P.Z T z ≍ y := by
  obtain ⟨T, z, hT, hz, hZ⟩ := h
  exact ⟨T, z, hT, fun i hi => by simpa [hi] using (hz i).2 (by omega),
    fun i hi => by simpa [hi] using (hz i).2 (by omega), hZ⟩

theorem isSigmaShift_sigmaShift (P : PlanarAlgebra K V) (u u' : V (.pos 1)) (k : ℕ)
    (x : V (Colour.ofNat k)) (y : V (Colour.ofNat (k + 1))) (h : P.IsSigmaShift u u' k x y) :
    P.IsSigmaShift u u' k x (P.sigmaShift u u' k x) :=
  Classical.epsilon_spec ⟨y, h⟩

theorem not_isSigmaTangle_of_isAnnular {k : ℕ} (hk : 0 < k) {T : PlanarTangle}
    (hT : T.IsAnnular) : ¬T.IsSigmaTangle k := by
  intro h
  have h1 := h.1
  unfold PlanarTangle.IsAnnular at hT
  omega

namespace HadamardSanity

open Set Metric Filter Topology
open scoped ContDiff

lemma isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

def affChart (c : ℂ) (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ℂ where
  toFun z := c + r • z
  invFun w := r⁻¹ • (w - c)
  left_inv z := by
    show r⁻¹ • (c + r • z - c) = z
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv w := by
    show c + r • (r⁻¹ • (w - c)) = w
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma isOrientedDiffeo_affChart (c : ℂ) (r : ℝ) (hr : 0 < r) :
    IsOrientedDiffeo (affChart c r hr) := by
  refine ⟨contDiff_const.add (contDiff_id.const_smul r),
    (contDiff_id.sub contDiff_const).const_smul r⁻¹, fun z => ?_⟩
  have h : HasFDerivAt (affChart c r hr) (r • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).const_smul r).const_add c
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
  positivity

lemma affChart_image_closedBall (c : ℂ) (r : ℝ) (hr : 0 < r) :
    affChart c r hr '' closedBall 0 1 = closedBall c r := by
  ext w
  rw [Homeomorph.image_eq_preimage_symm]
  show r⁻¹ • (w - c) ∈ closedBall (0 : ℂ) 1 ↔ w ∈ closedBall c r
  rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]

lemma isPreconnected_annulusAt (c : ℂ) {r ρ : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ} := by
  have h : {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Ioo r ρ ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      show c + (‖z - c‖ : ℂ) * Complex.exp (Complex.arg (z - c) * Complex.I) = z
      rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨s, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hs : ‖c + (s : ℂ) * Complex.exp (θ * Complex.I) - c‖ = s := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Complex.norm_of_nonneg (by linarith)
      exact ⟨by rw [hs]; exact h1, by rw [hs]; exact h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

lemma isPreconnected_diff_closedBall {C : Set ℂ} (hC : Convex ℝ C) {c : ℂ} {r ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hsub : closedBall c ρ ⊆ C) :
    IsPreconnected (C \ closedBall c r) := by
  set A := {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < ρ}
  have hA : A ⊆ C \ closedBall c r := fun z hz =>
    ⟨hsub (by rw [mem_closedBall, dist_eq_norm]; exact hz.2.le),
      by rw [mem_closedBall, dist_eq_norm]; exact not_le.2 hz.1⟩
  obtain ⟨ρ', h1, h2⟩ : ∃ ρ', r < ρ' ∧ ρ' < ρ := ⟨(r + ρ) / 2, by linarith, by linarith⟩
  have hρ0 : 0 ≤ ρ' := by linarith
  have hx : c + (ρ' : ℂ) ∈ A := by
    show r < ‖c + (ρ' : ℂ) - c‖ ∧ ‖c + (ρ' : ℂ) - c‖ < ρ
    rw [add_sub_cancel_left, Complex.norm_of_nonneg (by linarith)]; exact ⟨h1, h2⟩
  refine isPreconnected_of_forall (c + (ρ' : ℂ)) fun y hy => ?_
  have hyr : r < ‖y - c‖ := by
    have := hy.2; rw [mem_closedBall, dist_eq_norm, not_le] at this; exact this
  by_cases hyA : ‖y - c‖ < ρ
  · exact ⟨A, hA, hx, ⟨hyr, hyA⟩, isPreconnected_annulusAt c hr⟩
  push Not at hyA
  have hd : 0 < ‖y - c‖ := by linarith
  set q := c + ((ρ' / ‖y - c‖ : ℝ) : ℂ) * (y - c)
  have hqc : ‖q - c‖ = ρ' := by
    simp only [q, add_sub_cancel_left, norm_mul]
    rw [Complex.norm_of_nonneg (div_nonneg hρ0 (norm_nonneg _)), div_mul_cancel₀ _ hd.ne']
  have hq : q ∈ A := ⟨hqc ▸ h1, hqc ▸ h2⟩
  refine ⟨A ∪ segment ℝ y q, union_subset hA ?_, Or.inl hx, Or.inr (left_mem_segment ℝ y q),
    (isPreconnected_annulusAt c hr).union q hq (right_mem_segment ℝ y q)
      (convex_segment y q).isPreconnected⟩
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hC hy.1 (hsub (by rw [mem_closedBall, dist_eq_norm, hqc]; linarith)) ha hb hab, ?_⟩
  rw [mem_closedBall, dist_eq_norm, not_le]
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : a • y + b • q - c = ((a + b * (ρ' / ‖y - c‖) : ℝ) : ℂ) * (y - c) := by
    simp only [q, Complex.real_smul]; push_cast; linear_combination c * hab'
  rw [e, norm_mul, Complex.norm_of_nonneg (add_nonneg ha (mul_nonneg hb
    (div_nonneg hρ0 (norm_nonneg _)))), add_mul, mul_assoc,
    div_mul_cancel₀ _ hd.ne']
  nlinarith [mul_le_mul_of_nonneg_left hyA ha]

lemma closedBall_sub_ball {c : ℂ} {r : ℝ} (h : ‖c‖ + r < 1) : closedBall c r ⊆ ball 0 1 :=
  closedBall_subset_ball' (by rwa [dist_zero_right, add_comm])

lemma connectedComponentIn_eq_inter {C U V : Set ℂ} (hC : C ⊆ U ∪ V) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hp : IsPreconnected (C ∩ U)) {x : ℂ}
    (hx : x ∈ C ∩ U) : connectedComponentIn C x = C ∩ U := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_subset C x) ?_)
    (hp.subset_connectedComponentIn hx inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    ((connectedComponentIn_subset C x).trans hC) ⟨x, mem_connectedComponentIn hx.1, hx.2⟩

lemma re_le_of_mem_closedBall {z c : ℂ} {r : ℝ} (h : z ∈ closedBall c r) : z.re ≤ c.re + r := by
  have h1 := Complex.abs_re_le_norm (z - c)
  rw [mem_closedBall, dist_eq_norm] at h
  rw [Complex.sub_re] at h1
  linarith [le_abs_self (z.re - c.re)]

def chordCurve (t : ℝ) : ℂ := Complex.I * (2 * (t : ℂ) - 1)

lemma hasDerivAt_chordCurve (t : ℝ) : HasDerivAt chordCurve (Complex.I * 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have := ((h1.const_mul 2).sub_const 1).const_mul Complex.I
  rw [mul_one] at this
  exact this

lemma chordCurve_re (t : ℝ) : (chordCurve t).re = 0 := by simp [chordCurve]
lemma chordCurve_im (t : ℝ) : (chordCurve t).im = 2 * t - 1 := by simp [chordCurve]

lemma eq_I_mul_im {z : ℂ} (h : z.re = 0) : z = (z.im : ℂ) * Complex.I :=
  Complex.ext (by simp [h]) (by simp)

lemma norm_of_re_eq_zero {z : ℂ} (h : z.re = 0) : ‖z‖ = |z.im| := by
  conv_lhs => rw [eq_I_mul_im h]
  rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

def chordCurves : CurveSystem where
  m := 1
  l := 0
  curve := fun _ => chordCurve
  smooth := fun _ => contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).sub
    contDiff_const)
  regular := fun _ t => by
    rw [(hasDerivAt_chordCurve t).deriv]; exact mul_ne_zero Complex.I_ne_zero two_ne_zero
  injOn_arc := fun _ s _ t _ h => by
    have := congrArg Complex.im h
    rw [chordCurve_im, chordCurve_im] at this
    linarith
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s s' h => by
    rcases s with a | a
    · rcases s' with b | b
      · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) h
      · exact b.elim0
    · exact a.elim0

lemma chordCurves_endpoint (x : Fin chordCurves.m × Bool) :
    chordCurves.endpoint x = if x.2 then Complex.I else -Complex.I := by
  obtain ⟨a, b⟩ := x
  cases b <;> simp [CurveSystem.endpoint, chordCurves, chordCurve] <;> norm_num

lemma I_ne_neg_I : Complex.I ≠ -Complex.I := fun h => by
  have := congrArg Complex.im h; norm_num at this

lemma chordCurves_support : chordCurves.support = {z : ℂ | z.re = 0 ∧ |z.im| ≤ 1} := by
  ext z
  simp only [CurveSystem.support, mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, t, ⟨h0, h1⟩, rfl⟩
    refine ⟨chordCurve_re t, ?_⟩
    show |(chordCurve t).im| ≤ 1
    rw [chordCurve_im, abs_le]; constructor <;> linarith
  · rintro ⟨hre, him⟩
    obtain ⟨h1, h2⟩ := abs_le.1 him
    refine ⟨.inl ⟨0, zero_lt_one⟩, (z.im + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    show chordCurve _ = z
    apply Complex.ext
    · rw [chordCurve_re, hre]
    · rw [chordCurve_im]; ring

def leftChart (r : ℝ := 1 / 4) (hr : 0 < r ∧ r ≤ 1 / 4 := by norm_num) : ℂ ≃ₜ ℂ :=
  affChart (-1 / 2) r hr.1

lemma leftChart_image {r : ℝ} {hr : 0 < r ∧ r ≤ 1 / 4} :
    leftChart r hr '' closedBall 0 1 = closedBall (-1 / 2) r :=
  affChart_image_closedBall _ _ _

lemma re_neg_of_mem_left {z : ℂ} {r : ℝ} (hr : 0 < r ∧ r ≤ 1 / 4)
    (h : z ∈ closedBall (-1 / 2 : ℂ) r) : z.re ≤ -1 / 4 := by
  have := re_le_of_mem_closedBall h
  norm_num at this ⊢; linarith [hr.2]

def chordDiagram (n : ℕ) (hn : n ≤ 1) (r : ℝ := 1 / 4) (hr : 0 < r ∧ r ≤ 1 / 4 := by norm_num) :
    PlanarDiagram where
  n := n
  chart := fun i => if (i : ℕ) = 0 then Homeomorph.refl ℂ else leftChart r hr
  chart_diffeo := fun i => by
    split_ifs; exacts [isOrientedDiffeo_refl, isOrientedDiffeo_affChart _ _ _]
  chart_zero := by simp
  inside := fun i => by
    simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    rw [leftChart_image]; exact closedBall_sub_ball (by norm_num; linarith [hr.2])
  disjoint := fun i j h => absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) h
  colour := fun i => if (i : ℕ) = 0 then 1 else 0
  marks := fun i => if (i : ℕ) = 0 then {Complex.I, -Complex.I} else ∅
  card_marks := fun i => by
    split_ifs
    · rw [Finset.card_pair I_ne_neg_I]
    · rfl
  marks_sub := fun i => by
    split_ifs
    · intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hz
      refine ⟨z, ?_, rfl⟩
      rcases hz with rfl | rfl <;> simp
    · simp
  curves := chordCurves
  interior := by
    rintro z ⟨hz, hne⟩
    rw [chordCurves_support] at hz
    obtain ⟨hre, him⟩ := hz
    have hlt : |z.im| < 1 := by
      refine lt_of_le_of_ne him fun h => hne ?_
      rcases abs_eq (zero_le_one' ℝ) |>.1 h with h1 | h1
      · refine ⟨(⟨0, zero_lt_one⟩, true), ?_⟩
        rw [chordCurves_endpoint, eq_I_mul_im hre, h1]; simp
      · refine ⟨(⟨0, zero_lt_one⟩, false), ?_⟩
        rw [chordCurves_endpoint, eq_I_mul_im hre, h1]; simp
    refine ⟨by rw [mem_ball_zero_iff, norm_of_re_eq_zero hre]; exact hlt, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro i hi
    simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, leftChart_image] at hi
    have := re_neg_of_mem_left hr hi
    rw [hre] at this; norm_num at this
  transversal := fun x i hx => by
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, ↓reduceIte, Homeomorph.refl_symm]
      rw [show (⇑(Homeomorph.refl ℂ)) = id from rfl, fderiv_id,
        show chordCurves.curve (Sum.inl x.1) = chordCurve from rfl,
        (hasDerivAt_chordCurve _).deriv, chordCurves_endpoint]
      split_ifs <;> simp
    · exfalso
      simp only [hi, ↓reduceIte] at hx
      have hx' := image_mono sphere_subset_closedBall hx
      rw [leftChart_image] at hx'
      have := re_neg_of_mem_left hr hx'
      rw [chordCurves_endpoint] at this
      split_ifs at this <;> norm_num at this
  ends := by
    refine ⟨fun x _ => ⟨0, ?_⟩, fun x _ y _ h => ?_, fun p ⟨i, hi⟩ => ?_⟩
    · simp only [Fin.val_zero, ↓reduceIte, chordCurves_endpoint]
      split_ifs <;> simp
    · obtain ⟨a, b⟩ := x
      obtain ⟨a', b'⟩ := y
      have ha : a = a' := Fin.ext (by
        have := a.isLt; have := a'.isLt; change _ < 1 at *; omega)
      subst ha
      rw [chordCurves_endpoint, chordCurves_endpoint] at h
      cases b <;> cases b' <;> simp_all [I_ne_neg_I, I_ne_neg_I.symm]
    · by_cases hi0 : (i : ℕ) = 0
      · simp only [hi0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨(⟨0, zero_lt_one⟩, true), trivial, by rw [chordCurves_endpoint]; rfl⟩
        · exact ⟨(⟨0, zero_lt_one⟩, false), trivial, by rw [chordCurves_endpoint]; rfl⟩
      · simp [hi0] at hi

def chordHoles (n : ℕ) (r : ℝ) : Set ℂ := ⋃ _ : Fin n, closedBall (-1 / 2 : ℂ) r

lemma re_of_mem_chordHoles {n : ℕ} {r : ℝ} {z : ℂ} (hr : 0 < r ∧ r ≤ 1 / 4)
    (h : z ∈ chordHoles n r) : z.re ≤ -1 / 4 := by
  obtain ⟨_, h⟩ := mem_iUnion.1 h; exact re_neg_of_mem_left hr h

lemma chordDiagram_complement (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) (z : ℂ) :
    z ∈ (chordDiagram n hn r hr).complement ↔ ‖z‖ < 1 ∧ z.re ≠ 0 ∧ z ∉ chordHoles n r := by
  have hs : (chordDiagram n hn r hr).curves.support = _ := chordCurves_support
  have hd : (⋃ i : Fin (chordDiagram n hn r hr).n, (chordDiagram n hn r hr).disc i.succ) =
      chordHoles n r := by
    refine iUnion_congr fun i => ?_
    show (if ((i.succ : Fin _) : ℕ) = 0 then Homeomorph.refl ℂ else leftChart r hr) ''
      closedBall 0 1 = _
    rw [if_neg (by simp), leftChart_image]
  simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, hd, hs, mem_ball_zero_iff,
    Set.mem_ofPred_eq, not_or, not_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => ?_, h3⟩
    exact h2 h (by rw [← norm_of_re_eq_zero h]; exact h1.le)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h => absurd h h2, h3⟩

lemma isOpen_re_lt : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
lemma isOpen_re_gt : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
lemma disjoint_re : Disjoint {z : ℂ | z.re < 0} {z : ℂ | 0 < z.re} :=
  Set.disjoint_left.2 fun x h1 h2 =>
    lt_irrefl _ ((show x.re < 0 from h1).trans (show 0 < x.re from h2))

lemma chordDiagram_sub (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    (chordDiagram n hn r hr).complement ⊆ {z : ℂ | z.re < 0} ∪ {z : ℂ | 0 < z.re} := fun z hz =>
  ((chordDiagram_complement n hn r hr z).1 hz).2.1.lt_or_gt

lemma chordDiagram_left (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    (chordDiagram n hn r hr).complement ∩ {z | z.re < 0} =
    (ball 0 1 ∩ {z : ℂ | z.re < 0}) \ chordHoles n r := by
  ext z
  simp only [mem_inter_iff, chordDiagram_complement, Set.mem_sdiff, mem_ball_zero_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, _, h3⟩, h4⟩ => ⟨⟨h1, h4⟩, h3⟩, fun ⟨⟨h1, h4⟩, h3⟩ => ⟨⟨h1, h4.ne, h3⟩, h4⟩⟩

lemma chordDiagram_right (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    (chordDiagram n hn r hr).complement ∩ {z | 0 < z.re} =
    ball 0 1 ∩ {z : ℂ | 0 < z.re} := by
  ext z
  simp only [mem_inter_iff, chordDiagram_complement, mem_ball_zero_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨h1, _, _⟩, h4⟩ => ⟨h1, h4⟩, fun ⟨h1, h4⟩ => ⟨⟨h1, h4.ne', fun h => ?_⟩, h4⟩⟩
  have := re_of_mem_chordHoles hr h; linarith

lemma chordLeft_isPreconnected (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    IsPreconnected ((ball 0 1 ∩ {z : ℂ | z.re < 0}) \ chordHoles n r) := by
  have hC := (convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt 0)
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · rw [chordHoles, iUnion_of_empty, sdiff_empty]; exact hC.isPreconnected
  · rw [chordHoles, iUnion_const]
    refine isPreconnected_diff_closedBall hC hr.1.le (by linarith [hr.2] : r < 3 / 8)
      fun z hz => ⟨closedBall_sub_ball (by norm_num) hz, ?_⟩
    have := re_le_of_mem_closedBall hz
    show z.re < 0
    norm_num at this; linarith

lemma chord_component_left {n : ℕ} {hn : n ≤ 1} {r : ℝ} {hr : 0 < r ∧ r ≤ 1 / 4} {x : ℂ}
    (hx : x ∈ (chordDiagram n hn r hr).complement) (hx' : x.re < 0) :
    connectedComponentIn (chordDiagram n hn r hr).complement x =
      (ball 0 1 ∩ {z : ℂ | z.re < 0}) \ chordHoles n r := by
  rw [← chordDiagram_left]
  exact connectedComponentIn_eq_inter (chordDiagram_sub n hn r hr) isOpen_re_lt isOpen_re_gt
    disjoint_re (by rw [chordDiagram_left]; exact chordLeft_isPreconnected n hn r hr) ⟨hx, hx'⟩

lemma chord_component_right {n : ℕ} {hn : n ≤ 1} {r : ℝ} {hr : 0 < r ∧ r ≤ 1 / 4} {x : ℂ}
    (hx : x ∈ (chordDiagram n hn r hr).complement) (hx' : 0 < x.re) :
    connectedComponentIn (chordDiagram n hn r hr).complement x = ball 0 1 ∩ {z : ℂ | 0 < z.re} := by
  rw [← chordDiagram_right]
  exact connectedComponentIn_eq_inter ((chordDiagram_sub n hn r hr).trans (union_comm _ _).le)
    isOpen_re_gt isOpen_re_lt disjoint_re.symm
    (by rw [chordDiagram_right]; exact ((convex_ball 0 1).inter
      (convex_halfSpace_re_gt 0)).isPreconnected) ⟨hx, hx'⟩

def leftArc : Set ℂ := sphere 0 1 ∩ {z : ℂ | z.re < 0}

lemma leftArc_isPreconnected : IsPreconnected leftArc := by
  have e : leftArc = (fun z : ℂ => z / (‖z‖ : ℂ)) '' {z : ℂ | z.re < 0} := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_sphere_zero_iff_norm] at h1
      exact ⟨w, h2, by simp [h1]⟩
    · rintro ⟨z, hz, rfl⟩
      have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
        rw [h] at hz; simp at hz
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg
          (norm_nonneg _), div_self hz0]
      · show (z / (‖z‖ : ℂ)).re < 0
        rw [Complex.div_ofReal_re]
        exact div_neg_of_neg_of_pos hz (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0))
  rw [e]
  refine (convex_halfSpace_re_lt 0).isPreconnected.image _ fun z hz => ?_
  have hz0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by
    rw [h] at hz; simp at hz)
  exact (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    hz0).continuousWithinAt

lemma leftArc_sub_closure (n : ℕ) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    leftArc ⊆ closure ((ball 0 1 ∩ {z : ℂ | z.re < 0}) \ chordHoles n r) := by
  rintro z ⟨h1, h2⟩
  rw [mem_sphere_zero_iff_norm] at h1
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min (ε / 2) (1 / 16)
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ 1 / 16 := min_le_right _ _
  have hsε : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hb : ‖((1 - s : ℝ) : ℂ) * z‖ = 1 - s := by
    rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨((1 - s : ℝ) : ℂ) * z, ⟨⟨?_, ?_⟩, fun h => ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, hb]; linarith
  · show (((1 - s : ℝ) : ℂ) * z).re < 0
    rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg (by linarith) h2
  · obtain ⟨_, h⟩ := mem_iUnion.1 h
    rw [mem_closedBall, dist_eq_norm] at h
    have := norm_sub_norm_le (((1 - s : ℝ) : ℂ) * z) (-1 / 2)
    rw [hb] at this
    norm_num at this h
    linarith [hr.2]
  · rw [dist_eq_norm, show z - ((1 - s : ℝ) : ℂ) * z = (s : ℂ) * z by push_cast; ring, norm_mul,
      h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact hsε

lemma mem_chord_complement_left (n : ℕ) (hn : n ≤ 1) (r : ℝ) (hr : 0 < r ∧ r ≤ 1 / 4) :
    (-7 / 8 : ℂ) ∈ (chordDiagram n hn r hr).complement := by
  rw [chordDiagram_complement]
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  obtain ⟨_, h⟩ := mem_iUnion.1 h
  rw [mem_closedBall, dist_eq_norm] at h
  norm_num at h
  linarith [hr.2]

def chordTangle (n : ℕ) (hn : n ≤ 1) (r : ℝ := 1 / 4) (hr : 0 < r ∧ r ≤ 1 / 4 := by norm_num) :
    PlanarTangle where
  diagram := chordDiagram n hn r hr
  black := ball 0 1 ∩ {z : ℂ | 0 < z.re}
  black_sub := by rw [← chordDiagram_right n hn r hr]; exact inter_subset_left
  black_union := fun x hx => by
    have hx' : x ∈ (chordDiagram n hn r hr).complement := by
      rw [← chordDiagram_right n hn r hr] at hx; exact hx.1
    rw [chord_component_right hx' hx.2]
  alternate := by
    intro x hx y hy hne _
    rcases chordDiagram_sub n hn r hr hx with hx' | hx' <;>
      rcases chordDiagram_sub n hn r hr hy with hy' | hy'
    · exact absurd ((chord_component_left hx hx').trans (chord_component_left hy hy').symm) hne
    · exact iff_of_false (fun h => disjoint_re.le_bot ⟨hx', h.2⟩)
        (not_not.2 ⟨((chordDiagram_complement n hn r hr y).1 hy).1 |> mem_ball_zero_iff.2, hy'⟩)
    · exact iff_of_true ⟨((chordDiagram_complement n hn r hr x).1 hx).1 |> mem_ball_zero_iff.2, hx'⟩
        fun h => disjoint_re.le_bot ⟨hy', h.2⟩
    · exact absurd ((chord_component_right hx hx').trans (chord_component_right hy hy').symm) hne
  star := fun i => if (i : ℕ) = 0 then leftArc else ∅
  star_zero := fun i h => by
    split_ifs with hi
    · simp [chordDiagram, hi] at h
    · rfl
  star_spec := fun i h => by
    have hi : (i : ℕ) = 0 := by
      by_contra hi; simp [chordDiagram, hi] at h
    have hc : (chordDiagram n hn r hr).chart i = Homeomorph.refl ℂ := by simp [chordDiagram, hi]
    have hm : (chordDiagram n hn r hr).marks i = {Complex.I, -Complex.I} := by
      simp [chordDiagram, hi]
    have hsph : ⇑(Homeomorph.refl ℂ) '' sphere (0 : ℂ) 1 = sphere 0 1 := by ext; simp
    simp only [hi, ↓reduceIte, hc, hm, hsph]
    have hA : sphere (0 : ℂ) 1 \ ↑({Complex.I, -Complex.I} : Finset ℂ) ⊆
        {z : ℂ | z.re < 0} ∪ {z : ℂ | 0 < z.re} := by
      rintro w ⟨hw, hz⟩
      refine (show w.re ≠ 0 from fun h0 => hz ?_).lt_or_gt
      rw [mem_sphere_zero_iff_norm, norm_of_re_eq_zero h0] at hw
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      rcases abs_eq (zero_le_one' ℝ) |>.1 hw with h1 | h1
      · left; rw [eq_I_mul_im h0, h1]; simp
      · right; rw [eq_I_mul_im h0, h1]; simp
    have hAU : (sphere (0 : ℂ) 1 \ ↑({Complex.I, -Complex.I} : Finset ℂ)) ∩ {z : ℂ | z.re < 0} =
        leftArc := by
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff, leftArc]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        rintro (rfl | rfl) <;> simp at h2
    have hm1 : (-1 : ℂ) ∈ leftArc := ⟨by simp, by norm_num⟩
    refine ⟨⟨-1, ⟨by simp, ?_⟩, ?_⟩, -7 / 8, ⟨mem_chord_complement_left n hn r hr,
      fun h => by have := h.2; norm_num at this⟩, ?_⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or]
      exact ⟨fun h => by have := congrArg Complex.re h; norm_num at this,
        fun h => by have := congrArg Complex.re h; norm_num at this⟩
    · rw [connectedComponentIn_eq_inter hA isOpen_re_lt isOpen_re_gt disjoint_re
        (by rw [hAU]; exact leftArc_isPreconnected) (by rw [hAU]; exact hm1), hAU]
    · rw [chord_component_left (mem_chord_complement_left n hn r hr) (by norm_num)]
      exact leftArc_sub_closure n r hr

lemma not_isBlackAt_zero_chordTangle (n : ℕ) (hn : n ≤ 1) : ¬(chordTangle n hn).IsBlackAt 0 := by
  unfold PlanarTangle.IsBlackAt
  rw [if_pos rfl]
  rintro ⟨r, hr, h⟩
  have hmax : max r 0 < 1 := max_lt hr zero_lt_one
  have ht0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
  have hn' : ‖(-((max r 0 + 1) / 2 : ℝ) : ℂ)‖ = (max r 0 + 1) / 2 := by
    rw [norm_neg, Complex.norm_of_nonneg ht0]
  have := h (show -(((max r 0 + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} from
    ⟨by rw [hn']; linarith [le_max_left r 0], by rw [hn']; linarith⟩)
  have h2 := this.2
  simp only [Set.mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re] at h2
  linarith

lemma not_isBlackAt_one_chordTangle {r : ℝ} {hr : 0 < r ∧ r ≤ 1 / 4} :
    ¬(chordTangle 1 le_rfl r hr).IsBlackAt 1 := by
  unfold PlanarTangle.IsBlackAt
  split_ifs with h0
  · rw [Fin.one_eq_zero_iff] at h0; exact absurd h0 (by decide : ¬(2 : ℕ) = 1)
  rintro ⟨ρ, hρ, h⟩
  have hm : 1 < min ρ 2 := lt_min hρ (by norm_num)
  have hw : ‖(((1 + min ρ 2) / 2 : ℝ) : ℂ)‖ = (1 + min ρ 2) / 2 :=
    Complex.norm_of_nonneg (by linarith)
  have := h ⟨_, ⟨by rw [hw]; linarith, by rw [hw]; linarith [min_le_left ρ 2]⟩, rfl⟩
  have h2 := this.2
  change 0 < ((-1 / 2 : ℂ) + r • (((1 + min ρ 2) / 2 : ℝ) : ℂ)).re at h2
  simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  norm_num at h2
  nlinarith [min_le_right ρ 2, hr.1, hr.2]

lemma toIcoMod_pi_div_two : toIcoMod Real.two_pi_pos 0 (Real.pi / 2) = Real.pi / 2 :=
  (toIcoMod_eq_self _).2 ⟨by positivity, by linarith [Real.pi_pos]⟩

lemma toIcoMod_neg_pi_div_two :
    toIcoMod Real.two_pi_pos 0 (-(Real.pi / 2)) = 3 * Real.pi / 2 := by
  rw [← toIcoMod_add_right, (toIcoMod_eq_self _).2 ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩]
  ring

lemma arg_I_div : toIcoMod Real.two_pi_pos 0 ((-1 : ℂ) / Complex.I).arg = Real.pi / 2 := by
  rw [show (-1 : ℂ) / Complex.I = Complex.I by rw [Complex.div_I]; ring, Complex.arg_I,
    toIcoMod_pi_div_two]

lemma arg_neg_I_div :
    toIcoMod Real.two_pi_pos 0 ((-1 : ℂ) / -Complex.I).arg = 3 * Real.pi / 2 := by
  rw [show (-1 : ℂ) / -Complex.I = -Complex.I by rw [neg_div_neg_eq, one_div, Complex.inv_I],
    Complex.arg_neg_I, toIcoMod_neg_pi_div_two]

lemma chordTangle_joins (n : ℕ) (hn : n ≤ 1) : (chordTangle n hn).Joins 0 0 0 1 := by
  refine ⟨⟨0, zero_lt_one⟩, true, ⟨?_, -1, ?_, ?_⟩, ⟨?_, -1, ?_, ?_⟩⟩
  all_goals simp only [chordTangle, chordDiagram, Fin.val_zero, ↓reduceIte, chordCurves_endpoint,
    Bool.not_true, Bool.false_eq_true, Homeomorph.refl_symm, Homeomorph.refl_apply, id, leftArc]
  · simp
  · exact ⟨by simp, by norm_num⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact lt_irrefl _
    · rw [arg_I_div, arg_neg_I_div]; intro h; linarith [Real.pi_pos]
  · simp
  · exact ⟨by simp, by norm_num⟩
  · rw [Finset.card_eq_one]
    refine ⟨Complex.I, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd h (lt_irrefl _)
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rw [arg_I_div, arg_neg_I_div]; linarith [Real.pi_pos]

end HadamardSanity

open HadamardSanity in
theorem exists_isSigmaTangle_zero : ∃ T : PlanarTangle, T.IsSigmaTangle 0 := by
  refine ⟨chordTangle 1 le_rfl, rfl, rfl, rfl, fun _ => chordTangle_joins 1 le_rfl,
    fun i j hj => ⟨?_, fun hi => ?_, fun _ h => absurd h (lt_irrefl 0), fun hi => ?_⟩⟩
  · obtain rfl : j = 1 := Fin.ext hj
    have h1 : (chordTangle 1 le_rfl).diagram.colour 1 = 0 := rfl
    rw [PlanarTangle.discColour, h1]
    have h2 := not_isBlackAt_one_chordTangle (r := 1 / 4) (hr := by norm_num)
    simp only [Colour.ofNat, h2, decide_false]
  · have := i.isLt; change (i : ℕ) < 2 at this; omega
  · have := i.isLt; change (i : ℕ) < 2 at this; omega

end PlanarAlgebra
