/-
Tests for the linearised Kapustin–Witten equations on the half-space.
-/
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Gauge.NahmPole.Linearisation
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Published3.Gauge.HalfSpaceLinearization
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Tests for the linearised equations on the half-space

* The operator is `KapustinWitten.linearization` for the half-space as a manifold.
* The Kapustin–Witten equations at `(A + a, φ + ϕ)` are those at `(A, φ)` plus `L (a, ϕ)` plus terms
  that are quadratic in the values of `(a, ϕ)`.
* At the Nahm pole `L (y^λ a, y^λ ϕ) = 0` is the indicial equation, in its two blocks.
* The derivative of the Nahm pole in `y` is a solution, the pole itself is none.  Only the values of
  the forms above the boundary matter.
-/

namespace Published3.KapustinWitten
namespace HalfSpaceLinearizationSanity

open _root_.KapustinWitten
open scoped Matrix.Norms.Frobenius Topology ContDiff

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Property: for fields on the half-space as a manifold the operator is the linearisation of the
Kapustin–Witten equations in the standard chart. -/
theorem halfSpaceLinearization_eq {G : Submonoid 𝔸} (F : Fields (HalfSpace.bundle G))
    (i : (HalfSpace.bundle G).ι) (a ϕ : Coord → Fin 4 → 𝔸) {z : Coord} (hz : 0 < z 3) :
    halfSpaceLinearization (F.connectionIn HalfSpace.chart i) (F.higgsIn HalfSpace.chart i) a ϕ z =
      linearization HalfSpace.metric F HalfSpace.chart i z (jet a z, jet ϕ z) := by
  simp only [halfSpaceLinearization, linearization, HalfSpace.gram_chart hz.le,
    HalfSpace.divCoeff_chart hz.le]

/-- Property: the linearisation at the Nahm pole is that at the model solution on the half-space. -/
theorem nahmPoleLinearization_eq {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (i : (HalfSpace.bundle G).ι)
    (a ϕ : Coord → Fin 4 → 𝔸) {z : Coord} (hz : 0 < z 3) :
    nahmPoleLinearization t a ϕ z =
      linearization HalfSpace.metric (HalfSpace.poleFields t ht) HalfSpace.chart i z
        (jet a z, jet ϕ z) := by
  rw [← halfSpaceLinearization_eq _ i a ϕ hz, HalfSpace.connectionIn_poleFields]
  have h : nahmPole t (fun _ => 1) z = (HalfSpace.poleFields t ht).higgsIn HalfSpace.chart i z := by
    funext μ
    rw [HalfSpace.higgsIn_poleFields hz]
    simp [nahmPole, Matrix.one_apply]
  simp only [nahmPoleLinearization, halfSpaceLinearization, h]

/-- The jet of a sum. -/
theorem jet_add {f g : Coord → Fin 4 → 𝔸} {z : Coord} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : jet (f + g) z = jet f z + jet g z := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h := fderiv_add (differentiableAt_pi.1 hf ν) (differentiableAt_pi.1 hg ν)
  exact DFunLike.congr_fun h (Pi.single μ 1)

/-- Property: the equations at `(A + a, φ + ϕ)` are those at `(A, φ)`, plus `L (a, ϕ)`, plus a
remainder that is quadratic in the values of `(a, ϕ)`. -/
theorem jetEquations_add {A φ a ϕ : Coord → Fin 4 → 𝔸} {z : Coord} (hA : DifferentiableAt ℝ A z)
    (hφ : DifferentiableAt ℝ φ z) (ha : DifferentiableAt ℝ a z) (hϕ : DifferentiableAt ℝ ϕ z) :
    jetEquations 1 0 (jet (A + a) z) (jet (φ + ϕ) z) =
      jetEquations 1 0 (jet A z) (jet φ z) +
        ((halfSpaceLinearization A φ a ϕ z).1, (halfSpaceLinearization A φ a ϕ z).2.1) +
        jetEquations 1 0 (a z, 0) (ϕ z, 0) := by
  rw [jet_add hA ha, jet_add hφ hϕ]
  have e : ∀ f : Coord → Fin 4 → 𝔸, f z = (jet f z).1 := fun f => rfl
  rw [halfSpaceLinearization, e A, e φ, e a, e ϕ]
  generalize jet A z = A
  generalize jet φ z = φ
  generalize jet a z = a
  generalize jet ϕ z = ϕ
  refine Prod.ext (funext₂ fun μ ν => ?_) ?_
  · simp only [jetEquations, jetLinearization, starTwo, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.zero_apply, mul_add, add_mul, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, smul_zero, Finset.sum_const_zero]
    abel
  · simp only [jetEquations, jetLinearization, divergence, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.zero_apply, mul_add, add_mul, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, smul_zero, Finset.sum_const_zero, zero_smul]
    abel

/-- The first component of the linearisation is a two-form. -/
theorem linearization_skew (A φ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) (μ ν : Fin 4) :
    (jetLinearization 1 0 A φ j).1 μ ν = -(jetLinearization 1 0 A φ j).1 ν μ := by
  have h1 := (KapustinWitten.Sanity.linearization_eq 1 0 (A, 0) (φ, 0) j μ ν).1
  have h2 := (KapustinWitten.Sanity.linearization_eq 1 0 (A, 0) (φ, 0) j ν μ).1
  rw [(KapustinWitten.Sanity.equations_skew 1 0 ((A, 0) + j.1) ((φ, 0) + j.2)).1 μ ν,
    (KapustinWitten.Sanity.equations_skew 1 0 ((A, 0) - j.1) ((φ, 0) - j.2)).1 μ ν,
    neg_sub_neg, ← neg_sub, h2, ← smul_neg] at h1
  exact (smul_right_injective 𝔸 (two_ne_zero' ℝ) h1).symm

/-- The linearisation vanishes if and only if eight of its components do. -/
theorem linearization_eq_zero_iff (A φ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization 1 0 A φ j = 0 ↔
      ((jetLinearization 1 0 A φ j).1 0 3 = 0 ∧ (jetLinearization 1 0 A φ j).1 1 3 = 0 ∧
        (jetLinearization 1 0 A φ j).1 2 3 = 0 ∧ (jetLinearization 1 0 A φ j).2.1 = 0) ∧
      (jetLinearization 1 0 A φ j).1 1 2 = 0 ∧ (jetLinearization 1 0 A φ j).1 2 0 = 0 ∧
        (jetLinearization 1 0 A φ j).1 0 1 = 0 ∧ (jetLinearization 1 0 A φ j).2.2 = 0 := by
  have hs := linearization_skew A φ j
  refine ⟨fun h => by simp [h], fun ⟨⟨h03, h13, h23, h1⟩, h12, h20, h01, h2⟩ => ?_⟩
  have hd : ∀ μ, (jetLinearization 1 0 A φ j).1 μ μ = 0 := fun μ => by
    have h := hs μ μ
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
    exact (smul_eq_zero.1 h).resolve_left two_ne_zero
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext h1 h2)
  fin_cases μ <;> fin_cases ν
  exacts [hd 0, h01, by rw [hs]; exact neg_eq_zero.2 h20, h03,
    by rw [hs]; exact neg_eq_zero.2 h01, hd 1, h12, h13,
    h20, by rw [hs]; exact neg_eq_zero.2 h12, hd 2, h23,
    by rw [hs]; exact neg_eq_zero.2 h03, by rw [hs]; exact neg_eq_zero.2 h13,
    by rw [hs]; exact neg_eq_zero.2 h23, hd 3]

/-- The jet of `y^λ a`. -/
theorem jet_rpow (l : ℝ) (a : Fin 4 → 𝔸) {z : Coord} (hz : 0 < z 3) :
    jet (fun w => w 3 ^ l • a) z =
      (z 3 ^ l • a, fun μ ν => if μ = 3 then (z 3 ^ l * (z 3)⁻¹ * l) • a ν else 0) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h : HasFDerivAt (fun w : Coord => w 3 ^ l • a ν)
      (((l * z 3 ^ (l - 1)) • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)).smulRight (a ν)) z :=
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).comp_hasFDerivAt z
      (hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) z)).smul_const _
  simp only [jet]
  rw [show (fun v : Coord => (v 3 ^ l • a) ν) = fun v => v 3 ^ l • a ν from rfl, h.fderiv]
  by_cases hμ : μ = 3
  · subst hμ
    simp [Real.rpow_sub_one hz.ne', div_eq_mul_inv]
    congr 1
    ring
  · simp [hμ]

/-- The components of the Nahm pole. -/
theorem nahmPole_apply (t : Fin 3 → 𝔸) (z : Coord) :
    nahmPole t (fun _ => 1) z = ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0] := by
  funext μ
  fin_cases μ <;> simp [nahmPole, Fin.snoc, Fin.castLT, Matrix.one_apply]

/-- Property: at the Nahm pole the pair `(y^λ a, y^λ ϕ)` solves the linearised equations at a point
if and only if it solves the indicial equations, one block for `(a₀, a₁, a₂, ϕ_y)` and one for
`(ϕ₀, ϕ₁, ϕ₂, a_y)`. -/
theorem nahmPoleLinearization_rpow_eq_zero_iff (t : Fin 3 → 𝔸) (l : ℝ) (a ϕ : Fin 4 → 𝔸) {z : Coord}
    (hz : 0 < z 3) :
    nahmPoleLinearization t (fun w => w 3 ^ l • a) (fun w => w 3 ^ l • ϕ) z = 0 ↔
      (l • a 0 + ⁅t 0, ϕ 3⁆ - (⁅t 1, a 2⁆ - ⁅t 2, a 1⁆) = 0 ∧
        l • a 1 + ⁅t 1, ϕ 3⁆ - (⁅t 2, a 0⁆ - ⁅t 0, a 2⁆) = 0 ∧
        l • a 2 + ⁅t 2, ϕ 3⁆ - (⁅t 0, a 1⁆ - ⁅t 1, a 0⁆) = 0 ∧
        l • ϕ 3 - (⁅t 0, a 0⁆ + ⁅t 1, a 1⁆ + ⁅t 2, a 2⁆) = 0) ∧
      l • ϕ 0 - ⁅t 0, a 3⁆ + (⁅t 1, ϕ 2⁆ - ⁅t 2, ϕ 1⁆) = 0 ∧
        l • ϕ 1 - ⁅t 1, a 3⁆ + (⁅t 2, ϕ 0⁆ - ⁅t 0, ϕ 2⁆) = 0 ∧
        l • ϕ 2 - ⁅t 2, a 3⁆ + (⁅t 0, ϕ 1⁆ - ⁅t 1, ϕ 0⁆) = 0 ∧
        l • a 3 + (⁅t 0, ϕ 0⁆ + ⁅t 1, ϕ 1⁆ + ⁅t 2, ϕ 2⁆) = 0 := by
  have hs : z 3 ^ l * (z 3)⁻¹ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hz l).ne' (inv_ne_zero hz.ne')
  have key : ∀ X Y : 𝔸,
      X = (z 3 ^ l * (z 3)⁻¹) • Y ∨ X = -((z 3 ^ l * (z 3)⁻¹) • Y) → (X = 0 ↔ Y = 0) := by
    rintro X Y (rfl | rfl) <;> simp [hs]
  rw [nahmPoleLinearization, halfSpaceLinearization, jet_rpow l a hz, jet_rpow l ϕ hz,
    nahmPole_apply, linearization_eq_zero_iff]
  generalize z 3 ^ l = s at *
  generalize (z 3)⁻¹ = r at *
  refine and_congr (and_congr (key _ _ (Or.inr ?_)) (and_congr (key _ _ (Or.inr ?_))
    (and_congr (key _ _ (Or.inr ?_)) (key _ _ (Or.inl ?_)))))
    (and_congr (key _ _ (Or.inr ?_)) (and_congr (key _ _ (Or.inr ?_))
    (and_congr (key _ _ (Or.inr ?_)) (key _ _ (Or.inr ?_)))))
  all_goals
    simp [jetLinearization, divergence, KapustinWitten.Sanity.starTwo_one_apply,
      KapustinWitten.Sanity.leviCivita_eq, Fin.sum_univ_four, Ring.lie_def, Matrix.one_apply]
    norm_num
    module

/-- Example: the derivative of the Nahm pole under translations in `y`, up to its sign
`∑ tₐ dxᵃ / y²`, is a solution. -/
theorem isLinearizedSolution_translation {t : Fin 3 → 𝔸} (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsLinearizedSolution 0 (nahmPole t fun _ => 1) 0
      (fun z => z 3 ^ (-2 : ℝ) • ![t 0, t 1, t 2, 0]) := by
  refine ⟨contDiffOn_const, ?_, fun z hz => ?_⟩
  · exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.rpow_const_of_ne
      fun z hz => (ne_of_gt hz)).smul contDiffOn_const
  · have h := (nahmPoleLinearization_rpow_eq_zero_iff t (-2) 0 ![t 0, t 1, t 2, 0] hz).2
    have e : (fun w : Coord => w 3 ^ (-2 : ℝ) • (0 : Fin 4 → 𝔸)) = 0 := by
      funext w
      simp
    rw [e] at h
    have h0' : t 1 * t 0 - t 0 * t 1 = -t 2 := by rw [← h0, neg_sub]
    have h1' : t 2 * t 1 - t 1 * t 2 = -t 0 := by rw [← h1, neg_sub]
    have h2' : t 0 * t 2 - t 2 * t 0 = -t 1 := by rw [← h2, neg_sub]
    refine h ⟨by simp [Ring.lie_def], ?_⟩
    simp [Ring.lie_def, h0, h1, h2, h0', h1', h2', two_smul]

/-- Non-example: the Nahm pole itself does not solve the equations linearised at it. -/
theorem not_isLinearizedSolution_nahmPole {t : Fin 3 → 𝔸} (h1 : t 1 * t 2 - t 2 * t 1 = t 0)
    (ht : t 0 ≠ 0) :
    ¬ IsLinearizedSolution 0 (nahmPole t fun _ => 1) 0
      (fun z => z 3 ^ (-1 : ℝ) • ![t 0, t 1, t 2, 0]) := by
  rintro ⟨-, -, h⟩
  have h' := (nahmPoleLinearization_rpow_eq_zero_iff t (-1) 0 ![t 0, t 1, t 2, 0]
    (z := fun _ => 1) one_pos).1
  have e : (fun w : Coord => w 3 ^ (-1 : ℝ) • (0 : Fin 4 → 𝔸)) = 0 := by
    funext w
    simp
  rw [e] at h'
  have h0 := (h' (h _ one_pos)).2.1
  have h1' : t 2 * t 1 - t 1 * t 2 = -t 0 := by rw [← h1, neg_sub]
  simp [Ring.lie_def, h1, h1'] at h0
  exact ht h0

/-- Value: for real-valued forms the two scalars of `L (a, ϕ)` are the divergences of `ϕ` and `-a`;
at `ϕ = y dy` they are `1` and `0`. -/
theorem halfSpaceLinearization_value (A φ : Coord → Fin 4 → ℝ) (z : Coord) :
    (halfSpaceLinearization A φ 0 (fun w => ![0, 0, 0, w 3]) z).2 = (1, 0) := by
  have h : fderiv ℝ (fun v : Coord => v 3) z = ContinuousLinearMap.proj 3 :=
    (hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) z).fderiv
  simp [halfSpaceLinearization, jetLinearization, jet, divergence, Fin.sum_univ_four, h,
    Matrix.one_apply, mul_comm]

/-- Value: at height one, for the triple `(X, 0, 0)` and the constant one-form `a = Y dx⁰`, the
first scalar is `[Y, X]`. -/
theorem nahmPoleLinearization_value (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    (nahmPoleLinearization ![X, 0, 0] (fun _ => ![Y, 0, 0, 0]) 0 fun _ => 1).2.1 =
      Y * X - X * Y := by
  simp [nahmPoleLinearization, halfSpaceLinearization, jetLinearization, jet, nahmPole_apply,
    divergence, Fin.sum_univ_four, Matrix.one_apply]

/-- Value: for the constant fields `A = X dx⁰`, `φ = Y dx⁰` and forms `a = Z dx⁰`, `ϕ = W dx⁰` the
first scalar is `[X, W] + [Z, Y]` everywhere. -/
theorem halfSpaceLinearization_const (X Y Z W : Matrix (Fin 2) (Fin 2) ℝ) (z : Coord) :
    (halfSpaceLinearization (fun _ => ![X, 0, 0, 0]) (fun _ => ![Y, 0, 0, 0])
      (fun _ => ![Z, 0, 0, 0]) (fun _ => ![W, 0, 0, 0]) z).2.1 =
        X * W - W * X + (Z * Y - Y * Z) := by
  simp [halfSpaceLinearization, jetLinearization, jet, divergence, Fin.sum_univ_four,
    Matrix.one_apply]

/-- Property: only the values of the two forms above the boundary matter. -/
theorem isLinearizedSolution_congr (A φ a ϕ a' ϕ' : Coord → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ z : Coord, 0 < z 3 → a' z = a z ∧ ϕ' z = ϕ z) (hs : IsLinearizedSolution A φ a ϕ) :
    IsLinearizedSolution A φ a' ϕ' := by
  have hj : ∀ f g : Coord → Fin 4 → Matrix (Fin 2) (Fin 2) ℝ, (∀ z : Coord, 0 < z 3 → f z = g z) →
      ∀ z : Coord, 0 < z 3 → jet f z = jet g z := fun f g hfg z hz => by
    refine Prod.ext (hfg z hz) (funext₂ fun μ ν => ?_)
    have he : (fun w => f w ν) =ᶠ[𝓝 z] fun w => g w ν := Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz) fun w hw =>
        congrFun (hfg w hw) ν
    exact DFunLike.congr_fun he.fderiv_eq _
  refine ⟨hs.1.congr fun z hz => (h z hz).1, hs.2.1.congr fun z hz => (h z hz).2, fun z hz => ?_⟩
  rw [← hs.2.2 z hz, halfSpaceLinearization, hj a' a (fun w hw => (h w hw).1) z hz,
    hj ϕ' ϕ (fun w hw => (h w hw).2) z hz, halfSpaceLinearization]

/-- Non-example: the real one-form `y dy` has a derivative with `da = 0` but does not satisfy the
gauge condition. -/
theorem not_isLinearizedSolution_gauge :
    ¬ IsLinearizedSolution (𝔸 := ℝ) 0 0 (fun w => ![0, 0, 0, w 3]) 0 := by
  rintro ⟨-, -, h⟩
  have h' := congrArg (fun v : Target ℝ => v.2.2) (h (fun _ => 1) one_pos)
  have h3 : fderiv ℝ (fun v : Coord => v 3) (fun _ => 1) = ContinuousLinearMap.proj 3 :=
    (hasFDerivAt_apply (𝕜 := ℝ) (i := (3 : Fin 4)) _).fderiv
  simp [halfSpaceLinearization, jetLinearization, jet, divergence, Fin.sum_univ_four, h3,
    Matrix.one_apply] at h'

end HalfSpaceLinearizationSanity
end Published3.KapustinWitten
