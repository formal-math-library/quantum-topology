/-
Tests for the boundary term of the Weitzenböck formula.
-/
import Canon.Lemmas.Links2.HalfSpaceDerivative
import Canon.Lemmas.Links2.WeitzenboeckFlux
import Canon.Published2.Isotropy
import Canon.Published2.WeitzenboeckFlux

/-!
# Tests for the boundary term of the Weitzenböck formula

The formula of Matsushima and Murakami is proved at a point: the divergence of the flux is the sum
of the mixed terms.  The flux is invariant under rotations, and it is computed for forms with values
in a line.
-/

noncomputable section

namespace Published2.WeitzenboeckFluxSanity

open HalfSpaceDerivative Hyperbolic Isotropy Matrix UpperHalfSpace WeitzenboeckFlux
open scoped MatrixGroups

/-- An infinitesimal translation is a Hermitian matrix. -/
theorem conjTranspose_infinitesimalTranslation (v : ℂ × ℝ) :
    (infinitesimalTranslation v)ᴴ = infinitesimalTranslation v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infinitesimalTranslation]

/-- Property. The point `(0, 1)` moves with the velocity `v` under every curve of matrices that
leaves the identity in the direction of the infinitesimal translation. -/
theorem hasDerivAt_moebius (A : ℝ → SL(2, ℂ)) (v : ℂ × ℝ) (h0 : A 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (infinitesimalTranslation v i j) 0) :
    HasDerivAt (fun s => ((moebius (A s) basePoint).z, (moebius (A s) basePoint).t)) v 0 := by
  have hc (i j : Fin 2) : HasDerivAt (fun s => (starRingEnd ℂ) (A s i j))
      ((starRingEnd ℂ) (infinitesimalTranslation v i j)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hA i j)
  have hn (i j : Fin 2) : HasDerivAt (fun s => Complex.normSq (A s i j))
      (infinitesimalTranslation v i j * (starRingEnd ℂ) (A 0 i j) +
        A 0 i j * (starRingEnd ℂ) (infinitesimalTranslation v i j)).re 0 := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hA i j).mul (hc i j))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [Complex.mul_conj]
  have hN := (hn 1 1).add (hn 1 0)
  have hz := (((hA 0 1).mul (hc 1 1)).add ((hA 0 0).mul (hc 1 0))).div hN.ofReal_comp (by simp [h0])
  have ht := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hN (by simp [h0])
  refine ((hz.prodMk ht).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  · refine Prod.ext ?_ ?_
    · simp [h0, infinitesimalTranslation, map_ofNat]
    · simp [h0, infinitesimalTranslation, map_ofNat]
  · have h1 (g : SL(2, ℂ)) : (moebius g basePoint).z =
        ((g 0 0 * 0 + g 0 1) * (starRingEnd ℂ) (g 1 0 * 0 + g 1 1) +
          g 0 0 * (starRingEnd ℂ) (g 1 0) * ((1 : ℝ) : ℂ) ^ 2) /
            ((Complex.normSq (g 1 0 * 0 + g 1 1) + Complex.normSq (g 1 0) * 1 ^ 2 : ℝ) : ℂ) := rfl
    have h2 (g : SL(2, ℂ)) : (moebius g basePoint).t =
        1 / (Complex.normSq (g 1 0 * 0 + g 1 1) + Complex.normSq (g 1 0) * 1 ^ 2) := rfl
    simp [h1, h2]

/-- Property. The formula of Matsushima and Murakami at a point: `a i` is the covariant derivative
of the form `ω` in the direction of the basis vector `i`, and the last sum is the divergence of the
flux. -/
theorem weitzenboeck (ω : ℂ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (a : Fin 3 → ℂ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ → ℝ)
    (hN : ∀ A, N A = (A * Aᴴ).trace.re)
    (T : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ i A, T i A = ⁅infinitesimalTranslation (basis i), A⁆) :
    (∑ i, ∑ j, N (a i (basis j) - a j (basis i) + (T i (ω (basis j)) - T j (ω (basis i))))) / 2 +
        N (∑ i, a i (basis i) - ∑ i, T i (ω (basis i))) =
      (∑ i, ∑ j, N (a i (basis j) - a j (basis i))) / 2 + N (∑ i, a i (basis i)) +
        ((∑ i, ∑ j, N (T i (ω (basis j)) - T j (ω (basis i)))) / 2 + N (∑ i, T i (ω (basis i)))) +
        ∑ i, (flux (ω + a i) (basis i) - flux ω (basis i) - flux (a i) (basis i)) := by
  obtain rfl : N = fun A => traceForm A A := funext hN
  obtain rfl : T = fun i A => bracketMap (infinitesimalTranslation (basis i)) A :=
    funext fun i => funext (hT i)
  exact mixed_terms traceForm traceForm_comm
    (fun i => bracketMap (infinitesimalTranslation (basis i)))
    (fun i => traceForm_bracketMap (conjTranspose_infinitesimalTranslation _))
    (fun j => ω (basis j))
    (fun i j => a i (basis j))
    (fun i w => ∑ j, traceForm (w j) (bracketMap (infinitesimalTranslation (basis i)) (w j)) -
      2 * ∑ j, traceForm (w i) (bracketMap (infinitesimalTranslation (basis j)) (w j)))
    fun _ _ => rfl

/-- Value. The vertical infinitesimal translation multiplies the upper matrix unit by `1`, so the
vertical flux of a form with values in its line is the difference of the squares of its horizontal
and vertical values. -/
theorem flux_smulRight (c : ℂ × ℝ →ₗ[ℝ] ℝ) :
    flux (c.smulRight !![0, 1; 0, 0]) (0, 1) = c (1, 0) ^ 2 + c (Complex.I, 0) ^ 2 -
      c (0, 1) ^ 2 := by
  simp only [flux, Fin.sum_univ_three, Ring.lie_def, trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two,
    conjTranspose_apply, Matrix.sub_apply]
  simp [infinitesimalTranslation]
  ring

/-- Property. The flux is invariant under the rotations of the tangent space and of the values. -/
theorem flux_isotropy (U : specialUnitaryGroup (Fin 2) ℂ)
    (ω ω' : ℂ × ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ v, ω' (isotropy U v) = (U : Matrix (Fin 2) (Fin 2) ℂ) * ω v *
      (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
    (v : ℂ × ℝ) : flux ω' (isotropy U v) = flux ω v := by
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 U.2).1
  have hX (x : ℂ × ℝ) : infinitesimalTranslation x = (1 / 2 : ℂ) • tangentMatrix x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [infinitesimalTranslation, tangentMatrix] <;> ring
  have hR (x : ℂ × ℝ) : infinitesimalTranslation (isotropy U x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * infinitesimalTranslation x *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [hX, hX, mul_smul_comm, smul_mul_assoc]
    exact congrArg _ (tangentMatrix_fderiv U x)
  have hM (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (U : Matrix (Fin 2) (Fin 2) ℂ) * A * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
          (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, hU, one_mul]
  have hB (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      ⁅(U : Matrix (Fin 2) (Fin 2) ℂ) * A * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ,
        (U : Matrix (Fin 2) (Fin 2) ℂ) * B * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ⁆ =
          (U : Matrix (Fin 2) (Fin 2) ℂ) * ⁅A, B⁆ * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
    rw [Ring.lie_def, Ring.lie_def, hM, hM, mul_sub, sub_mul]
  have hT (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      traceForm ((U : Matrix (Fin 2) (Fin 2) ℂ) * A * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) = traceForm A B := by
    refine congrArg Complex.re ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc _ Bᴴ, hM,
      trace_mul_cycle, hU, one_mul]
  let b₁ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ →ₗ[ℝ] ℝ :=
    traceForm.compl₁₂ ω' (bracketMap (infinitesimalTranslation (isotropy U v)) ∘ₗ ω')
  let b₂ : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => traceForm (ω' (isotropy U v)) ⁅infinitesimalTranslation x, ω' y⁆)
      (fun x y z => by
        have h1 : infinitesimalTranslation (x + y) =
            infinitesimalTranslation x + infinitesimalTranslation y := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [infinitesimalTranslation] <;> ring
        rw [← map_add, h1]
        congr 1
        simp only [Ring.lie_def, add_mul, mul_add]
        abel)
      (fun c x y => by
        have h1 : infinitesimalTranslation (c • x) = c • infinitesimalTranslation x := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [infinitesimalTranslation] <;> ring
        rw [← map_smul, h1]
        congr 1
        simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun x y z => by
        rw [← map_add, map_add ω']
        congr 1
        exact map_add (bracketMap (infinitesimalTranslation x)) _ _)
      (fun c x y => by
        rw [← map_smul, map_smul ω']
        congr 1
        exact map_smul (bracketMap (infinitesimalTranslation x)) _ _)
  have h₁ := sum_comp (moebius (toSL U)) basePoint b₁
  have h₂ := sum_comp (moebius (toSL U)) basePoint b₂
  rw [moebius_toSL, basePoint_t, one_pow, one_mul, one_mul] at h₁ h₂
  have h₃ (i : Fin 3) : b₁ (isotropy U (basis i)) (isotropy U (basis i)) =
      traceForm (ω (basis i)) ⁅infinitesimalTranslation v, ω (basis i)⁆ := by
    change traceForm (ω' (isotropy U (basis i)))
      ⁅infinitesimalTranslation (isotropy U v), ω' (isotropy U (basis i))⁆ = _
    rw [h, hR, hB, hT]
  have h₄ (i : Fin 3) : b₂ (isotropy U (basis i)) (isotropy U (basis i)) =
      traceForm (ω v) ⁅infinitesimalTranslation (basis i), ω (basis i)⁆ := by
    change traceForm (ω' (isotropy U v))
      ⁅infinitesimalTranslation (isotropy U (basis i)), ω' (isotropy U (basis i))⁆ = _
    rw [h, h, hR, hB, hT]
  have h₅ : flux ω' (isotropy U v) =
      ∑ i, b₁ (basis i) (basis i) - 2 * ∑ i, b₂ (basis i) (basis i) := rfl
  rw [h₅, ← h₁, ← h₂]
  exact congrArg₂ (fun x y => x - 2 * y) (Finset.sum_congr rfl fun i _ => h₃ i)
    (Finset.sum_congr rfl fun i _ => h₄ i)

end Published2.WeitzenboeckFluxSanity

end
