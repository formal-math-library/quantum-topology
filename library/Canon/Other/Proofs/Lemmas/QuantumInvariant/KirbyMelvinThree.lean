import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesThree
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation

/-!
# The value `τ₃` of a framed link

For a framed link with `n` components and linking matrix `A` of signature `σ`, the value `τ₃` of
Kirby and Melvin is `(√2)^(-n) exp (-πi σ / 4)` times the sum of `i ^ (v A v)` over the sublinks
`v`, so it depends only on the congruence class of `A`.

## Main results

* `Canon.SpatialFramedLink.IsKirbyMelvinValue.eq_parityGaussSum`
* `Canon.SpatialFramedLink.IsKirbyMelvinValue.exists_eq_gaussSum`
-/

noncomputable section

open Finset Matrix Complex
open scoped ComplexConjugate

namespace Canon

namespace LinkDiagram

variable {D : LinkDiagram} {F : SpatialFramedLink}

/-- The linking matrix of a framed link with a diagram is symmetric. -/
theorem RepresentsFramed.isSymm_linkingMatrix (h : D.RepresentsFramed F) :
    F.linkingMatrix.IsSymm := by
  obtain ⟨κ, hκ⟩ := h.exists_componentEquiv
  ext i j
  obtain ⟨x, rfl⟩ := κ.surjective i
  obtain ⟨y, rfl⟩ := κ.surjective j
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [transpose_apply, ← hκ, ← hκ, doubledLinkingMatrix, doubledLinkingMatrix]
  exact sum_congr rfl fun c _ => by rw [add_comm]

/-- The crossings between the components in a sublink, counted with signs, are the value of the
linking form on its indicator. -/
theorem sum_sign_mul_eq_dotProduct {κ : D.Component ≃ Fin F.numComponents}
    (hκ : ∀ x y, D.doubledLinkingMatrix x y = 2 * F.linkingMatrix (κ x) (κ y))
    (v : Fin F.numComponents → ℤ) :
    ∑ c, D.sign c * (v (κ (D.componentAt (c, false))) * v (κ (D.componentAt (c, true)))) =
      v ⬝ᵥ F.linkingMatrix *ᵥ v := by
  classical
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  have h2 : 2 * (v ⬝ᵥ F.linkingMatrix *ᵥ v) =
      ∑ x, ∑ y, v (κ x) * (D.doubledLinkingMatrix x y * v (κ y)) := by
    simp only [dotProduct, mulVec, mul_sum, hκ]
    rw [← κ.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [← κ.sum_comp]
    exact sum_congr rfl fun y _ => by ring
  rw [h2]
  simp only [doubledLinkingMatrix, sum_mul, mul_sum]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun c _ => ?_
  simp only [mul_add, add_mul, sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    ite_and, sum_ite_eq, mem_univ, if_true]
  rw [sum_comm (γ := D.Component)]
  simp only [sum_ite_eq, mem_univ, if_true]
  ring

end LinkDiagram

/-- The value `τ₃` of a framed link. -/
theorem SpatialFramedLink.IsKirbyMelvinValue.eq_parityGaussSum {F : SpatialFramedLink} {x : ℂ}
    (h : F.IsKirbyMelvinValue 3 x) :
    x = ((Real.sqrt 2 : ℂ) ^ F.numComponents)⁻¹ *
        cexp (-(Real.pi * I / 4 * IntegralForm.signature F.linkingMatrix)) *
        ∑ v : Fin F.numComponents → Fin 2, parityWeight F.linkingMatrix (parityVec v) := by
  classical
  obtain ⟨-, D, hD, rfl⟩ := h
  obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
  obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
  set a : ℂˣ := Units.mk0 (cexp (Real.pi * I / (2 * (3 : ℕ)))) (Complex.exp_ne_zero _) with ha
  have hau : (a : ℂ) - (a : ℂ)⁻¹ = I := by
    have harg : (Real.pi : ℂ) * I / (2 * (3 : ℕ)) = (Real.pi / 6 : ℂ) * I := by push_cast; ring
    rw [ha, Units.val_mk0, ← Complex.exp_neg, harg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg,
      show ((Real.pi : ℂ) / 6) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin,
      Real.sin_pi_div_six]
    push_cast
    ring
  have hsum : bracketEval a (D.kirbyJones 3) =
      ∑ v : Fin F.numComponents → Fin 2, parityWeight F.linkingMatrix (parityVec v) := by
    rw [LinkDiagram.bracketEval_kirbyJones_three hau I_sq D hD.represents.isPlanar,
      ← (κ.arrowCongr (Equiv.refl (Fin 2))).sum_comp
        fun v => parityWeight F.linkingMatrix (parityVec v)]
    refine sum_congr rfl fun v _ => ?_
    rw [parityWeight, ← LinkDiagram.sum_sign_mul_eq_dotProduct hκ]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    simp [parityVec, Equiv.arrowCongr]
  have hb : (Real.sqrt (2 / (3 : ℕ)) * Real.sin (Real.pi / (3 : ℕ)) : ℝ) = (Real.sqrt 2)⁻¹ := by
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    push_cast
    rw [Real.sin_pi_div_three, Real.sqrt_div zero_le_two]
    field_simp
    exact Real.sq_sqrt zero_le_two
  rw [LinkDiagram.kirbyMelvinValue, ← ha, hsum, hb, hD.represents.numComponents_eq, ofReal_inv, inv_pow,
    ← Complex.exp_int_mul, IntegralForm.signature, hp, hq]
  congr 3
  push_cast
  ring

/-- The value `τ₃` of a framed link is `(√2)^k / √|det B|` times the conjugate Gauss sum of the
form `B⁻¹` on the cokernel of `B`, the linking matrix being congruent to `B ⊕ 0` with `B`
non-singular and `k` zero rows. -/
theorem SpatialFramedLink.IsKirbyMelvinValue.exists_eq_gaussSum {F : SpatialFramedLink} {x : ℂ}
    (h : F.IsKirbyMelvinValue 3 x) :
    ∃ (r k : ℕ) (B : Matrix (Fin r) (Fin r) ℤ) (hB : B.IsSymm) (hB0 : B.det ≠ 0),
      MatrixCongruent F.linkingMatrix (fromBlocks B 0 0 (0 : Matrix (Fin k) (Fin k) ℤ)) ∧
      x = (Real.sqrt 2 : ℂ) ^ k * (Real.sqrt (B.det.natAbs : ℕ) : ℂ)⁻¹ *
        conj (∑ᶠ y, linkingWeight hB hB0 y) := by
  obtain ⟨-, D, hD, -⟩ := id h
  obtain ⟨r, k, B, hB, hB0, hc⟩ := exists_congruent_fromBlocks_zero hD.isSymm_linkingMatrix
  have := finite_matrixCokernel hB0
  have : Fintype (MatrixCokernel B) := Fintype.ofFinite _
  refine ⟨r, k, B, hB, hB0, hc, ?_⟩
  rw [h.eq_parityGaussSum, finsum_eq_sum_of_fintype]
  simpa using normalised_sum_parityWeight hD.isSymm_linkingMatrix hB hB0 hc

end Canon

end
