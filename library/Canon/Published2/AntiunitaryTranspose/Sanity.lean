import Canon.Lemmas.Links2.GNS.CommutationTheorem
import Canon.Lemmas.VonNeumann.Transpose
import Canon.Published2.AntiunitaryTranspose

/-!
# Checks on transposition by an antiunitary operator

Complex conjugation of coordinates gives the transposition of matrices.  For a trace the conjugation
of its Hilbert space carries left multiplications to right multiplications, and the von Neumann
algebra that they generate onto its commutant.
-/

namespace Published2.AntiunitaryTransposeSanity

open scoped InnerProductSpace
open MulOpposite InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem unop_apply (J : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) (x : H) :
    (antiunitaryTranspose J S).unop x = J (star S (J.symm x)) := rfl

/-- The defining relation between the inner products. -/
theorem inner_unop_apply (J : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) (x y : H) :
    ⟪J x, (antiunitaryTranspose J S).unop (J y)⟫_ℂ = ⟪y, S x⟫_ℂ := by
  rw [unop_apply, J.symm_apply_apply, TomitaTakesaki.inner_map_map_antiunitary,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- Complex conjugation of the coordinates of square-summable families transposes matrices. -/
theorem inner_single {ι : Type*} [DecidableEq ι]
    (S : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) (i j : ι) :
    ⟪lp.single 2 i (1 : ℂ), (antiunitaryTranspose (starₗᵢ ℂ) S).unop (lp.single 2 j (1 : ℂ))⟫_ℂ =
      ⟪lp.single 2 j (1 : ℂ), S (lp.single 2 i (1 : ℂ))⟫_ℂ := by
  have h (k : ι) : starₗᵢ ℂ (lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ)) =
      lp.single (E := fun _ : ι => ℂ) 2 k (1 : ℂ) := by
    ext l
    by_cases hl : l = k <;> simp [lp.single_apply, hl]
  have := inner_unop_apply (starₗᵢ ℂ) S (lp.single (E := fun _ : ι => ℂ) 2 i (1 : ℂ))
    (lp.single (E := fun _ : ι => ℂ) 2 j (1 : ℂ))
  rwa [h, h] at this

/-- For an involution the map is the one of the library, and it is its own inverse. -/
theorem unop_eq_transpose {J : H ≃ₗᵢ⋆[ℂ] H} (hJ : ∀ x, J (J x) = x) (S : H →L[ℂ] H) :
    (antiunitaryTranspose J S).unop = VonNeumannAlgebra.transpose J S ∧
      antiunitaryTranspose J (antiunitaryTranspose J S).unop = op S := by
  have h (T : H →L[ℂ] H) : (antiunitaryTranspose J T).unop = VonNeumannAlgebra.transpose J T := by
    ext x
    rw [unop_apply, VonNeumannAlgebra.transpose_apply, J.symm_apply_eq.2 (hJ x).symm]
  exact ⟨h S, unop_injective <| by rw [h, h, VonNeumannAlgebra.transpose_transpose hJ, unop_op]⟩

section Trace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)

/-- Left multiplication by `a` becomes right multiplication by `a`. -/
theorem leftMul (a : A) :
    antiunitaryTranspose τ.conjugation (τ.leftMul a) = τ.rightMul a := by
  refine unop_injective <| ContinuousLinearMap.ext fun x => ?_
  rw [unop_apply, τ.conjugation.symm_apply_eq.2 (τ.conjugation_conjugation x).symm, ← map_star,
    τ.conjugation_leftMul_conjugation, star_star]

/-- The von Neumann algebra of the left multiplications is carried onto its commutant. -/
theorem mem_commutant_iff (x : τ.L2 →L[ℂ] τ.L2) :
    x ∈ τ.leftMul.generatedVonNeumannAlgebra.commutant ↔
      ∃ m ∈ τ.leftMul.generatedVonNeumannAlgebra,
        antiunitaryTranspose τ.conjugation m = op x := by
  have h (m : τ.L2 →L[ℂ] τ.L2) : antiunitaryTranspose τ.conjugation m = op x ↔
      ∀ ξ, x ξ = τ.conjugation (star m (τ.conjugation ξ)) := by
    rw [← unop_inj, ContinuousLinearMap.ext_iff, unop_op]
    refine forall_congr' fun ξ => ?_
    rw [unop_apply, τ.conjugation.symm_apply_eq.2 (τ.conjugation_conjugation ξ).symm, eq_comm]
  simp only [τ.mem_commutant_iff, h]
  exact ⟨fun ⟨m, hm, hx⟩ => ⟨star m, star_mem hm, by rwa [star_star]⟩,
    fun ⟨m, hm, hx⟩ => ⟨star m, star_mem hm, hx⟩⟩

end Trace

end Published2.AntiunitaryTransposeSanity
