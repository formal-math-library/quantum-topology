/-
Tests for Vogel's element `ω`.
-/
import Canon.Published3.Jacobi.VogelOmega
import Canon.Published3.Jacobi.VogelGrading
import Canon.Lemmas.Jacobi.VogelDegree
import Canon.Lemmas.LieSuper.Ladder.DTwoOneWitness
import Canon.Lemmas.LieSuper.Ladder.SpecialLinear

/-!
# Tests for `Published3.Jacobi.vogelOmega`

The values of the characters of Vogel's algebra on `ω`: the product `(t + a) (t + b) (t + c)` for a
simple Lie superalgebra with Vogel's parameters `a`, `b`, `c`; in particular a multiple of the cube
of the value on `t` for `sl(m|n)`, which vanishes for `sl(2)`, and a value that is not zero for a
Lie superalgebra `D(2,1;α)`, on which `t` vanishes.  The element has degree three.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi LieSuperalgebraB

/-- The element `ω` is the combination `W` of `t ^ 3` and `x_3` of the lemmas on the characters of
Vogel's algebra. -/
theorem vogelOmega_eq_W : vogelOmega = Lambda.W := by
  rw [vogelOmega, nsmul_eq_mul]
  rfl

/-- Three times `ω` is the combination `8 t ^ 3 - 2 x_3` with integral coefficients. -/
theorem three_mul_vogelOmega : 3 * vogelOmega = 8 * Lambda.T ^ 3 - 2 * Lambda.X 3 := by
  rw [vogelOmega_eq_W, Lambda.three_mul_W, vogelW]
  ring

section Character

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℚ K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The value of the character of a simple Lie superalgebra on `ω`, from the values on the triangle
and on the ladder with three rungs. -/
theorem three_mul_vogelCharacter_vogelOmega (h : g.IsMetrized B) (hs : g.IsSimple) :
    3 * g.vogelCharacter B vogelOmega =
      8 * g.vogelCharacter B Lambda.T ^ 3 - 2 * g.vogelCharacter B (Lambda.X 3) := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple h hs
  have h3 := congrArg χ three_mul_vogelOmega
  rw [map_mul, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, map_ofNat, hχ, hχ,
    hχ] at h3
  exact h3

/-- On a simple Lie superalgebra with Vogel's parameters `a`, `b`, `c` the character takes `ω` to
`(t + a) (t + b) (t + c)`, where `t = a + b + c`. -/
theorem vogelCharacter_vogelOmega (h : g.IsMetrized B) (hs : g.IsSimple) {a b c : K}
    (hv : g.HasVogelParameters B a b c) :
    g.vogelCharacter B vogelOmega = (a + b + c + a) * (a + b + c + b) * (a + b + c + c) := by
  have := algebraRat.charZero K
  have h1 := three_mul_vogelCharacter_vogelOmega h hs
  rw [vogelCharacter_eq_of_val_eq_triangle h hs hv.1 Lambda.T Lambda.val_T,
    (hv.hasLadderValue h hs 3).vogelCharacter_X h hs, ladderConst_three _ _ _ two_ne_zero] at h1
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  refine mul_left_cancel₀ h3 (h1.trans ?_)
  field_simp
  ring

/-- On `sl(m|n)`, with `d = m - n` not zero, the values on `ω` and `t` satisfy
`d ^ 2 ω = 2 (d ^ 2 - 4) t ^ 3`. -/
theorem vogelCharacter_vogelOmega_of_isSl [CharZero K] {m n : ℕ} (hg : g.IsSl m n) (hmn : m ≠ n)
    (hs : g.IsSimple) (h : g.IsMetrized B) :
    ((m : K) - n) ^ 2 * g.vogelCharacter B vogelOmega =
      2 * (((m : K) - n) ^ 2 - 4) * g.vogelCharacter B Lambda.T ^ 3 := by
  obtain ⟨s, hv⟩ := hg.exists_hasVogelParameters hmn hs h
  rw [vogelCharacter_vogelOmega h hs hv,
    vogelCharacter_eq_of_val_eq_triangle h hs hv.1 Lambda.T Lambda.val_T]
  ring

/-- The character of `sl(2)` vanishes on `ω`. -/
theorem vogelCharacter_vogelOmega_of_isSl_two [CharZero K] (hg : g.IsSl 2 0) (hs : g.IsSimple)
    (h : g.IsMetrized B) : g.vogelCharacter B vogelOmega = 0 := by
  have h1 := vogelCharacter_vogelOmega_of_isSl hg two_ne_zero hs h
  norm_num at h1
  exact h1

end Character

/-- The element `ω` has degree three in Vogel's algebra. -/
theorem vogelOmega_mem_lambdaDegreePart : vogelOmega ∈ lambdaDegreePart 3 := by
  refine Submodule.span_mono ?_ (vogelOmega_eq_W ▸ Lambda.W_mem_degreePart)
  rintro _ ⟨D, hD, rfl⟩
  exact ⟨7, D, hD, by rw [Nat.card_fin], rfl⟩

/-- The element `ω` is not zero. -/
theorem vogelOmega_ne_zero : vogelOmega ≠ 0 := by
  obtain ⟨L₀, _, _, _, g₀, B₀, s, hs, hD, hB, hs0, h3, -⟩ :=
    exists_isDTwoOneAlpha_two_hasLadderValue (K := AlgebraicClosure ℚ)
  have h1 := three_mul_vogelCharacter_vogelOmega hB hs
  obtain ⟨χ, hχ⟩ := exists_ringHom_vogelCharacter_of_isSimple hB hs
  have hT : g₀.vogelCharacter B₀ Lambda.T = 0 :=
    vogelCharacter_eq_of_val_eq_triangle hB hs (fun x y => by
      rw [hD.supertrace_bracket_comp_bracket, mul_zero, zero_mul]) Lambda.T Lambda.val_T
  intro h0
  rw [h0, ← hχ, map_zero, hT, h3.vogelCharacter_X hB hs] at h1
  refine hs0 (pow_eq_zero_iff three_ne_zero |>.mp ?_)
  linear_combination (-1 / 18 : AlgebraicClosure ℚ) * h1

end Published3.Jacobi

end
