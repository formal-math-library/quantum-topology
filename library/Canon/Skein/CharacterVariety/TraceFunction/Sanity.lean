import Canon.Skein.CharacterVariety.TraceFunction
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Tests for the trace function `χ_g`

The trace function is evaluated at representations (`χ_g(ρ) = Tr ρ(g)`, the same on conjugate
representations), its first identities are proved (`χ_e = n`, `χ_{gh} = χ_{hg}`, and for `n = 2`
the identities `χ_{gh} + χ_{gh⁻¹} = χ_g χ_h` and `χ_{g⁻¹} = χ_g`), and it is computed on the
infinite cyclic group: it is not constant, it separates `t` from `t²`, and for `n = 3` it
separates `t` from `t⁻¹`.  Over `ℤ/4` the function `χ_e` of the trivial group vanishes for `n = 2`,
while the trace itself, an invariant, does not: the nilpotents are divided out.
-/

noncomputable section

namespace Skein.TraceFunctionSanity

open Matrix
open scoped MatrixGroups

section General

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- The trace function is `Skein.traceFunction`, whose target is the same ring under the name
`Skein.ReducedCharacterRing`. -/
theorem traceRegularFunction_eq_traceFunction (g : G) :
    traceRegularFunction R n G g = traceFunction R n G g :=
  rfl

/-- Evaluation of regular functions on the character variety at a representation `ρ` in a
reduced `R`-algebra `S`. -/
def evalAt {S : Type*} [CommRing S] [Algebra R S] [IsReduced S] (ρ : G →* SL(n, S)) :
    characterRing R n G ⧸ nilradical (characterRing R n G) →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ ((SLRepRing.lift ρ).comp (characterRing R n G).val) fun _ ha =>
    SLRepRing.lift_eq_zero_of_mem_nilradical ρ ha

/-- As a function on characters, `χ_g` takes the value `Tr ρ(g)` at the character of `ρ`. -/
theorem evalAt_traceRegularFunction {S : Type*} [CommRing S] [Algebra R S] [IsReduced S]
    (ρ : G →* SL(n, S)) (g : G) :
    evalAt ρ (traceRegularFunction R n G g) = (ρ g : Matrix (Fin n) (Fin n) S).trace :=
  SLRepRing.lift_trace_universalRep ρ g

/-- `χ_g` takes the same value at a representation and at its conjugates by `GL_n(R)`: it is a
function of the character. -/
theorem evalAt_conjRep_traceRegularFunction {S : Type*} [CommRing S] [Algebra R S] [IsReduced S]
    (A : GL (Fin n) R) (ρ : G →* SL(n, S)) (g : G) :
    evalAt (conjRep A ρ) (traceRegularFunction R n G g) =
      evalAt ρ (traceRegularFunction R n G g) := by
  rw [evalAt_traceRegularFunction, evalAt_traceRegularFunction]
  change ((((GeneralLinearGroup.map (algebraMap R S) A)⁻¹ : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) * (ρ g : Matrix (Fin n) (Fin n) S) *
      ((GeneralLinearGroup.map (algebraMap R S) A : GL (Fin n) S) :
        Matrix (Fin n) (Fin n) S)).trace = _
  rw [trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- `χ_e = n`, the trace of the identity matrix. -/
theorem traceRegularFunction_one : traceRegularFunction R n G 1 = n := by
  rw [traceRegularFunction, ← map_natCast (Ideal.Quotient.mk (nilradical (characterRing R n G)))]
  congr 1
  apply Subtype.ext
  simp

/-- `χ_{gh} = χ_{hg}`. -/
theorem traceRegularFunction_mul_comm (g h : G) :
    traceRegularFunction R n G (g * h) = traceRegularFunction R n G (h * g) := by
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  change (universalRep R n G (g * h) : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace =
    (universalRep R n G (h * g) : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace
  rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_comm]

/-- `χ` is a class function: `χ_{h g h⁻¹} = χ_g`. -/
theorem traceRegularFunction_conj (g h : G) :
    traceRegularFunction R n G (h * g * h⁻¹) = traceRegularFunction R n G g := by
  rw [mul_assoc, traceRegularFunction_mul_comm, inv_mul_cancel_right]

/-- For `n = 2`: `χ_{gh} + χ_{gh⁻¹} = χ_g χ_h`. -/
theorem traceRegularFunction_mul_add_mul_inv (g h : G) :
    traceRegularFunction R 2 G (g * h) + traceRegularFunction R 2 G (g * h⁻¹) =
      traceRegularFunction R 2 G g * traceRegularFunction R 2 G h := by
  unfold traceRegularFunction
  rw [← map_add, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, map_mul, map_inv,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

/-- For `n = 2`: `χ_{g⁻¹} = χ_g`. -/
theorem traceRegularFunction_inv (g : G) :
    traceRegularFunction R 2 G g⁻¹ = traceRegularFunction R 2 G g := by
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  change (universalRep R 2 G g⁻¹ : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace =
    (universalRep R 2 G g : Matrix (Fin 2) (Fin 2) (SLRepRing R 2 G)).trace
  rw [map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, trace_fin_two]
  simp
  ring

end General

section Cyclic

/-- `diag(2, 1/2) ∈ SL₂(ℚ)`. -/
def diagTwo : SL(2, ℚ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- The representation of the infinite cyclic group whose generator `t` goes to
`diag(2, 1/2)`. -/
def cyclicRep : Multiplicative ℤ →* SL(2, ℚ) := zpowersHom SL(2, ℚ) diagTwo

/-- At the representation `t ↦ diag(2, 1/2)` the function `χ_t` takes the value `5/2`. -/
theorem evalAt_cyclicRep_traceRegularFunction :
    evalAt cyclicRep (traceRegularFunction ℚ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)) =
      5 / 2 := by
  rw [evalAt_traceRegularFunction]
  have h : cyclicRep (Multiplicative.ofAdd 1) = diagTwo := by simp [cyclicRep]
  rw [h, trace_fin_two]
  norm_num [diagTwo]

/-- `χ_t` is not a constant function: its values at the trivial representation and at
`t ↦ diag(2, 1/2)` are `2` and `5/2`. -/
theorem traceRegularFunction_notMem_range_algebraMap :
    traceRegularFunction ℚ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) ∉
      Set.range (algebraMap ℚ
        (characterRing ℚ 2 (Multiplicative ℤ) ⧸ nilradical (characterRing ℚ 2 (Multiplicative ℤ)))) := by
  rintro ⟨c, hc⟩
  have h1 := congrArg (evalAt cyclicRep) hc
  have h2 := congrArg (evalAt (1 : Multiplicative ℤ →* SL(2, ℚ))) hc
  rw [AlgHom.commutes, evalAt_cyclicRep_traceRegularFunction] at h1
  rw [AlgHom.commutes, evalAt_traceRegularFunction] at h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply, MonoidHom.one_apply,
    SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin] at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- `χ_t ≠ χ_{t²}`: at `t ↦ diag(2, 1/2)` the values are `5/2` and `17/4`. -/
theorem traceRegularFunction_ofAdd_one_ne_ofAdd_two :
    traceRegularFunction ℚ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) ≠
      traceRegularFunction ℚ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 2) := by
  intro h
  have h1 := congrArg (evalAt cyclicRep) h
  rw [evalAt_cyclicRep_traceRegularFunction, evalAt_traceRegularFunction] at h1
  have h2 : cyclicRep (Multiplicative.ofAdd 2) = diagTwo * diagTwo := by
    simp [cyclicRep, pow_two]
  rw [h2, SpecialLinearGroup.coe_mul, trace_fin_two] at h1
  norm_num [diagTwo, Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- `diag(2, 2, 1/4) ∈ SL₃(ℚ)`. -/
def diagThree : SL(3, ℚ) :=
  ⟨Matrix.diagonal ![2, 2, 1 / 4], by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]⟩

/-- `diag(1/2, 1/2, 4) ∈ SL₃(ℚ)`, the inverse of `diagThree`. -/
def diagThreeInv : SL(3, ℚ) :=
  ⟨Matrix.diagonal ![1 / 2, 1 / 2, 4], by
    rw [det_diagonal, Fin.prod_univ_three]
    norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]⟩

/-- For `n = 3` the identity `χ_{g⁻¹} = χ_g` fails: at `t ↦ diag(2, 2, 1/4)` the values of
`χ_{t⁻¹}` and `χ_t` are `5` and `17/4`. -/
theorem traceRegularFunction_inv_ne :
    traceRegularFunction ℚ 3 (Multiplicative ℤ) (Multiplicative.ofAdd 1)⁻¹ ≠
      traceRegularFunction ℚ 3 (Multiplicative ℤ) (Multiplicative.ofAdd 1) := by
  intro h
  have h1 := congrArg (evalAt (zpowersHom SL(3, ℚ) diagThree)) h
  rw [evalAt_traceRegularFunction, evalAt_traceRegularFunction, map_inv] at h1
  have h2 : zpowersHom SL(3, ℚ) diagThree (Multiplicative.ofAdd 1) = diagThree := by simp
  have h3 : diagThree⁻¹ = diagThreeInv := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    rw [SpecialLinearGroup.coe_mul]
    change Matrix.diagonal ![(2 : ℚ), 2, 1 / 4] * Matrix.diagonal ![(1 / 2 : ℚ), 1 / 2, 4] = 1
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [h2, h3] at h1
  change (Matrix.diagonal ![(1 / 2 : ℚ), 1 / 2, 4]).trace =
    (Matrix.diagonal ![(2 : ℚ), 2, 1 / 4]).trace at h1
  rw [trace_diagonal, trace_diagonal, Fin.sum_univ_three, Fin.sum_univ_three] at h1
  norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1

end Cyclic

section Nilpotents

/-- The nilpotents are divided out: for the trivial group over `ℤ/4` and `n = 2` the function
`χ_e` is `0`, while the trace `Tr j(e) = 2` is a non-zero element of the ring of invariants. -/
theorem traceRegularFunction_zmod_four :
    traceRegularFunction (ZMod 4) 2 PUnit.{1} 1 = 0 ∧ characterTrace (ZMod 4) 2 PUnit.{1} 1 ≠ 0 := by
  constructor
  · rw [traceRegularFunction_one]
    have h2 : ((2 : ℕ) : characterRing (ZMod 4) 2 PUnit.{1}) ^ 2 = 0 := by
      have h : ((2 : ℕ) : characterRing (ZMod 4) 2 PUnit.{1}) =
          algebraMap (ZMod 4) (characterRing (ZMod 4) 2 PUnit.{1}) 2 := by
        rw [map_ofNat, Nat.cast_ofNat]
      rw [h, ← map_pow]
      have h4 : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [h4, map_zero]
    rw [← map_natCast (Ideal.Quotient.mk (nilradical (characterRing (ZMod 4) 2 PUnit.{1})))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 ⟨2, h2⟩)
  · intro h
    have h1 : SLRepRing.lift (1 : PUnit.{1} →* SL(2, ZMod 4))
        ((characterTrace (ZMod 4) 2 PUnit.{1} 1 : characterRing (ZMod 4) 2 PUnit.{1}) :
          SLRepRing (ZMod 4) 2 PUnit.{1}) = 0 := by
      rw [h, Subalgebra.coe_zero, map_zero]
    change SLRepRing.lift (1 : PUnit.{1} →* SL(2, ZMod 4))
      (universalRep (ZMod 4) 2 PUnit.{1} 1 :
        Matrix (Fin 2) (Fin 2) (SLRepRing (ZMod 4) 2 PUnit.{1})).trace = 0 at h1
    rw [SLRepRing.lift_trace_universalRep] at h1
    simp only [MonoidHom.one_apply, SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin] at h1
    exact absurd h1 (by decide)

end Nilpotents

end Skein.TraceFunctionSanity

end
