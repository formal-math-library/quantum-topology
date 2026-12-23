/-
Proof of the coproduct formula for the quantum Weyl group elements.
-/
import Canon.QuantumGroup.QuantumWeylGroup.Statements
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.FurtherTheory.QuantumWeyl.LusztigOperator
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoTensor
import Canon.Lemmas.QuantumGroup.QuantumWeyl.TensorSimpleSpan
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Proof of the coproduct of the quantum Weyl group elements
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

/-- Over `ℂ(s)`, with `q = s⁴`: there is exactly one element `w_i` of the completion with
`w_i T_i = q_i^(H_i²/4)`, for Lusztig's operator `T_i`; it is the only one with
`w_i (F_i^(a) v) = (-1)^a q_i^(a + n²/4) F_i^(n-a) v` on the strings of the index `i`; the
R-matrices `R_i` of quantum `sl₂` are well defined; and `Δ(w_i) = (w_i ⊗ w_i) R_i`.

Route: the sources cite Kirillov–Reshetikhin and Levendorskii–Soibelman for the formula. As there,
the identity is reduced to quantum `sl₂` of the index `i` on each `V_λ ⊗ V_μ`. Departure: for
quantum `sl₂` it is computed directly. Both sides obey the same commutation rules with the
coproducts of `E_i` and `F_i` (`Crystal.IsTensorRMatrix.apply_lower`,
`Crystal.IsTensorRMatrix.apply_raise`), so they are compared on the tensor strings modulo the image
of `E_i`, where an alternating `q`-binomial sum gives equality
(`Crystal.IsTensorRMatrix.eq_map_comp`). Existence of `w_i` is read off Lusztig's sum, its
uniqueness from the strings spanning (`existsUnique_isStringReversal`), and the relation with `T_i`
from its values on the strings
(`FurtherTheory.QuantumWeyl.isStringReversal_iff_apply_quantumWeylT`). `V_λ ⊗ V_μ` is spanned by
images of the `V_ν` by complete reducibility (`span_range_isRepHom_tensorRep_eq_top`). -/
theorem quantumWeylOperator_coproduct_proved {I : Type*} [Fintype I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (s : (RatFunc ℂ)ˣ)
    (hs : (s : RatFunc ℂ) = RatFunc.X) (i : I) :
    ∃ w : Completion (RatFunc ℂ) (s ^ 4) C,
      (∀ W : Completion (RatFunc ℂ) (s ^ 4) C, W = w ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ),
          ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          W x (quantumWeylT (s ^ 4) (RootDatum.rootLattice C)
              (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) i v) =
            ((s ^ ((C.d i : ℤ) * μ i ^ 2) : (RatFunc ℂ)ˣ) : RatFunc ℂ) • v) ∧
      (∀ W : Completion (RatFunc ℂ) (s ^ 4) C, W = w ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ) (n a : ℕ),
          ∀ v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C)
            (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          E (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i • v = 0 → μ i = n → a ≤ n →
          W x (dividedPowerB ((s ^ 4) ^ C.d i)
              (F (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i) a • v) =
            ((-1) ^ a * ((s ^ (C.d i * (4 * a + n ^ 2)) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) •
              dividedPowerB ((s ^ 4) ^ C.d i)
                (F (RatFunc ℂ) (s ^ 4) (RootDatum.rootLattice C) i) (n - a) • v) ∧
      (∀ x y : {x : I → ℤ // C.IsDominant x}, ∃! Rm,
        IsSlTwoRMatrix (C := C) s (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x))
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)) i Rm) ∧
      ∀ Rm : ∀ x y : {x : I → ℤ // C.IsDominant x}, Module.End (RatFunc ℂ)
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[RatFunc ℂ]
            SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)),
        (∀ x y : {x : I → ℤ // C.IsDominant x}, IsSlTwoRMatrix (C := C) s
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x))
          (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y)) i (Rm x y)) →
        IsCoproduct w fun x y => TensorProduct.map (w x) (w y) ∘ₗ Rm x y := by
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1 := by
    intro n hn h
    have h' := congrArg Units.val h
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_one, hs] at h'
    exact RatFunc.transcendental_X (K := ℂ)
      ⟨Polynomial.X ^ (4 * n) - 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1, by simp [h']⟩
  classical
  have hfin := fun x : {x : I → ℤ // C.IsDominant x} =>
    finiteDimensional_simpleModule (k := RatFunc ℂ) (q := s ^ 4) hC hq x.2
  have hsup := fun x : {x : I → ℤ // C.IsDominant x} =>
    iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule (k := RatFunc ℂ) (q := s ^ 4)
      (C := C) x.1)
  choose w hw hu using fun x : {x : I → ℤ // C.IsDominant x} =>
    existsUnique_isStringReversal hq (hsup x) i
  refine ⟨w, fun W => ⟨?_, fun hW => funext fun x => hu x (W x) ?_⟩,
    fun W => ⟨?_, fun hW => funext fun x => hu x (W x) ?_⟩,
    fun x y => FurtherTheory.QuantumWeyl.existsUnique_slTwoRMatrix hq (hsup x) (hsup y) i,
    fun Rm hR x y => ⟨fun z φ hφ => ?_, ?_⟩⟩
  · rintro rfl x
    exact (FurtherTheory.QuantumWeyl.isStringReversal_iff_apply_quantumWeylT hq (hsup x) i _).1
      (hw x)
  · exact (FurtherTheory.QuantumWeyl.isStringReversal_iff_apply_quantumWeylT hq (hsup x) i _).2
      (hW x)
  · rintro rfl x μ n a v hv hE hn ha
    rw [pow_mul s (C.d i), ← pow_string_scalar]
    exact (isStringReversal_iff hq (hsup x) i _).2 (hw x) μ v hv hE n hn a ha
  · refine (isStringReversal_iff hq (hsup x) i _).1 fun μ v hv hE n hn a ha => ?_
    rw [pow_string_scalar, ← pow_mul s (C.d i)]
    exact hW x μ n a v hv hE hn ha
  · exact FurtherTheory.QuantumWeyl.slTwoRMatrix_comp_intertwiner hq (hsup x) (hsup y) (hsup z)
      (hw x) (hw y) (hw z) (hR x y) hφ
  · exact span_range_isRepHom_tensorRep_eq_top two_ne_zero hC hq x y

end Uq

end QuantumGroup
