import Canon.RepresentationTheory.RepresentationRingZTwo
import Canon.AlgebraicTopology.Spectrum.Equivariant.ZTwoAction
import Canon.Lemmas.RepresentationTheory.RepresentationRingZTwoClasses
import Mathlib.Tactic.FinCases

/-!
# Tests for the virtual representations `γ = 1 - σ` and `δ = σ - 1` of `ℤ/2`

The character at the generator tells `γ`, `δ` and `0` apart (values `2`, `-2`, `0`), while the
character at the unit (the virtual dimension) vanishes on both.  The listed presentation
`δ = ℝ[ℤ/2] - 2` is proved for the regular representation on functions `ℤ/2 → ℝ`, and the sign
representation used in the pair is identified with `Representation.sigma`.
-/

namespace FDRep.realRepresentationRing

open FDRep.GrothendieckRing CategoryTheory MonoidalCategory

/-- The generator acts by `-1` in the sign representation, the unit by `1`. -/
theorem signZTwo_generator :
    Representation.signZTwo (Multiplicative.ofAdd (1 : ZMod 2)) = -LinearMap.id ∧
      Representation.signZTwo 1 = LinearMap.id := by
  refine ⟨?_, map_one _⟩
  change (-1 : ℝ) ^ (1 : ZMod 2).val • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) = -LinearMap.id
  rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  exact LinearMap.ext fun x => neg_one_mul x

/-- The character of the sign class at the generator is `-1`, and at the unit it is `1`. -/
theorem traceHom_signZTwo :
    traceHom (Multiplicative.ofAdd (1 : ZMod 2))
        (GrothendieckRing.of (FDRep.of Representation.signZTwo)) = -1 ∧
      traceHom 1 (GrothendieckRing.of (FDRep.of Representation.signZTwo)) = 1 := by
  rw [traceHom_of_of, traceHom_of_of, signZTwo_generator.1, signZTwo_generator.2, map_neg,
    LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  exact ⟨rfl, rfl⟩

/-- The first component is `1 - σ` and the second is `σ - 1`, for the unit `1` of the ring
`RO(ℤ/2)`: the class of the trivial representation on `ℝ` is the unit. -/
theorem gammaDelta_eq_one_sub :
    gammaDelta =
      (1 - ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology),
        ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology) - 1) := by
  have h : ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)
      (fun _ => continuous_const) = 1 := Subtype.ext of_trivial_eq_one
  rw [gammaDelta, h]

/-- Values: at the generator of `ℤ/2` the character of `γ` is `2` and that of `δ` is `-2`. -/
theorem traceHom_generator_gammaDelta :
    traceHom (Multiplicative.ofAdd (1 : ZMod 2))
        (gammaDelta.1 : GrothendieckRing (Multiplicative (ZMod 2))) = 2 ∧
      traceHom (Multiplicative.ofAdd (1 : ZMod 2))
        (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2))) = -2 := by
  rw [gammaDelta_eq_one_sub]
  change traceHom _ (1 - GrothendieckRing.of (FDRep.of Representation.signZTwo)) = 2 ∧
    traceHom _ (GrothendieckRing.of (FDRep.of Representation.signZTwo) - 1) = -2
  rw [map_sub, map_sub, map_one, traceHom_signZTwo.1]
  norm_num

/-- Values: both `γ` and `δ` have virtual dimension `0` (the character at the unit). -/
theorem traceHom_one_gammaDelta :
    traceHom 1 (gammaDelta.1 : GrothendieckRing (Multiplicative (ZMod 2))) = 0 ∧
      traceHom 1 (gammaDelta.2 : GrothendieckRing (Multiplicative (ZMod 2))) = 0 := by
  rw [gammaDelta_eq_one_sub]
  change traceHom _ (1 - GrothendieckRing.of (FDRep.of Representation.signZTwo)) = 0 ∧
    traceHom _ (GrothendieckRing.of (FDRep.of Representation.signZTwo) - 1) = 0
  rw [map_sub, map_sub, map_one, traceHom_signZTwo.2]
  norm_num

/-- `δ = -γ`: the two classes add up to zero. -/
theorem gammaDelta_fst_add_snd : gammaDelta.1 + gammaDelta.2 = 0 := by
  rw [gammaDelta_eq_one_sub]
  exact (sub_add_sub_cancel (1 : realRepresentationRing (Multiplicative (ZMod 2))) _ 1).trans
    (sub_self 1)

/-- `γ` has infinite order in `RO(ℤ/2)`; in particular `γ ≠ 0`. -/
theorem zsmul_gammaDelta_fst_eq_zero_iff (n : ℤ) : n • gammaDelta.1 = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h2 : traceHom (Multiplicative.ofAdd (1 : ZMod 2))
      ((n • gammaDelta.1 : realRepresentationRing (Multiplicative (ZMod 2))) :
        GrothendieckRing (Multiplicative (ZMod 2))) = 0 := by
    rw [h, ZeroMemClass.coe_zero, map_zero]
  rw [show ((n • gammaDelta.1 : realRepresentationRing (Multiplicative (ZMod 2))) :
      GrothendieckRing (Multiplicative (ZMod 2))) = n • (gammaDelta.1 : GrothendieckRing _)
      from rfl, map_zsmul, traceHom_generator_gammaDelta.1, zsmul_eq_mul] at h2
  have h3 : (n : ℝ) = 0 := by linarith
  exact_mod_cast h3

/-- Non-examples: `γ` and `δ` are different, and neither is zero. -/
theorem gammaDelta_fst_ne_snd :
    gammaDelta.1 ≠ gammaDelta.2 ∧ gammaDelta.1 ≠ 0 ∧ gammaDelta.2 ≠ 0 := by
  have key : ∀ x y : realRepresentationRing (Multiplicative (ZMod 2)),
      traceHom (Multiplicative.ofAdd (1 : ZMod 2)) (x : GrothendieckRing _) ≠
        traceHom (Multiplicative.ofAdd (1 : ZMod 2)) (y : GrothendieckRing _) → x ≠ y :=
    fun x y h e => h (e ▸ rfl)
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
  · rw [traceHom_generator_gammaDelta.1, traceHom_generator_gammaDelta.2]
    norm_num
  · rw [traceHom_generator_gammaDelta.1, ZeroMemClass.coe_zero, map_zero]
    norm_num
  · rw [traceHom_generator_gammaDelta.2, ZeroMemClass.coe_zero, map_zero]
    norm_num

/-- The regular representation of `ℤ/2` on the functions `ℤ/2 → ℝ`, by translation: `g` sends
`f` to `x ↦ f (x + g)`. -/
noncomputable def regularZTwo : Representation ℝ (Multiplicative (ZMod 2)) (ZMod 2 → ℝ) where
  toFun g := LinearMap.funLeft ℝ ℝ fun x => x + Multiplicative.toAdd g
  map_one' := LinearMap.ext fun f => funext fun x => congrArg f (add_zero x)
  map_mul' _ _ := LinearMap.ext fun f => funext fun x => congrArg f (add_assoc x _ _).symm

/-- The linear isomorphism `f ↦ (f 0 + f 1, f 0 - f 1)` from the functions on `ℤ/2` to the
plane. -/
noncomputable def sumDiffEquiv : (ZMod 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun f := (f 0 + f 1, f 0 - f 1)
  map_add' f f' := Prod.ext (add_add_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)
  map_smul' c f := Prod.ext (mul_add c _ _).symm (mul_sub c _ _).symm
  invFun p x := if x = 0 then (p.1 + p.2) / 2 else (p.1 - p.2) / 2
  left_inv f := funext fun x => by
    fin_cases x
    · change (f 0 + f 1 + (f 0 - f 1)) / 2 = f 0
      ring
    · change (f 0 + f 1 - (f 0 - f 1)) / 2 = f 1
      ring
  right_inv p := Prod.ext
    (show (p.1 + p.2) / 2 + (p.1 - p.2) / 2 = p.1 by ring)
    (show (p.1 + p.2) / 2 - (p.1 - p.2) / 2 = p.2 by ring)

/-- The regular representation is the sum of the trivial and the sign representation, by
`f ↦ (f 0 + f 1, f 0 - f 1)`. -/
noncomputable def regularZTwoEquiv :
    regularZTwo.Equiv ((Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ).prod
      Representation.signZTwo) :=
  have key : ∀ k : ZMod 2, sumDiffEquiv.toLinearMap ∘ₗ regularZTwo (Multiplicative.ofAdd k) =
      ((Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ).prod Representation.signZTwo)
        (Multiplicative.ofAdd k) ∘ₗ sumDiffEquiv.toLinearMap := fun k => by
    refine LinearMap.ext fun f => ?_
    fin_cases k
    · refine Prod.ext ?_ ?_
      · change f (0 + 0) + f (1 + 0) = f 0 + f 1
        rw [add_zero, add_zero]
      · change f (0 + 0) - f (1 + 0) = (-1 : ℝ) ^ (0 : ZMod 2).val * (f 0 - f 1)
        rw [add_zero, add_zero, ZMod.val_zero, pow_zero, one_mul]
    · refine Prod.ext ?_ ?_
      · change f (0 + 1) + f (1 + 1) = f 0 + f 1
        rw [zero_add, show (1 : ZMod 2) + 1 = 0 from rfl, add_comm]
      · change f (0 + 1) - f (1 + 1) = (-1 : ℝ) ^ (1 : ZMod 2).val * (f 0 - f 1)
        rw [zero_add, show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
          pow_one]
        ring
  .mk sumDiffEquiv fun g => key (Multiplicative.toAdd g)

/-- The source's example: `δ = σ - 1` is `ℝ[ℤ/2] - 2`, the class of the regular representation
minus the class of the trivial representation on `ℝ²`, which is twice the unit. -/
theorem gammaDelta_snd_eq_regular_sub_two :
    gammaDelta.2 = ofRep regularZTwo (fun _ => continuous_of_discreteTopology) -
        ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) (ℝ × ℝ))
          (fun _ => continuous_const) ∧
      ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) (ℝ × ℝ))
        (fun _ => continuous_const) = 2 := by
  have h2 : ofRep (Representation.trivial ℝ (Multiplicative (ZMod 2)) (ℝ × ℝ))
      (fun _ => continuous_const) = 2 := by
    refine Subtype.ext ?_
    have h := GrothendieckRing.of_prod
      (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)
      (Representation.trivial ℝ (Multiplicative (ZMod 2)) ℝ)
    rw [of_trivial_eq_one, one_add_one_eq_two] at h
    exact h
  refine ⟨?_, h2⟩
  rw [h2, gammaDelta_eq_one_sub]
  refine Subtype.ext ?_
  change GrothendieckRing.of (FDRep.of Representation.signZTwo) - 1 =
    GrothendieckRing.of (FDRep.of regularZTwo) - 2
  rw [GrothendieckRing.of_eq_of_equiv regularZTwoEquiv,
    GrothendieckRing.of_prod, of_trivial_eq_one]
  ring

/-- The sign class squares to the unit: the tensor square of the sign representation is the
trivial representation. -/
theorem of_signZTwo_mul_self :
    GrothendieckRing.of (FDRep.of Representation.signZTwo) *
      GrothendieckRing.of (FDRep.of Representation.signZTwo) = 1 :=
  of_signZTwo_sq

/-- Products in the ring `RO(ℤ/2)`, where `σ² = 1`: `γ² = 2γ`, `δ² = -2δ` and `γδ = -2γ`. -/
theorem gammaDelta_mul :
    gammaDelta.1 * gammaDelta.1 = 2 * gammaDelta.1 ∧
      gammaDelta.2 * gammaDelta.2 = -2 * gammaDelta.2 ∧
      gammaDelta.1 * gammaDelta.2 = -2 * gammaDelta.1 := by
  have h : ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology) *
      ofRep Representation.signZTwo (fun _ => continuous_of_discreteTopology) =
        (1 : realRepresentationRing (Multiplicative (ZMod 2))) :=
    Subtype.ext of_signZTwo_mul_self
  rw [gammaDelta_eq_one_sub]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  · linear_combination -h

/-- The sign representation used here is the library's `Representation.sigma`. -/
theorem signZTwo_eq_sigma : Representation.signZTwo = Representation.sigma :=
  rfl

/-- In terms of the library's sign representation `Representation.sigma` of `ℤ/2`:
`γ = 1 - σ` and `δ = σ - 1`. -/
theorem gammaDelta_eq_one_sub_sigma :
    gammaDelta =
      (1 - ofRep Representation.sigma (fun _ => continuous_of_discreteTopology),
        ofRep Representation.sigma (fun _ => continuous_of_discreteTopology) - 1) :=
  gammaDelta_eq_one_sub

end FDRep.realRepresentationRing
