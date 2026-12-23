import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.ToGeneric
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.WeightWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule

/-!
# The extreme weights of a simple module

At a transcendental parameter a simple finite-dimensional module of type one has a greatest weight
with a line of vectors, only these vectors are singular, and the image of that weight under the
longest element is a least weight, with the same diagonal exponent and opposite pairing with `2ρ`.

## Main definitions

* `Canon.LusztigSpecialisation.HasExtremeWeights`: these properties of two weights.
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D) in
/-- The weight `top` is the greatest and `bot` the least, `v` spans the vectors of weight `top`
and these are the only singular vectors. -/
structure HasExtremeWeights (top bot : I → ℤ) (v : V) : Prop where
  /-- The chosen vector has the greatest weight. -/
  mem : v ∈ weightSpace D ζ V top
  /-- The chosen vector is not zero. -/
  ne_zero : v ≠ 0
  /-- The chosen vector is singular. -/
  E_eq_zero : ∀ i, genericAction D hζ V (QuantumGroup.E i) v = 0
  /-- A submodule containing the chosen vector is everything. -/
  span_eq_top : Submodule.span (LusztigSpecialisation D ζ) {v} = ⊤
  /-- The greatest weight is dominant. -/
  nonneg : ∀ i, 0 ≤ top i
  /-- The greatest weight space is a line. -/
  mem_span : ∀ w ∈ weightSpace D ζ V top, w ∈ Submodule.span k {v}
  /-- Every weight is below the greatest one. -/
  below : ∀ μ, weightSpace D ζ V μ ≠ ⊥ →
    ∃ x : I →₀ ℤ, 0 ≤ x ∧ μ = top - D.weightLattice.rootHom x
  /-- A singular vector of another weight is zero. -/
  singular : ∀ μ, μ ≠ top → ∀ w ∈ weightSpace D ζ V μ,
    (∀ i, genericAction D hζ V (QuantumGroup.E i) w = 0) → w = 0
  /-- The least weight occurs. -/
  bot_ne_bot : weightSpace D ζ V bot ≠ ⊥
  /-- Nothing lies below the least weight. -/
  eq_bot_of_lt : ∀ x : I →₀ ℤ, 0 ≤ x → x ≠ 0 →
    weightSpace D ζ V (bot - D.weightLattice.rootHom x) = ⊥
  /-- The extreme weights pair oppositely with `2ρ`. -/
  pairing_bot : D.weightPairing bot D.twoRho = -D.weightPairing top D.twoRho
  /-- The extreme weights have one diagonal exponent. -/
  exponent_bot : (D.symmetriserGcd : ℤ) * D.weightExponent bot bot =
    (D.symmetriserGcd : ℤ) * D.weightExponent top top

include hζ in
omit [Fintype I] in
/-- A transcendental parameter is no root of unity. -/
lemma pow_ne_one_of_evalLaurent {n : ℕ} (hn : 0 < n) : ζ ^ n ≠ 1 := fun e => by
  have h := zpow_injective_of_evalLaurent hζ (a₁ := (n : ℤ)) (a₂ := 0) (by simpa using e)
  omega

/-- A simple finite-dimensional module of type one has extreme weights. -/
theorem exists_hasExtremeWeights [FiniteDimensional k V]
    [IsSimpleModule (LusztigSpecialisation D ζ) V] (hD : D.IsFiniteType)
    (hV : IsTypeOne D ζ V) :
    ∃ top bot v, HasExtremeWeights D hζ (V := V) top bot v := by
  classical
  let _ := quantumGroupModule D hζ V
  have : IsScalarTower k (QuantumGroup D.rootLattice ζ) V :=
    isScalarTower_quantumGroupModule (D := D) hζ V
  have : IsSimpleModule (QuantumGroup D.rootLattice ζ) V :=
    isSimpleModule_quantumGroupModule (D := D) hζ V
  have : Nontrivial V := IsSimpleModule.nontrivial (LusztigSpecialisation D ζ) V
  have hq : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1 := fun n => pow_ne_one_of_evalLaurent hζ
  have hwt := weightSpace_quantumGroupModule (D := D) hζ hV
  have hT := isTypeOne_quantumGroupModule (D := D) hζ hV
  have hE' : ∀ i (w : V), (QuantumGroup.E i : QuantumGroup D.rootLattice ζ) • w =
      genericAction D hζ V (QuantumGroup.E i) w := fun i w => by
    change fieldHom D hζ (QuantumGroup.E i) • w = _
    rw [fieldHom_E]
    rfl
  obtain ⟨top, v, hv⟩ := QuantumGroup.exists_singular hq hD hT
  have hgen : Submodule.span (QuantumGroup D.rootLattice ζ) {v} = ⊤ :=
    IsSimpleModule.span_singleton_eq_top _ hv.1
  have hbelow : ∀ μ, weightSpace D ζ V μ ≠ ⊥ →
      ∃ x : I →₀ ℤ, 0 ≤ x ∧ μ = top - D.weightLattice.rootHom x := fun μ hμ => by
    rw [← hwt] at hμ
    exact QuantumGroup.hasWeightsBelow_of_generated hv.2.1 hv.2.2 hgen hq μ hμ
  have hint : QuantumGroup.IsIntegrable D ζ V := by
    refine ⟨hT, fun i w => ⟨?_, ?_⟩⟩
    · have hw : w ∈ ⨆ μ, QuantumGroup.weightSpace D ζ V μ := by rw [hT]; trivial
      induction hw using Submodule.iSup_induction' with
      | mem μ w hw =>
        by_contra! hne
        refine Set.infinite_range_of_injective (f := fun n : ℕ =>
          μ + (n : ℤ) • D.weightLattice.root i) (fun a b e => ?_)
            ((QuantumGroup.finite_weights (V := V) (D := D) hq).subset ?_)
        · have := congrFun (add_left_cancel e) i
          simp only [Pi.smul_apply, smul_eq_mul, CartanDatum.weightLattice, D.a_self] at this
          omega
        · rintro _ ⟨n, rfl⟩ hbot
          refine hne n ((Submodule.eq_bot_iff _).1 hbot _ ?_)
          clear hbot hne
          induction n with
          | zero => simpa using hw
          | succ n ih =>
            show _ ∈ QuantumGroup.weightSpace D ζ V (μ + ((n + 1 : ℕ) : ℤ) • _)
            rw [pow_succ', mul_smul, Nat.cast_succ, add_smul, one_smul, ← add_assoc]
            exact QuantumGroup.E_smul_mem_weightSpace ih i
      | zero => exact ⟨0, smul_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨m, hm⟩ := ha
        obtain ⟨n, hn⟩ := hb
        refine ⟨m + n, ?_⟩
        rw [smul_add, pow_add]
        conv_lhs => arg 1; rw [← pow_add, add_comm, pow_add, mul_smul, hm, smul_zero]
        rw [zero_add, mul_smul, hn, smul_zero]
    · have hw : w ∈ ⨆ μ, QuantumGroup.weightSpace D ζ V μ := by rw [hT]; trivial
      induction hw using Submodule.iSup_induction' with
      | mem μ w hw => exact QuantumGroup.exists_F_pow_smul_eq_zero hq hw i
      | zero => exact ⟨0, smul_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨m, hm⟩ := ha
        obtain ⟨n, hn⟩ := hb
        refine ⟨m + n, ?_⟩
        rw [smul_add, pow_add]
        conv_lhs => arg 1; rw [← pow_add, add_comm, pow_add, mul_smul, hm, smul_zero]
        rw [zero_add, mul_smul, hn, smul_zero]
  have hrefl : ∀ (u : List I) μ, weightSpace D ζ V μ ≠ ⊥ →
      weightSpace D ζ V (D.weightWord u μ) ≠ ⊥ := by
    intro u μ hμ
    induction u with
    | nil => simpa using hμ
    | cons i u ih =>
      rw [← hwt] at ih ⊢
      rw [CartanDatum.weightWord_cons, RootDatum.reflection_apply]
      exact QuantumGroup.weightSpace_reflection_ne_bot hq hint ih i
  obtain ⟨w₀, hw₀⟩ := hD.exists_isLongestWord
  refine ⟨top, D.weightWord w₀ top, v, ⟨hwt top ▸ hv.2.1, hv.1, fun i => ?_,
    IsSimpleModule.span_singleton_eq_top _ hv.1,
    QuantumGroup.isDominant_of_singular hq hv, fun w hw => ?_, hbelow, fun μ hμ w hw hwE => ?_,
    hrefl _ _ ((Submodule.ne_bot_iff _).2 ⟨v, hwt top ▸ hv.2.1, hv.1⟩), fun x hx hx0 => ?_, ?_,
    congrArg _ (hD.weightExponent_weightWord w₀ top top)⟩⟩
  · rw [← hE', hv.2.2 i]
  · rw [← hwt] at hw
    exact QuantumGroup.mem_span_of_mem_weightSpace hv.2.1 hv.2.2 hgen hD hq hw
  · by_contra hw0
    rw [← hwt] at hw
    exact hμ (QuantumGroup.eq_of_generated hq hD ⟨hw0, hw, fun i => (hE' i w).trans (hwE i)⟩
      (IsSimpleModule.span_singleton_eq_top _ hw0) hv hgen)
  · by_contra hne
    obtain ⟨x', hx', e⟩ := hbelow _ (hrefl w₀.reverse _ hne)
    rw [map_sub, show D.weightWord w₀.reverse (D.weightWord w₀ top) = top by
        simpa using D.weightWord_reverse_apply w₀.reverse top, ← D.rootHom_wordProd,
      sub_right_inj] at e
    have e' : x = D.wordProd w₀ x' := by
      have h1 := LinearEquiv.congr_fun (D.wordProd_reverse_mul w₀.reverse) x
      rw [List.reverse_reverse, LinearEquiv.mul_apply] at h1
      rw [← hD.rootHom_injective e]
      exact h1.symm
    exact hx0 (le_antisymm (e' ▸ hw₀.wordProd_nonpos hx') hx)
  · have h1 := D.weightPairing_weightWord w₀ top (D.wordProd w₀.reverse D.twoRho)
    have h2 := LinearEquiv.congr_fun (D.wordProd_reverse_mul w₀.reverse) D.twoRho
    rw [List.reverse_reverse, LinearEquiv.mul_apply] at h2
    rw [h2, hw₀.wordProd_reverse_twoRho hD, map_neg] at h1
    exact h1

end Canon.LusztigSpecialisation

end
