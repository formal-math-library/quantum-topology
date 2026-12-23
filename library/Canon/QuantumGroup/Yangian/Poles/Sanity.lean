/-
Tests of the pole sets of Yangian modules and of non-congruence.
-/
import Canon.Analysis.RationalSeries.Sanity
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.ModuleWeights
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruentTensor
import Canon.Lemmas.QuantumGroup.Yangian.ContourModes
import Canon.Lemmas.QuantumGroup.Yangian.CurrentPoles
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.ScaledSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TwoNodeEval
import Canon.Lemmas.QuantumGroup.Yangian.WeightSpacePoles
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Tests of poles and non-congruence

Strips of width one are non-congruent; on the two-dimensional evaluation module at `a` of the
Yangian of `𝔰𝔩₂` the fields have the one pole `a` and the inverses add `a + ħ` and `a - ħ`.

For semisimple Lie algebras the modules of Gautam and Toledano Laredo, the integrable ones in
category `𝒪`, are the finite-dimensional ones, and the poles are those on the weight spaces.  The
generators are contour integrals round the poles, the curves of the functor exist exactly for the
non-congruent modules, and almost all tensor products of non-congruent modules are non-congruent.
-/

noncomputable section

namespace YangianPolesTests

open QuantumGroup hiding weightSpace
open QuantumGroup.Yangian YangianEvalSlTwo YangianTwoNodes
open QuantumGroup.CartanDatum.SimplyLacedExamples (twoNodes)

variable {h a : ℂ}

/-! ### Non-congruent sets -/

/-- A strip of width one is non-congruent. -/
theorem isNonCongruent_strip (b : ℝ) :
    Complex.IsNonCongruent {z : ℂ | b ≤ z.re ∧ z.re < b + 1} := by
  intro x hx y hy n hn
  have h : x.re - y.re = n := by simpa using congrArg Complex.re hn
  have h1 : (n : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < n := by linarith [hy.2, hx.1]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  omega

/-- One point is non-congruent. -/
theorem isNonCongruent_singleton (a : ℂ) : Complex.IsNonCongruent {a} := by
  intro x hx y hy n hn
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy, sub_self] at hn
  exact_mod_cast hn.symm

/-- Two points one apart are congruent. -/
theorem not_isNonCongruent_pair (a : ℂ) : ¬ Complex.IsNonCongruent {a, a + 1} := fun h =>
  absurd (h (a + 1) (by simp) a (by simp) 1 (by simp)) one_ne_zero

/-- Two points two apart are congruent. -/
theorem not_isNonCongruent_two : ¬ Complex.IsNonCongruent {0, 2} := fun h =>
  absurd (h 2 (by simp) 0 (by simp) 2 (by simp)) two_ne_zero

/-- Two points that differ by `1/2` are non-congruent. -/
theorem isNonCongruent_half : Complex.IsNonCongruent {0, 1 / 2} := by
  refine fun x hx y hy n hn => ?_
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simpa using hn.symm
  · exfalso
    have h : ((-1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * hn
    have := Int.cast_injective h
    omega
  · exfalso
    have h : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; linear_combination 2 * hn
    have := Int.cast_injective h
    omega
  · simpa using hn.symm

/-- The sets `{0}` and `{1/2}` are non-congruent to each other, `{0}` and `{3}` are not. -/
theorem areNonCongruent_examples :
    Complex.AreNonCongruent {0} {1 / 2} ∧ ¬ Complex.AreNonCongruent {0} {3} := by
  refine ⟨fun x hx y hy => ?_, fun h => ?_⟩
  · obtain rfl : x = 0 := hx
    obtain rfl : y = 1 / 2 := hy
    exact isNonCongruent_half 0 (Or.inl rfl) (1 / 2) (Or.inr rfl)
  · exact absurd (h 0 rfl 3 rfl (-3) (by simp)) (by decide)

/-- The relation is symmetric. -/
theorem areNonCongruent_comm (A B : Set ℂ) :
    Complex.AreNonCongruent A B ↔ Complex.AreNonCongruent B A := by
  constructor <;> exact fun h a ha b hb n hn =>
    neg_eq_zero.1 (h b hb a ha (-n) (by push_cast; linear_combination -hn))

/-- A set is non-congruent exactly when it is non-congruent to itself, and a union is so exactly
when both parts are and are non-congruent to each other. -/
theorem isNonCongruent_union (A B : Set ℂ) :
    Complex.IsNonCongruent (A ∪ B) ↔
      Complex.IsNonCongruent A ∧ Complex.IsNonCongruent B ∧ Complex.AreNonCongruent A B := by
  refine ⟨fun h => ⟨fun a ha b hb => h a (Or.inl ha) b (Or.inl hb),
    fun a ha b hb => h a (Or.inr ha) b (Or.inr hb), fun a ha b hb => h a (Or.inl ha) b (Or.inr hb)⟩,
    ?_⟩
  rintro ⟨hA, hB, hAB⟩ a (ha | ha) b (hb | hb)
  · exact hA a ha b hb
  · exact hAB a ha b hb
  · exact (areNonCongruent_comm A B).1 hAB a ha b hb
  · exact hB a ha b hb

/-! ### The evaluation module -/

/-- Example: for `ħ ≠ 0` both `x^±(u)` of the evaluation module at `a` have the single pole
`a`. -/
theorem xPoles_eval (hh : h ≠ 0) (s : Bool) :
    xPoles CartanDatum.slTwo h (Eval h a) s 0 = {a} := by
  rw [xPoles, RationalSeries.poles_const_smul hh,
    show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
  cases s
  · exact RationalSeries.Sanity.poles_geometric a (evalEnd_ne_zero 1 0 (by simp))
  · exact RationalSeries.Sanity.poles_geometric a (evalEnd_ne_zero 0 1 (by simp))

/-- At `ħ = 0` the fields `x^±(u) = 0` have no poles, although the operators `x^±_r` of the
evaluation module do not vanish. -/
theorem xPoles_eval_zero (s : Bool) : xPoles CartanDatum.slTwo 0 (Eval 0 a) s 0 = ∅ := by
  simp [xPoles, RationalSeries.poles_zero]

/-- Example: for `ħ ≠ 0` on the evaluation module `ξ(u)` has the single pole `a`. -/
theorem xiPoles_eval (hh : h ≠ 0) : xiPoles CartanDatum.slTwo h (Eval h a) 0 = {a} := by
  rw [xiPoles, RationalSeries.poles_const_smul hh,
    show xiOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiOp_eval r]
  exact RationalSeries.Sanity.poles_geometric a (evalEnd_ne_zero 0 0 (by simp))

/-- At `ħ = 0` the series `ξ(u) = 1` has no pole. -/
theorem xiPoles_eval_zero : xiPoles CartanDatum.slTwo 0 (Eval 0 a) 0 = ∅ := by
  simp [xiPoles, RationalSeries.poles_zero]

/-- On a finite-dimensional module `ξ_i(u)` has finitely many poles. -/
theorem xiPoles_finite {I : Type} [Fintype I] (C : CartanDatum I) (h : ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    [FiniteDimensional ℂ V] (i : I) : (xiPoles C h V i).Finite := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [xiPoles, RationalSeries.poles_zero]
  · obtain ⟨P, K, hP, -⟩ := GTL.exists_isPoleBound
      (Algebra.lsmul ℂ ℂ V : Yangian C h →ₐ[ℂ] Module.End ℂ V)
    rw [xiPoles, RationalSeries.poles_const_smul hh]
    exact (P i).finite_toSet.subset (hP.xiSeq_adapted i).poles_subset

/-- On a finite-dimensional module the poles of `x^±_i(u)` are among those of `ξ_i(u)`. -/
theorem xPoles_subset_xiPoles {I : Type} [Fintype I] (C : CartanDatum I) (h : ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    [FiniteDimensional ℂ V] (s : Bool) (i : I) : xPoles C h V s i ⊆ xiPoles C h V i := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [xPoles, RationalSeries.poles_zero]
  · obtain ⟨P, K, hP, -⟩ := GTL.exists_isPoleBound
      (Algebra.lsmul ℂ ℂ V : Yangian C h →ₐ[ℂ] Module.End ℂ V)
    rw [xPoles, xiPoles, RationalSeries.poles_const_smul hh, RationalSeries.poles_const_smul hh]
    exact hP.poles_xSeq_subset_poles_xiSeq s i

/-- As `ξ_i(u) = 1 + [x^+_i(u), x^-_{i,0}] = 1 + [x^+_{i,0}, x^-_i(u)]`, the poles of `ξ_i(u)`
are poles of `x^+_i(u)` and of `x^-_i(u)`. -/
theorem xiPoles_subset_xPoles {I : Type} (C : CartanDatum I) (h : ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    (s : Bool) (i : I) : xiPoles C h V i ⊆ xPoles C h V s i := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp [xiPoles, RationalSeries.poles_zero]
  rw [xPoles, xiPoles, RationalSeries.poles_const_smul hh, RationalSeries.poles_const_smul hh]
  intro z hz g hg
  let ρ : Yangian C h →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  have hg' : ∀ f : Polynomial ℂ, GTL.evalSeq (GTL.xSeq ρ s i) (f * g) = 0 :=
    GTL.isGeneratingPoly_iff.1 hg
  refine hz g (GTL.isGeneratingPoly_iff (c := GTL.xiSeq ρ i) |>.2 fun f => ?_)
  cases s
  · rw [← GTL.evalSeq_commutator_left, hg', mul_zero, zero_mul, sub_zero]
  · rw [← GTL.evalSeq_commutator_right, hg', mul_zero, zero_mul, sub_zero]

/-! ### Non-congruent modules -/

/-- On finite-dimensional modules non-congruence is that of the poles of each `ξ_i(u)`. -/
theorem isNonCongruentModule_iff {I : Type} [Fintype I] (C : CartanDatum I) (h : ℂ) (V : Type)
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    [FiniteDimensional ℂ V] :
    IsNonCongruentModule C h V ↔ ∀ i, Complex.IsNonCongruent (xiPoles C h V i) := by
  have e : ∀ s i, xPoles C h V s i = xiPoles C h V i := fun s i =>
    (xPoles_subset_xiPoles C h V s i).antisymm (xiPoles_subset_xPoles C h V s i)
  simp only [IsNonCongruentModule, e]
  exact ⟨fun H i => H.2 true i, fun H => ⟨inferInstance, fun _ i => H i⟩⟩

instance : FiniteDimensional ℂ (Eval h a) :=
  inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))

/-- Example: the evaluation modules are non-congruent, also when `ħ` is an integer, so that the
poles `a ± ħ` of the inverse fields are congruent to `a`. -/
theorem isNonCongruentModule_eval (h a : ℂ) :
    IsNonCongruentModule CartanDatum.slTwo h (Eval h a) := by
  rw [isNonCongruentModule_iff, Fin.forall_fin_one]
  rcases eq_or_ne h 0 with rfl | hh
  · rw [xiPoles_eval_zero]
    exact fun x hx => hx.elim
  · rw [xiPoles_eval hh]
    exact isNonCongruent_singleton a

/-- A linear image of a series has no new poles. -/
theorem poles_comp_subset {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (L : M →ₗ[ℂ] N) (c : ℕ → M) :
    RationalSeries.poles (fun r => L (c r)) ⊆ RationalSeries.poles c := fun z hz g hg =>
  hz g (GTL.isGeneratingPoly_iff.2 fun f => by
    rw [← GTL.map_evalSeq, GTL.isGeneratingPoly_iff.1 hg, map_zero])

/-- Non-example: the sum of two evaluation modules at points one apart is congruent. -/
theorem not_isNonCongruentModule_prod (hh : h ≠ 0) :
    ¬IsNonCongruentModule CartanDatum.slTwo h (Eval h a × Eval h (a + 1)) := fun H => by
  let L₁ : Module.End ℂ (Eval h a × Eval h (a + 1)) →ₗ[ℂ] Module.End ℂ (Eval h a) :=
    LinearMap.lcomp ℂ _ (LinearMap.inl ℂ (Eval h a) (Eval h (a + 1))) ∘ₗ
      LinearMap.compRight ℂ (LinearMap.fst ℂ (Eval h a) (Eval h (a + 1)))
  let L₂ : Module.End ℂ (Eval h a × Eval h (a + 1)) →ₗ[ℂ] Module.End ℂ (Eval h (a + 1)) :=
    LinearMap.lcomp ℂ _ (LinearMap.inr ℂ (Eval h a) (Eval h (a + 1))) ∘ₗ
      LinearMap.compRight ℂ (LinearMap.snd ℂ (Eval h a) (Eval h (a + 1)))
  let c := xOp CartanDatum.slTwo h (Eval h a × Eval h (a + 1)) true 0
  have e₁ : ∀ r, L₁ (c r) = xOp CartanDatum.slTwo h (Eval h a) true 0 r :=
    fun r => LinearMap.ext fun v => by
      simp [L₁, c, xOp]
  have e₂ : ∀ r, L₂ (c r) = xOp CartanDatum.slTwo h (Eval h (a + 1)) true 0 r :=
    fun r => LinearMap.ext fun v => by
      simp [L₂, c, xOp]
  have h₁ := poles_comp_subset L₁ c
  have h₂ := poles_comp_subset L₂ c
  simp only [e₁, e₂] at h₁ h₂
  have hp : ∀ z, z ∈ RationalSeries.poles c → z ∈ xPoles CartanDatum.slTwo h
      (Eval h a × Eval h (a + 1)) true 0 := fun z hz => by
    rwa [xPoles, RationalSeries.poles_const_smul hh]
  have ha : a ∈ RationalSeries.poles c := h₁ <| by
    rw [← RationalSeries.poles_const_smul hh]
    exact (xPoles_eval hh true).ge rfl
  have ha' : a + 1 ∈ RationalSeries.poles c := h₂ <| by
    rw [← RationalSeries.poles_const_smul hh]
    exact (xPoles_eval hh true).ge rfl
  exact absurd (H.2 true 0 (a + 1) (hp _ ha') a (hp _ ha) 1 (by simp)) one_ne_zero

/-- Non-example: an infinite sum of copies of an evaluation module is not non-congruent. -/
theorem not_isNonCongruentModule_finsupp :
    ¬IsNonCongruentModule CartanDatum.slTwo h (ℕ →₀ Eval h a) := fun H => by
  have := H.1
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := Module.Finite.of_injective
    (Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton ℂ (Eval h a) (topVector h a)))
    (Finsupp.mapRange_injective _ (zero_smul ℂ (topVector h a)) (smul_left_injective ℂ fun e =>
      by simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from e) 0))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ))
  exact not_finite ℕ

/-- Non-example: the regular module, generated by one element, is not non-congruent: the elements
`ξ_r` are linearly independent, as their eigenvalues `a ^ r` on the evaluation modules at `a`
are. -/
theorem not_isNonCongruentModule_regular :
    ¬IsNonCongruentModule CartanDatum.slTwo h (Yangian CartanDatum.slTwo h) := fun H => by
  have := H.1
  have hξ : LinearIndependent ℂ (xi CartanDatum.slTwo h 0) := by
    let L : Yangian CartanDatum.slTwo h →ₗ[ℂ] ℂ → ℂ := LinearMap.pi fun a =>
      (evalBasis h a).coord 0 ∘ₗ (Algebra.lsmul ℂ ℂ (Eval h a)).toLinearMap.flip (topVector h a)
    refine .of_comp L ?_
    have hL : L ∘ xi CartanDatum.slTwo h 0 = fun r => ⇑(powMonoidHom r : ℂ →* ℂ) :=
      funext fun r => funext fun a => (congrFun (xiOp_eval_apply r (topVector h a)) 0).trans (by
        simp [topVector])
    refine hL ▸ (linearIndependent_monoidHom ℂ ℂ).comp (powMonoidHom ·) fun m n hmn => ?_
    have h2 : (2 : ℂ) ^ m = 2 ^ n := DFunLike.congr_fun hmn 2
    exact Nat.pow_right_injective le_rfl (show 2 ^ m = 2 ^ n by exact_mod_cast h2)
  have := hξ.finite
  exact not_finite ℕ

/-- Example: the fields of the two factors of `𝔰𝔩₂ × 𝔰𝔩₂` have poles of their own. -/
theorem xPoles_twoNodes (hh : h ≠ 0) (a : Fin 2 → ℂ) (s : Bool) (i : Fin 2) :
    xPoles twoNodes h (∀ k, NodeEval h (a k) k) s i = {a i} := by
  obtain ⟨v, hv⟩ := exists_x_smul_ne_zero (h := h) a s i
  rw [xPoles, RationalSeries.poles_const_smul hh,
    show xOp twoNodes h (∀ k, NodeEval h (a k) k) s i =
      fun r => a i ^ r • xOp twoNodes h _ s i 0 from
      funext fun r => LinearMap.ext (x_smul a s i r)]
  exact RationalSeries.Sanity.poles_geometric _ fun e => hv (LinearMap.congr_fun e v)

/-- Example: a module is non-congruent although poles of different nodes differ by one. -/
theorem isNonCongruentModule_twoNodes (hh : h ≠ 0) :
    IsNonCongruentModule twoNodes h (∀ k, NodeEval h (![0, 1] k) k) :=
  ⟨inferInstance, fun s i => (xPoles_twoNodes hh _ s i).symm ▸ isNonCongruent_singleton _⟩

/-! ### The inverse fields -/

open PowerSeries in
/-- The series `1 + e t/(1 - b t)` and `1 - e t/(1 - (b - e) t)` are inverse to each other. -/
theorem mk_mul_mk (b e : ℂ) :
    (PowerSeries.mk fun n => if n = 0 then 1 else e * b ^ (n - 1)) *
      (PowerSeries.mk fun n => if n = 0 then 1 else -e * (b - e) ^ (n - 1)) = 1 := by
  have key : ∀ b e : ℂ, (1 - C b * X) *
      (PowerSeries.mk fun n => if n = 0 then 1 else e * b ^ (n - 1)) = 1 - C (b - e) * X := by
    intro b e
    ext n
    rcases n with _ | _ | n <;>
      simp [sub_mul, mul_assoc, coeff_one, pow_succ]
    ring
  have h1 := key b e
  have h2 := key (b - e) (-e)
  rw [sub_neg_eq_add, sub_add_cancel] at h2
  have hne : ∀ b : ℂ, (1 : ℂ⟦X⟧) - C b * X ≠ 0 := fun b hb => by
    simpa using congrArg constantCoeff hb
  apply mul_left_cancel₀ (mul_ne_zero (hne b) (hne (b - e)))
  linear_combination ((1 - C (b - e) * X) *
    (PowerSeries.mk fun n => if n = 0 then 1 else -e * (b - e) ^ (n - 1))) * h1 +
    (1 - C (b - e) * X) * h2

/-- The inverse series of `ξ(u)` on the evaluation module. -/
theorem xiInvOp_eval (r : ℕ) :
    xiInvOp CartanDatum.slTwo h (Eval h a) 0 r =
      evalDiag h a ![-h * (a - h) ^ r, h * (a + h) ^ r] := by
  set f := PowerSeries.mk fun n => if n = 0 then 1 else
    h • xiOp CartanDatum.slTwo h (Eval h a) 0 (n - 1)
  set g : PowerSeries (Module.End ℂ (Eval h a)) := PowerSeries.map (evalDiag h a)
    (PowerSeries.mk fun n => if n = 0 then 1 else
      ![-h * (a - h) ^ (n - 1), h * (a + h) ^ (n - 1)])
  have hf : f = PowerSeries.map (evalDiag h a) (PowerSeries.mk fun n => if n = 0 then 1 else
      ![h * a ^ (n - 1), -h * a ^ (n - 1)]) := by
    ext n : 1
    rcases n with _ | n
    · simp [f]
    · simp only [f, PowerSeries.coeff_mk, PowerSeries.coeff_map, Nat.add_one_ne_zero, if_false]
      rw [xiOp_eval, smul_smul, ← map_smul]
      refine congrArg (evalEnd h a) ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  have hgf : g * f = 1 := by
    rw [hf, ← map_mul, ← map_one (PowerSeries.map (evalDiag h a))]
    congr 1
    ext n j
    fin_cases j
    · have := congrArg (PowerSeries.coeff n) (mk_mul_mk a h)
      rw [mul_comm] at this
      simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at this ⊢
      rw [PowerSeries.coeff_one] at this ⊢
      convert this using 1
      · simp only [Finset.sum_apply, Pi.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · split_ifs <;> simp
    · have := congrArg (PowerSeries.coeff n) (mk_mul_mk a (-h))
      rw [mul_comm] at this
      simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] at this ⊢
      rw [PowerSeries.coeff_one] at this ⊢
      convert this using 1
      · simp only [Finset.sum_apply, Pi.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      · split_ifs <;> simp
  have hinv : PowerSeries.invOfUnit f 1 = g := by
    have h1 := PowerSeries.mul_invOfUnit f 1 (by simp [f])
    calc PowerSeries.invOfUnit f 1 = g * f * PowerSeries.invOfUnit f 1 := by rw [hgf, one_mul]
      _ = g := by rw [mul_assoc, h1, mul_one]
  change PowerSeries.coeff (r + 1) (PowerSeries.invOfUnit f 1) = _
  rw [hinv]
  simp [g]

/-- The inverse series begins with `1 - ħ ξ_{i,0} u⁻¹`. -/
theorem xiInvOp_zero {I : Type} (C : CartanDatum I) (h : ℂ) (V : Type) [AddCommGroup V]
    [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V] (i : I) :
    xiInvOp C h V i 0 = -(h • xiOp C h V i 0) := by
  rw [xiInvOp]
  set f := PowerSeries.mk fun n => if n = 0 then 1 else h • xiOp C h V i (n - 1) with hf
  have h1 : f * PowerSeries.invOfUnit f 1 = 1 := PowerSeries.mul_invOfUnit f 1 (by simp [hf])
  have h2 := congrArg (PowerSeries.coeff 1) h1
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_one] at h2
  simp [hf] at h2
  rw [hf]
  exact eq_neg_of_add_eq_zero_left h2

/-- Example: for `ħ ≠ 0` the pole set of the evaluation module at `a` consists of `a` and
`a ± ħ`. -/
theorem poleSet_eval (hh : h ≠ 0) :
    poleSet CartanDatum.slTwo h (Eval h a) = {a, a - h, a + h} := by
  have hinv : RationalSeries.poles (xiInvOp CartanDatum.slTwo h (Eval h a) 0) =
      {a - h, a + h} := by
    rw [show xiInvOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiInvOp_eval r]
    have sp : ∀ g : Polynomial ℂ, LinearRecurrence.starProd g
        (fun r => evalDiag h a ![-h * (a - h) ^ r, h * (a + h) ^ r]) =
          evalDiag h a ![-h * g.eval (a - h), h * g.eval (a + h)] := by
      intro g
      induction g using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [LinearRecurrence.starProd, Polynomial.sum_add_index _ _ _ (by simp)
          (fun n x y => add_smul x y _)]
        change LinearRecurrence.starProd p _ + LinearRecurrence.starProd q _ = _
        rw [hp, hq, ← map_add]
        congr 1
        ext j
        fin_cases j <;> simp [mul_add]
      | monomial n c =>
        rw [LinearRecurrence.starProd, Polynomial.sum_monomial_index _ _ (by simp)]
        change c • evalEnd h a _ = evalEnd h a _
        rw [← map_smul]
        refine congrArg (evalEnd h a) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
    ext z
    constructor
    · intro hz
      have := hz ((Polynomial.X - Polynomial.C (a - h)) * (Polynomial.X - Polynomial.C (a + h)))
        fun i => by rw [sp, ← map_zero (evalDiag h a)]; congr 1; ext j; fin_cases j <;> simp
      simpa [sub_eq_zero] using this
    · intro hz g hg
      have h0 := hg 0
      rw [pow_zero, one_mul, sp] at h0
      have h1 : Matrix.diagonal ![-h * g.eval (a - h), h * g.eval (a + h)] = 0 :=
        (evalEnd h a).injective (h0.trans (map_zero _).symm)
      have h2 := congrFun (congrFun h1 0) 0
      have h3 := congrFun (congrFun h1 1) 1
      simp [hh] at h2 h3
      rcases hz with rfl | rfl <;> assumption
  ext z
  simp [poleSet, Fin.exists_fin_one, xiPoles_eval hh, xPoles_eval hh, hinv, or_assoc, or_comm]

/-! ### Eigenvalues and weights -/

/-- Example: the eigenvalues `(u - a + ħ)/(u - a)` and `(u - a - ħ)/(u - a)` have the zeros
`a ± ħ` and the pole `a`. -/
theorem eigenvalueZerosPoles_eval (hh : h ≠ 0) :
    eigenvalueZerosPoles CartanDatum.slTwo h (Eval h a) = {a, a - h, a + h} := by
  have zeros : ∀ e z : ℂ, e ≠ 0 →
      ((z ∈ RationalSeries.poles (fun r : ℕ => h * a ^ r • e) ∨
        1 + h * RationalSeries.value (fun r : ℕ => a ^ r • e) z = 0) ↔
      (z = a ∨ z = a - h * e)) := by
    intro e z he
    have hp : (fun r : ℕ => h * a ^ r • e) = fun r : ℕ => a ^ r • (h * e) :=
      funext fun r => mul_smul_comm _ _ _
    rw [hp, RationalSeries.Sanity.poles_geometric a (mul_ne_zero hh he), Set.mem_singleton_iff]
    by_cases hz : z = a
    · simp [hz]
    · have h0 : z - a ≠ 0 := sub_ne_zero.2 hz
      have hrw : 1 + h * ((z - a)⁻¹ • e) = (z - (a - h * e)) / (z - a) := by
        rw [smul_eq_mul]; field_simp; ring
      rw [RationalSeries.Sanity.value_geometric a e hz, hrw, div_eq_zero_iff, sub_eq_zero]
      simp [h0]
  ext z
  constructor
  · rintro ⟨i, γ, v, hv, hγ, hz⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have e0 : ∀ r, a ^ r * (v : Fin 2 → ℂ) 0 = γ r * (v : Fin 2 → ℂ) 0 := fun r => by
      have := congrFun ((xiOp_eval_apply r v).symm.trans (hγ r)) 0
      simpa using this.trans (Pi.smul_apply (γ r) (v : Fin 2 → ℂ) 0)
    have e1 : ∀ r, -(a ^ r * (v : Fin 2 → ℂ) 1) = γ r * (v : Fin 2 → ℂ) 1 := fun r => by
      have := congrFun ((xiOp_eval_apply r v).symm.trans (hγ r)) 1
      simpa using this.trans (Pi.smul_apply (γ r) (v : Fin 2 → ℂ) 1)
    by_cases hv0 : (v : Fin 2 → ℂ) 0 = 0
    · have hv1 : (v : Fin 2 → ℂ) 1 ≠ 0 := fun hv1 => hv <| by
        funext j
        fin_cases j <;> assumption
      have hγ' : γ = fun r : ℕ => a ^ r • (-1 : ℂ) := funext fun r => by
        apply mul_right_cancel₀ hv1
        rw [← e1 r, smul_eq_mul]; ring
      rw [hγ', zeros _ z (by norm_num)] at hz
      rcases hz with rfl | rfl <;> simp
    · have hγ' : γ = fun r : ℕ => a ^ r • (1 : ℂ) := funext fun r => by
        apply mul_right_cancel₀ hv0
        rw [← e0 r, smul_eq_mul]; ring
      rw [hγ', zeros _ z one_ne_zero] at hz
      rcases hz with rfl | rfl <;> simp
  · intro hz
    have top : ∀ z, z = a ∨ z = a - h →
        z ∈ eigenvalueZerosPoles CartanDatum.slTwo h (Eval h a) := by
      intro z hz
      refine ⟨0, fun r => a ^ r • (1 : ℂ), topVector h a,
        fun e => by simpa using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from e) 0, fun r => ?_,
        (zeros 1 z one_ne_zero).2 (by simpa using hz)⟩
      refine (xiOp_eval_apply r (topVector h a)).trans ?_
      change _ = (a ^ r • (1 : ℂ)) • (![1, 0] : Fin 2 → ℂ)
      ext j
      fin_cases j <;> simp [topVector]
    rcases hz with rfl | rfl | rfl
    · exact top _ (Or.inl rfl)
    · exact top _ (Or.inr rfl)
    · refine ⟨0, fun r => a ^ r • (-1 : ℂ), bottomVector h a,
        fun e => by simpa using congrFun (show (![0, 1] : Fin 2 → ℂ) = 0 from e) 1, fun r => ?_,
        (zeros (-1) _ (by norm_num)).2 (Or.inr (by ring))⟩
      refine (xiOp_eval_apply r (bottomVector h a)).trans ?_
      change _ = (a ^ r • (-1 : ℂ)) • (![0, 1] : Fin 2 → ℂ)
      ext j
      fin_cases j <;> simp [bottomVector]

/-- The highest vector has weight `1` and no other complex weight. -/
theorem topVector_mem_weightSpace (n : ℂ) :
    topVector h a ∈ weightSpace CartanDatum.slTwo h (Eval h a) (fun _ => n) ↔ n = 1 := by
  simp only [weightSpace, Submodule.mem_iInf, Fin.forall_fin_one, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hd : CartanDatum.slTwo.d 0 = 1 := rfl
  rw [hd, Nat.cast_one, one_mul]
  constructor
  · intro e
    have := congrFun ((xiOp_eval_apply 0 (topVector h a)).symm.trans e) 0
    have e2 : (1 : ℂ) = n * 1 := by
      simpa [topVector] using this.trans (Pi.smul_apply n (![1, 0] : Fin 2 → ℂ) 0)
    rw [mul_one] at e2
    exact e2.symm
  · rintro rfl
    refine (xiOp_eval_apply 0 (topVector h a)).trans ?_
    change _ = (1 : ℂ) • (![1, 0] : Fin 2 → ℂ)
    ext j
    fin_cases j <;> simp [topVector]

open YangianScaledSlTwo in
/-- For the symmetrizer `2` the vector on which `ξ_0 = 2 α^∨` acts by `2` has weight `1`, not
weight `2`. -/
theorem scaledTop_mem_weightSpace (n : ℂ) :
    top ∈ weightSpace datum 0 Space (fun _ => n) ↔ n = 1 := by
  simp only [weightSpace, Submodule.mem_iInf, Fin.forall_fin_one, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change xi datum 0 0 0 • top - (((2 : ℕ) : ℂ) * n) • top = 0 ↔ n = 1
  rw [xi_smul_top, ← sub_smul, smul_eq_zero, or_iff_left top_ne_zero, sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h]; norm_num⟩
  push_cast at h
  linear_combination -h / 2

/-! ### All modules -/

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- For `ħ = 0` the eigenvalue `1` has no zero and no pole. -/
theorem eigenvalueZerosPoles_zero [Module (Yangian C 0) V]
    [IsScalarTower ℂ (Yangian C 0) V] : eigenvalueZerosPoles C 0 V = ∅ := by
  simp [eigenvalueZerosPoles, RationalSeries.poles_zero]

variable [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- The zeros and poles of the eigenvalues lie in `σ(V)`. -/
theorem eigenvalueZerosPoles_subset_poleSet [Fintype I] :
    eigenvalueZerosPoles C ħ V ⊆ poleSet C ħ V := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp [eigenvalueZerosPoles_zero]
  rintro z ⟨i, γ, v, hv, hγ, hz⟩
  obtain ⟨P, K, hP, he⟩ := GTL.exists_isPoleBound
    (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
    by_contra! hall
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
  refine GTL.eigenSet_subset_poleSet hP (fun j w hw => ?_) i
    ⟨γ, φ.smulRight v, fun e => smul_ne_zero hφ hv (LinearMap.congr_fun e v),
      fun r => LinearMap.ext fun x => ?_, hz.imp_left fun h => ?_⟩
  · rw [he j] at hw
    refine Set.mem_iUnion.2 ⟨j, Or.inr ?_⟩
    simp only [xPoles, RationalSeries.poles_const_smul hħ]
    exact hw
  · change xiOp C ħ V i r (φ x • v) = γ r • φ x • v
    rw [map_smul, hγ r, smul_comm]
  · rwa [show (fun r => ħ * γ r) = fun r => ħ • γ r from rfl,
      RationalSeries.poles_const_smul hħ] at h

/-- The weight spaces of a finite-dimensional module span it. -/
theorem iSup_weightSpace : ⨆ μ : I → ℂ, weightSpace C ħ V μ = ⊤ :=
  eq_top_iff.2 ((GTL.iSup_weightSpace_eq_top C ħ V).ge.trans
    (iSup_le fun _ => le_iSup (fun μ : I → ℂ => weightSpace C ħ V μ) _))

omit [FiniteDimensional ℂ V] in
/-- A weight space is an intersection of Mathlib's eigenspaces: those of the operators `ξ_{i,0}`
for the eigenvalues `d_i μ_i`. -/
theorem weightSpace_eq_iInf_eigenspace (μ : I → ℂ) :
    weightSpace C ħ V μ =
      ⨅ i, Module.End.eigenspace (Algebra.lsmul ℂ ℂ V (xi C ħ i 0)) ((C.d i : ℂ) * μ i) := by
  ext v
  simp [weightSpace, xiOp, sub_eq_zero]

omit [FiniteDimensional ℂ V] in
/-- A highest weight vector with eigenvalues `c` has the weight `λ` with
`d_i λ(α_i^∨) = c_{i,0}`, and no other: the weight is determined by `c`. -/
theorem isHighestWeightVector_weight {c : I → ℕ → ℂ} {v : V}
    (hv : IsHighestWeightVector C ħ c v) (μ : I → ℂ) :
    v ∈ weightSpace C ħ V μ ↔ μ = fun i => c i 0 / (C.d i : ℂ) := by
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, xiOp, Algebra.lsmul_coe]
  constructor
  · intro h
    funext i
    have := smul_left_injective ℂ hv.1 ((hv.2.2.1 i 0).symm.trans (h i))
    rw [this, mul_div_cancel_left₀ _ (hd i)]
  · rintro rfl i
    rw [hv.2.2.1 i 0, mul_div_cancel₀ _ (hd i)]

/-! ### The definitions of Gautam and Toledano Laredo

For a semisimple Lie algebra their modules are the direct sums of finite-dimensional weight spaces
whose weights lie below finitely many elements, such that for each weight `μ` and each `i` only
finitely many of the `μ - n α_i` are weights.  They take poles weight space by weight space. -/

open Checks.PathResidues in
/-- The generators `x^±_{i,r}` are the integrals `ħ⁻¹ ∮ u^r x^±_i(u) du` along closed curves round
the poles of `x^±_i(u)`. -/
theorem xOp_eq_curveIntegral (hħ : ħ ≠ 0) {ι : Type} [Fintype ι] {a : ι → ℂ}
    {γ : ∀ j, Path (a j) (a j)} {s : Bool} {i : I} (hγ : Encloses γ (xPoles C ħ V s i) ∅)
    (L : Module.End ℂ V →ₗ[ℂ] ℂ) (r : ℕ) :
    L (xOp C ħ V s i r) = ħ⁻¹ * ((2 * Real.pi * Complex.I)⁻¹ * ∑ j, ∫ᶜ z in γ j,
      form (fun z => z ^ r * L (ħ • RationalSeries.value (xOp C ħ V s i) z)) z) :=
  ContourModes.map_x_eq_curveIntegral hħ hγ L r subset_rfl

open Checks.PathResidues in
/-- The functor of Gautam and Toledano Laredo is given by integrals along curves that enclose the
poles of `x^±_i(u)` and none of their translates by nonzero integers.  These curves exist for the
non-congruent modules and for no others. -/
theorem isNonCongruentModule_iff_exists_encloses (hħ : ħ ≠ 0) :
    IsNonCongruentModule C ħ V ↔ ∀ s i,
      ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (γ : ∀ j, Path (a j) (a j)),
        Encloses γ (xPoles C ħ V s i)
          {z | ∃ p ∈ xPoles C ħ V s i, ∃ n : ℤ, n ≠ 0 ∧ p + n = z} :=
  ContourModes.isNonCongruentModule_iff_exists_encloses hħ

variable [Fintype I]

omit [FiniteDimensional ℂ V] in
/-- Non-congruence is the condition of the source on the modules of the source. -/
theorem isNonCongruentModule_iff_weightSpace (hC : C.IsFiniteType) : IsNonCongruentModule C ħ V ↔
    ((⨆ μ, weightSpace C ħ V μ = ⊤ ∧ ∀ μ, FiniteDimensional ℂ (weightSpace C ħ V μ)) ∧
      (∃ L : Finset (I → ℂ), ∀ μ, weightSpace C ħ V μ ≠ ⊥ →
        ∃ l ∈ L, ∃ β, 0 ≤ β ∧ ∀ i, l i = μ i + C.toWeight β i) ∧
      ∀ μ, weightSpace C ħ V μ ≠ ⊥ → ∀ i, ∃ N : ℕ, ∀ n ≥ N,
        weightSpace C ħ V (fun j => μ j - n * C.cartan j i) = ⊥) ∧
    ∀ s i, Complex.IsNonCongruent (⋃ μ, RationalSeries.poles fun r =>
      (ħ • xOp C ħ V s i r).domRestrict (weightSpace C ħ V μ)) := by
  rw [← IntegrableModule.finiteDimensional_iff hC, IsNonCongruentModule]
  exact and_congr_right fun _ => by simp only [WeightSpacePoles.xPoles_eq_iUnion]

/-- The set `σ(V)` consists of the poles of the fields and of the inverses on the weight spaces. -/
theorem poleSet_eq_iUnion_weightSpace : poleSet C ħ V = ⋃ μ, ⋃ i,
    (RationalSeries.poles fun r => (ħ • xiOp C ħ V i r).domRestrict (weightSpace C ħ V μ)) ∪
    (RationalSeries.poles fun r => (xiInvOp C ħ V i r).domRestrict (weightSpace C ħ V μ)) ∪
    ⋃ s, RationalSeries.poles fun r => (ħ • xOp C ħ V s i r).domRestrict (weightSpace C ħ V μ) :=
  WeightSpacePoles.poleSet_eq_iUnion C ħ V

omit [Fintype I] in
/-- A module is non-congruent if all its poles together are. -/
theorem isNonCongruentModule_of_poleSet (h : Complex.IsNonCongruent (poleSet C ħ V)) :
    IsNonCongruentModule C ħ V :=
  ⟨inferInstance, fun s i a ha b hb => h a (Set.mem_iUnion.2 ⟨i, .inr (Set.mem_iUnion.2 ⟨s, ha⟩)⟩) b
    (Set.mem_iUnion.2 ⟨i, .inr (Set.mem_iUnion.2 ⟨s, hb⟩)⟩)⟩

/-- There are finitely many poles. -/
theorem poleSet_finite : (poleSet C ħ V).Finite :=
  GTL.finite_poleSet

/-- A pole `u₀` of `x^±_k(u)` makes `u₀ + b` and `u₀ - b`, where `b = ħ d_i a_ik / 2` is not zero,
poles of `ξ_i(u)` or of its inverse. -/
theorem add_mem_poles (hħ : ħ ≠ 0) {i k : I} (hik : C.cartan i k ≠ 0) {s : Bool} {u₀ : ℂ}
    (hu : u₀ ∈ xPoles C ħ V s k) (t : Bool) : u₀ + sgn t * (ħ * C.pairing i k / 2) ∈
      xiPoles C ħ V i ∪ RationalSeries.poles (xiInvOp C ħ V i) :=
  CurrentPoles.add_shift_mem_poles hħ hik hu t

open Filter TensorProduct in
open scoped ModuleCat in
/-- For almost all `s` the tensor product `V ⊗_s W` of two non-congruent modules exists and is
non-congruent. -/
theorem eventually_exists_isNonCongruentModule (hħ : ħ ≠ 0) {V W : ModuleCat.{0} (Yangian C ħ)}
    (hV : IsNonCongruentModule C ħ V) (hW : IsNonCongruentModule C ħ W) :
    ∀ᶠ s in codiscrete ℂ, ∃ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U),
      IsDrinfeldTensor C ħ s e ∧ IsNonCongruentModule C ħ U := by
  have := hV.1
  have := hW.1
  exact GTL.eventually_notMem_poleSet_sub_add.mono fun _ hs =>
    GTL.exists_isNonCongruentModule_isDrinfeldTensor hħ hV hW hs

end YangianPolesTests

end
