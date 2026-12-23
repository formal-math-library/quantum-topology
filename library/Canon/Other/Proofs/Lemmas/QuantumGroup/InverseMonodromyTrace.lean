import Canon.Other.Proofs.Lemmas.QuantumGroup.AlternatingCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightReflection

/-!
# The inverse monodromy with a Weyl module

The inverse of the monodromy of a Weyl module with a second module, traced over that module with
`K_{2ρ}`, is a scalar. It is read on the lowest weight vectors, where both R-matrices are
triangular, and is the sum over the weights of the second module at `-(n + ρ)`.

## Main statements

* `Canon.LusztigSpecialisation.trace_inverse_monodromy_eq`
-/

noncomputable section

open Finsupp TensorProduct Module

namespace Canon

/-- The longest element sends the Weyl vector to its negative. -/
lemma CartanDatum.IsLongestWord.weightWord_reverse_weylVector {I : Type*} {D : CartanDatum I}
    {word : List I} (hword : D.IsLongestWord word) (hD : D.IsFiniteType) :
    D.weightWord word.reverse D.weylVector = -D.weylVector := by
  have h3 : D.weightWord word D.weylVector = -D.weylVector := by
    refine smul_right_injective (I → ℤ) (two_ne_zero (α := ℤ)) ?_
    simp only
    rw [← map_zsmul, ← hD.rootHom_twoRho_eq, ← D.rootHom_wordProd, hword.wordProd_twoRho hD,
      map_neg, hD.rootHom_twoRho_eq, smul_neg]
  have h4 : D.weightWord word.reverse (D.weightWord word D.weylVector) = D.weylVector := by
    simpa using D.weightWord_reverse_apply word.reverse D.weylVector
  rw [h3, map_neg] at h4
  exact neg_eq_iff_eq_neg.1 h4

namespace LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

/-- The weighted sum over the weights of a module does not change under the Weyl group. -/
lemma weightedCharacterSum_weylGroup (hD : D.IsFiniteType) {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) (x : I → ℤ) :
    weightedCharacterSum D ζ W s (g x) = weightedCharacterSum D ζ W s x := by
  rw [weightedCharacterSum, weightedCharacterSum, ← finsum_comp_equiv g.toEquiv]
  refine finsum_congr fun η => ?_
  rw [LinearEquiv.coe_toEquiv, finrank_weightSpace_weylGroup hg,
    hD.monodromyCharacter_weylGroup hg]

/-- Below the image of the highest weight under the longest element a Weyl module has no
weights. -/
lemma weightSpace_lowest_sub_eq_bot (hD : D.IsFiniteType) (hword : D.IsLongestWord word)
    {n : I → ℕ} {δ : I →₀ ℤ} (hδ : 0 ≤ δ) (hne : δ ≠ 0) :
    weightSpace D ζ (WeylModule D ζ n)
      (D.weightWord word.reverse (fun i => (n i : ℤ)) - D.weightLattice.rootHom δ) = ⊥ := by
  have := finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  by_contra hη
  obtain ⟨-, -, hmax⟩ := isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD
  obtain ⟨x, hx, he⟩ := hmax _ (weightSpace_weylGroup_ne_bot (D.weightWord_mem_weylGroup word) hη)
  rw [map_sub, D.weightWord_reverse_apply, ← D.rootHom_wordProd] at he
  have hx' : x = D.wordProd word δ :=
    hD.rootHom_injective (by linear_combination (norm := module) -he)
  have hle : D.wordProd word δ ≤ 0 := by
    rw [← Finsupp.sum_single δ, Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [show Finsupp.single i (δ i) = δ i • Finsupp.single i (1 : ℤ) by simp, map_zsmul]
    exact smul_nonpos_of_nonneg_of_nonpos (hδ i) (hword.2 i)
  exact hne ((D.wordProd word).map_eq_zero_iff.1 (le_antisymm hle (hx' ▸ hx)))

/-- The trace of the inverse monodromy after `K_{2ρ}` on both factors, a Weyl module being the
first factor, is the sum over the weights of the second at `-(n + ρ)` times the trace of `K_{2ρ}`
on the first. -/
theorem trace_inverse_monodromy_eq (hD : D.IsFiniteType) {n : I → ℕ}
    [FiniteDimensional k (WeylModule D ζ n)]
    {R : WeylModule D ζ n ⊗[k] W →ₗ[k] WeylModule D ζ n ⊗[k] W}
    (hR : IsRMatrixAction D ζ s word (WeylModule D ζ n) W R)
    {R' : W ⊗[k] WeylModule D ζ n →ₗ[k] W ⊗[k] WeylModule D ζ n}
    (hR' : IsRMatrixAction D ζ s word W (WeylModule D ζ n) R')
    (hcomm : ∀ h, Commute ((TensorProduct.comm k W (WeylModule D ζ n)).toLinearMap ∘ₗ R' ∘ₗ
        (TensorProduct.comm k (WeylModule D ζ n) W).toLinearMap ∘ₗ R :
          Module.End k (WeylModule D ζ n ⊗[k] W))
      (tensorPairAction (WeylModule D ζ n) W
        (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h)))
    {M' : Module.End k (WeylModule D ζ n ⊗[k] W)}
    (hM' : M' * ((TensorProduct.comm k W (WeylModule D ζ n)).toLinearMap ∘ₗ R' ∘ₗ
        (TensorProduct.comm k (WeylModule D ζ n) W).toLinearMap ∘ₗ R) = 1) :
    LinearMap.trace k (WeylModule D ζ n ⊗[k] W)
        (TensorProduct.map (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ))
            (Algebra.lsmul k k W (pivotalElement D ζ)) ∘ₗ M') =
      weightedCharacterSum D ζ W s (-((fun i => (n i : ℤ)) + D.weylVector)) *
        LinearMap.trace k (WeylModule D ζ n)
          (Algebra.lsmul k k (WeylModule D ζ n) (pivotalElement D ζ)) := by
  classical
  obtain ⟨hs, hword, hV, hW, hRf⟩ := hR
  obtain ⟨-, -, -, -, hR'f⟩ := hR'
  set V := WeylModule D ζ n
  set G : V ⊗[k] W →ₗ[k] V ⊗[k] W := (TensorProduct.comm k W V).toLinearMap ∘ₗ R' ∘ₗ
    (TensorProduct.comm k V W).toLinearMap with hG
  have hM'' : M' * (G * R) = 1 := hM'
  have hGR : G * R * M' = 1 := mul_eq_one_comm.1 hM''
  set g := Algebra.lsmul k k V (pivotalElement D ζ)
  set g' := Algebra.lsmul k k W (pivotalElement D ζ) with hg'
  set z := partialTraceRight (M' * g'.lTensor V) with hz
  -- the partial trace is a scalar
  have hcomm' : ∀ h, Commute M' (tensorPairAction V W
      (Coalgebra.comul (R := k) (A := LusztigSpecialisation D ζ) h)) := fun h => by
    have e := (hcomm h).eq
    change (G * R) * _ = _ * (G * R) at e
    calc _ = M' * tensorPairAction V W (Coalgebra.comul (R := k) h) * (G * R * M') := by
          rw [hGR, mul_one]
      _ = _ := by
          rw [← mul_assoc (M' * _), mul_assoc M', ← e, ← mul_assoc M', hM'', one_mul]
  have hact : ∀ (a : LusztigSpecialisation D ζ) (x : V), z (a • x) = a • z x := fun a x =>
    (LinearMap.congr_fun (commute_partialTraceRight_pivotal
      (isPivotalElement_pivotalElement hD) hcomm' a).eq x).symm
  let zA : V →ₗ[LusztigSpecialisation D ζ] V := ⟨z.toAddHom, hact⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_weylVector (D := D) (ζ := ζ) (n := n) hD
    (x := z (weylVector D ζ n)) (mapsTo_weightSpace zA _ _ weylVector_mem_weightSpace)
  have hzc : ∀ x : V, z x = c • x := fun x => by
    obtain ⟨a, ha⟩ := WeylModule.mk_surjective x
    rw [WeylModule.mk_eq_smul] at ha
    rw [← ha, hact, hc, smul_comm]
  -- a functional that reads the lowest weight
  set l : I → ℤ := fun i => (n i : ℤ)
  set w₀ := D.weightWord word.reverse
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 <| weightSpace_weylGroup_ne_bot
    (D.weightWord_mem_weylGroup word.reverse)
    (isGreatestWeight_weylModule (k := k) (ζ := ζ) (n := n) hD).2.1
  have hlow : ∀ m : Fin word.length → ℕ, m ≠ 0 → ∀ η : I → ℤ, η + monomialWeight D word m = w₀ l →
      weightSpace D ζ V η = ⊥ := fun m hm η hη => by
    obtain ⟨δ, -, hδ, hpos, hne⟩ := exists_monomialWeight_eq hD hword.1 m
    rw [eq_sub_of_add_eq hη, hδ]
    exact weightSpace_lowest_sub_eq_bot hD hword hpos (hne hm)
  obtain ⟨κ, _, bV, wtV, hbV⟩ := exists_weightBasis D ζ V hV
  obtain ⟨j, hj⟩ : ∃ j, bV.repr u j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (bV.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have hwtj : wtV j = w₀ l := by
    by_contra h
    exact hj (coord_eq_zero_of_ne bV hbV hu h)
  set p : V →ₗ[k] k := (bV.repr u j)⁻¹ • bV.coord j with hp
  have hpu : p u = 1 := by simp [hp, inv_mul_cancel₀ hj]
  have hp0 : ∀ {η : I → ℤ} {x : V}, x ∈ weightSpace D ζ V η → η ≠ w₀ l → p x = 0 :=
    fun {η x} hx h => by
      simp [hp, show bV.repr x j = 0 from coord_eq_zero_of_ne bV hbV hx
        (by rw [hwtj]; exact h.symm)]
  obtain ⟨σ, _, b, wt, hb⟩ := exists_weightBasis D ζ W hW
  set e : σ → kˣ := fun a => s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent (w₀ l) (wt a)) with he
  set φ : σ → V ⊗[k] W →ₗ[k] k := fun a =>
    LinearMap.mul' k k ∘ₗ TensorProduct.map p (b.coord a) with hφ
  have hφt : ∀ a (x : V) (y : W), φ a (x ⊗ₜ y) = p x * b.coord a y := fun a x y => by simp [hφ]
  -- the second R-matrix is diagonal on lowest vectors
  have hGu : ∀ a, G (u ⊗ₜ b a) = (e a : k) • (u ⊗ₜ b a) := fun a => by
    simp only [hG, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    obtain ⟨hfin, h⟩ := hR'f _ _ _ (hb a) _ hu
    rw [h, finsum_eq_single _ 0 fun m hm => ?_]
    · rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
      simp [he, w₀, l, rMatrixCoefficient, monomialWeight, qFactorial_zero,
        D.weightExponent_comm (wt a)]
    · obtain ⟨δ, rfl, hδ, -⟩ := exists_monomialWeight_eq hD hword.1 m
      have hF := ofForm_smul_mem_weightSpace_add (ζ := ζ)
        (isHomogeneous_formMonomialF hD hword.1 m) hu
      rw [map_neg, ← hδ, hlow m hm _ (by abel), Submodule.mem_bot] at hF
      rw [rMatrixTerm, hF, tmul_zero, smul_zero]
  -- the first is triangular
  have hφR : ∀ a, φ a ∘ₗ R = (e a : k) • φ a := fun a => by
    refine ext_weight_tmul hV hW fun η x hx θ y hy => ?_
    obtain ⟨hfin, h⟩ := hRf η θ x hx y hy
    rw [LinearMap.comp_apply, h, map_finsum _ hfin, finsum_eq_single _ 0 fun m hm => ?_]
    · rw [rMatrixTerm, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul,
        map_smul, LinearMap.smul_apply, hφt]
      by_cases hη : η = w₀ l
      · subst hη
        by_cases hθ : wt a = θ
        · subst hθ
          simp [he, rMatrixCoefficient, monomialWeight, qFactorial_zero]
        · simp [show b.coord a y = 0 from coord_eq_zero_of_ne b hb hy hθ]
      · simp [hp0 hx hη]
    · rw [rMatrixTerm, map_smul, hφt]
      by_cases hη : η + monomialWeight D word m = w₀ l
      · have hx0 : x = 0 := by
          rwa [hlow m hm η hη, Submodule.mem_bot] at hx
        simp [hx0]
      · rw [hp0 (formMonomialE_smul_mem hD hword.1 m hx) hη, zero_mul, smul_zero]
  have hterm : ∀ a, φ a (M' (u ⊗ₜ b a)) = (e a : k)⁻¹ * (e a : k)⁻¹ := fun a => by
    have hsurj : Function.Surjective G := fun y =>
      ⟨R (M' y), LinearMap.congr_fun hGR y⟩
    have hinj : Function.Injective G := LinearMap.injective_iff_surjective.2 hsurj
    have h1 : R (M' (u ⊗ₜ b a)) = (e a : k)⁻¹ • (u ⊗ₜ b a) := hinj <| by
      rw [map_smul, hGu, inv_smul_smul₀ (e a).ne_zero]
      exact LinearMap.congr_fun hGR _
    have h2 := LinearMap.congr_fun (hφR a) (M' (u ⊗ₜ b a))
    rw [LinearMap.comp_apply, h1, map_smul, hφt, hpu, one_mul] at h2
    simp only [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, mul_one] at h2
    exact (eq_inv_mul_iff_mul_eq₀ (e a).ne_zero).2 h2.symm
  have hρ : w₀ D.weylVector = -D.weylVector := hword.weightWord_reverse_weylVector hD
  -- so the scalar is the sum at `-(n + ρ)`
  have key : c = weightedCharacterSum D ζ W s (-(l + D.weylVector)) := by
    have h := congrArg p (hzc u)
    rw [map_smul, hpu, smul_eq_mul, mul_one, hz, partialTraceRight_apply b, map_sum] at h
    rw [← h, ← weightedCharacterSum_weylGroup hD (D.weightWord_mem_weylGroup word.reverse),
      map_neg, map_add, hρ, weightedCharacterSum_eq_sum_basis b hb]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpφ : ∀ t : V ⊗[k] W, p (TensorProduct.rid k V ((b.coord a).lTensor V t)) = φ a t :=
      fun t => by
        induction t with
        | zero => simp
        | tmul x y => rw [hφt]; simp [mul_comm]
        | add x y hx hy => simp only [map_add, hx, hy]
    rw [hpφ, Module.End.mul_apply, LinearMap.lTensor_tmul, hg', Algebra.lsmul_coe]
    dsimp only
    rw [pivotalElement_smul_mem (hb a), tmul_smul, map_smul, map_smul, hterm, smul_eq_mul, he]
    simp only [CartanDatum.monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg, ← zpow_add]
    rw [← hs, ← zpow_natCast s, ← zpow_mul, ← zpow_add,
      show -(w₀ l + -D.weylVector) = (-1 : ℤ) • w₀ l + D.weylVector by module,
      CartanDatum.weightExponent_add_left, D.weightExponent_zsmul_left,
      CartanDatum.weightExponent_comm D.weylVector]
    congr 2
    linear_combination -two_mul_weightExponent_weylVector hD (wt a)
  have e₁ : TensorProduct.map g g' ∘ₗ M' = g.rTensor W * (g'.lTensor V * M') :=
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, Module.End.mul_apply]
      rw [← LinearMap.comp_apply (g.rTensor W), LinearMap.rTensor_comp_lTensor]
  rw [e₁, trace_rTensor_mul, partialTraceRight_lTensor_comm,
    show partialTraceRight (M' * g'.lTensor V) = c • (1 : Module.End k V) from LinearMap.ext hzc,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul, key]

end LusztigSpecialisation

end Canon

end
