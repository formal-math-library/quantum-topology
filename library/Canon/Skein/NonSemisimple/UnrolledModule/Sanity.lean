import Canon.Skein.NonSemisimple.UnrolledModule
import Canon.Skein.NonSemisimple.UnrolledModule.Widening.ExampleProjectiveTypical
import Canon.Lemmas.QuantumSl2.RestrictedAbelianRep

open Complex

namespace QuantumSl2.OddWeightModule

/-- The zero weight module, on `ℂ⁰`. -/
noncomputable abbrev zeroModule (N : ℕ) (k : ℤ) : OddWeightModule.{0} N k :=
  haveI : Subsingleton (Module.End ℂ (Fin 0 → ℂ)) :=
    ⟨fun _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  { carrier := Fin 0 → ℂ
    ρ :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    iSup_eigenspace := eq_top_iff.mpr fun x _ => (Subsingleton.elim x 0) ▸ zero_mem _
    k_eq_qPow := fun _ _ _ => Subsingleton.elim _ _ }

variable {N : ℕ} {k : ℤ} {μ α : ℂ}

/-- The representation `oddTypicalRep` on a lift from the free algebra. -/
theorem oddTypicalRep_mk (x : FreeAlgebra ℂ GeneratorH) :
    oddTypicalRep N k μ (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (oddQ N k) N) x) =
      FreeAlgebra.lift ℂ (oddTypicalAction N k μ) x := by
  simp only [oddTypicalRep, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The generators act by `oddTypicalAction`. -/
theorem oddTypicalRep_gen (g : GeneratorH) :
    oddTypicalRep N k μ (Restricted.gen g) = oddTypicalAction N k μ g := by
  rw [Restricted.gen, oddTypicalRep_mk, FreeAlgebra.lift_ι_apply]

/-- `E` in coordinates. -/
theorem oddTypicalRep_E_apply (v : Fin N → ℂ) (i : Fin N) :
    oddTypicalRep N k μ (Restricted.gen .E) v i = if h : (i : ℕ) + 1 < N then
      oddECoeff N k μ (i + 1) * v ⟨i + 1, h⟩ else 0 := by
  rw [oddTypicalRep_gen]; rfl

/-- `F` in coordinates. -/
theorem oddTypicalRep_F_apply (v : Fin N → ℂ) (i : Fin N) :
    oddTypicalRep N k μ (Restricted.gen .F) v i =
      if _h : (i : ℕ) = 0 then 0 else v ⟨i - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ := by
  rw [oddTypicalRep_gen]; rfl

/-- `H` in coordinates. -/
theorem oddTypicalRep_H_apply (v : Fin N → ℂ) (i : Fin N) :
    oddTypicalRep N k μ (Restricted.gen .H) v i = (μ - 2 * ((i : ℕ) : ℂ)) * v i := by
  rw [oddTypicalRep_gen]; rfl

/-- The weights of `V_α` are exactly `α/k + N − 1 − 2i`, `0 ≤ i < N`. -/
theorem typical_weights :
    (typical N k α).weights = {β | ∃ i : Fin N, β = α / k + N - 1 - 2 * ((i : ℕ) : ℂ)} := by
  ext β
  constructor
  · intro hβ
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
    have h := congr_fun hv.apply_eq_smul i
    rw [oddTypicalRep_H_apply, Pi.smul_apply, smul_eq_mul] at h
    exact ⟨i, (mul_right_cancel₀ hi h).symm⟩
  · rintro ⟨i, rfl⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (Pi.single i 1 : Fin N → ℂ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext l
      rw [oddTypicalRep_H_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : l = i
      · subst h; rfl
      · simp [h]
    · intro h
      have : (Pi.single i 1 : Fin N → ℂ) i = 0 := congr_fun h i
      simp at this

/-- `V_α` is `N`-dimensional. -/
theorem finrank_typical : Module.finrank ℂ (typical N k α) = N :=
  Module.finrank_fin_fun ℂ

/-- `V_α` (`N ≥ 1`) is a highest weight module of highest weight `α/k + N − 1`, with highest
weight vector `v₀`. -/
theorem typical_isHighestWeight (hN : 0 < N) :
    (typical N k α).IsHighestWeight (α / k + N - 1) := by
  have hF : ∀ j (hj : j < N), ((typical N k α).ρ (Restricted.gen .F) ^ j)
      (Pi.single ⟨0, hN⟩ 1 : Fin N → ℂ) = (Pi.single ⟨j, hj⟩ 1 : Fin N → ℂ) := by
    intro j
    induction j with
    | zero => intro hj; rw [pow_zero, Module.End.one_apply]
    | succ j ih =>
      intro hj
      rw [pow_succ', Module.End.mul_apply, ih (by omega)]
      funext l
      rw [oddTypicalRep_F_apply]
      split_ifs with h0
      · simp [Fin.ext_iff, h0]
      · simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | rfl | omega
  refine ⟨(Pi.single ⟨0, hN⟩ 1 : Fin N → ℂ), ?_, ?_, ?_, ?_⟩
  · intro h
    have : (Pi.single ⟨0, hN⟩ 1 : Fin N → ℂ) ⟨0, hN⟩ = 0 := congr_fun h _
    simp at this
  · funext i
    rw [oddTypicalRep_E_apply]
    split_ifs with h
    · simp [Fin.ext_iff]
      rfl
    · rfl
  · funext i
    rw [oddTypicalRep_H_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : i = ⟨0, hN⟩
    · subst h; simp
    · simp [h]
  · intro w
    refine ⟨∑ i : Fin N, algebraMap ℂ _ (w i) * Restricted.gen .F ^ (i : ℕ), ?_⟩
    have hF' : ∀ i : Fin N, ((typical N k α).ρ (Restricted.gen .F) ^ (i : ℕ))
        (Pi.single ⟨0, hN⟩ 1 : Fin N → ℂ) = (Pi.single i 1 : Fin N → ℂ) := fun i => hF i i.isLt
    funext l
    simp only [map_sum, map_mul, AlgHom.commutes, map_pow, LinearMap.sum_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, hF', Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simp [Pi.single_apply]

/-- The zero module is not a highest weight module. -/
theorem not_isHighestWeight_zeroModule (β : ℂ) : ¬ (zeroModule N k).IsHighestWeight β := by
  rintro ⟨v, hv, -⟩
  exact hv (funext fun i => i.elim0)

/-- At `N = 3`, `k = 1`, `α = 1`, the vector `v₁` has `E v₁ = 0` and weight `1`, but `V_1` is not a
highest weight module of weight `1`: the span of `v₁, v₂` is a proper submodule. -/
theorem not_isHighestWeight_typical_three : ¬ (typical 3 1 1).IsHighestWeight 1 := by
  have hP : ∀ s : ℤ, oddQPow 3 1 (3 * s) = 1 := fun s => by
    unfold oddQPow
    rw [← exp_int_mul_two_pi_mul_I s]
    congr 1
    push_cast
    ring
  have hc : ∀ μ : ℂ, μ = 3 → ∀ m : ℕ, m = 1 → oddECoeff 3 1 μ m = 0 := by
    rintro μ rfl m rfl
    have h1 : oddQPow 3 1 ((3 : ℂ) - ((1 : ℕ) : ℂ) + 1) = 1 := by
      rw [show (3 : ℂ) - ((1 : ℕ) : ℂ) + 1 = 3 * ((1 : ℤ) : ℂ) by push_cast; ring, hP]
    have h2 : oddQPow 3 1 (-((3 : ℂ) - ((1 : ℕ) : ℂ) + 1)) = 1 := by
      rw [show -((3 : ℂ) - ((1 : ℕ) : ℂ) + 1) = 3 * ((-1 : ℤ) : ℂ) by push_cast; ring, hP]
    rw [oddECoeff, h1, h2, sub_self, mul_zero, zero_div]
  have hμ : (1 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 = 3 := by push_cast; norm_num
  have hinv : ∀ x : FreeAlgebra ℂ GeneratorH, ∀ w : Fin 3 → ℂ, w 0 = 0 →
      (typical 3 1 1).ρ (RingQuot.mkAlgHom ℂ (RestrictedRel ℂ (oddQ 3 1) 3) x) w 0 = 0 := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      intro w hw
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, hw,
        smul_zero]
    | grade1 g =>
      intro w hw
      show (typical 3 1 1).ρ (Restricted.gen g) w 0 = 0
      cases g
      · rw [oddTypicalRep_E_apply]
        split_ifs with h
        · exact mul_eq_zero_of_left (hc _ hμ _ (by simp)) _
        · rfl
      · rw [oddTypicalRep_F_apply]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      · rw [oddTypicalRep_gen]
        show oddQPow 3 1 _ * w 0 = 0
        rw [hw, mul_zero]
      · rw [oddTypicalRep_gen]
        show oddQPow 3 1 _ * w 0 = 0
        rw [hw, mul_zero]
      · rw [oddTypicalRep_H_apply, hw, mul_zero]
    | mul a b ha hb =>
      intro w hw
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact ha _ (hb w hw)
    | add a b ha hb =>
      intro w hw
      rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, ha w hw, hb w hw, add_zero]
  rintro ⟨v, -, -, hH, hcyc⟩
  have hv0 : v 0 = 0 := by
    have h := congr_fun hH 0
    rw [oddTypicalRep_H_apply, Pi.smul_apply, smul_eq_mul] at h
    have e : (1 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 - 2 * (((0 : Fin 3) : ℕ) : ℂ) = 3 := by
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, hμ]
    rw [e] at h
    linear_combination h / 2
  obtain ⟨a, ha⟩ := hcyc (Pi.single 0 1 : Fin 3 → ℂ)
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ a
  have := hinv x v hv0
  rw [ha] at this
  simp at this

/-- `V_α` lies in `C_α` (`k ≠ 0`): every weight `β` has `kβ ≡ α (mod ℤ)`. -/
theorem typical_isHomogeneous (hk : k ≠ 0) :
    (typical N k α).IsHomogeneous (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro β hβ
  rw [typical_weights] at hβ
  obtain ⟨i, rfl⟩ := hβ
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  refine ⟨-(k * ((N : ℤ) - 1 - 2 * (i : ℕ))), ?_⟩
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have e : (k : ℂ) * (α / k) = α := by rw [← mul_div_assoc, mul_div_cancel_left₀ α hk']
  rw [zsmul_eq_mul, mul_one]
  push_cast
  linear_combination e

/-- The zero module lies in every graded piece `C_α`. -/
theorem zeroModule_isHomogeneous (a : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    (zeroModule N k).IsHomogeneous a := by
  intro β hβ
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
  exact absurd (funext fun i => i.elim0) hv.2

/-- `V_α` (`N ≥ 1`, `k ≠ 0`) does not lie in `C_{α + 1/2}`. -/
theorem typical_not_isHomogeneous (hN : 0 < N) (hk : k ≠ 0) :
    ¬ (typical N k α).IsHomogeneous ((α + 1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro h
  have hw : α / k + N - 1 - 2 * (((⟨0, hN⟩ : Fin N) : ℕ) : ℂ) ∈ (typical N k α).weights := by
    rw [typical_weights]; exact ⟨_, rfl⟩
  have e := (h _ hw).symm.trans (typical_isHomogeneous hk _ hw)
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at e
  obtain ⟨n, hn⟩ := e
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by push_cast; rw [hn]; ring
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- A linear map between two `ℂᴺ`-modules is `U_q sl(2)`-linear once it intertwines the
generators. -/
theorem comm_of_gen {μ μ' : ℂ} (φ : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (h : ∀ g, φ ∘ₗ oddTypicalAction N k μ g = oddTypicalAction N k μ' g ∘ₗ φ) (a) :
    φ ∘ₗ oddTypicalRep N k μ a = oddTypicalRep N k μ' a ∘ₗ φ := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (oddQ N k) N) a
  rw [oddTypicalRep_mk, oddTypicalRep_mk]
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    ext v
    simp [Module.algebraMap_end_apply]
  | grade1 g => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; exact h g
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- `q^{x + N} = q^x` at `k = 1`. -/
theorem oddQPow_add_self (x : ℂ) (hN : N ≠ 0) : oddQPow N 1 (x + N) = oddQPow N 1 x := by
  unfold oddQPow
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [show 2 * ↑Real.pi * I * ((1 : ℤ) : ℂ) * (x + N) / N
      = 2 * ↑Real.pi * I * ((1 : ℤ) : ℂ) * x / N + 2 * ↑Real.pi * I by field_simp; push_cast; ring,
    exp_add, exp_two_pi_mul_I, mul_one]

/-- `q^x` at `N = 3`, `k = 1` only depends on `x` modulo `3`. -/
theorem oddQPow_three_one_sub (x : ℂ) : oddQPow 3 1 (x - 3) = oddQPow 3 1 x := by
  simpa using (oddQPow_add_self (N := 3) (x - 3) three_ne_zero).symm

/-- `[1][3] = 0` at `q = exp(2iπ/3)`. -/
theorem oddECoeff_three_one_three_one : oddECoeff 3 1 3 1 = 0 := by
  have h := oddQPow_three_one_sub 0
  have h' := oddQPow_three_one_sub 3
  norm_num at h h'
  unfold oddECoeff
  norm_num [h, h']

/-- `[1][1] = [2][2]` at `q = exp(2iπ/3)`. -/
theorem oddECoeff_three_one_one_one : oddECoeff 3 1 1 1 = oddECoeff 3 1 3 2 := by
  have h := oddQPow_three_one_sub 2
  have h' := oddQPow_three_one_sub 1
  norm_num at h h'
  unfold oddECoeff
  norm_num
  rw [← h, h']
  ring

/-- `[2][0] = 0`. -/
theorem oddECoeff_one_two : oddECoeff N k 1 2 = 0 := by
  unfold oddECoeff; norm_num

/-- The shift `vᵢ ↦ vᵢ₊₁` of `ℂᴺ` (the action of `F`, which does not depend on the weight). -/
noncomputable def typicalShift (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
  oddTypicalAction N 1 0 .F

/-- The embedding `V_{-1} → V_1` at `N = 3`, `k = 1`, `wᵢ ↦ vᵢ₊₁`, of the highest weight module of
highest weight `1` onto the submodule spanned by the singular vector `v₁` of `V_1` (highest weight
`3`, `E v₁ = [1][3] v₀ = 0`). -/
noncomputable def singularInclusion : Hom (typical 3 1 (-1)) (typical 3 1 1) where
  toLinearMap := typicalShift 3
  comm := comm_of_gen _ fun g => by
    refine LinearMap.ext fun v => funext fun i => ?_
    cases g <;> fin_cases i <;> simp [typicalShift, oddTypicalAction] <;> left <;>
      norm_num [oddECoeff_three_one_three_one, oddECoeff_three_one_one_one, oddECoeff_one_two]

/-- `singularInclusion` sends `(w₀, w₁, w₂)` to `(0, w₀, w₁)`. -/
theorem singularInclusion_apply (w : Fin 3 → ℂ) :
    singularInclusion.toLinearMap w = ![0, w 0, w 1] := by
  funext i
  fin_cases i <;> rfl

/-- `singularInclusion` is not zero. -/
theorem singularInclusion_ne_zero : singularInclusion.toLinearMap ≠ 0 := by
  intro h
  have := congr_fun (singularInclusion_apply (Pi.single 0 1)) 1
  rw [h] at this
  exact zero_ne_one this

/-- `singularInclusion` is not the zero morphism of the preadditive category of weight modules, and
`2 • singularInclusion = singularInclusion + singularInclusion` in its `ℂ`-vector space of
morphisms. -/
theorem singularInclusion_hom_ne_zero :
    (show typical 3 1 (-1) ⟶ typical 3 1 1 from singularInclusion) ≠ 0 ∧
      (2 : ℂ) • (show typical 3 1 (-1) ⟶ typical 3 1 1 from singularInclusion) =
        (show typical 3 1 (-1) ⟶ typical 3 1 1 from singularInclusion) +
          (show typical 3 1 (-1) ⟶ typical 3 1 1 from singularInclusion) := by
  refine ⟨fun h => singularInclusion_ne_zero (congrArg Hom.toLinearMap h), two_smul ℂ _⟩

/-- `singularInclusion` misses `v₀`, so it is not an isomorphism. -/
theorem singularInclusion_not_surjective :
    ¬ Function.Surjective singularInclusion.toLinearMap := by
  intro h
  obtain ⟨w, hw⟩ := h (Pi.single 0 1)
  have := congr_fun hw 0
  rw [singularInclusion_apply] at this
  simp at this

/-- `V_{-1}` at `N = 3`, `k = 1`: the three-dimensional module of highest weight `1`, the source of
`singularInclusion`. Korinman p. 41 (`V_α` with basis `v₀, v₁, v₂`). -/
noncomputable abbrev typicalThreeNegOne : OddWeightModule.{0} 3 1 := typical 3 1 (-1)

/-- `V_1` at `N = 3`, `k = 1`: the three-dimensional module of highest weight `3`, the target of
`singularInclusion`, the source's module at `α = 1`, basis `v₀, v₁, v₂`.
See more: korinman-stated-skein-survey, p. 41, §5.2. -/
noncomputable abbrev typicalThreeOne : OddWeightModule.{0} 3 1 := typical 3 1 1

/-- `V_1` at `N = 3`, `k = 1` is not simple, as the source notes of `V_α` (p. 41), since
`1 ∈ ½ℤ ∖ (3/2)ℤ`: the image of `singularInclusion`, the span of `v₁, v₂`, is a nonzero, proper,
`U_q sl(2)`-stable subspace.
Catches a `V_α` simple at every `α`, e.g. `E` acting without the zero `[1][3] = 0` on `v₁`.
Catalogue: qt-con-explicit-n-dimensional-module-v-for-the-unrolled-quantum-gro. -/
theorem typicalThreeOne_not_simple :
    LinearMap.range singularInclusion.toLinearMap ≠ ⊥ ∧
      LinearMap.range singularInclusion.toLinearMap ≠ ⊤ ∧
      (∀ w : Fin 3 → ℂ, w ∈ LinearMap.range singularInclusion.toLinearMap ↔ w 0 = 0) ∧
      ∀ a, ∀ w ∈ LinearMap.range singularInclusion.toLinearMap,
        typicalThreeOne.ρ a w ∈ LinearMap.range singularInclusion.toLinearMap := by
  refine ⟨?_, ?_, fun w => ⟨?_, fun hw => ⟨![w 1, w 2, 0], ?_⟩⟩, ?_⟩
  · rw [Ne, LinearMap.range_eq_bot]
    exact singularInclusion_ne_zero
  · rw [Ne, LinearMap.range_eq_top]
    exact singularInclusion_not_surjective
  · rintro ⟨u, rfl⟩
    rw [singularInclusion_apply]
    rfl
  · rw [singularInclusion_apply]
    funext i
    fin_cases i <;> simp [hw]
  · rintro a _ ⟨u, rfl⟩
    exact ⟨(typical 3 1 (-1)).ρ a u, LinearMap.congr_fun (singularInclusion.comm a) u⟩

/-- The highest weight of `V_{-1}` at `N = 3`, `k = 1` is `−1/1 + 3 − 1 = 1`. -/
theorem threeNegOne_hw : (-1 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 = 1 := by
  push_cast; norm_num

/-- The highest weight of `V_1` at `N = 3`, `k = 1` is `1/1 + 3 − 1 = 3`. -/
theorem threeOne_hw : (1 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 = 3 := by
  push_cast; norm_num

/-- `V_{-1}` is three-dimensional. -/
theorem finrank_typicalThreeNegOne : Module.finrank ℂ typicalThreeNegOne = 3 :=
  Module.finrank_fin_fun ℂ

/-- `V_1` is three-dimensional. -/
theorem finrank_typicalThreeOne : Module.finrank ℂ typicalThreeOne = 3 :=
  Module.finrank_fin_fun ℂ

/-- `V_{-1}` is a highest weight module of highest weight `1`. -/
theorem typicalThreeNegOne_isHighestWeight : typicalThreeNegOne.IsHighestWeight 1 := by
  have h := typical_isHighestWeight (N := 3) (k := 1) (α := -1) (by norm_num)
  rwa [threeNegOne_hw] at h

/-- `V_1` is a highest weight module of highest weight `3`. -/
theorem typicalThreeOne_isHighestWeight : typicalThreeOne.IsHighestWeight 3 := by
  have h := typical_isHighestWeight (N := 3) (k := 1) (α := 1) (by norm_num)
  rwa [threeOne_hw] at h

/-- `V_{-1}` lies in the graded piece `C_{-1}`. -/
theorem typicalThreeNegOne_isHomogeneous :
    typicalThreeNegOne.IsHomogeneous ((-1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  typical_isHomogeneous one_ne_zero

/-- `V_1` lies in the graded piece `C_1`. -/
theorem typicalThreeOne_isHomogeneous :
    typicalThreeOne.IsHomogeneous ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  typical_isHomogeneous one_ne_zero

/-- `F` on `V_{-1}` sends `(w₀, w₁, w₂)` to `(0, w₀, w₁)`. -/
theorem typicalThreeNegOne_F_apply (w : Fin 3 → ℂ) :
    typicalThreeNegOne.ρ (Restricted.gen .F) w = ![0, w 0, w 1] := by
  rw [oddTypicalRep_gen]
  funext i
  fin_cases i <;> rfl

/-- `F` on `V_1` sends `(w₀, w₁, w₂)` to `(0, w₀, w₁)`. -/
theorem typicalThreeOne_F_apply (w : Fin 3 → ℂ) :
    typicalThreeOne.ρ (Restricted.gen .F) w = ![0, w 0, w 1] := by
  rw [oddTypicalRep_gen]
  funext i
  fin_cases i <;> rfl

/-- `F` acts non-trivially on `V_{-1}`: it is not a sum of one-dimensional modules. -/
theorem typicalThreeNegOne_F_ne_zero : typicalThreeNegOne.ρ (Restricted.gen .F) ≠ 0 := by
  intro h
  have h1 : typicalThreeNegOne.ρ (Restricted.gen .F) (Pi.single 0 1 : Fin 3 → ℂ) 1 = 1 := by
    rw [typicalThreeNegOne_F_apply]; simp
  rw [h] at h1
  exact zero_ne_one (Eq.trans rfl h1)

/-- `F` acts non-trivially on `V_1`: it is not a sum of one-dimensional modules. -/
theorem typicalThreeOne_F_ne_zero : typicalThreeOne.ρ (Restricted.gen .F) ≠ 0 := by
  intro h
  have h1 : typicalThreeOne.ρ (Restricted.gen .F) (Pi.single 0 1 : Fin 3 → ℂ) 1 = 1 := by
    rw [typicalThreeOne_F_apply]; simp
  rw [h] at h1
  exact zero_ne_one (Eq.trans rfl h1)

/-- `q ≠ q⁻¹` at `q = exp(2iπ/3)`: the imaginary parts are `± sin(2π/3)`, and `sin(2π/3) > 0`. -/
theorem oddQPow_three_one_ne : oddQPow 3 1 1 ≠ oddQPow 3 1 (-1) := by
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h1 : oddQPow 3 1 1 = exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) := by
    unfold oddQPow; congr 1; push_cast; ring
  have h2 : oddQPow 3 1 (-1) = exp (((-(2 * Real.pi / 3) : ℝ) : ℂ) * I) := by
    unfold oddQPow; congr 1; push_cast; ring
  intro h
  have him := congrArg Complex.im h
  rw [h1, h2, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg] at him
  linarith

/-- `[1][1] = 1 ≠ 0` at `q = exp(2iπ/3)`. -/
theorem oddECoeff_three_one_one_one_ne_zero : oddECoeff 3 1 1 1 ≠ 0 := by
  have hD : oddQPow 3 1 1 - oddQPow 3 1 (-1) ≠ 0 := sub_ne_zero.mpr oddQPow_three_one_ne
  have e : oddECoeff 3 1 1 1 =
      (oddQPow 3 1 1 - oddQPow 3 1 (-1)) * (oddQPow 3 1 1 - oddQPow 3 1 (-1)) /
        (oddQPow 3 1 1 - oddQPow 3 1 (-1)) ^ 2 := by
    simp only [oddECoeff, Nat.cast_one, sub_self, zero_add]
  rw [e]
  exact div_ne_zero (mul_ne_zero hD hD) (pow_ne_zero 2 hD)

/-- `E` acts non-trivially on `V_{-1}`: `E v₁ = [1][1] v₀ ≠ 0`. -/
theorem typicalThreeNegOne_E_ne_zero : typicalThreeNegOne.ρ (Restricted.gen .E) ≠ 0 := by
  intro h
  have h1 : typicalThreeNegOne.ρ (Restricted.gen .E) (Pi.single 1 1 : Fin 3 → ℂ) 0 =
      oddECoeff 3 1 1 1 := by
    rw [oddTypicalRep_E_apply, threeNegOne_hw]
    simp
  rw [h] at h1
  exact oddECoeff_three_one_one_one_ne_zero (Eq.trans rfl h1).symm

/-- `singularInclusion` kills `w₂`, so it is not injective: its image is the proper submodule
spanned by the singular vector `v₁` of `V_1`, and `V_{-1}` is not simple either. -/
theorem singularInclusion_not_injective : ¬ Function.Injective singularInclusion.toLinearMap := by
  intro h
  have h0 : singularInclusion.toLinearMap (Pi.single 2 1 : Fin 3 → ℂ) =
      singularInclusion.toLinearMap (0 : Fin 3 → ℂ) := by
    rw [singularInclusion_apply, singularInclusion_apply]
    funext i
    fin_cases i <;> simp
  have h2 := congr_fun (h h0) 2
  simp at h2

/-- The value of `q = exp(2iπk/N)`: `q = −1` at `N = 2`, `k = 1`, and `q ≠ 1` at `N = 3`, `k = 1`,
which rules out the unit `1` (the junk value of `ℂˣ`) in an even and in an odd case.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem oddQ_two_one_and_three_one :
    ((oddQ 2 1 : ℂˣ) : ℂ) = -1 ∧ ((oddQ 3 1 : ℂˣ) : ℂ) ≠ 1 := by
  refine ⟨?_, fun h1 => oddQPow_three_one_ne ?_⟩
  · simp only [oddQ, Units.val_mk0]
    unfold oddQPow
    rw [show 2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) * 1 / ((2 : ℕ) : ℂ) = Real.pi * I by
      push_cast; ring]
    exact exp_pi_mul_I
  · simp only [oddQ, Units.val_mk0] at h1
    have hinv : oddQPow 3 1 (-1) = (oddQPow 3 1 1)⁻¹ := by
      unfold oddQPow; rw [← exp_neg]; congr 1; ring
    rw [hinv, h1, inv_one]

/-- The graded piece `C_1` at `N = 3`, `k = 1` has two distinct explicit objects, `V_1` and the
zero module: it is neither the empty type nor a one-point type (its junk values).
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem component_three_one_typical_ne_zeroModule :
    (⟨typicalThreeOne, typicalThreeOne_isHomogeneous⟩ :
        Component.{0} 3 1 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))) ≠
      ⟨zeroModule 3 1, zeroModule_isHomogeneous _⟩ := by
  intro h
  have h' := congrArg
    (fun X : Component.{0} 3 1 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =>
      Module.finrank ℂ X.obj.carrier) h
  change Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ (Fin 0 → ℂ) at h'
  simp at h'

universe u

/-- `Component N k α` agrees with Mathlib's full subcategory on the modules in `C_α`: its objects,
read through `FullSubcategory.obj`, are exactly the homogeneous modules of degree `α`, and the
inclusion `ObjectProperty.ι` is bijective on morphisms (the subcategory is full).
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem component_fullSubcategory_agreement (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    (∀ M : OddWeightModule.{u} N k, M.IsHomogeneous α ↔
      ∃ X : Component.{u} N k α, CategoryTheory.ObjectProperty.FullSubcategory.obj X = M) ∧
    ∀ X Y : Component.{u} N k α, Function.Bijective fun f : X ⟶ Y =>
      (CategoryTheory.ObjectProperty.ι fun M : OddWeightModule.{u} N k => M.IsHomogeneous α).map f
    := by
  refine ⟨fun M => ⟨fun h => ⟨⟨M, h⟩, rfl⟩, ?_⟩, fun X Y => ?_⟩
  · rintro ⟨X, rfl⟩
    exact X.property
  · exact (CategoryTheory.ObjectProperty.fullyFaithfulι _).map_bijective X Y

/-- `V_0` at `N = 2`, `k = 1` is a highest weight module of highest weight `1`. Catches a highest
weight vector killed by `F` instead of `E`: the `F`-singular vectors of `V_0` lie on `v₁`, of
weight `−1 ≠ 1`.
Catalogue: qt-def-highest-weight-module. -/
theorem typical_two_one_zero_isHighestWeight : (typical 2 1 0).IsHighestWeight 1 := by
  have h := typical_isHighestWeight (N := 2) (k := 1) (α := 0) (by norm_num)
  rwa [show (0 : ℂ) / ((1 : ℤ) : ℂ) + ((2 : ℕ) : ℂ) - 1 = 1 by push_cast; norm_num] at h

/-- `V_0` at `N = 0` (the zero module `ℂ⁰`) is not a highest weight module. Catches a definition
without `v₀ ≠ 0`, under which the zero vector is a cyclic highest weight vector of `ℂ⁰`.
Catalogue: qt-def-highest-weight-module. -/
theorem not_isHighestWeight_typical_zero : ¬ (typical 0 1 0).IsHighestWeight 0 := by
  rintro ⟨v, hv, -⟩
  exact hv (funext fun i => i.elim0)

/-- At `N = 3`, `k = 2`, `α = 2`, the vector `v₀` of `V_α` has weight `α/k + N − 1 = 3`, and
`v₁` has weight `1`. -/
theorem typical_three_two_two_H_single :
    (typical 3 2 2).ρ (Restricted.gen .H) (Pi.single 0 1 : Fin 3 → ℂ) 0 = 3 ∧
      (typical 3 2 2).ρ (Restricted.gen .H) (Pi.single 1 1 : Fin 3 → ℂ) 1 = 1 := by
  rw [oddTypicalRep_H_apply, oddTypicalRep_H_apply]
  push_cast
  norm_num

/-- `V_1` at `N = 1`, `k = 2` (weight `1/2`) lies in `C_1`, since `k · 1/2 = 1`. Catches a grading
read off `β mod ℤ` instead of `kβ mod ℤ`: `1/2 ≢ 1`.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem typical_one_two_one_isHomogeneous :
    (typical 1 2 1).IsHomogeneous ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
  typical_isHomogeneous (by norm_num)

/-- `V_0` at `N = 0` (the zero module, no weights) lies in `C_0`. Catches membership of `C_α` read
off one weight (`∃`) instead of every weight, under which the zero module lies in no `C_α`.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem typical_zero_isHomogeneous :
    (typical 0 1 0).IsHomogeneous ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro β hβ
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
  exact absurd (funext fun i => i.elim0) hv.2

/-- The generators on the trivial module `ℂ`: `E = F = H = 0`, `K = K⁻¹ = 1`. -/
def trivAction : GeneratorH → Module.End ℂ ℂ
  | .E => 0
  | .F => 0
  | .K => 1
  | .Kinv => 1
  | .H => 0

/-- The trivial module `ℂ` at `N = 3`, `k = 1`: `E = F = H = 0` and `K = K⁻¹ = 1`. -/
noncomputable abbrev triv : OddWeightModule.{0} 3 1 where
  carrier := ℂ
  ρ := RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ trivAction, by
    intro x y h
    cases h <;> simp only [map_mul, map_sub, map_neg, map_smul, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, trivAction, mul_one, mul_zero, sub_self, smul_zero, neg_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]⟩
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun v _ => Submodule.mem_iSup_of_mem 0 ?_
    rw [Module.End.mem_eigenspace_iff]
    simp only [Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      trivAction, LinearMap.zero_apply, smul_eq_mul, zero_mul]
  k_eq_qPow := by
    intro μ v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    simp only [Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      trivAction, LinearMap.zero_apply, smul_eq_mul, zero_eq_mul, Module.End.one_apply] at hv ⊢
    rcases hv with rfl | rfl
    · simp only [oddQPow, mul_zero, zero_div, exp_zero, one_mul]
    · simp only [mul_zero]

/-- The generators act on `triv` by `trivAction`. -/
theorem triv_gen (g : GeneratorH) : triv.ρ (Restricted.gen g) = trivAction g := by
  simp only [Restricted.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `[1][0] = 0`. -/
theorem oddECoeff_zero_one : oddECoeff N k 0 1 = 0 := by
  unfold oddECoeff; norm_num

/-- The projection `V_{-2} → ℂ`, `v ↦ v₀`, at `N = 3`, `k = 1`: `V_{-2}` has highest weight `0` and
`E v₁ = [1][0] v₀ = 0`, so the span of `v₁, v₂` is a submodule with quotient `triv`. -/
noncomputable def trivProj : typical 3 1 (-2) ⟶ triv :=
  ⟨LinearMap.proj 0, fun a => by
    have hμ : (-2 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 = 0 := by push_cast; norm_num
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (oddQ 3 1) 3) a
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      ext v
      simp only [Fin.isValue, LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.coe_single,
        Function.comp_apply, Function.eval, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.commutes]
    | grade1 g =>
      change LinearMap.proj 0 ∘ₗ (typical 3 1 (-2)).ρ (Restricted.gen g) =
        triv.ρ (Restricted.gen g) ∘ₗ LinearMap.proj 0
      rw [triv_gen]
      refine LinearMap.ext fun v => ?_
      change ((typical 3 1 (-2)).ρ (Restricted.gen g) v) 0 = trivAction g (v 0)
      cases g
      · rw [oddTypicalRep_E_apply, dif_pos (by decide), hμ]
        norm_num [oddECoeff_zero_one, trivAction]
      · rw [oddTypicalRep_F_apply, dif_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)]
        rfl
      · rw [oddTypicalRep_gen]
        change oddQPow 3 1 _ * v 0 = _
        rw [hμ]
        norm_num [oddQPow, trivAction]
      · rw [oddTypicalRep_gen]
        change oddQPow 3 1 _ * v 0 = _
        rw [hμ]
        norm_num [oddQPow, trivAction]
      · rw [oddTypicalRep_H_apply, hμ]
        norm_num [trivAction]
    | mul a b ha hb =>
      simp only [map_mul, Module.End.mul_eq_comp]
      rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
    | add a b ha hb =>
      simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]⟩

/-- The trivial module at `N = 3`, `k = 1` is not a projective object of the category of weight
modules: `trivProj : V_{-2} → triv` is an epimorphism (it is onto), and a section `s` of it would
send `1` to a vector `w` with `w₀ = 1` and `F w = s (F 1) = 0`, while `(F w)₁ = w₀`.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem triv_not_projective : ¬ CategoryTheory.Projective triv := by
  intro hP
  have : CategoryTheory.Epi trivProj := ⟨fun g h hgh => Hom.ext (LinearMap.ext fun x => by
    have := congrArg (fun f : typical 3 1 (-2) ⟶ _ => f.toLinearMap (Pi.single 0 x)) hgh
    change g.toLinearMap ((Pi.single 0 x : Fin 3 → ℂ) 0) =
      h.toLinearMap ((Pi.single 0 x : Fin 3 → ℂ) 0) at this
    rwa [Pi.single_eq_same] at this)⟩
  obtain ⟨s, hs⟩ := hP.factors (CategoryTheory.CategoryStruct.id triv) trivProj
  have h1 : (s.toLinearMap 1 : Fin 3 → ℂ) 0 = 1 :=
    congrArg (fun f : triv ⟶ triv => f.toLinearMap 1) hs
  have h2 := congr_fun (LinearMap.congr_fun (s.comm (Restricted.gen .F)) 1) 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, oddTypicalRep_F_apply,
    dif_neg (show ((1 : Fin 3) : ℕ) ≠ 0 by decide)] at h2
  rw [triv_gen] at h2
  change s.toLinearMap (trivAction .F 1) 1 = s.toLinearMap 1 0 at h2
  rw [h1, show trivAction .F 1 = 0 from rfl, map_zero] at h2
  exact zero_ne_one (α := ℂ) h2

/-- At `N = 3`, `k = 1` there is a one-dimensional module in `C_0` that is not an object of
`ProjectiveComponent 3 1 0`: the trivial module. Catches a projective piece read as the whole of
`C_α`, with projectivity not imposed.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem exists_isHomogeneous_not_projectiveComponent :
    ∃ M : OddWeightModule.{0} 3 1, Module.finrank ℂ M = 1 ∧
      M.IsHomogeneous ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ∧
      ¬ ∃ X : ProjectiveComponent.{0} 3 1 ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)),
        X.obj = M := by
  refine ⟨triv, Module.finrank_self ℂ, fun β hβ => ?_, fun ⟨X, hX⟩ => ?_⟩
  · obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
    have h := hv.apply_eq_smul
    rw [triv_gen, show trivAction .H v = 0 from rfl, eq_comm, smul_eq_zero] at h
    rcases h with rfl | h
    · rw [mul_zero]
    · exact absurd h hv.2
  · exact triv_not_projective (hX ▸ X.property.1)

/-- The zero module is a projective object: every morphism out of it is zero. So it lies in
`ProjectiveComponent N k α` for every `α`. -/
theorem zeroModule_projective : CategoryTheory.Projective (zeroModule N k) :=
  ⟨fun f e _ => ⟨0, Hom.ext (LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero])⟩⟩

/-- `ProjectiveComponent N k α` agrees with Mathlib's projective objects: its objects, read through
`FullSubcategory.obj`, are exactly the modules in `C_α` that are `CategoryTheory.Projective`.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem projectiveComponent_agreement (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    (M : OddWeightModule.{u} N k) :
    CategoryTheory.Projective M ∧ M.IsHomogeneous α ↔
      ∃ X : ProjectiveComponent.{u} N k α,
        CategoryTheory.ObjectProperty.FullSubcategory.obj X = M :=
  ⟨fun h => ⟨⟨M, h⟩, rfl⟩, fun ⟨X, hX⟩ => hX ▸ X.property⟩

/-- At `N = 3`, `k = 1` there is a one-dimensional weight module that is not an object of
`ProjectiveModule 3 1`: the trivial module. Catches the projective weight modules read as all weight
modules, with projectivity not imposed.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem exists_not_projectiveModule :
    ∃ M : OddWeightModule.{0} 3 1, Module.finrank ℂ M = 1 ∧
      ¬ ∃ X : ProjectiveModule.{0} 3 1, X.obj = M :=
  ⟨triv, Module.finrank_self ℂ, fun ⟨X, hX⟩ => triv_not_projective (hX ▸ X.property)⟩

/-- `ProjectiveModule N k` agrees with Mathlib's projective objects: its objects, read through
`FullSubcategory.obj`, are exactly the weight modules that are `CategoryTheory.Projective`.
Catalogue: qt-def-c-z-grading-of-the-category-of-projective-weight-representat. -/
theorem projectiveModule_agreement (M : OddWeightModule.{u} N k) :
    CategoryTheory.Projective M ↔
      ∃ X : ProjectiveModule.{u} N k, CategoryTheory.ObjectProperty.FullSubcategory.obj X = M :=
  ⟨fun h => ⟨⟨M, h⟩, rfl⟩, fun ⟨X, hX⟩ => hX ▸ X.property⟩

/-- The source's printed condition on a highest weight vector, `F v₀ = 0` and `F H v₀ = α v₀`,
forces `α = 0` in every weight module: `[H, F] = −2F` gives `F H v₀ = H F v₀ + 2 F v₀ = 0`. So
under the printed pair every highest weight is `0`, whatever `α/k + N − 1` is; `IsHighestWeight`
reads the pair as `E v₀ = 0`, `H v₀ = β v₀`.
Catalogue: qt-def-highest-weight-module. -/
theorem printed_forces_zero (M : OddWeightModule.{u} N k) (v : M) (α : ℂ) (hv : v ≠ 0)
    (hF : M.ρ (Restricted.gen .F) v = 0)
    (hFH : M.ρ (Restricted.gen .F) (M.ρ (Restricted.gen .H) v) = α • v) : α = 0 := by
  have hrel : (Restricted.gen .H * Restricted.gen .F - Restricted.gen .F * Restricted.gen .H :
      Restricted ℂ (oddQ N k) N) = -((2 : ℂ) • Restricted.gen .F) := by
    have h := RingQuot.mkAlgHom_rel ℂ (RestrictedRel.hF (k := ℂ) (q := oddQ N k) (r := N))
    rw [map_sub, map_mul, map_mul, map_neg, map_smul] at h
    exact h
  have h := congrArg (fun a => M.ρ a v) hrel
  simp only [map_sub, map_mul, map_neg, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, hF, map_zero, smul_zero, neg_zero, zero_sub,
    neg_eq_zero] at h
  rw [h] at hFH
  exact (smul_eq_zero.mp hFH.symm).resolve_right hv

/-- On `V_α` (`μ = α/k + N − 1`, `N ≠ 0`, `k ≠ 0`) the coefficient `[m][μ − m + 1]` of `E` is
`−[m](q^m e^{−2iπα/N} − q^{−m} e^{2iπα/N})/(q − q⁻¹)`, since `q^{μ − m + 1} = e^{2iπα/N} q^{−m}`:
minus the form in which the source displays `E vᵢ` on p. 41. Both sides are `0` when `q = q⁻¹`.
Catalogue: qt-con-explicit-n-dimensional-module-v-for-the-unrolled-quantum-gro. -/
theorem oddECoeff_typical (hN : N ≠ 0) (hk : k ≠ 0) (α : ℂ) (m : ℕ) :
    oddECoeff N k (α / k + N - 1) m =
      -((oddQPow N k m - oddQPow N k (-m)) *
          (oddQPow N k m * exp (-(2 * Real.pi * I * α / N)) -
            oddQPow N k (-m) * exp (2 * Real.pi * I * α / N)) /
        (oddQPow N k 1 - oddQPow N k (-1)) ^ 2) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have key : ∀ (n : ℤ) (x y : ℂ), x = y + (n : ℂ) * (2 * Real.pi * I) → exp x = exp y := by
    intro n x y h
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have h1 : oddQPow N k (α / k + N - 1 - m + 1) =
      exp (2 * Real.pi * I * α / N) * oddQPow N k (-m) := by
    unfold oddQPow
    rw [← exp_add]
    apply key k
    field_simp
    ring
  have h2 : oddQPow N k (-(α / k + N - 1 - m + 1)) =
      exp (-(2 * Real.pi * I * α / N)) * oddQPow N k m := by
    unfold oddQPow
    rw [← exp_add]
    apply key (-k)
    push_cast
    field_simp
    ring
  rw [oddECoeff, h1, h2]
  ring

/-- The Casimir element `C = EF + (q⁻¹K + qK⁻¹)/(q − q⁻¹)²` acts on `V_α` (`N ≥ 1`, `k ≠ 0`) by the
scalar `(e^{2iπα/N} + e^{−2iπα/N})/(q − q⁻¹)²`, as on p. 41 of the source; on `vᵢ` it is
`[i + 1][μ − i] + (q^{μ − 2i − 1} + q^{−μ + 2i + 1})/(q − q⁻¹)²`, which is
`(q^{μ + 1} + q^{−μ − 1})/(q − q⁻¹)²` with `q^{μ + 1} = e^{2iπα/N}`. It holds also when
`q = q⁻¹`, where both sides are `0`.
Catalogue: qt-con-explicit-n-dimensional-module-v-for-the-unrolled-quantum-gro. -/
theorem typical_casimir (hN : 0 < N) (hk : k ≠ 0) (α : ℂ) :
    (typical N k α).ρ (Restricted.gen .E * Restricted.gen .F +
        ((oddQPow N k 1 - oddQPow N k (-1)) ^ 2)⁻¹ •
          (oddQPow N k (-1) • Restricted.gen .K + oddQPow N k 1 • Restricted.gen .Kinv)) =
      ((exp (2 * Real.pi * I * α / N) + exp (-(2 * Real.pi * I * α / N))) /
        (oddQPow N k 1 - oddQPow N k (-1)) ^ 2) • 1 := by
  have hN0 : N ≠ 0 := hN.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have key : ∀ (n : ℤ) (x y : ℂ), x = y + (n : ℂ) * (2 * Real.pi * I) → exp x = exp y := by
    intro n x y h
    rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hneg : ∀ x : ℂ, oddQPow N k (-x) = (oddQPow N k x)⁻¹ := fun x => by
    simp only [oddQPow]; rw [← exp_neg]; congr 1; ring
  have hnat : ∀ n : ℕ, oddQPow N k n = oddQPow N k 1 ^ n := fun n => by
    simp only [oddQPow]; rw [← exp_nat_mul]; congr 1; ring
  have hqN : oddQPow N k (N : ℕ) = 1 := by
    unfold oddQPow
    refine (key k _ 0 ?_).trans exp_zero
    rw [mul_div_assoc, div_self hN']
    ring
  have hcN : oddECoeff N k (α / k + N - 1) N = 0 := by
    rw [oddECoeff_typical hN0 hk, hneg, hqN, inv_one, sub_self, zero_mul, zero_div, neg_zero]
  refine LinearMap.ext fun v => funext fun i => ?_
  have hEF : (typical N k α).ρ (Restricted.gen .E) ((typical N k α).ρ (Restricted.gen .F) v) i =
      oddECoeff N k (α / k + N - 1) ((i : ℕ) + 1) * v i := by
    rw [oddTypicalRep_E_apply]
    split_ifs with h
    · rw [oddTypicalRep_F_apply]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, add_tsub_cancel_right,
        Fin.eta]
    · rw [show (i : ℕ) + 1 = N by have := i.isLt; omega, hcN, zero_mul]
  have hK : (typical N k α).ρ (Restricted.gen .K) v i =
      exp (2 * Real.pi * I * α / N) * (oddQPow N k 1 ^ (2 * (i : ℕ) + 1))⁻¹ * v i := by
    rw [oddTypicalRep_gen]
    change oddQPow N k (α / k + N - 1 - 2 * ((i : ℕ) : ℂ)) * v i = _
    congr 1
    rw [← hnat, ← hneg]
    unfold oddQPow
    rw [← exp_add]
    apply key k
    push_cast
    field_simp
    ring
  have hKi : (typical N k α).ρ (Restricted.gen .Kinv) v i =
      exp (-(2 * Real.pi * I * α / N)) * oddQPow N k 1 ^ (2 * (i : ℕ) + 1) * v i := by
    rw [oddTypicalRep_gen]
    change oddQPow N k (-(α / k + N - 1 - 2 * ((i : ℕ) : ℂ))) * v i = _
    congr 1
    rw [← hnat]
    unfold oddQPow
    rw [← exp_add]
    apply key (-k)
    push_cast
    field_simp
    ring
  simp only [map_add, map_mul, map_smul, LinearMap.add_apply, Module.End.mul_apply,
    LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.End.one_apply]
  rw [hEF, hK, hKi, oddECoeff_typical hN0 hk, hneg, hneg, hnat, exp_neg]
  have hq : oddQPow N k 1 ≠ 0 := exp_ne_zero _
  have hA : exp (2 * Real.pi * I * α / N) ≠ 0 := exp_ne_zero _
  rcases eq_or_ne (oddQPow N k 1 - (oddQPow N k 1)⁻¹) 0 with hD | hD
  · simp only [hD, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero, div_zero,
      neg_zero, zero_mul, zero_add]
  · field_simp
    ring

/-- `−[1][1] ≠ [1][1]` at `q = exp(2iπ/3)` (`N = 3`, `k = 1`, highest weight `μ = 1`, the module
`V_{−1}`), since `[1][1] ≠ 0`: a coefficient of the opposite sign gives another action of `E` on
`v₁` of `V_{−1}`, and with `typical_casimir` another scalar on `v₀`.
Catalogue: qt-con-explicit-n-dimensional-module-v-for-the-unrolled-quantum-gro. -/
theorem neg_oddECoeff_three_one_one_one_ne : -oddECoeff 3 1 1 1 ≠ oddECoeff 3 1 1 1 := by
  intro h
  exact oddECoeff_three_one_one_one_ne_zero (by linear_combination (-1 / 2 : ℂ) * h)

section HighestWeight

open ExampleProjectiveTypical

variable (M : OddWeightModule.{u} N k)

/-- If `v` has weight `β`, then `F^m v` has weight `β - 2m`. -/
theorem H_F_pow {β : ℂ} {v : M} (hv : M.ρ (Restricted.gen .H) v = β • v) (m : ℕ) :
    M.ρ (Restricted.gen .H) ((M.ρ (Restricted.gen .F) ^ m) v) =
      (β - 2 * m) • (M.ρ (Restricted.gen .F) ^ m) v := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, H_F_of_weight M ih]
    congr 1
    push_cast
    ring

/-- If `E v = 0` and `v` has weight `β`, the span of the vectors `F^m v` is stable under
the whole algebra. -/
theorem span_F_pow_stable {β : ℂ} {v : M} (hE : M.ρ (Restricted.gen .E) v = 0)
    (hv : M.ρ (Restricted.gen .H) v = β • v) (a : Restricted ℂ (oddQ N k) N) (w : M)
    (hw : w ∈ Submodule.span ℂ (Set.range fun m : ℕ => (M.ρ (Restricted.gen .F) ^ m) v)) :
    M.ρ a w ∈ Submodule.span ℂ (Set.range fun m : ℕ => (M.ρ (Restricted.gen .F) ^ m) v) := by
  set W := Submodule.span ℂ (Set.range fun m : ℕ => (M.ρ (Restricted.gen .F) ^ m) v) with hW
  have hmem : ∀ m : ℕ, (M.ρ (Restricted.gen .F) ^ m) v ∈ W := fun m =>
    Submodule.subset_span ⟨m, rfl⟩
  have hgen : ∀ g : GeneratorH, ∀ m : ℕ,
      M.ρ (Restricted.gen g) ((M.ρ (Restricted.gen .F) ^ m) v) ∈ W := by
    intro g m
    cases g with
    | F =>
      have := hmem (m + 1)
      rwa [pow_succ', Module.End.mul_apply] at this
    | H => rw [H_F_pow M hv m]; exact W.smul_mem _ (hmem m)
    | K => rw [K_of_weight M (H_F_pow M hv m)]; exact W.smul_mem _ (hmem m)
    | Kinv => rw [Kinv_of_weight M (H_F_pow M hv m)]; exact W.smul_mem _ (hmem m)
    | E =>
      induction m with
      | zero => rw [pow_zero, Module.End.one_apply, hE]; exact W.zero_mem
      | succ m ih =>
        rw [pow_succ', Module.End.mul_apply, E_F_of_weight M (H_F_pow M hv m)]
        refine W.add_mem ?_ (W.smul_mem _ (hmem m))
        obtain ⟨c, hc⟩ : ∃ c : ℕ →₀ ℂ, M.ρ (Restricted.gen .E) ((M.ρ (Restricted.gen .F) ^ m) v) =
            c.sum fun i a => a • (M.ρ (Restricted.gen .F) ^ i) v := by
          obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 ih
          exact ⟨c, hc.symm⟩
        rw [hc, Finsupp.sum, map_sum]
        refine W.sum_mem fun i _ => ?_
        rw [map_smul]
        refine W.smul_mem _ ?_
        have := hmem (i + 1)
        rwa [pow_succ', Module.End.mul_apply] at this
  have hgenW : ∀ g : GeneratorH, ∀ w ∈ W, M.ρ (Restricted.gen g) w ∈ W := by
    intro g w hw
    refine Submodule.span_induction (p := fun w _ => M.ρ (Restricted.gen g) w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨m, rfl⟩; exact hgen g m
    · rw [map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem _ hx
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (oddQ N k) N) a
  induction x using FreeAlgebra.induction generalizing w with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact W.smul_mem _ hw
  | grade1 g => exact hgenW g w hw
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha _ (hb _ hw)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact W.add_mem (ha _ hw) (hb _ hw)

/-- A highest weight module is spanned by the vectors `F^m v₀`: with `E v₀ = 0` the lowering
operator alone reaches every vector from `v₀`. -/
theorem span_F_pow_eq_top {β : ℂ} {v : M} (hE : M.ρ (Restricted.gen .E) v = 0)
    (hv : M.ρ (Restricted.gen .H) v = β • v) (hc : ∀ w : M, ∃ a, M.ρ a v = w) :
    Submodule.span ℂ (Set.range fun m : ℕ => (M.ρ (Restricted.gen .F) ^ m) v) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨a, rfl⟩ := hc w
  exact span_F_pow_stable M hE hv a v (Submodule.subset_span ⟨0, by simp⟩)

/-- The weight `β` of a highest weight module is the highest one: every weight is `β - 2m` for a
natural number `m`. -/
theorem weights_subset_of_isHighestWeight {β : ℂ} (h : M.IsHighestWeight β) :
    M.weights ⊆ Set.range fun m : ℕ => β - 2 * (m : ℂ) := by
  obtain ⟨v, -, hE, hv, hc⟩ := h
  intro μ hμ
  by_contra hne
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hle : Submodule.span ℂ (Set.range fun m : ℕ => (M.ρ (Restricted.gen .F) ^ m) v) ≤
      ⨆ ν ≠ μ, (M.ρ (Restricted.gen .H)).eigenspace ν := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, rfl⟩
    have hm : β - 2 * (m : ℂ) ≠ μ := fun hm => hne ⟨m, hm⟩
    exact Submodule.mem_iSup_of_mem (β - 2 * (m : ℂ)) (Submodule.mem_iSup_of_mem hm
      (Module.End.mem_eigenspace_iff.2 (H_F_pow M hv m)))
  rw [span_F_pow_eq_top M hE hv hc, top_le_iff] at hle
  have hdis := (Module.End.eigenspaces_iSupIndep (M.ρ (Restricted.gen .H))) μ
  rw [hle, disjoint_top] at hdis
  exact hw.2 ((Submodule.eq_bot_iff _).1 hdis w hw.1)

/-- The highest weight is a weight. -/
theorem mem_weights_of_isHighestWeight {β : ℂ} (h : M.IsHighestWeight β) : β ∈ M.weights := by
  obtain ⟨v, hv0, -, hv, -⟩ := h
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩

/-- The highest weight of a highest weight module is unique. -/
theorem isHighestWeight_unique {β β' : ℂ} (h : M.IsHighestWeight β) (h' : M.IsHighestWeight β') :
    β = β' := by
  obtain ⟨m, hm⟩ := weights_subset_of_isHighestWeight M h (mem_weights_of_isHighestWeight M h')
  obtain ⟨m', hm'⟩ := weights_subset_of_isHighestWeight M h' (mem_weights_of_isHighestWeight M h)
  simp only at hm hm'
  have h2 : ((m + m' : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination (-1 / 2 : ℂ) * hm + (-1 / 2 : ℂ) * hm'
  have h3 : m + m' = 0 := by exact_mod_cast h2
  have hm0 : m = 0 := by omega
  rw [hm0] at hm
  simpa using hm

/-- The source's form: on a nonzero weight module, `IsHighestWeight β` says that some `v₀` is
cyclic, that is the orbit map `a ↦ a v₀` from the algebra is onto, with `E v₀ = 0` and
`H v₀ = β v₀`; the vector `v₀` is then nonzero of itself. -/
theorem isHighestWeight_iff_of_nontrivial [Nontrivial M] (β : ℂ) :
    M.IsHighestWeight β ↔ ∃ v₀ : M,
      LinearMap.range ((LinearMap.applyₗ v₀ : Module.End ℂ M →ₗ[ℂ] M) ∘ₗ M.ρ.toLinearMap) = ⊤ ∧
        M.ρ (Restricted.gen .E) v₀ = 0 ∧ M.ρ (Restricted.gen .H) v₀ = β • v₀ := by
  constructor
  · rintro ⟨v, -, hE, hv, hc⟩
    exact ⟨v, LinearMap.range_eq_top.2 hc, hE, hv⟩
  · rintro ⟨v, hc, hE, hv⟩
    refine ⟨v, ?_, hE, hv, LinearMap.range_eq_top.1 hc⟩
    rintro rfl
    obtain ⟨w, hw⟩ := exists_ne (0 : M)
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 hc w
    exact hw (by rw [← ha]; simp)

/-- An example in the source's category of projective weight modules: the typical module
`V_{1/3}` at `N = 3`, `k = 1` is projective, and it is a highest weight module of highest weight
`1/3 + 2` and of no other weight. -/
theorem typical_third_projective_isHighestWeight_iff (β : ℂ) :
    CategoryTheory.Projective (typical 3 1 (1 / 3)) ∧
      ((typical 3 1 (1 / 3)).IsHighestWeight β ↔ β = 1 / 3 + 2) := by
  have h : (typical 3 1 (1 / 3)).IsHighestWeight (1 / 3 + 2) := by
    have h0 := typical_isHighestWeight (N := 3) (k := 1) (α := 1 / 3) (by norm_num)
    have e : ((1 : ℂ) / 3 / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1) = 1 / 3 + 2 := by
      push_cast
      ring
    rwa [e] at h0
  exact ⟨typical_third_projective, fun hβ => isHighestWeight_unique _ hβ h, fun hβ => hβ ▸ h⟩

end HighestWeight

section Grading

open ExampleProjectiveTypical CategoryTheory

variable {N : ℕ} {k : ℤ} (M : OddWeightModule.{u} N k)

/-- The piece `V_ᾱ` of a weight module `V`, for a class `ᾱ` of `ℂ/ℤ`: the sum of the eigenspaces
of `H` whose eigenvalues `β` satisfy `kβ ≡ α` modulo `ℤ`. -/
noncomputable def gradedPiece (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) : Submodule ℂ M :=
  ⨆ β ∈ {β : ℂ | ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α},
    (M.ρ (Restricted.gen .H)).eigenspace β

/-- A vector of weight `β` lies in the piece of the class of `kβ`. -/
theorem mem_gradedPiece_of_weight {α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} {β : ℂ}
    (hβ : ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α) {x : M}
    (hx : M.ρ (Restricted.gen .H) x = β • x) : x ∈ M.gradedPiece α :=
  le_biSup (fun β => (M.ρ (Restricted.gen .H)).eigenspace β)
    (show β ∈ {β : ℂ | ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α} from hβ)
    (Module.End.mem_eigenspace_iff.mpr hx)

/-- Induction on the vectors of a piece, which are sums of weight vectors. -/
theorem gradedPiece_induction (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) {motive : M → Prop}
    {v : M} (hv : v ∈ M.gradedPiece α)
    (mem : ∀ β : ℂ, ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α →
      ∀ x : M, M.ρ (Restricted.gen .H) x = β • x → motive x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y)) : motive v := by
  rw [gradedPiece, ← iSup_subtype''] at hv
  exact Submodule.iSup_induction _ (motive := motive) hv
    (fun β x hx => mem β.1 β.2 x (Module.End.mem_eigenspace_iff.mp hx)) zero add

/-- The first half of the splitting `V = ⊕ V_ᾱ`: the pieces `V_ᾱ` span `V`. -/
theorem iSup_gradedPiece : ⨆ α, M.gradedPiece α = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← M.iSup_eigenspace]
  exact iSup_le fun β => le_trans
    (fun x hx => mem_gradedPiece_of_weight M rfl (Module.End.mem_eigenspace_iff.mp hx))
    (le_iSup M.gradedPiece _)

/-- The second half of the splitting `V = ⊕ V_ᾱ`: the pieces `V_ᾱ` are independent, that is
each one meets the sum of the others in zero. -/
theorem iSupIndep_gradedPiece : iSupIndep M.gradedPiece := by
  intro α
  have h := (Module.End.eigenspaces_iSupIndep (M.ρ (Restricted.gen .H))).disjoint_biSup_biSup
    (s := {β : ℂ | ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = α})
    (t := {β : ℂ | ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠ α})
    (Set.disjoint_left.mpr fun β h1 h2 => h2 h1)
  refine h.mono_right (iSup₂_le fun α' hα' => iSup₂_le fun β hβ => ?_)
  exact le_biSup (fun β => (M.ρ (Restricted.gen .H)).eigenspace β)
    (show β ∈ {β : ℂ | ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠ α} from
      fun e => hα' (hβ.symm.trans e))

/-- The sum `V = ⊕ V_ᾱ` is finite: only finitely many pieces are not zero. -/
theorem finite_gradedPiece_ne_bot : {α | M.gradedPiece α ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_gradedPiece M)

/-- `k(β + 2) ≡ kβ` modulo `ℤ`. -/
theorem mk_mul_add_two (β : ℂ) :
    ((k * (β + 2) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = ((k * β : ℂ) : ℂ ⧸ _) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-(2 * k), by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩

/-- `k(β - 2) ≡ kβ` modulo `ℤ`. -/
theorem mk_mul_sub_two (β : ℂ) :
    ((k * (β - 2) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = ((k * β : ℂ) : ℂ ⧸ _) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨2 * k, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩

/-- The generators map each piece `V_ᾱ` to itself. -/
theorem gen_mem_gradedPiece (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) (g : GeneratorH) {v : M}
    (hv : v ∈ M.gradedPiece α) : M.ρ (Restricted.gen g) v ∈ M.gradedPiece α := by
  refine gradedPiece_induction M α
    (motive := fun x => M.ρ (Restricted.gen g) x ∈ M.gradedPiece α) hv (fun β hβ x hx => ?_)
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  cases g with
  | E => exact mem_gradedPiece_of_weight M ((mk_mul_add_two β).trans hβ) (H_E_of_weight M hx)
  | F => exact mem_gradedPiece_of_weight M ((mk_mul_sub_two β).trans hβ) (H_F_of_weight M hx)
  | K =>
    rw [K_of_weight M hx]
    exact Submodule.smul_mem _ _ (mem_gradedPiece_of_weight M hβ hx)
  | Kinv =>
    rw [Kinv_of_weight M hx]
    exact Submodule.smul_mem _ _ (mem_gradedPiece_of_weight M hβ hx)
  | H =>
    rw [hx]
    exact Submodule.smul_mem _ _ (mem_gradedPiece_of_weight M hβ hx)

/-- Each piece `V_ᾱ` is a submodule for the whole algebra. -/
theorem map_mem_gradedPiece (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    (a : Restricted ℂ (oddQ N k) N) {v : M} (hv : v ∈ M.gradedPiece α) :
    M.ρ a v ∈ M.gradedPiece α := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (oddQ N k) N) a
  induction x using FreeAlgebra.induction generalizing v with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ hv
  | grade1 g => exact gen_mem_gradedPiece M α g hv
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply]
    exact ha (hb hv)
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact add_mem (ha hv) (hb hv)

/-- The action of the algebra on the piece `V_ᾱ`, the restriction of its action on
`V`. -/
noncomputable def gradedPieceRep (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    Restricted ℂ (oddQ N k) N →ₐ[ℂ] Module.End ℂ (M.gradedPiece α) where
  toFun a := (M.ρ a).restrict fun _ hv => map_mem_gradedPiece M α a hv
  map_one' := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_one, Module.End.one_apply, Module.End.one_apply])
  map_mul' a b := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply])
  map_zero' := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      Submodule.coe_zero])
  map_add' a b := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, map_add, LinearMap.add_apply, LinearMap.add_apply,
      Submodule.coe_add, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply])
  commutes' c := LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.coe_restrict_apply, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, Submodule.coe_smul])

/-- The action on the piece `V_ᾱ` is the action on `V`. -/
theorem coe_gradedPieceRep_apply (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    (a : Restricted ℂ (oddQ N k) N) (w : M.gradedPiece α) :
    (M.gradedPieceRep α a w : M) = M.ρ a w :=
  rfl

/-- The piece `V_ᾱ` of a weight module `V` as a weight module of its own: the algebra acts on
it by the restriction of its action on `V`. -/
noncomputable def gradedPieceModule (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    OddWeightModule.{u} N k where
  carrier := M.gradedPiece α
  ρ := M.gradedPieceRep α
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun w _ => ?_
    obtain ⟨hw, h⟩ := gradedPiece_induction M α
      (motive := fun x => ∃ hx : x ∈ M.gradedPiece α, (⟨x, hx⟩ : M.gradedPiece α) ∈
        ⨆ μ : ℂ, (M.gradedPieceRep α (Restricted.gen .H)).eigenspace μ) w.2
      (fun β hβ x hx => ⟨mem_gradedPiece_of_weight M hβ hx, Submodule.mem_iSup_of_mem β
        (Module.End.mem_eigenspace_iff.mpr (Subtype.ext hx))⟩)
      ⟨zero_mem _, zero_mem _⟩ (fun x y hx hy => ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩)
    exact h
  k_eq_qPow μ w hw := Subtype.ext
    (M.k_eq_qPow μ w (Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw))))

/-- The inclusion of the piece `V_ᾱ` in `V` is a morphism of weight modules. -/
noncomputable def gradedPieceHom (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    M.gradedPieceModule α ⟶ M :=
  ⟨(M.gradedPiece α).subtype, fun _ => rfl⟩

/-- The inclusion of the piece `V_ᾱ` in `V` is injective, and its image is `V_ᾱ`. -/
theorem gradedPieceHom_injective_and_range (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    Function.Injective (M.gradedPieceHom α).toLinearMap ∧
      LinearMap.range (M.gradedPieceHom α).toLinearMap = M.gradedPiece α :=
  ⟨Subtype.val_injective, Submodule.range_subtype _⟩

/-- Each piece `V_ᾱ` of a weight module is an object of `C_ᾱ`: every eigenvalue `β` of `H` on
`V_ᾱ` has `kβ ≡ α` modulo `ℤ`. -/
theorem gradedPieceModule_isHomogeneous (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    (M.gradedPieceModule α).IsHomogeneous α := by
  intro β hβ
  obtain ⟨w, hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
  let w' : M.gradedPiece α := w
  by_contra hne
  have h1 : (w' : M) ∈ M.gradedPiece ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
    mem_gradedPiece_of_weight M rfl (congrArg Subtype.val hw.apply_eq_smul)
  have hd := (iSupIndep_gradedPiece M).pairwiseDisjoint hne
  exact hw.2 (Subtype.ext (Submodule.disjoint_def.mp hd w' h1 w'.2))

/-- The sum of the pieces other than `V_ᾱ` is a complement of `V_ᾱ`. -/
theorem isCompl_gradedPiece (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    IsCompl (M.gradedPiece α) (⨆ (α') (_ : α' ≠ α), M.gradedPiece α') := by
  refine ⟨iSupIndep_gradedPiece M α, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  rw [← iSup_gradedPiece M]
  refine iSup_le fun α' => ?_
  rcases eq_or_ne α' α with rfl | h
  · exact le_sup_left
  · exact le_trans (le_iSup₂ (f := fun α' (_ : α' ≠ α) => M.gradedPiece α') α' h) le_sup_right

/-- The sum of the pieces other than `V_ᾱ` is a submodule for the whole algebra. -/
theorem map_mem_iSup_gradedPiece_ne (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    (a : Restricted ℂ (oddQ N k) N) {v : M} (hv : v ∈ ⨆ (α') (_ : α' ≠ α), M.gradedPiece α') :
    M.ρ a v ∈ ⨆ (α') (_ : α' ≠ α), M.gradedPiece α' := by
  have h : (⨆ (α') (_ : α' ≠ α), M.gradedPiece α') =
      ⨆ α' : {α' // α' ≠ α}, M.gradedPiece α' := iSup_subtype'
  rw [h] at hv ⊢
  exact Submodule.iSup_induction _
    (motive := fun v => M.ρ a v ∈ ⨆ α' : {α' // α' ≠ α}, M.gradedPiece α') hv
    (fun α' x hx => Submodule.mem_iSup_of_mem α' (map_mem_gradedPiece M α' a hx))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)

/-- The projection of `V` onto `V_ᾱ` along the other pieces commutes with the action of
the algebra. -/
theorem projectionOnto_gradedPiece_map (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))
    (a : Restricted ℂ (oddQ N k) N) (v : M) :
    (M.gradedPiece α).projectionOnto _ (isCompl_gradedPiece M α) (M.ρ a v) =
      M.gradedPieceRep α a ((M.gradedPiece α).projectionOnto _ (isCompl_gradedPiece M α) v) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ M.gradedPiece α ⊔ ⨆ (α') (_ : α' ≠ α), M.gradedPiece α' by
      rw [(isCompl_gradedPiece M α).sup_eq_top]; exact Submodule.mem_top)
  rw [map_add, map_add, map_add,
    Submodule.projectionOnto_apply_of_mem_left _ (map_mem_gradedPiece M α a hx),
    Submodule.projectionOnto_apply_of_mem_right _ (map_mem_iSup_gradedPiece_ne M α a hy),
    Submodule.projectionOnto_apply_of_mem_left _ hx,
    Submodule.projectionOnto_apply_of_mem_right _ hy, add_zero, add_zero]
  rfl

/-- The projection of `V` onto its piece `V_ᾱ` along the other pieces is a morphism of weight
modules. -/
noncomputable def gradedPieceProj (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    M ⟶ M.gradedPieceModule α :=
  ⟨(M.gradedPiece α).projectionOnto _ (isCompl_gradedPiece M α), fun a =>
    LinearMap.ext fun v => projectionOnto_gradedPiece_map M α a v⟩

/-- The projection onto `V_ᾱ` restricts to the identity of `V_ᾱ`. -/
theorem gradedPieceHom_comp_gradedPieceProj (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    M.gradedPieceHom α ≫ M.gradedPieceProj α = 𝟙 (M.gradedPieceModule α) :=
  Hom.ext (LinearMap.ext fun w => Submodule.projectionOnto_apply_left _ w)

/-- Each piece `V_ᾱ` of a projective weight module is projective, being a direct summand. -/
theorem projective_gradedPieceModule [CategoryTheory.Projective M]
    (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    CategoryTheory.Projective (M.gradedPieceModule α) :=
  CategoryTheory.Retract.projective
    ⟨M.gradedPieceHom α, M.gradedPieceProj α, gradedPieceHom_comp_gradedPieceProj M α⟩

open scoped Classical in
/-- The first meaning of `C_A^NS = ⊕ C_ᾱ`, for all weight modules: every weight module `V` is
the direct sum of its pieces `V_ᾱ`, of which only finitely many are not zero, and each piece is
the image of an injective morphism from an object of `C_ᾱ`. -/
theorem gradedPiece_splitting :
    DirectSum.IsInternal M.gradedPiece ∧ {α | M.gradedPiece α ≠ ⊥}.Finite ∧
      ∀ α, ∃ (V : Component.{u} N k α) (f : V.obj ⟶ M),
        Function.Injective f.toLinearMap ∧ LinearMap.range f.toLinearMap = M.gradedPiece α :=
  ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨iSupIndep_gradedPiece M, iSup_gradedPiece M⟩,
    finite_gradedPiece_ne_bot M, fun α =>
      ⟨⟨M.gradedPieceModule α, gradedPieceModule_isHomogeneous M α⟩, M.gradedPieceHom α,
        gradedPieceHom_injective_and_range M α⟩⟩

open scoped Classical in
/-- The first meaning of `C_A^NS = ⊕ C_ᾱ`, as the source has it for the projective weight
modules: every object `V` of `C_A^NS` is the direct sum of its pieces `V_ᾱ`, of which only
finitely many are not zero, and each piece is the image of an injective morphism from a
projective weight module all of whose weights `β` have `kβ ≡ α` modulo `ℤ`. -/
theorem projectiveModule_gradedPiece_splitting (P : ProjectiveModule.{u} N k) :
    DirectSum.IsInternal P.obj.gradedPiece ∧ {α | P.obj.gradedPiece α ≠ ⊥}.Finite ∧
      ∀ α, ∃ (V : ProjectiveComponent.{u} N k α) (f : V.obj ⟶ P.obj),
        Function.Injective f.toLinearMap ∧ LinearMap.range f.toLinearMap = P.obj.gradedPiece α :=
  haveI : CategoryTheory.Projective P.obj := P.property
  ⟨(gradedPiece_splitting P.obj).1, (gradedPiece_splitting P.obj).2.1, fun α =>
    ⟨⟨P.obj.gradedPieceModule α, projective_gradedPieceModule P.obj α,
        gradedPieceModule_isHomogeneous P.obj α⟩, P.obj.gradedPieceHom α,
      gradedPieceHom_injective_and_range P.obj α⟩⟩

/-- A weight module is an object of `C_ᾱ` exactly when it is its own piece `V_ᾱ`. -/
theorem isHomogeneous_iff_gradedPiece_eq_top (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    M.IsHomogeneous α ↔ M.gradedPiece α = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.mpr ?_
    rw [← M.iSup_eigenspace]
    refine iSup_le fun β x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    · exact mem_gradedPiece_of_weight M
        (h β (Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩))
        (Module.End.mem_eigenspace_iff.mp hx)
  · intro h β hβ
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hβ
    by_contra hne
    have h1 : v ∈ M.gradedPiece ((k * β : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :=
      mem_gradedPiece_of_weight M rfl hv.apply_eq_smul
    have hd := (iSupIndep_gradedPiece M).pairwiseDisjoint hne
    exact hv.2 (Submodule.disjoint_def.mp hd v h1 (h ▸ Submodule.mem_top))

/-- A morphism of weight modules is zero when the two modules have no weight in common: it
sends vectors of weight `β` to vectors of weight `β`. -/
theorem hom_eq_zero_of_disjoint_weights {M M' : OddWeightModule.{u} N k}
    (h : Disjoint M.weights M'.weights) (f : Hom M M') : f.toLinearMap = 0 := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ := by
    rw [M.iSup_eigenspace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun v => f.toLinearMap v = (0 : M →ₗ[ℂ] M') v) hv
    (fun μ x hx => ?_) (by rw [map_zero, map_zero])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  rw [LinearMap.zero_apply]
  by_contra hne
  have hx' := Module.End.mem_eigenspace_iff.mp hx
  have h1 : M'.ρ (Restricted.gen .H) (f.toLinearMap x) = μ • f.toLinearMap x := by
    rw [← LinearMap.comp_apply, ← f.comm, LinearMap.comp_apply, hx', map_smul]
  have hμ' : μ ∈ M'.weights :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h1, hne⟩
  have hμ : μ ∈ M.weights :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, fun h => hne (by rw [h, map_zero])⟩
  exact Set.disjoint_left.mp h hμ hμ'

/-- The second meaning of `C_A^NS = ⊕ C_ᾱ`: there are no non-zero morphisms between objects of
`C_ᾱ` and of `C_β̄` when `ᾱ ≠ β̄`. -/
theorem hom_eq_zero_of_isHomogeneous_of_ne {M M' : OddWeightModule.{u} N k}
    {α β : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (hM : M.IsHomogeneous α)
    (hM' : M'.IsHomogeneous β) (hαβ : α ≠ β) (f : Hom M M') : f.toLinearMap = 0 :=
  hom_eq_zero_of_disjoint_weights
    (Set.disjoint_left.mpr fun μ hμ hμ' => hαβ ((hM μ hμ).symm.trans (hM' μ hμ'))) f

/-- The same for the pieces `C_ᾱ` as categories: from an object of `C_ᾱ` to an object of `C_β̄`
with `ᾱ ≠ β̄` the only morphism of weight modules is zero. -/
theorem component_hom_eq_zero {α β : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)} (hαβ : α ≠ β)
    (X : Component.{u} N k α) (Y : Component.{u} N k β) (f : X.obj ⟶ Y.obj) : f = 0 :=
  Hom.ext (hom_eq_zero_of_isHomogeneous_of_ne X.property Y.property hαβ f)

end Grading

section GradingExamples

variable {N : ℕ} {k : ℤ}

/-- `q^0 = 1`. -/
theorem oddQPow_zero (N : ℕ) (k : ℤ) : oddQPow N k 0 = 1 := by
  rw [oddQPow, mul_zero, zero_div, exp_zero]

/-- `q^{3/2} = -1` at `N = 3`, `k = 1`. -/
theorem oddQPow_three_one_three_halves : oddQPow 3 1 (3 / 2) = -1 := by
  rw [oddQPow, show 2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) * (3 / 2) / ((3 : ℕ) : ℂ) = Real.pi * I by
    push_cast; ring, exp_pi_mul_I]

/-- The action of the algebra on the module `twoClass`. -/
noncomputable def twoClassRep : Restricted ℂ (oddQ 3 1) 3 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  Restricted.abelianRep (oddQ 3 1) (by norm_num) (Restricted.diag ![0, 3 / 2])
    (Restricted.diag (oddQPow 3 1 ∘ ![0, 3 / 2])) (Restricted.diag_mul_diag_comm _ _)
    (Restricted.diag_mul_self_eq_one fun i => by
      fin_cases i <;> simp [oddQPow_zero, oddQPow_three_one_three_halves])

/-- `H` acts on `twoClass` by the diagonal matrix with entries `0` and `3/2`. -/
theorem twoClassRep_H : twoClassRep (Restricted.gen .H) = Restricted.diag ![0, 3 / 2] := by
  rw [twoClassRep, Restricted.abelianRep_gen]
  rfl

/-- A weight module with two pieces, at `N = 3`, `k = 1`: the space `ℂ²` on which `E` and `F`
act by zero, `H` by the diagonal matrix with entries `0` and `3/2`, and `K` and `K⁻¹` by the
diagonal matrix with entries `q^0 = 1` and `q^{3/2} = -1`. -/
noncomputable abbrev twoClass : OddWeightModule.{0} 3 1 where
  carrier := Fin 2 → ℂ
  ρ := twoClassRep
  iSup_eigenspace := by
    rw [twoClassRep_H]
    exact Restricted.iSup_eigenspace_diag _
  k_eq_qPow μ v hv := by
    rw [twoClassRep_H] at hv
    rw [twoClassRep, Restricted.abelianRep_gen]
    exact Restricted.diag_comp_apply_of_mem_eigenspace _ _ hv

/-- The weights of `twoClass` are `0` and `3/2`. -/
theorem twoClass_weights : twoClass.weights = {0, 3 / 2} := by
  ext μ
  rw [weights, Set.mem_ofPred_eq, twoClassRep_H, Restricted.hasEigenvalue_diag_iff,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_congr eq_comm eq_comm

/-- `0` and `3/2` are different modulo `ℤ`. -/
theorem mk_zero_ne_mk_three_halves :
    ((((1 : ℤ) : ℂ) * 0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠
      ((((1 : ℤ) : ℂ) * (3 / 2) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  intro e
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at e
  obtain ⟨n, hn⟩ := e
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℂ) = ((3 : ℤ) : ℂ) := by push_cast; rw [hn]; ring
  have h3 : 2 * n = 3 := by exact_mod_cast h2
  omega

/-- The module `twoClass` lies in no `C_ᾱ`: its weights `0` and `3/2` differ modulo `ℤ`. -/
theorem twoClass_not_isHomogeneous (α : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    ¬ twoClass.IsHomogeneous α := fun h =>
  mk_zero_ne_mk_three_halves
    ((h 0 (by rw [twoClass_weights]; exact Set.mem_insert _ _)).trans
      (h (3 / 2) (by rw [twoClass_weights]; exact Set.mem_insert_of_mem _ rfl)).symm)

/-- A coordinate of a weight vector of `twoClass` is zero unless the weight is the
entry of `H` at that coordinate. -/
theorem twoClass_apply_eq_zero {β : ℂ} {x : Fin 2 → ℂ}
    (hx : twoClassRep (Restricted.gen .H) x = β • x) (i : Fin 2) (hi : ![0, 3 / 2] i ≠ β) :
    x i = 0 := by
  rw [twoClassRep_H] at hx
  exact Restricted.mem_eigenspace_diag_iff.mp (Module.End.mem_eigenspace_iff.mpr hx) i hi

/-- The piece of `twoClass` for the class of `0` is the first coordinate axis. -/
theorem twoClass_gradedPiece_zero :
    twoClass.gradedPiece ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  refine le_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · refine gradedPiece_induction twoClass _
      (motive := fun x => x ∈ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) hv
      (fun β hβ x hx => ?_) (zero_mem _) (fun x y hx hy => add_mem hx hy)
    refine LinearMap.mem_ker.mpr (twoClass_apply_eq_zero hx 1 fun e => ?_)
    refine mk_zero_ne_mk_three_halves ?_
    rw [mul_zero, ← hβ, ← e]
    rfl
  · refine mem_gradedPiece_of_weight twoClass (β := 0) (by rw [mul_zero]) ?_
    change twoClassRep (Restricted.gen .H) v = (0 : ℂ) • v
    rw [twoClassRep_H, zero_smul]
    funext i
    rw [Restricted.diag_apply]
    fin_cases i
    · exact zero_mul _
    · exact mul_eq_zero_of_right _ (LinearMap.mem_ker.mp hv)

/-- The piece of `twoClass` for the class of `1/2` is the second coordinate axis. -/
theorem twoClass_gradedPiece_half :
    twoClass.gradedPiece ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  have e32 : ((((1 : ℤ) : ℂ) * (3 / 2) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨-1, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩
  refine le_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · refine gradedPiece_induction twoClass _
      (motive := fun x => x ∈ LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) hv
      (fun β hβ x hx => ?_) (zero_mem _) (fun x y hx hy => add_mem hx hy)
    refine LinearMap.mem_ker.mpr (twoClass_apply_eq_zero hx 0 fun e => ?_)
    refine mk_zero_ne_mk_three_halves ?_
    rw [e32, ← hβ, ← e]
    rfl
  · refine mem_gradedPiece_of_weight twoClass (β := 3 / 2) e32 ?_
    change twoClassRep (Restricted.gen .H) v = (3 / 2 : ℂ) • v
    rw [twoClassRep_H]
    funext i
    rw [Restricted.diag_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · exact (mul_eq_zero_of_right _ (LinearMap.mem_ker.mp hv)).trans
        (mul_eq_zero_of_right _ (LinearMap.mem_ker.mp hv)).symm
    · rfl

/-- So `twoClass` is the sum of two non-zero pieces, the two coordinate axes: neither piece is
zero and neither is the whole module. -/
theorem twoClass_gradedPiece_ne :
    twoClass.gradedPiece ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠ ⊥ ∧
      twoClass.gradedPiece ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠ ⊥ ∧
      twoClass.gradedPiece ((0 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) ≠
        twoClass.gradedPiece ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  have h0 : (Pi.single 0 1 : Fin 2 → ℂ) ∈
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    exact Pi.single_eq_of_ne (by decide) 1
  have h1 : (Pi.single 1 1 : Fin 2 → ℂ) ∈
      LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    exact Pi.single_eq_of_ne (by decide) 1
  have n0 : (Pi.single 0 1 : Fin 2 → ℂ) ∉
      LinearMap.ker (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
    rw [LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_eq_same]
    exact one_ne_zero
  have ne0 : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := fun h => n0 (h ▸ zero_mem _)
  have ne1 : (Pi.single 1 1 : Fin 2 → ℂ) ≠ 0 := fun h => by
    have e := congrFun h 1
    rw [Pi.single_eq_same, Pi.zero_apply] at e
    exact one_ne_zero e
  rw [twoClass_gradedPiece_zero, twoClass_gradedPiece_half]
  exact ⟨fun h => ne0 ((Submodule.mem_bot ℂ).mp (h ▸ h0)),
    fun h => ne1 ((Submodule.mem_bot ℂ).mp (h ▸ h1)), fun h => n0 (h ▸ h0)⟩

/-- A representation that is not a weight module, at `N = 3`, `k = 1`: the space `ℂ²` on which
`H` acts by the nilpotent Jordan block, `K` and `K⁻¹` by the identity, and `E` and `F` by zero. -/
noncomputable def jordanRep : Restricted ℂ (oddQ 3 1) 3 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  Restricted.abelianRep (oddQ 3 1) (by norm_num) Restricted.jordan 1 (by rw [mul_one, one_mul])
    (mul_one 1)

/-- In `jordanRep` the element `K` acts by `q^λ` on every vector `v` with `Hv = λv`, as in a
weight module. -/
theorem jordanRep_K_of_weight (μ : ℂ) (v : Fin 2 → ℂ)
    (hv : v ∈ (jordanRep (Restricted.gen .H)).eigenspace μ) :
    jordanRep (Restricted.gen .K) v = oddQPow 3 1 μ • v := by
  rw [jordanRep, Restricted.abelianRep_gen] at hv ⊢
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [oddQPow_zero, one_smul]
    rfl
  · rw [Restricted.eq_zero_of_mem_eigenspace_jordan hμ hv, map_zero, smul_zero]

/-- But `H` does not act semisimply in `jordanRep`: its eigenvectors do not span `ℂ²`. -/
theorem jordanRep_iSup_eigenspace_ne_top :
    ⨆ μ : ℂ, (jordanRep (Restricted.gen .H)).eigenspace μ ≠ ⊤ := by
  intro h
  have hle : ⨆ μ : ℂ, (jordanRep (Restricted.gen .H)).eigenspace μ ≤
      LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
    rw [jordanRep, Restricted.abelianRep_gen]
    exact iSup_le Restricted.eigenspace_jordan_le
  exact Restricted.single_one_notMem_ker_proj (hle (h ▸ Submodule.mem_top))

/-- So no weight module is isomorphic to the representation `jordanRep`: semisimplicity of `H`
is a condition on a weight module, not a consequence of the others. -/
theorem not_exists_equiv_jordanRep :
    ¬ ∃ (M : OddWeightModule.{0} 3 1) (e : M ≃ₗ[ℂ] (Fin 2 → ℂ)),
      ∀ a v, e (M.ρ a v) = jordanRep a (e v) := by
  rintro ⟨M, e, he⟩
  refine jordanRep_iSup_eigenspace_ne_top (eq_top_iff.mpr fun w _ => ?_)
  obtain ⟨v, rfl⟩ := e.surjective w
  have hv : v ∈ ⨆ μ : ℂ, (M.ρ (Restricted.gen .H)).eigenspace μ := by
    rw [M.iSup_eigenspace]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _
    (motive := fun v => e v ∈ ⨆ μ : ℂ, (jordanRep (Restricted.gen .H)).eigenspace μ) hv
    (fun μ x hx => Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.mpr ?_))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  rw [← he, Module.End.mem_eigenspace_iff.mp hx, map_smul]

/-- In a weight module `K` fixes every vector killed by `H`, since `q^0 = 1`. -/
theorem K_apply_of_H_apply_eq_zero (M : OddWeightModule.{u} N k) {v : M}
    (hv : M.ρ (Restricted.gen .H) v = 0) : M.ρ (Restricted.gen .K) v = v := by
  rw [M.k_eq_qPow 0 v (Module.End.mem_eigenspace_iff.mpr (by rw [hv, zero_smul])),
    oddQPow_zero, one_smul]

/-- Another representation that is not a weight module, at `N = 3`, `k = 1`: the space `ℂ` on
which `H`, `E` and `F` act by zero and `K` and `K⁻¹` by `-1`. -/
noncomputable def signRep : Restricted ℂ (oddQ 3 1) 3 →ₐ[ℂ] Module.End ℂ ℂ :=
  Restricted.abelianRep (oddQ 3 1) (by norm_num) 0 (-1) (by rw [zero_mul, mul_zero])
    (by rw [neg_mul_neg, mul_one])

/-- No weight module is isomorphic to the representation `signRep`, in which `H` acts
semisimply: there `K` acts by `-1`, and not by `q^0 = 1`, on the vectors of weight `0`. -/
theorem not_exists_equiv_signRep :
    ¬ ∃ (M : OddWeightModule.{0} 3 1) (e : M ≃ₗ[ℂ] ℂ), ∀ a v, e (M.ρ a v) = signRep a (e v) := by
  rintro ⟨M, e, he⟩
  have hH : M.ρ (Restricted.gen .H) (e.symm 1) = 0 := by
    apply e.injective
    rw [he, signRep, Restricted.abelianRep_gen, map_zero]
    rfl
  have hK := congrArg e (K_apply_of_H_apply_eq_zero M hH)
  rw [he, signRep, Restricted.abelianRep_gen, e.apply_symm_apply] at hK
  have h1 : (-1 : ℂ) = 1 := hK
  norm_num at h1

/-- `q^{x + 3} = q^x` at `N = 3`, `k = 1`. -/
theorem oddQPow_three_one_add (x : ℂ) : oddQPow 3 1 (x + 3) = oddQPow 3 1 x := by
  simpa using oddQPow_add_self (N := 3) x three_ne_zero

/-- The coefficients of `E` at `N = 3`, `k = 1` only depend on the highest weight
modulo `3`. -/
theorem oddECoeff_three_one_add (μ : ℂ) (m : ℕ) : oddECoeff 3 1 (μ + 3) m = oddECoeff 3 1 μ m := by
  unfold oddECoeff
  rw [show μ + 3 - (m : ℂ) + 1 = μ - m + 1 + 3 by ring, oddQPow_three_one_add,
    show -(μ - (m : ℂ) + 1 + 3) = -(μ - m + 1) - 3 by ring, oddQPow_three_one_sub]

/-- At `N = 3`, `k = 1` the generators `E`, `F`, `K` and `K⁻¹` act on `V_3` as they do on
`V_0`, both modules being `ℂ³`: only the action of `H` tells the two modules apart. -/
theorem typical_three_one_three_gen (g : GeneratorH) (hg : g ≠ .H) :
    (typical 3 1 3).ρ (Restricted.gen g) = (typical 3 1 0).ρ (Restricted.gen g) := by
  change oddTypicalRep 3 1 _ (Restricted.gen g) = oddTypicalRep 3 1 _ (Restricted.gen g)
  rw [oddTypicalRep_gen, oddTypicalRep_gen,
    show (3 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 =
      (0 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 + 3 by push_cast; ring]
  cases g with
  | E =>
    refine LinearMap.ext fun v => funext fun i => ?_
    change (if h : (i : ℕ) + 1 < 3 then oddECoeff 3 1 _ ((i : ℕ) + 1) * v ⟨i + 1, h⟩ else 0) =
      if h : (i : ℕ) + 1 < 3 then oddECoeff 3 1 _ ((i : ℕ) + 1) * v ⟨i + 1, h⟩ else 0
    rw [oddECoeff_three_one_add]
  | F => rfl
  | K =>
    refine LinearMap.ext fun v => funext fun i => ?_
    change oddQPow 3 1 _ * v i = oddQPow 3 1 _ * v i
    rw [show (0 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 + 3 - 2 * ((i : ℕ) : ℂ) =
      (0 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 - 2 * ((i : ℕ) : ℂ) + 3 by ring,
      oddQPow_three_one_add]
  | Kinv =>
    refine LinearMap.ext fun v => funext fun i => ?_
    change oddQPow 3 1 _ * v i = oddQPow 3 1 _ * v i
    rw [show -((0 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 + 3 - 2 * ((i : ℕ) : ℂ)) =
      -((0 : ℂ) / ((1 : ℤ) : ℂ) + ((3 : ℕ) : ℂ) - 1 - 2 * ((i : ℕ) : ℂ)) - 3 by ring,
      oddQPow_three_one_sub]
  | H => exact absurd rfl hg

/-- Morphisms respect the weights and not only the action of `E`, `F` and `K`: at `N = 3`,
`k = 1` the only morphism from `V_0`, of weights `2, 0, -2`, to `V_3`, of weights `5, 3, 1`, is
zero, although the identity of `ℂ³` commutes with `E`, `F`, `K` and `K⁻¹` and both modules lie
in the piece of the class of `0`. -/
theorem hom_typical_three_zero_three (f : Hom (typical 3 1 0) (typical 3 1 3)) :
    f.toLinearMap = 0 := by
  refine hom_eq_zero_of_disjoint_weights (Set.disjoint_left.mpr ?_) f
  rw [typical_weights, typical_weights]
  rintro β ⟨i, rfl⟩ ⟨j, hj⟩
  have h2 : ((2 * ((j : ℕ) : ℤ) : ℤ) : ℂ) = ((2 * ((i : ℕ) : ℤ) + 3 : ℤ) : ℂ) := by
    push_cast
    linear_combination hj
  have h3 : 2 * ((j : ℕ) : ℤ) = 2 * ((i : ℕ) : ℤ) + 3 := by exact_mod_cast h2
  omega

end GradingExamples

end QuantumSl2.OddWeightModule
