import Canon.Published3.QuantumGroup.UnrolledHighestWeight
import Canon.Lemmas.QuantumGroup.UnrolledAtypical
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledUniversal

/-!
# Tests of highest weight vectors of the unrolled quantum group

* In a weight module `K` acts on a highest weight vector of weight `μ` by `q ^ μ`.
* Every non-zero weight module has a highest weight vector, and in an irreducible one it is unique
  up to a scalar.
* Values: the highest weight vectors of the modules `V_α` and `S_i`.
* Highest weight vectors of weight `α + r - 1` are the images of the first basis vector of `V_α`.
* The reducible module `V_1` at `r = 2` has highest weight vectors of two weights.
* The second basis vector of `S_1` is not a highest weight vector.
-/

namespace Published3.UnrolledSl2

open QuantumGroup QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB
open scoped CategoryTheory

variable {r : ℕ} {M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))}

/-! ### Properties -/

/-- Property. In a weight module `K` acts on a highest weight vector of weight `μ` as the scalar
`exp (π i μ / r)`. -/
theorem isHighestWeightVector_K_apply (hM : isWeightModule r M) {μ : ℂ} {v : M.V}
    (h : IsHighestWeightVector M μ v) :
    M.ρ K v = Complex.exp (Real.pi * Complex.I * μ / r) • v :=
  hM.2.1 μ v h.2.1

/-- Property. The weight of a highest weight vector is determined by the vector. -/
theorem isHighestWeightVector_weight_unique {μ μ' : ℂ} {v : M.V}
    (h : IsHighestWeightVector M μ v) (h' : IsHighestWeightVector M μ' v) : μ = μ' := by
  have h1 : (μ - μ') • v = 0 := by rw [sub_smul, ← h.2.1, ← h'.2.1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h.1)

/-- Property. A non-zero multiple of a highest weight vector is one of the same weight. -/
theorem IsHighestWeightVector.smul {μ : ℂ} {v : M.V} (h : IsHighestWeightVector M μ v) {c : ℂ}
    (hc : c ≠ 0) : IsHighestWeightVector M μ (c • v) :=
  ⟨smul_ne_zero hc h.1, by rw [map_smul, h.2.1, smul_comm], by rw [map_smul, h.2.2, smul_zero]⟩

/-- Property. Every non-zero weight module has a highest weight vector. -/
theorem exists_isHighestWeightVector (hM : isWeightModule r M) [Nontrivial M.V] :
    ∃ (μ : ℂ) (v : M.V), IsHighestWeightVector M μ v := by
  classical
  obtain ⟨ι, _, b, wt, hb⟩ := Module.End.exists_basis_of_iSup_eigenspace (M.ρ H) hM.1
  obtain ⟨i⟩ : Nonempty ι := b.index_nonempty
  -- raise a weight vector until it is killed
  have hex : ∃ n, (M.ρ E ^ n) (b i) = 0 := ⟨r, by rw [hM.2.2.1, LinearMap.zero_apply]⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => b.ne_zero i ?_
    have h1 := Nat.find_spec hex
    rwa [h0, pow_zero, Module.End.one_apply] at h1
  have h1 := Nat.find_spec hex
  exact ⟨wt i + 2 * n, (M.ρ E ^ n) (b i), Nat.find_min hex (by omega),
    H_apply_E_pow (V := ⟨M, hM⟩) (hb i) n, by
      rwa [hn, pow_succ', Module.End.mul_apply] at h1⟩

/-- In an irreducible weight module with a highest weight vector `v` of weight `μ` every weight
vector is a multiple of `v` or has a weight `μ - 2 n` with `n ≥ 1`. -/
private theorem exists_smul_eq_or_weight (hM : isWeightModule r M)
    (hirr : ∀ W : Submodule ℂ M.V, (∀ x, ∀ w ∈ W, M.ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ ν : ℂ} {v w : M.V} (h : IsHighestWeightVector M μ v) (hw : M.ρ H w = ν • w) :
    (∃ c : ℂ, w = c • v) ∨ ∃ n : ℕ, 0 < n ∧ ν = μ - 2 * n := by
  obtain ⟨V, rfl⟩ : ∃ V : WeightModuleB r, V.obj = M := ⟨⟨M, hM⟩, rfl⟩
  set S : Submodule ℂ V.obj.V := Submodule.span ℂ (Set.range fun n : ℕ => (V.obj.ρ F ^ n) v)
    with hS
  have hmem : ∀ n : ℕ, (V.obj.ρ F ^ n) v ∈ S := fun n => Submodule.subset_span ⟨n, rfl⟩
  have hH : ∀ n : ℕ, V.obj.ρ H ((V.obj.ρ F ^ n) v) = (μ - 2 * n) • (V.obj.ρ F ^ n) v :=
    fun n => H_apply_F_pow h.2.1 n
  -- the span of the vectors `F ^ n v` is a submodule
  have hgen : ∀ x ∈ ({E, F, K, Kinv, H} : Set (UnrolledSl2 ℂ (rootQ r))), ∀ u ∈ S,
      V.obj.ρ x u ∈ S := by
    intro x hx u hu
    have hle : S ≤ S.comap (V.obj.ρ x) := by
      rw [hS, Submodule.span_le]
      rintro - ⟨n, rfl⟩
      change V.obj.ρ x ((V.obj.ρ F ^ n) v) ∈ S
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · cases n with
        | zero =>
          rw [pow_zero, Module.End.one_apply, h.2.2]
          exact S.zero_mem
        | succ n =>
          rw [E_F_pow_succ_apply n h.2.1, h.2.2, map_zero, zero_add]
          exact S.smul_mem _ (hmem n)
      · rw [← Module.End.mul_apply, ← pow_succ']
        exact hmem (n + 1)
      · rw [V.K_apply (hH n)]
        exact S.smul_mem _ (hmem n)
      · rw [V.Kinv_apply (hH n)]
        exact S.smul_mem _ (hmem n)
      · rw [hH n]
        exact S.smul_mem _ (hmem n)
    exact hle hu
  have htop : S = ⊤ := by
    refine (hirr S fun x => ?_).resolve_left fun h0 => h.1 ?_
    · have hx : x ∈ Algebra.adjoin ℂ ({E, F, K, Kinv, H} : Set (UnrolledSl2 ℂ (rootQ r))) := by
        rw [adjoin_generators_eq_top]
        trivial
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hgen x hx
      | algebraMap c =>
        intro w hw
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact S.smul_mem c hw
      | add x y _ _ hx hy =>
        intro w hw
        rw [map_add, LinearMap.add_apply]
        exact S.add_mem (hx w hw) (hy w hw)
      | mul x y _ _ hx hy =>
        intro w hw
        rw [map_mul, Module.End.mul_apply]
        exact hx _ (hy w hw)
    · have h1 := hmem 0
      rwa [h0, Submodule.mem_bot, pow_zero, Module.End.one_apply] at h1
  -- a polynomial in `H` that kills the vectors `F ^ n v` with `n ≥ 1`
  set p : Polynomial ℂ :=
    ∏ n ∈ Finset.Ico 1 r, (Polynomial.X - Polynomial.C (μ - 2 * (n : ℂ))) with hp
  have heval : ∀ x : ℂ, p.eval x = ∏ n ∈ Finset.Ico 1 r, (x - (μ - 2 * (n : ℂ))) := fun x => by
    rw [hp, Polynomial.eval_prod]
    simp
  have hline : S ≤ (Submodule.span ℂ {v}).comap (Polynomial.aeval (V.obj.ρ H) p) := by
    rw [hS, Submodule.span_le]
    rintro - ⟨n, rfl⟩
    change Polynomial.aeval (V.obj.ρ H) p ((V.obj.ρ F ^ n) v) ∈ Submodule.span ℂ {v}
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hH n)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, Module.End.one_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    · rcases lt_or_ge n r with hnr | hnr
      · rw [heval, Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hn, hnr⟩) (sub_self _), zero_smul]
        exact Submodule.zero_mem _
      · rw [pow_eq_zero_of_le hnr V.F_pow, LinearMap.zero_apply, smul_zero]
        exact Submodule.zero_mem _
  have hw1 : w ∈ S := by
    rw [htop]
    trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hline hw1)
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hw] at hc
  by_cases h0 : p.eval ν = 0
  · rw [heval, Finset.prod_eq_zero_iff] at h0
    obtain ⟨n, hn, h1⟩ := h0
    exact Or.inr ⟨n, (Finset.mem_Ico.1 hn).1, sub_eq_zero.1 h1⟩
  · exact Or.inl ⟨(p.eval ν)⁻¹ * c, by rw [mul_smul, hc, smul_smul, inv_mul_cancel₀ h0, one_smul]⟩

/-- Property. In an irreducible weight module a highest weight vector is unique up to a scalar. -/
theorem isHighestWeightVector_unique (hM : isWeightModule r M)
    (hirr : ∀ W : Submodule ℂ M.V, (∀ x, ∀ w ∈ W, M.ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
    {μ μ' : ℂ} {v v' : M.V} (h : IsHighestWeightVector M μ v)
    (h' : IsHighestWeightVector M μ' v') : ∃ c : ℂ, v' = c • v := by
  rcases exists_smul_eq_or_weight hM hirr h h'.2.1 with h1 | ⟨n, hn, h1⟩
  · exact h1
  rcases exists_smul_eq_or_weight hM hirr h' h.2.1 with ⟨c, h2⟩ | ⟨m, hm, h2⟩
  · refine ⟨c⁻¹, ?_⟩
    have hc : c ≠ 0 := by
      rintro rfl
      exact h.1 (by rw [h2, zero_smul])
    rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · exfalso
    have h3 : ((n + m : ℕ) : ℂ) = 0 := by
      push_cast
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
    rw [Nat.cast_eq_zero] at h3
    omega

/-! ### Values -/

/-- Example. The first basis vector of the module `V_α`, of dimension `r ≥ 1`, is a highest weight
vector of weight `α + r - 1`. -/
theorem isHighestWeightVector_typicalModule (hr : 0 < r) (α : ℂ) :
    IsHighestWeightVector (typicalModule r α).obj (α + r - 1) (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) :=
  ⟨Pi.single_ne_zero_iff.2 one_ne_zero,
    by simpa using highestWeightRep_H_single (hwCoeff_cast_self r (α + r - 1)) ⟨0, hr⟩,
    highestWeightRep_E_single_zero _ hr⟩

/-- Value. For `α` not an integer, or an integer multiple of `r`, the highest weight vectors of the
module `V_α` are the non-zero multiples of its first basis vector, of weight `α + r - 1`. -/
theorem isHighestWeightVector_typicalModule_iff (hr : 0 < r) {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) (μ : ℂ) (v : Fin r → ℂ) :
    IsHighestWeightVector (typicalModule r α).obj μ v ↔
      μ = α + r - 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
  have h0 := isHighestWeightVector_typicalModule hr α
  constructor
  · intro h
    have h1 := highestWeightRep_eq_smul_single_of_E_apply _
      (fun j hj hjr => hwCoeff_typical_ne_zero hα hj hjr) hr h.2.2
    have hc : v ⟨0, hr⟩ ≠ 0 := fun hc => h.1 (by rw [h1, hc, zero_smul])
    exact ⟨isHighestWeightVector_weight_unique (h1 ▸ h) (h0.smul hc), _, hc, h1⟩
  · rintro ⟨rfl, c, hc, rfl⟩
    exact h0.smul hc

/-- Value. The highest weight vectors of the simple module `S_i`, `i < r`, of dimension `i + 1` are
the non-zero multiples of its first basis vector, and their weight is `i`. -/
theorem isHighestWeightVector_standardModule_iff (i : Fin r) (μ : ℂ) (v : Fin (i + 1) → ℂ) :
    IsHighestWeightVector (standardModule r i).obj μ v ↔
      μ = (i : ℕ) ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • (Pi.single 0 1 : Fin (i + 1) → ℂ) := by
  have h0 : IsHighestWeightVector (standardModule r i).obj (i : ℕ)
      (Pi.single 0 1 : Fin (i + 1) → ℂ) :=
    ⟨Pi.single_ne_zero_iff.2 one_ne_zero,
      by simpa using highestWeightRep_H_single (hwCoeff_natCast_succ r i) 0,
      highestWeightRep_E_single_zero _ (Nat.succ_pos i)⟩
  constructor
  · intro h
    have h1 : v = v 0 • (Pi.single 0 1 : Fin (i + 1) → ℂ) :=
      highestWeightRep_eq_smul_single_of_E_apply _
        (fun j hj hji => hwCoeff_standard_ne_zero hj (Nat.lt_succ_iff.1 hji) i.2)
        (Nat.succ_pos i) h.2.2
    have hc : v 0 ≠ 0 := fun hc => h.1 (by rw [h1, hc, zero_smul])
    exact ⟨isHighestWeightVector_weight_unique (h1 ▸ h) (h0.smul hc), _, hc, h1⟩
  · rintro ⟨rfl, c, hc, rfl⟩
    exact h0.smul hc

/-- Property. A non-zero vector of a weight module `N` is a highest weight vector of weight
`α + r - 1` exactly when some morphism from `V_α` to `N` sends the first basis vector to it. -/
theorem isHighestWeightVector_iff_exists_hom (hr : 0 < r) (α : ℂ) (N : WeightModuleB r)
    {x : N.obj.V} (hx : x ≠ 0) :
    IsHighestWeightVector N.obj (α + r - 1) x ↔
      ∃ f : typicalModule r α ⟶ N, f.hom.1 (Pi.single ⟨0, hr⟩ 1) = x := by
  constructor
  · rintro ⟨-, hH, hE⟩
    exact (existsUnique_hom_typicalModule hr α N hE hH).exists
  · rintro ⟨f, rfl⟩
    obtain ⟨-, hH, hE⟩ := isHighestWeightVector_typicalModule hr α
    refine ⟨hx, ?_, ?_⟩
    · have h1 := congrArg (fun φ => φ (Pi.single ⟨0, hr⟩ 1)) (f.hom.2 H)
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hH, map_smul]
    · have h1 := congrArg (fun φ => φ (Pi.single ⟨0, hr⟩ 1)) (f.hom.2 E)
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hE, map_zero]

/-- Value. At `r = 2` the module `V_1` is reducible: both basis vectors are highest weight vectors,
the first of weight `2` and the second of weight `0`. -/
theorem isHighestWeightVector_atypical :
    IsHighestWeightVector (typicalModule 2 1).obj 2 (![1, 0] : Fin 2 → ℂ) ∧
      IsHighestWeightVector (typicalModule 2 1).obj 0 (![0, 1] : Fin 2 → ℂ) := by
  refine ⟨⟨fun h => one_ne_zero (congrFun h 0), funext fun i => ?_, atypical_E_apply _⟩,
    fun h => one_ne_zero (congrFun h 1), funext fun i => ?_, atypical_E_apply _⟩
  · fin_cases i
    · exact atypical_H_apply_zero _
    · exact (atypical_H_apply_one _).trans (by simp)
  · fin_cases i
    · exact (atypical_H_apply_zero _).trans (by simp)
    · exact (atypical_H_apply_one _).trans (by simp)

/-- Non-example. The sum of highest weight vectors of two weights is not a highest weight vector. -/
theorem not_isHighestWeightVector_add (μ : ℂ) :
    ¬ IsHighestWeightVector (typicalModule 2 1).obj μ (![1, 1] : Fin 2 → ℂ) := by
  rintro ⟨-, h, -⟩
  have h0 := (atypical_H_apply_zero _).symm.trans (congrFun h 0)
  have h1 := (atypical_H_apply_one _).symm.trans (congrFun h 1)
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
  exact two_ne_zero (α := ℂ) (by simpa using h0.trans h1.symm)

/-- Non-example. The second basis vector of the simple module `S_1`, `r ≥ 2`, is not a highest
weight vector: `E` does not kill it. -/
theorem not_isHighestWeightVector_standardModule (hr : 1 < r) (μ : ℂ) :
    ¬ IsHighestWeightVector (standardModule r ⟨1, hr⟩).obj μ (![0, 1] : Fin 2 → ℂ) := by
  intro h
  obtain ⟨-, c, hc, h1⟩ := (isHighestWeightVector_standardModule_iff ⟨1, hr⟩ μ _).1 h
  exact one_ne_zero ((congrFun h1 1).trans (by simp))

end Published3.UnrolledSl2
