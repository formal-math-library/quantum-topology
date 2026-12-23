import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Dihedral

noncomputable section

open LaurentPolynomial Module

namespace CoxeterSystem.HeckeBoundSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simple_ne_one (i : B) : cs.simple i ≠ 1 := fun h ↦ by
  simpa [h] using cs.length_simple i

theorem coeff_T (m n : ℤ) : (T m : ℤ[T;T⁻¹]).coeff n = if m = n then 1 else 0 := by
  rw [T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem chosen_one : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (1 : W))
  generalize Classical.choose (cs.exists_isReduced (1 : W)) = ω at hred hprod ⊢
  rw [IsReduced, ← hprod, length_one] at hred
  cases ω with
  | nil => rfl
  | cons a l => simp at hred

theorem chosen_simple (i : B) : ∃ j, Classical.choose (cs.exists_isReduced (cs.simple i)) = [j] ∧
    cs.simple j = cs.simple i := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  generalize Classical.choose (cs.exists_isReduced (cs.simple i)) = ω at hred hprod ⊢
  have hlen : ω.length = 1 := by rw [IsReduced, ← hprod, length_simple] at hred; exact hred.symm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨j, rfl, by rw [hprod, wordProd_singleton]⟩

theorem not_isLeftDescent_one (i : B) : ¬cs.IsLeftDescent 1 i := by
  unfold IsLeftDescent
  rw [mul_one, length_simple, length_one]
  omega

theorem isLeftDescent_simple (i : B) : cs.IsLeftDescent (cs.simple i) i := by
  unfold IsLeftDescent
  rw [simple_mul_simple_self, length_simple, length_one]
  omega

/-- In rank one every element is `1` or `s`. -/
theorem eq_one_or_eq_simple [Subsingleton B] (i : B) (w : W) : w = 1 ∨ w = cs.simple i := by
  refine cs.simple_induction_left (p := fun w ↦ w = 1 ∨ w = cs.simple i) w (Or.inl rfl)
    fun w j ih ↦ ?_
  rw [Subsingleton.elim j i]
  rcases ih with rfl | rfl
  · exact Or.inr (mul_one _)
  · exact Or.inl (cs.simple_mul_simple_self i)

include cs in
/-- With no simple reflections the group is trivial. -/
theorem eq_one_of_isEmpty [IsEmpty B] (w : W) : w = 1 :=
  cs.simple_induction_left (p := fun w ↦ w = 1) w rfl fun _ j _ ↦ isEmptyElim j

section Params

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

theorem mul_apply' (a b : cs.iwahoriHeckeAlgebra p) (x : W →₀ R) :
    ((a * b : cs.iwahoriHeckeAlgebra p) : Module.End R (W →₀ R)) x =
      (a : Module.End R (W →₀ R)) ((b : Module.End R (W →₀ R)) x) :=
  rfl

theorem one_apply' (x : W →₀ R) :
    ((1 : cs.iwahoriHeckeAlgebra p) : Module.End R (W →₀ R)) x = x :=
  rfl

theorem standard_one : cs.iwahoriHeckeStandard p 1 = 1 := by
  simp [iwahoriHeckeStandard, iwahoriHeckeWord, chosen_one]

theorem standard_simple [Subsingleton B] (i : B) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i := by
  obtain ⟨j, hj, -⟩ := chosen_simple cs i
  rw [iwahoriHeckeStandard, hj, iwahoriHeckeWord, List.map_singleton, List.prod_singleton,
    Subsingleton.elim j i]

theorem generator_apply {i : B} {w : W} (hw : ¬cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single (cs.simple i * w) r := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw]

theorem generator_apply_of_descent {i : B} {w : W} (hw : cs.IsLeftDescent w i) (r : R) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single w r) =
      Finsupp.single w (p.a i * r) + Finsupp.single (cs.simple i * w) (p.b i * r) := by
  simp [iwahoriHeckeGenerator, iwahoriHeckeOperator, hw, mul_comm]

/-- `T_s δ_1 = δ_s`. -/
theorem generator_apply_one (i : B) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 := by
  rw [generator_apply cs p (not_isLeftDescent_one cs i), mul_one]

/-- `T_s δ_s = a_s δ_s + b_s δ_1`. -/
theorem generator_apply_simple (i : B) :
    (cs.iwahoriHeckeGenerator p i : Module.End R (W →₀ R)) (Finsupp.single (cs.simple i) 1) =
      Finsupp.single (cs.simple i) (p.a i) + Finsupp.single 1 (p.b i) := by
  rw [generator_apply_of_descent cs p (isLeftDescent_simple cs i), simple_mul_simple_self,
    mul_one, mul_one]

end Params

theorem lusztig_const_a (c : ℤ) (i : B) :
    (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ c) fun _ _ _ ↦ rfl).a i =
      T c - T (-c) :=
  rfl

theorem lusztig_const_b (c : ℤ) (i : B) :
    (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ c) fun _ _ _ ↦ rfl).b i = 1 :=
  rfl

theorem degree_one_le (N : ℕ) : (1 : ℤ[T;T⁻¹]).degree ≤ ((N : ℤ) : WithBot ℤ) := by
  rw [← T_zero]
  exact (degree_T_le 0).trans (WithBot.coe_le_coe.mpr (by omega))

theorem degree_T_sub_T_le (c : ℤ) (hc : 0 ≤ c) :
    (T c - T (-c) : ℤ[T;T⁻¹]).degree ≤ (c : WithBot ℤ) := by
  unfold LaurentPolynomial.degree
  refine Finset.max_le fun n hn ↦ WithBot.coe_le_coe.mpr ?_
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_T] at hn
  split_ifs at hn <;> omega

theorem le_degree_T_sub_T (c : ℤ) (hc : 0 < c) :
    (c : WithBot ℤ) ≤ (T c - T (-c) : ℤ[T;T⁻¹]).degree := by
  unfold LaurentPolynomial.degree
  apply Finset.le_max
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    coeff_T]
  have hne : ¬-c = c := by omega
  simp [hne]

/-- `f_{s,s,s} = v_s − v_s⁻¹`, from `T_s² = (v_s − v_s⁻¹) T_s + 1`. -/
theorem rankOne_f_simple [Subsingleton B] (i : B) (c : ℤ) :
    cs.klStructureConstF (fun _ ↦ c) (fun _ _ _ ↦ rfl) (cs.simple i) (cs.simple i)
      (cs.simple i) = T c - T (-c) := by
  unfold klStructureConstF
  rw [mul_apply', standard_simple, generator_apply_one, generator_apply_simple,
    Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (simple_ne_one cs i),
    add_zero, lusztig_const_a]

/-- In rank one with `L(s) = c ≥ 0`, every `N ≥ c` is a bound. -/
theorem rankOne_isHeckeBound [Subsingleton B] (i : B) (c : ℤ) (hc : 0 ≤ c) (N : ℕ)
    (hN : c ≤ N) : cs.IsHeckeBound (fun _ ↦ c) (fun _ _ _ ↦ rfl) N := by
  classical
  intro x y z
  have hs1 := simple_ne_one cs i
  have h0 : (0 : ℤ[T;T⁻¹]).degree ≤ ((N : ℤ) : WithBot ℤ) := by
    rw [degree_zero]; exact bot_le
  have h1 := degree_one_le N
  have ha : (T c - T (-c) : ℤ[T;T⁻¹]).degree ≤ ((N : ℤ) : WithBot ℤ) :=
    (degree_T_sub_T_le c hc).trans (WithBot.coe_le_coe.mpr hN)
  unfold klStructureConstF
  rw [mul_apply']
  rcases eq_one_or_eq_simple cs i x with rfl | rfl <;>
    rcases eq_one_or_eq_simple cs i y with rfl | rfl <;>
    simp only [standard_one, standard_simple, one_apply', generator_apply_one,
      generator_apply_simple, lusztig_const_a, lusztig_const_b, Finsupp.add_apply,
      Finsupp.single_apply] <;>
    split_ifs <;>
    (try simp only [add_zero, zero_add]) <;>
    first
      | exact h0
      | exact h1
      | exact ha
      | (rename_i hA hB; exact absurd (hA.trans hB.symm) hs1)

/-- Test (Lusztig 13.4): for `A₁` with `L(s) = 2`, `N = L(w₀) = 2` is a bound.
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
theorem isHeckeBound_A1_two :
    (CoxeterMatrix.A 1).toCoxeterSystem.IsHeckeBound (fun _ ↦ 2) (fun _ _ _ ↦ rfl) 2 :=
  rankOne_isHeckeBound _ 0 2 (by norm_num) 2 (by norm_num)

/-- Non-instance: for `A₁` with `L(s) = 2`, `N = 1` is not a bound (`f_{s,s,s} = v² − v⁻²`).
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
theorem not_isHeckeBound_A1_one :
    ¬(CoxeterMatrix.A 1).toCoxeterSystem.IsHeckeBound (fun _ ↦ 2) (fun _ _ _ ↦ rfl) 1 := by
  intro h
  have hb := h ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)
    ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0) ((CoxeterMatrix.A 1).toCoxeterSystem.simple 0)
  rw [rankOne_f_simple] at hb
  have := WithBot.coe_le_coe.mp ((le_degree_T_sub_T 2 (by norm_num)).trans hb)
  omega

/-- Degenerate case: for the trivial Coxeter group (`S = ∅`), `N = 0` is a bound
(`T_1 T_1 = T_1`, so the only structure constant is `f_{1,1,1} = 1`).
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
theorem isHeckeBound_zero_of_isEmpty [IsEmpty B] (L : B → ℤ)
    (hL : ∀ i j, Odd (M i j) → L i = L j) : cs.IsHeckeBound L hL 0 := by
  intro x y z
  rw [eq_one_of_isEmpty cs x, eq_one_of_isEmpty cs y, eq_one_of_isEmpty cs z]
  unfold klStructureConstF
  rw [mul_apply', standard_one, one_apply', one_apply', Finsupp.single_eq_same]
  exact degree_one_le 0

/-- `A₁` with `L(s) = 2` is bounded.
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
theorem isHeckeBounded_A1 :
    (CoxeterMatrix.A 1).toCoxeterSystem.IsHeckeBounded (fun _ ↦ 2) (fun _ _ _ ↦ rfl) :=
  ⟨2, isHeckeBound_A1_two⟩

/-- Degenerate case: the trivial Coxeter group `A₀` (`S = ∅`) is bounded, by `N = 0`.
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
theorem isHeckeBounded_A0 :
    (CoxeterMatrix.A 0).toCoxeterSystem.IsHeckeBounded (fun _ ↦ 0) (fun _ _ _ ↦ rfl) :=
  ⟨0, isHeckeBound_zero_of_isEmpty _ _ _⟩

end CoxeterSystem.HeckeBoundSanity

namespace CoxeterMatrix.Realization.RhoSanity

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [Field k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h)

/-- Degenerate case: with `S = ∅` every `ρ ∈ 𝔥^*` is admissible.
Catalogue: rt-con-choice-rho. -/
theorem strictlyDominant_of_isEmpty [LinearOrder k] [IsEmpty B] : P.strictlyDominant = Set.univ :=
  Set.eq_univ_of_forall fun _ s ↦ isEmptyElim s

/-- Non-instance: `ρ = 0` is not admissible as soon as `S ≠ ∅` (the half-spaces are open).
Catalogue: rt-con-choice-rho. -/
theorem zero_notMem_strictlyDominant [LinearOrder k] [Nonempty B] :
    (0 : Dual k h) ∉ P.strictlyDominant := by
  intro h0
  have := (P.mem_strictlyDominant 0).mp h0 (Classical.arbitrary B)
  simp at this

/-- Non-instance: if two coroots are opposite (`α_t^∨ = −α_s^∨`, not linearly independent), no
`ρ` is admissible.
Catalogue: rt-con-choice-rho. -/
theorem strictlyDominant_eq_empty_of_coroot_eq_neg [LinearOrder k] [IsStrictOrderedRing k]
    {s t : B} (hst : P.coroot t = -P.coroot s) : P.strictlyDominant = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ρ hρ ↦ ?_
  have h1 := (P.mem_strictlyDominant ρ).mp hρ s
  have h2 := (P.mem_strictlyDominant ρ).mp hρ t
  rw [hst, map_neg] at h2
  linarith

/-- The fixed `ρ` takes the value `1` on every simple coroot, as the half-sum of positive roots
does.
Catalogue: rt-con-choice-rho. -/
theorem rho_coroot (hP : LinearIndependent k P.coroot) (s : B) : P.rho hP (P.coroot s) = 1 := by
  have hg := Classical.choose_spec (LinearMap.exists_extend
    ((Finsupp.linearCombination k fun _ : B ↦ (1 : k)) ∘ₗ hP.repr))
  have hmem : P.coroot s ∈ Submodule.span k (Set.range P.coroot) :=
    Submodule.subset_span (Set.mem_range_self s)
  have := LinearMap.congr_fun hg ⟨P.coroot s, hmem⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hP.repr_eq_single s ⟨P.coroot s, hmem⟩ rfl,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one] at this
  exact this

/-- The fixed `ρ` lies in the intersection of the open half-spaces: `ρ(α_s^∨) > 0` for all `s`.
Catalogue: rt-con-choice-rho. -/
theorem rho_mem_strictlyDominant [LinearOrder k] [IsStrictOrderedRing k]
    (hP : LinearIndependent k P.coroot) :
    P.rho hP ∈ P.strictlyDominant :=
  (P.mem_strictlyDominant _).mpr fun s ↦ by rw [rho_coroot]; exact one_pos

end CoxeterMatrix.Realization.RhoSanity

namespace CoxeterMatrix.Realization.RhoSanity

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization of `A₁` on `𝔥 = ℚ`: `α^∨ = 1`, `α = 2·id` (the simple reflection acts
by `−1`). -/
def a1Rat : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by simp)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- The Coxeter matrix of the infinite dihedral group `I₂(∞)`: `m₀₁ = ∞`, stored as `0`. -/
def infDihedral : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j ↦ if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

/-- A realization of `I₂(∞)` on `𝔥 = ℚ` with opposite coroots: `α_0^∨ = 1`, `α_1^∨ = −1`,
`α_0 = 2·id`, `α_1 = −2·id` (both simple reflections act by `−1`). -/
def infOpp : infDihedral.Realization ℚ ℚ where
  coroot s := if s = 0 then 1 else -1
  root s := if s = 0 then 2 • LinearMap.id else -(2 • LinearMap.id)
  root_coroot s := by fin_cases s <;> simp
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      show _ ^ (if s = s then 1 else 0) = 1
      rw [if_pos rfl, pow_one]
      exact preReflection_mul_self (by fin_cases s <;> simp)
    · show _ ^ (if s = t then 1 else 0) = 1
      rw [if_neg hst, pow_zero]
  twoColorQuantum_eq_zero s t hst hm := (hm (show (if s = t then 1 else 0) = 0 from
    if_neg hst)).elim

/-- The coroot `α^∨ = 1` of `A₁` on `𝔥 = ℚ` is linearly independent.
Catalogue: rt-con-choice-rho. -/
theorem linearIndependent_a1Rat : LinearIndependent ℚ a1Rat.coroot :=
  linearIndependent_unique_iff.mpr one_ne_zero

/-- At `A₁` over `ℚ`, the fixed `ρ` takes the value `1` on the coroot: `ρ(α^∨) = 1`.
Catalogue: rt-con-choice-rho. -/
theorem rho_coroot_a1Rat : a1Rat.rho linearIndependent_a1Rat (a1Rat.coroot 0) = 1 :=
  rho_coroot a1Rat linearIndependent_a1Rat 0

/-- At `A₁` over `ℚ` (`𝔥 = ℚ` is spanned by `α^∨ = 1`, so no choice is left), the fixed `ρ` is
the identity `v ↦ v`.
Catalogue: rt-con-choice-rho. -/
theorem rho_a1Rat_apply (v : ℚ) : a1Rat.rho linearIndependent_a1Rat v = v := by
  have h1 : a1Rat.rho linearIndependent_a1Rat 1 = 1 := rho_coroot_a1Rat
  calc a1Rat.rho linearIndependent_a1Rat v = a1Rat.rho linearIndependent_a1Rat (v • 1) := by
        rw [smul_eq_mul, mul_one]
    _ = v := by rw [map_smul, h1, smul_eq_mul, mul_one]

/-- At `A₁` over `ℚ`, the fixed `ρ` lies in the open half-space `ρ(α^∨) > 0`.
Catalogue: rt-con-choice-rho. -/
theorem rho_mem_strictlyDominant_a1Rat :
    a1Rat.rho linearIndependent_a1Rat ∈ a1Rat.strictlyDominant :=
  rho_mem_strictlyDominant a1Rat linearIndependent_a1Rat

/-- Non-instance: at `A₁` over `ℚ`, `ρ = 0` is not admissible (the half-space is open).
Catalogue: rt-con-choice-rho. -/
theorem zero_notMem_strictlyDominant_a1Rat : (0 : Dual ℚ ℚ) ∉ a1Rat.strictlyDominant :=
  zero_notMem_strictlyDominant a1Rat

/-- Non-instance: at `A₁` over `ℚ`, `ρ = −id` is not admissible (`−id(α^∨) = −1 < 0`).
Catalogue: rt-con-choice-rho. -/
theorem neg_id_notMem_strictlyDominant_a1Rat :
    -(LinearMap.id : Dual ℚ ℚ) ∉ a1Rat.strictlyDominant := fun h ↦ by
  have := (a1Rat.mem_strictlyDominant _).mp h 0
  simp [a1Rat] at this
  linarith

/-- The opposite coroots `1`, `−1` of `infOpp` are not linearly independent.
Catalogue: rt-con-choice-rho. -/
theorem not_linearIndependent_infOpp : ¬LinearIndependent ℚ infOpp.coroot := fun h ↦ by
  have := linearIndependent_iff'.mp h Finset.univ (fun _ ↦ 1) (by simp [infOpp]) 0
    (Finset.mem_univ _)
  exact one_ne_zero this

/-- Non-instance: at the `I₂(∞)` realization over `ℚ` with opposite coroots, no `ρ` is
admissible.
Catalogue: rt-con-choice-rho. -/
theorem strictlyDominant_infOpp : infOpp.strictlyDominant = ∅ :=
  strictlyDominant_eq_empty_of_coroot_eq_neg infOpp (s := 0) (t := 1) (by simp [infOpp])

end CoxeterMatrix.Realization.RhoSanity
