import Canon.RepresentationTheory.FiniteReductive.TypeD.Regular
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial Complex

namespace ChevalleyGroup.Sanity

open ChevalleyGroup Module.End

/-- `d_2(3) = 2`: for `ℓ = 2` the order is taken modulo `4` (`3 ≡ -1`), not modulo `2`.
Catalogue: rt-def-d-order-q-modulo. -/
theorem orderModEll_two_three : Nat.orderModEll 2 3 = 2 := by
  rw [Nat.orderModEll, if_pos rfl]
  exact orderOf_eq_prime (by decide) (by decide)

/-- `d_5(2) = 4`: `2` has multiplicative order `4` modulo `5`.
Catalogue: rt-def-d-order-q-modulo. -/
theorem orderModEll_five_two : Nat.orderModEll 5 2 = 4 := by
  rw [Nat.orderModEll, if_neg (by decide), orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm h0 => ?_⟩
  interval_cases m <;> decide

/-- Degenerate `ℓ ∣ q`: `d_3(3) = 0`, since `q` is not a unit modulo `ℓ`.
Catalogue: rt-def-d-order-q-modulo. -/
theorem orderModEll_three_three : Nat.orderModEll 3 3 = 0 := by
  rw [Nat.orderModEll, if_neg (by decide), orderOf_eq_zero_iff']
  intro n hn
  rw [ZMod.natCast_self, zero_pow hn.ne']
  decide

theorem dotProductBilin_two (α : Fin 2 → ℤ) (x : Fin 2 → ℂ) :
    dotProductBilin ℂ ℂ (fun i => (α i : ℂ)) x = (α 0 : ℂ) * x 0 + (α 1 : ℂ) * x 1 := by
  simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two]

theorem reflection_apply (α : Fin 2 → ℤ) (x : Fin 2 → ℂ) (k : Fin 2) :
    reflection α x k = x k - 2 / ((α 0 : ℂ) ^ 2 + (α 1 : ℂ) ^ 2) *
      ((α 0 : ℂ) * x 0 + (α 1 : ℂ) * x 1) * (α k : ℂ) := by
  simp only [reflection, Module.preReflection_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, dotProductBilin_two]
  ring

theorem reflection_e1 (x : Fin 2 → ℂ) : reflection (unitVec 2 0) x = ![-x 0, x 1] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> rw [reflection_apply]
  · simp [unitVec]
    ring
  · simp [unitVec]

theorem reflection_e2_sub_e1 (x : Fin 2 → ℂ) :
    reflection (unitVec 2 1 - unitVec 2 0) x = ![x 1, x 0] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> rw [reflection_apply] <;>
    simp [unitVec] <;> ring

theorem reflection_of_sq (α : Fin 2 → ℤ) (h0 : α 0 ^ 2 = 1) (h1 : α 1 ^ 2 = 1)
    (x : Fin 2 → ℂ) : reflection α x = (-((α 0 : ℂ) * α 1)) • ![x 1, x 0] := by
  have h0' : (α 0 : ℂ) ^ 2 = 1 := by exact_mod_cast h0
  have h1' : (α 1 : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> rw [reflection_apply, h0', h1'] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  · linear_combination (-x 0) * h0'
  · linear_combination (-x 1) * h1'

theorem unitVec_zero_mem_rootsB : unitVec 2 0 ∈ rootsB 2 := Or.inr ⟨0, by norm_num, Or.inl rfl⟩

theorem unitVec_one_mem_rootsB : unitVec 2 1 ∈ rootsB 2 := Or.inr ⟨1, by norm_num, Or.inl rfl⟩

theorem e2_sub_e1_mem_rootsD : unitVec 2 1 - unitVec 2 0 ∈ rootsD 2 :=
  ⟨1, 0, by norm_num, by norm_num, by norm_num, 1, -1, Or.inl rfl, Or.inr rfl, by decide⟩

theorem rootsB_two_ne_zero {α : Fin 2 → ℤ} (hα : α ∈ rootsB 2) : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
  rcases hα with ⟨i, j, hi, hj, hij, a, b, ha, hb, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> interval_cases i <;>
      interval_cases j <;> first | omega | simp [unitVec]
  all_goals interval_cases i <;> simp [unitVec]

theorem dotProductBilin_ne_zero {α : Fin 2 → ℤ} (hα : α ∈ rootsB 2) :
    dotProductBilin ℂ ℂ (fun i => (α i : ℂ)) ![(1 : ℂ), I] ≠ 0 := by
  rw [dotProductBilin_two]
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  rcases rootsB_two_ne_zero hα with h | h <;> simp_all

/-- The Coxeter element `c = s_{α_2} s_{e_1}` of `W(B_2)`: `c x = (x_1, -x_0)`. -/
theorem coxeter_apply (x : Fin 2 → ℂ) :
    (reflection (unitVec 2 1 - unitVec 2 0) * reflection (unitVec 2 0) :
      Module.End ℂ (Fin 2 → ℂ)) x = ![x 1, -x 0] := by
  rw [Module.End.mul_apply, reflection_e1, reflection_e2_sub_e1]
  simp

theorem coxeter_isZetaRegular {Ψ : Set (Fin 2 → ℤ)} (hΨ : Ψ ⊆ rootsB 2) :
    IsZetaRegular (rootForms (K := ℂ) Ψ) I
      (reflection (unitVec 2 1 - unitVec 2 0) * reflection (unitVec 2 0)) := by
  refine ⟨![1, I], ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩,
    fun α => dotProductBilin_ne_zero (hΨ α.2)⟩
  · rw [coxeter_apply]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp
  · intro h
    simpa using congrFun h 0

/-- Test (type `B_2`, Coxeter number `h = 4`): the Coxeter element `s_{α_2} s_{e_1}` of `W(B_2)`
is `i`-regular on `ℂ²` (`i` a primitive `4`-th root of unity), so `h = 4` is a regular number.
Catalogue: rt-def-regular-element-weyl-group. -/
theorem coxeter_B2_regular :
    IsZetaRegular (rootForms (K := ℂ) (rootsB 2)) I
        (reflection (unitVec 2 1 - unitVec 2 0) * reflection (unitVec 2 0)) ∧
      4 ∈ regularNumbers (rootForms (K := ℂ) (rootsB 2)) (weylCoset (rootsB 2) 1) := by
  refine ⟨coxeter_isZetaRegular le_rfl, by norm_num, _, ⟨_, mul_mem
    (Submonoid.subset_closure ⟨_, Or.inl e2_sub_e1_mem_rootsD, rfl⟩)
    (Submonoid.subset_closure ⟨_, unitVec_zero_mem_rootsB, rfl⟩), (mul_one _).symm⟩,
    I, isPrimitiveRoot_I, coxeter_isZetaRegular le_rfl⟩

/-- Non-instance: the reflection `s_{e_1}` of `W(B_2)` is not regular (its eigenvectors lie on
the hyperplanes `x_0 = 0` or `x_1 = 0`).
Catalogue: rt-def-regular-element-weyl-group. -/
theorem reflection_e1_not_isSpringerRegular :
    ¬ IsSpringerRegular (rootForms (K := ℂ) (rootsB 2)) (reflection (unitVec 2 0)) := by
  rintro ⟨ζ, v, hv, hH⟩
  have h := hv.apply_eq_smul
  have hv0 := hH ⟨unitVec 2 0, unitVec_zero_mem_rootsB⟩
  have hv1 := hH ⟨unitVec 2 1, unitVec_one_mem_rootsB⟩
  simp [rootForms, unitVec] at hv0 hv1
  rw [reflection_e1] at h
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp at e0 e1
  have hζ : ζ = 1 := by
    have : (ζ - 1) * v 1 = 0 := by linear_combination -e1
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hv1)
  subst hζ
  exact hv0 (by linear_combination (-1 / 2 : ℂ) * e0)

/-- Degenerate: on the zero space nothing is regular (an eigenvector is nonzero), whatever the
forms; so the set of regular numbers is empty.
Catalogue: rt-def-regular-element-weyl-group. -/
theorem regularNumbers_zero_space {ι : Type*} (H : ι → (Fin 0 → ℂ) →ₗ[ℂ] ℂ)
    (C : Set (Module.End ℂ (Fin 0 → ℂ))) : regularNumbers H C = ∅ := by
  ext d
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, g, -, ζ, -, v, hv, -⟩
  exact hv.2 (Subsingleton.elim _ _)

theorem rootsD_two_sq {α : Fin 2 → ℤ} (hα : α ∈ rootsD 2) : α 0 ^ 2 = 1 ∧ α 1 ^ 2 = 1 := by
  obtain ⟨i, j, hi, hj, hij, a, b, ha, hb, rfl⟩ := hα
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> interval_cases i <;>
    interval_cases j <;> first | omega | decide

/-- Every element of `W(D_2)` on `ℂ²` is `x ↦ σ x` or `x ↦ σ (x_1, x_0)` with `σ² = 1`. -/
theorem reflectionMonoid_D2 {g : Module.End ℂ (Fin 2 → ℂ)}
    (hg : g ∈ reflectionMonoid (rootsD 2)) :
    ∃ σ : ℂ, σ ^ 2 = 1 ∧ ((∀ x, g x = σ • x) ∨ ∀ x, g x = σ • ![x 1, x 0]) := by
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨α, hα, rfl⟩ := hg
    obtain ⟨h0, h1⟩ := rootsD_two_sq hα
    have h0' : (α 0 : ℂ) ^ 2 = 1 := by exact_mod_cast h0
    have h1' : (α 1 : ℂ) ^ 2 = 1 := by exact_mod_cast h1
    exact ⟨-((α 0 : ℂ) * α 1), by rw [neg_sq, mul_pow, h0', h1', one_mul],
      Or.inr (reflection_of_sq α h0 h1)⟩
  | one => exact ⟨1, one_pow 2, Or.inl fun x => by rw [Module.End.one_apply, one_smul]⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨σ, hσ, hg | hg⟩ := ihg <;> obtain ⟨τ, hτ, hh | hh⟩ := ihh
    · exact ⟨σ * τ, by rw [mul_pow, hσ, hτ, one_mul], Or.inl fun x => by
        rw [Module.End.mul_apply, hh, hg]; funext k; fin_cases k <;> simp [mul_assoc]⟩
    · exact ⟨σ * τ, by rw [mul_pow, hσ, hτ, one_mul], Or.inr fun x => by
        rw [Module.End.mul_apply, hh, hg]; funext k; fin_cases k <;> simp [mul_assoc]⟩
    · exact ⟨σ * τ, by rw [mul_pow, hσ, hτ, one_mul], Or.inr fun x => by
        rw [Module.End.mul_apply, hh, hg]; funext k; fin_cases k <;> simp [mul_assoc]⟩
    · exact ⟨σ * τ, by rw [mul_pow, hσ, hτ, one_mul], Or.inl fun x => by
        rw [Module.End.mul_apply, hh, hg]; funext k; fin_cases k <;> simp [mul_assoc]⟩

theorem reflectionMonoid_D2_invol {g : Module.End ℂ (Fin 2 → ℂ)}
    (hg : g ∈ reflectionMonoid (rootsD 2)) (x : Fin 2 → ℂ) : g (g x) = x := by
  obtain ⟨σ, hσ, hg | hg⟩ := reflectionMonoid_D2 hg <;>
  · have hσ' : σ * σ = 1 := by rw [← sq, hσ]
    rw [hg, hg]
    funext k
    fin_cases k <;> simp [← mul_assoc, hσ']

/-- `d = 4` is doubly regular for `²D_2(q) ≤ B_2(q)` (`4 ∣ 2l`, `(-1)^{2l/d} = -1 = ε`): the
element `s_{α_2} φ₀`, `φ₀ = s_{e_1}`, is `i`-regular for both `D_2` and `B_2`.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
theorem isDoublyRegular_two_neg_one_four : IsDoublyRegular 2 (-1) 4 := by
  have hmem : ∀ Ψ : Set (Fin 2 → ℤ), unitVec 2 1 - unitVec 2 0 ∈ Ψ → Ψ ⊆ rootsB 2 →
      4 ∈ regularNumbers (rootForms (K := ℂ) Ψ) (weylCoset Ψ (twistD 2 (-1))) := by
    intro Ψ h hΨ
    refine ⟨by norm_num, _, ⟨reflection (unitVec 2 1 - unitVec 2 0),
      Submonoid.subset_closure ⟨_, h, rfl⟩, ?_⟩, I, isPrimitiveRoot_I, coxeter_isZetaRegular hΨ⟩
    rw [twistD, if_neg (by decide)]
  exact ⟨by norm_num, hmem _ e2_sub_e1_mem_rootsD Set.subset_union_left,
    hmem _ (Or.inl e2_sub_e1_mem_rootsD) le_rfl⟩

/-- Non-instance: `d = 4` is not doubly regular for the split `D_2(q)` (`(-1)^{4/4} ≠ 1 = ε`):
every element of `W(D_2)` squares to `1`, so none has an eigenvalue `i`.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
theorem not_isDoublyRegular_two_one_four : ¬ IsDoublyRegular 2 1 4 := by
  rintro ⟨-, ⟨-, g, ⟨w, hw, rfl⟩, ζ, hζ, v, hv, -⟩, -⟩
  rw [twistD, if_pos rfl, mul_one] at hv
  have h1 := hv.apply_eq_smul
  have h2 : w (w v) = (ζ ^ 2) • v := by rw [h1, map_smul, h1, smul_smul, sq]
  rw [reflectionMonoid_D2_invol hw] at h2
  have hζ2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3 : (ζ ^ 2 - 1) • v = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact hv.2 ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hζ2))

/-- Degenerate: `d = 2` (a regular number of every `W(B_l)`, `W(D_l)`) is never doubly regular.
Catalogue: rt-def-doubly-regular-integers-d-l-sc. -/
theorem not_isDoublyRegular_two (l : ℕ) (ε : ℤˣ) : ¬ IsDoublyRegular l ε 2 := fun h => by
  have := h.1
  omega

section Tits

variable {F : Type*} [Field F] {l : ℕ} {G : Type*} [Group G]
  (S : System F (rootsB l) (simpleRootB l) G)

/-- `uF = ad(v_B^t) ∘ F_q` for both `ε`: for `ε = -1` the factor `n_{e_1}(ϖ)⁻¹` of `u` cancels
the graph automorphism `γ` in `F = γ F_q`, so `V_d` is cut out by `v_B^t F_q`.
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
theorem conj_distinguishedElt_comp_typeDFrobenius (d : ℕ) {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ω : {ω : Fˣ // ω ^ 2 = ϖ.1}) (ε : ℤˣ) :
    (MulAut.conj (S.distinguishedElt d ϖ ω ε)).toMonoidHom.comp (S.typeDFrobeniusGraphConj φ ϖ ε) =
      (MulAut.conj (S.distinguishedElt d ϖ ω 1)).toMonoidHom.comp φ.toHom := by
  ext x
  by_cases hε : ε = 1
  · subst hε
    simp [System.typeDFrobeniusGraphConj]
  · simp [System.typeDFrobeniusGraphConj, System.distinguishedElt, hε]
    group

/-- For `d = 2l` (`l ≥ 1`), `v_B` is the lift `n_{e_1}(1) n_{α_2}(1) ⋯ n_{α_l}(1)` of a Coxeter
element itself (exponent `2l/d = 1`).
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
theorem coxeterPower_two_mul (hl : 0 < l) :
    S.coxeterPower (2 * l) = (List.ofFn fun i => weylElt S.x (simpleRootB l i) 1).prod := by
  rw [System.coxeterPower, Nat.div_self (by omega), pow_one]

/-- Degenerate: for `d > 2l` and `ε = 1`, `2l/d = 0`, so `u = 1` (and `V_d = V ∩ G^{F}`).
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
theorem distinguishedElt_of_lt {d : ℕ} (hd : 2 * l < d) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1})
    (ω : {ω : Fˣ // ω ^ 2 = ϖ.1}) : S.distinguishedElt d ϖ ω 1 = 1 := by
  simp [System.distinguishedElt, System.coxeterPower, Nat.div_eq_of_lt hd]

/-- Degenerate: for `d > 2l` and `ε = 1`, `V_d = V ∩ G^{F_q}` (the `F_q`-fixed points of `V`).
Catalogue: rt-not-distinguished-element-u-groups-v-d-h-d. -/
theorem twistedTitsGroup_of_lt {d : ℕ} (hd : 2 * l < d) {q : ℕ} (φ : S.StandardFrobenius q)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (ω : {ω : Fˣ // ω ^ 2 = ϖ.1}) :
    S.twistedTitsGroup d φ ϖ ω 1 = S.titsGroup (rootsD l) ⊓
      (S.typeDSubgroup ⊓ MonoidHom.eqLocus (MonoidHom.id G) φ.toHom) := by
  have h : (MulAut.conj (S.distinguishedElt d ϖ ω 1)).toMonoidHom.comp
      (S.typeDFrobeniusGraphConj φ ϖ 1) = φ.toHom := by
    ext x
    simp [distinguishedElt_of_lt S hd ϖ ω, System.typeDFrobeniusGraphConj]
  rw [System.twistedTitsGroup, h]

end Tits

theorem I_facts : I ≠ 0 ∧ I ≠ 1 ∧ I ≠ -1 ∧ I ≠ -I ∧ (1 : ℂ) ≠ I ∧ (1 : ℂ) ≠ -I := by
  refine ⟨I_ne_zero, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have := congrArg Complex.im h; norm_num at this)

theorem C_I_sq : (C I : ℂ[X]) ^ 2 = -1 := by rw [← C_pow, I_sq, map_neg, map_one]

theorem exp_div_one : Complex.exp (2 * Real.pi * I / ((1 : ℕ) : ℂ)) = 1 := by
  simp

theorem exp_div_four : Complex.exp (2 * Real.pi * I / ((4 : ℕ) : ℂ)) = I := by
  rw [show (2 * Real.pi * I / ((4 : ℕ) : ℂ) : ℂ) = Real.pi / 2 * I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- `a(1) = l` for the split `D_2(q)`: `P = X²(X²-1)(X²-1)` has `1` as a double root.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
theorem typeDCyclotomicMultiplicity_two_one_one : typeDCyclotomicMultiplicity 2 1 1 = 2 := by
  classical
  have hP : (typeDOrderPolynomial 2 1).map (Int.castRingHom ℂ) =
      (X - C 0) * (X - C 0) * ((X - C 1) * (X - C (-1))) * ((X - C 1) * (X - C (-1))) := by
    rw [typeDOrderPolynomial, show (2 : ℕ) ^ 2 - 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      Finset.prod_range_one]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Units.val_one, map_neg, map_zero, map_one]
    ring
  rw [typeDCyclotomicMultiplicity, if_neg one_ne_zero, exp_div_one, hP]
  simp only [rootMultiplicity_mul, ne_eq, mul_eq_zero, X_sub_C_ne_zero, or_self,
    not_false_eq_true, rootMultiplicity_X_sub_C]
  norm_num

/-- `a(1) = l - 1` for the twisted `²D_2(q)`: `P = X²(X²-1)(X²+1)` has `1` as a simple root.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
theorem typeDCyclotomicMultiplicity_two_neg_one_one :
    typeDCyclotomicMultiplicity 2 (-1) 1 = 1 := by
  classical
  have hP : (typeDOrderPolynomial 2 (-1)).map (Int.castRingHom ℂ) =
      (X - C 0) * (X - C 0) * ((X - C 1) * (X - C (-1))) * ((X - C I) * (X - C (-I))) := by
    rw [typeDOrderPolynomial, show (2 : ℕ) ^ 2 - 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      Finset.prod_range_one]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_neg, Units.val_neg, Units.val_one, map_neg, map_zero,
      map_one]
    linear_combination (X ^ 2 * (X ^ 2 - 1)) * C_I_sq
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := I_facts
  rw [typeDCyclotomicMultiplicity, if_neg one_ne_zero, exp_div_one, hP]
  simp only [rootMultiplicity_mul, ne_eq, mul_eq_zero, X_sub_C_ne_zero, or_self,
    not_false_eq_true, rootMultiplicity_X_sub_C]
  norm_num [h4, h5]

/-- `a(4) = 1` for the twisted `²D_2(q)`: the factor `X^l - ε = X² + 1` has the root `i`.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
theorem typeDCyclotomicMultiplicity_two_neg_one_four :
    typeDCyclotomicMultiplicity 2 (-1) 4 = 1 := by
  classical
  have hP : (typeDOrderPolynomial 2 (-1)).map (Int.castRingHom ℂ) =
      (X - C 0) * (X - C 0) * ((X - C 1) * (X - C (-1))) * ((X - C I) * (X - C (-I))) := by
    rw [typeDOrderPolynomial, show (2 : ℕ) ^ 2 - 2 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      Finset.prod_range_one]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_neg, Units.val_neg, Units.val_one, map_neg, map_zero,
      map_one]
    linear_combination (X ^ 2 * (X ^ 2 - 1)) * C_I_sq
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := I_facts
  rw [typeDCyclotomicMultiplicity, if_neg (by norm_num), exp_div_four, hP]
  simp only [rootMultiplicity_mul, ne_eq, mul_eq_zero, X_sub_C_ne_zero, or_self,
    not_false_eq_true, rootMultiplicity_X_sub_C]
  norm_num [h0, h1, h2, h3]

/-- Degenerate: for `l = 0`, `ε = 1` the polynomial order is `X^0 · 1 · (X^0 - 1) = 0`, so every
multiplicity is `0` (Mathlib's `rootMultiplicity` of the zero polynomial); `a(0) = 0` by
convention.
Catalogue: rt-not-multiplicity-primitive-d-th-root-unity-polynomial-order. -/
theorem typeDOrderPolynomial_zero_one (d : ℕ) :
    typeDOrderPolynomial 0 1 = 0 ∧ typeDCyclotomicMultiplicity 0 1 d = 0 ∧
      typeDCyclotomicMultiplicity 2 (-1) 0 = 0 := by
  have hP : typeDOrderPolynomial 0 1 = 0 := by
    simp only [typeDOrderPolynomial, Units.val_one, map_one, pow_zero, sub_self, mul_zero]
  refine ⟨hP, ?_, if_pos rfl⟩
  unfold typeDCyclotomicMultiplicity
  split_ifs
  · rfl
  · rw [hP, Polynomial.map_zero, rootMultiplicity_zero]

end ChevalleyGroup.Sanity
