import Canon.RepresentationTheory.Hecke.WeightFunction

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

/-- The values on generators of the character of `W(B_n)` with `s_i ↦ 1` for `i < n`, `s_n ↦ −1`.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-helper. -/
def lastSign (n : ℕ) (i : Fin n) : ℤˣ := if (i : ℕ) + 1 = n then -1 else 1

/-- `lastSign` respects the Coxeter relations of type `B_n` (the bonds at `s_n` are `4` or `2`).
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-helper. -/
theorem isLiftable_lastSign (n : ℕ) : (CoxeterMatrix.B n).IsLiftable (lastSign n) := by
  intro i i'
  have hi := i.isLt
  have hi' := i'.isLt
  by_cases hii : i = i'
  · subst hii
    unfold lastSign
    split_ifs <;> simp
  have hv : (i : ℕ) ≠ i' := fun h ↦ hii (Fin.ext h)
  unfold lastSign
  by_cases h1 : (i : ℕ) + 1 = n <;> by_cases h2 : (i' : ℕ) + 1 = n
  · omega
  · rw [if_pos h1, if_neg h2, mul_one]
    apply Even.neg_one_pow
    simp only [CoxeterMatrix.B, Matrix.of_apply, if_neg hii]
    split_ifs <;> first | decide | omega
  · rw [if_neg h1, if_pos h2, one_mul]
    apply Even.neg_one_pow
    simp only [CoxeterMatrix.B, Matrix.of_apply, if_neg hii]
    split_ifs <;> first | decide | omega
  · rw [if_neg h1, if_neg h2, mul_one, one_pow]

/-- A reduced expression of a simple reflection `s_i` is a single letter `j` with `s_j = s_i`.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-helper. -/
theorem choose_exists_isReduced_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    ∃ j, (cs.exists_isReduced (cs.simple i)).choose = [j] ∧ cs.simple j = cs.simple i := by
  have hspec := (cs.exists_isReduced (cs.simple i)).choose_spec
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hspec ⊢
  obtain ⟨hred, hprod⟩ := hspec
  have h1 : cs.length (cs.wordProd ω) = ω.length := hred
  rw [← hprod, cs.length_simple] at h1
  rcases ω with _ | ⟨j, _ | ⟨k, t⟩⟩
  · simp only [List.length_nil] at h1
    omega
  · exact ⟨j, rfl, by simpa using hprod.symm⟩
  · simp only [List.length_cons] at h1
    omega

/-- The quadratic relation `T_s² = a_s T_s + b_s` in the Iwahori–Hecke algebra.
Catalogue: rt-not-bott-samelson-element-b-hecke-algebra-sanity-helper. -/
theorem iwahoriHeckeGenerator_mul_self {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {R : Type*} [CommRing R] (p : M.HeckeParameters R) (i : B) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + algebraMap R _ (p.b i) := by
  apply Subtype.ext
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  have hw := cs.isLeftDescent_iff_not_isLeftDescent_mul (w := w) (i := i)
  by_cases h : cs.IsLeftDescent w i
  · have h' := hw.mp h
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Subalgebra.coe_mul,
      Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply,
      iwahoriHeckeGenerator, iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul,
      map_add, map_smul, h, h', ↓reduceIte, simple_mul_simple_cancel_left]
  · have h' : cs.IsLeftDescent (cs.simple i * w) i := by_contra fun h'' ↦ h (hw.mpr h'')
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Subalgebra.coe_mul,
      Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply,
      iwahoriHeckeGenerator, iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul,
      h, h', ↓reduceIte, simple_mul_simple_cancel_left]

section EqualParameter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- In the split case the parameter of every simple reflection is `v_s = v^{L(s)} = v`.
Catalogue: rt-def-equal-parameter-case-sanity-1. -/
theorem IsEqualParameter.T_simple {L : W → ℤ} (h : cs.IsEqualParameter L) (i : B) :
    (T (L (cs.simple i)) : ℤ[T;T⁻¹]) = T 1 := by
  rw [h, cs.length_simple, Nat.cast_one]

open Classical in
/-- In type `B_2`, the function `w ↦ 0` at `w = 1` and `1` elsewhere is `1` on every simple
reflection but is not the split case (it is `1`, not `2`, at `s_1 s_2`).
Catalogue: rt-def-equal-parameter-case-sanity-2. -/
theorem not_isEqualParameter_indicator {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.B 2) W) :
    (∀ i, (if cs.simple i = 1 then 0 else 1 : ℤ) = 1) ∧
      ¬ cs.IsEqualParameter (fun w ↦ if w = 1 then 0 else 1) := by
  have hne : ∀ i, cs.simple i ≠ 1 := fun i h ↦ by
    have := cs.length_simple i
    rw [h, cs.length_one] at this
    omega
  refine ⟨fun i ↦ if_neg (hne i), fun h ↦ ?_⟩
  have h01 : cs.simple 0 * cs.simple 1 ≠ 1 := by
    intro h01
    have h' := congrArg (cs.lift ⟨lastSign 2, isLiftable_lastSign 2⟩) h01
    rw [map_mul, cs.lift_apply_simple (isLiftable_lastSign 2),
      cs.lift_apply_simple (isLiftable_lastSign 2), map_one] at h'
    exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) h') (by norm_num [lastSign])
  have hlen : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    rcases cs.length_mul_simple (cs.simple 0) 1 with h2 | h2
    · rw [h2, cs.length_simple]
    · rw [cs.length_simple] at h2
      exact absurd (cs.length_eq_zero_iff.mp (by omega)) h01
  have := h (cs.simple 0 * cs.simple 1)
  norm_num [h01, hlen] at this

end EqualParameter

section TwoParameter

variable {n : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)

/-- The two-parameter weight function vanishes at the identity.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-1. -/
theorem twoParameterWeight_one (a b : ℤ) : cs.twoParameterWeight a b 1 = 0 := by
  have hspec := (cs.exists_isReduced (1 : W)).choose_spec
  unfold twoParameterWeight
  generalize (cs.exists_isReduced (1 : W)).choose = ω at hspec ⊢
  obtain ⟨hred, hprod⟩ := hspec
  have h1 : cs.length (cs.wordProd ω) = ω.length := hred
  rw [← hprod, cs.length_one] at h1
  rw [List.eq_nil_of_length_eq_zero h1.symm]
  simp

/-- `L(s_i) = a` for `i < n` and `L(s_n) = b` (`s_n` the index `n - 1`, at the bond `4`).
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-2. -/
theorem twoParameterWeight_simple (a b : ℤ) (i : Fin n) :
    cs.twoParameterWeight a b (cs.simple i) = if (i : ℕ) + 1 = n then b else a := by
  obtain ⟨j, hj, hji⟩ := cs.choose_exists_isReduced_simple i
  have hsign : lastSign n j = lastSign n i := by
    rw [← cs.lift_apply_simple (isLiftable_lastSign n),
      ← cs.lift_apply_simple (isLiftable_lastSign n), hji]
  unfold twoParameterWeight
  rw [hj]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  unfold lastSign at hsign
  split_ifs at hsign ⊢ <;>
    first | rfl | exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) hsign) (by norm_num)

/-- At `a = b = 1` the two-parameter weight function is the split case `L = ℓ`.
Catalogue: rt-con-two-parameter-weight-function-l-wn-sanity-3. -/
theorem isEqualParameter_twoParameterWeight_one_one :
    cs.IsEqualParameter (cs.twoParameterWeight 1 1) := by
  intro w
  have hspec := (cs.exists_isReduced w).choose_spec
  unfold twoParameterWeight
  generalize (cs.exists_isReduced w).choose = ω at hspec ⊢
  obtain ⟨hred, hprod⟩ := hspec
  have h1 : cs.length (cs.wordProd ω) = ω.length := hred
  rw [hprod, h1]
  simp

end TwoParameter

section BottSamelson

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `b(s, s) = (q + 1) b(s)`, from `(T_s + 1)² = (q + 1)(T_s + 1)` (`q = T 2`).
Catalogue: rt-not-bott-samelson-element-b-hecke-algebra-sanity-1. -/
theorem bottSamelsonElement_pair (i : B) :
    cs.bottSamelsonElement [i, i] =
      algebraMap ℤ[T;T⁻¹] _ (T 2 + 1) * cs.bottSamelsonElement [i] := by
  have hq := cs.iwahoriHeckeGenerator_mul_self (CoxeterMatrix.HeckeParameters.generic M) i
  have ha : (CoxeterMatrix.HeckeParameters.generic M).a i = T 2 - 1 := rfl
  have hb : (CoxeterMatrix.HeckeParameters.generic M).b i = T 2 := rfl
  rw [ha, hb, Algebra.algebraMap_eq_smul_one] at hq
  simp only [bottSamelsonElement, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, hq, one_mul, smul_mul_assoc]
  module

/-- `b(s)` sends the basis vector `δ_e` of the regular module to `δ_s + δ_e` (`b(s) = T_s + T_e`).
Catalogue: rt-not-bott-samelson-element-b-hecke-algebra-sanity-2. -/
theorem bottSamelsonElement_singleton_apply_one (i : B) :
    (cs.bottSamelsonElement [i] : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + Finsupp.single 1 1 := by
  have h : ¬ cs.IsLeftDescent 1 i := by simp [IsLeftDescent, cs.length_simple]
  simp only [bottSamelsonElement, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Subalgebra.coe_add, Subalgebra.coe_one, LinearMap.add_apply, Module.End.one_apply,
    iwahoriHeckeGenerator, iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, h,
    ↓reduceIte]

end BottSamelson

end CoxeterSystem

namespace MvPolynomial

/-- `x_i − x_j ≠ 0` in `ℤ[x]` for `i ≠ j`.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-helper. -/
theorem X_sub_X_ne_zero {σ : Type*} {i j : σ} (hij : i ≠ j) :
    (X i - X j : MvPolynomial σ ℤ) ≠ 0 :=
  fun h ↦ hij (X_injective (sub_eq_zero.mp h))

/-- `∂_{ij} f = g` as soon as `(x_i − x_j) g = f − s_{ij} f` (`i ≠ j`, in `ℤ[x]`).
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-helper. -/
theorem dividedDifference_eq_of_mul_eq {σ : Type*} [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    {f g : MvPolynomial σ ℤ} (hg : (X i - X j) * g = f - rename (Equiv.swap i j) f) :
    dividedDifference i j hij f = g := by
  have hs : f - rename (Equiv.swap i j) f = (X i - X j) * dividedDifference i j hij f :=
    Classical.choose_spec (p := fun g ↦ f - rename (Equiv.swap i j) f = (X i - X j) * g) _
  exact mul_left_cancel₀ (X_sub_X_ne_zero hij) (hs.symm.trans hg.symm)

/-- `∂_1(x_1) = 1` on `ℤ[x_1, x_2]`.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-1. -/
theorem dividedDifference_X_zero :
    dividedDifference (0 : Fin 2) 1 (by decide) (X 0 : MvPolynomial (Fin 2) ℤ) = 1 :=
  dividedDifference_eq_of_mul_eq _ (by rw [rename_X, Equiv.swap_apply_left]; ring)

/-- `∂_1(x_2) = −1` on `ℤ[x_1, x_2]`.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-2. -/
theorem dividedDifference_X_one :
    dividedDifference (0 : Fin 2) 1 (by decide) (X 1 : MvPolynomial (Fin 2) ℤ) = -1 :=
  dividedDifference_eq_of_mul_eq _ (by rw [rename_X, Equiv.swap_apply_right]; ring)

/-- `∂_1(1) = 0`: divided differences kill symmetric polynomials.
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-3. -/
theorem dividedDifference_one :
    dividedDifference (0 : Fin 2) 1 (by decide) (1 : MvPolynomial (Fin 2) ℤ) = 0 :=
  dividedDifference_eq_of_mul_eq _ (by rw [map_one]; ring)

/-- `κ` of the empty datum is `1` (no operator applied to `1`).
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-4. -/
theorem dividedDifferenceKappa_nil :
    dividedDifferenceKappa ([] : List (List (Fin 1) × ℕ × ℕ)) = 1 := by
  simp [dividedDifferenceKappa]

/-- `κ = ∂_1(x_1^0 x_2^0 · ∂_∅(x_1)) = ∂_1(x_1) = 1` for `n = 2`: the data are read innermost-first
(the other order gives `x_1 · ∂_1(1) = 0`).
Catalogue: rt-con-integer-built-iterated-divided-difference-operators-sanity-5. -/
theorem dividedDifferenceKappa_order :
    dividedDifferenceKappa [([], 1, 0), ([(0 : Fin 1)], 0, 0)] = 1 := by
  simp only [dividedDifferenceKappa, List.foldl_cons, List.foldl_nil, List.foldr_cons,
    List.foldr_nil, pow_one, pow_zero, mul_one, one_mul]
  rw [dividedDifference_eq_of_mul_eq _ (g := 1) (by
    show (X 0 - X 1 : MvPolynomial (Fin 2) ℤ) * 1 = X 0 - rename (Equiv.swap (0 : Fin 2) 1) (X 0)
    rw [rename_X, Equiv.swap_apply_left]; ring), coeff_zero_one]

end MvPolynomial
