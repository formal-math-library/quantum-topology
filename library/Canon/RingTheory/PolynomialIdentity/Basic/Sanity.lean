/-
Tests for polynomial identities: values, identities, linearity and monic polynomials in `ℤ⟨X⟩`.
-/
import Canon.RingTheory.PolynomialIdentity.Basic
import Canon.Skein.PITheory
import Mathlib.Data.Matrix.Basis

/-!
# Tests for `Canon.RingTheory.PolynomialIdentity.Basic`

The running examples are the commutator `x₀ x₁ - x₁ x₀` in two variables, which is multilinear,
monic, an identity of every commutative ring and not an identity of the `2 × 2` integer matrices,
and the polynomial `2 x₀² + x₀` in one variable, whose coefficient `1` sits below the top degree.
-/

namespace PolynomialIdentityBasicSanity

open FreeAlgebra

variable {X : Type*}

/-- The commutator `x₀ x₁ - x₁ x₀` in `ℤ⟨x₀, x₁⟩`. -/
abbrev comm : FreeAlgebra ℤ (Fin 2) := ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0

/-- The polynomial `2 x₀² + x₀` in `ℤ⟨x₀⟩`. -/
abbrev twoSqAdd : FreeAlgebra ℤ (Fin 1) := 2 * (ι ℤ 0 * ι ℤ 0) + ι ℤ 0

/-- The matrix unit `E i j` of the `2 × 2` integer matrices. -/
abbrev E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single i j 1

/-- A variable corresponds to the word of length one with coefficient `1`. -/
theorem equiv_ι (i : X) :
    equivMonoidAlgebraFreeMonoid (ι ℤ i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) := by
  simp [equivMonoidAlgebraFreeMonoid]

/-- The words `x₀ x₁` and `x₁ x₀` differ. -/
theorem of_mul_of_ne : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠
    FreeMonoid.of 1 * FreeMonoid.of 0 := fun h => by
  simpa using congrArg FreeMonoid.toList h

/-- The words `x₀ x₀` and `x₀` differ. -/
theorem of_mul_of_ne_of : FreeMonoid.of (0 : Fin 1) * FreeMonoid.of 0 ≠ FreeMonoid.of 0 :=
  fun h => by simpa using congrArg FreeMonoid.toList h

/-- The matrix units `E 0 0` and `E 1 1` differ. -/
theorem E_zero_ne_E_one : E 0 0 ≠ E 1 1 := fun h => by
  simpa [Matrix.single_apply] using congrFun (congrFun h 0) 0

/-- The coefficients of the commutator: `1` on `x₀ x₁` and `-1` on `x₁ x₀`. -/
theorem coeff_comm : (equivMonoidAlgebraFreeMonoid comm).coeff =
    Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 1) 1 -
      Finsupp.single (FreeMonoid.of 1 * FreeMonoid.of 0) 1 := by
  simp only [comm, map_sub, map_mul, equiv_ι, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single]

/-- The monomials of the commutator are among `x₀ x₁` and `x₁ x₀`. -/
theorem support_comm : ∀ w ∈ (equivMonoidAlgebraFreeMonoid comm).coeff.support,
    w = FreeMonoid.of 0 * FreeMonoid.of 1 ∨ w = FreeMonoid.of 1 * FreeMonoid.of 0 := by
  classical
  intro w hw
  rw [coeff_comm] at hw
  rcases Finset.mem_union.1 (Finsupp.support_sub hw) with h | h
  · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset h))
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset h))

/-- The coefficients of `2 x₀² + x₀`: `2` on `x₀ x₀` and `1` on `x₀`. -/
theorem coeff_twoSqAdd : (equivMonoidAlgebraFreeMonoid twoSqAdd).coeff =
    Finsupp.single (FreeMonoid.of 0 * FreeMonoid.of 0) 2 + Finsupp.single (FreeMonoid.of 0) 1 := by
  have h2 : equivMonoidAlgebraFreeMonoid (2 : FreeAlgebra ℤ (Fin 1)) =
      MonoidAlgebra.single 1 (2 : ℤ) := by
    rw [show (2 : FreeAlgebra ℤ (Fin 1)) = algebraMap ℤ _ 2 from (map_ofNat _ 2).symm,
      AlgEquiv.commutes]
    rfl
  simp only [twoSqAdd, map_add, map_mul, equiv_ι, h2, MonoidAlgebra.single_mul_single, mul_one,
    one_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]

/-! ### The set of values `f(R)` -/

/-- Membership in `f(R)`: the values `f(r)` at the assignments `r`. -/
theorem mem_evalSet_iff (R : Type*) [Ring R] (f : FreeAlgebra ℤ X) (a : R) :
    a ∈ evalSet R f ↔ ∃ r : X → R, lift ℤ r f = a :=
  Iff.rfl

/-- A variable takes every value: `x(R) = R`. -/
theorem evalSet_ι (R : Type*) [Ring R] (i : X) : evalSet R (ι ℤ i) = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨fun _ => a, by simp⟩

/-- A constant polynomial `c` has the single value `c`, here for `X` non-empty or not. -/
theorem evalSet_algebraMap (R : Type*) [Ring R] (c : ℤ) :
    evalSet R (algebraMap ℤ (FreeAlgebra ℤ X) c) = {(c : R)} := by
  ext a
  have h : ∀ r : X → R, lift ℤ r (algebraMap ℤ (FreeAlgebra ℤ X) c) = (c : R) := fun r => by
    rw [AlgHom.commutes, eq_intCast]
  simp only [mem_evalSet_iff, h, exists_const, Set.mem_singleton_iff, eq_comm]

/-- The constant polynomial `1` in one variable has the single value `1` on `ℤ`: the set of
values holds nothing but values, and in particular not `0`. -/
theorem evalSet_one_int : evalSet ℤ (1 : FreeAlgebra ℤ (Fin 1)) = {1} := by
  ext a
  simp only [mem_evalSet_iff, map_one, exists_const, Set.mem_singleton_iff, eq_comm]

/-- The zero polynomial has the single value `0`. -/
theorem evalSet_zero (R : Type*) [Ring R] : evalSet R (0 : FreeAlgebra ℤ X) = {0} := by
  ext a
  simp only [mem_evalSet_iff, map_zero, exists_const, Set.mem_singleton_iff, eq_comm]

/-- The difference `x₀ - x₁` takes every integer value: the variables are substituted
independently of each other. -/
theorem evalSet_ι_sub_ι_int : evalSet ℤ (ι ℤ (0 : Fin 2) - ι ℤ 1) = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨![a, 0], by simp⟩

/-- The value of `x₀ x₁` at `(E 0 1, E 1 0)` is `E 0 0`: the first variable gives the left
factor. -/
theorem lift_ι_mul_ι_matrix :
    lift ℤ ![E 0 1, E 1 0] (ι ℤ 0 * ι ℤ 1) = E 0 0 := by
  simp [E, Matrix.single_mul_single_same]

/-- The commutator takes the non-zero value `E 0 0 - E 1 1` on the `2 × 2` integer matrices. -/
theorem sub_mem_evalSet_comm : E 0 0 - E 1 1 ∈ evalSet (Matrix (Fin 2) (Fin 2) ℤ) comm :=
  ⟨![E 0 1, E 1 0], by simp [comm, E, Matrix.single_mul_single_same]⟩

/-- On a commutative ring the commutator takes the value `0` only. -/
theorem evalSet_comm_of_commRing (R : Type*) [CommRing R] : evalSet R comm = {0} := by
  ext a
  simp only [mem_evalSet_iff, comm, map_sub, map_mul, lift_ι_apply, Set.mem_singleton_iff]
  exact ⟨fun ⟨r, hr⟩ => by rw [← hr, mul_comm, sub_self], fun h => ⟨0, by simp [h]⟩⟩

/-- Evaluation commutes with ring homomorphisms: `φ (f(r)) = f(φ ∘ r)`. -/
theorem map_lift {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (f : FreeAlgebra ℤ X)
    (r : X → R) : φ (lift ℤ r f) = lift ℤ (φ ∘ r) f := by
  induction f using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 i => simp
  | mul a b ha hb => simp_all
  | add a b ha hb => simp_all

/-- A ring homomorphism `R → S` carries `f(R)` into `f(S)`. -/
theorem image_evalSet_subset {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (f : FreeAlgebra ℤ X) : φ '' evalSet R f ⊆ evalSet S f := by
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  exact ⟨φ ∘ r, (map_lift φ f r).symm⟩

/-- A surjective ring homomorphism `R → S` carries `f(R)` onto `f(S)`. -/
theorem image_evalSet_of_surjective {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (f : FreeAlgebra ℤ X) : φ '' evalSet R f = evalSet S f := by
  refine (image_evalSet_subset φ f).antisymm ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨r, rfl⟩ := hφ.comp_left s
  exact ⟨_, ⟨r, rfl⟩, map_lift φ f r⟩

/-- Substituting the variables for themselves returns the polynomial, so `f` is one of its own
values on the free algebra. -/
theorem self_mem_evalSet (f : FreeAlgebra ℤ X) : f ∈ evalSet (FreeAlgebra ℤ X) f := by
  refine ⟨ι ℤ, ?_⟩
  induction f using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 i => simp
  | mul a b ha hb => simp_all
  | add a b ha hb => simp_all

/-! ### Polynomial identities -/

/-- `f` is a polynomial identity of `R` exactly when it vanishes at every assignment. -/
theorem isPolynomialIdentity_iff (R : Type*) [Ring R] (f : FreeAlgebra ℤ X) :
    IsPolynomialIdentity R f ↔ ∀ r : X → R, lift ℤ r f = 0 := by
  rw [IsPolynomialIdentity, Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h r => h.2 _ ⟨r, rfl⟩, fun h => ⟨⟨0, h 0⟩, by rintro _ ⟨r, rfl⟩; exact h r⟩⟩

/-- The commutator is a polynomial identity of every commutative ring. -/
theorem isPolynomialIdentity_comm (R : Type*) [CommRing R] : IsPolynomialIdentity R comm :=
  evalSet_comm_of_commRing R

/-- The commutator is not a polynomial identity of the `2 × 2` integer matrices. -/
theorem not_isPolynomialIdentity_comm_matrix :
    ¬ IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℤ) comm := fun h =>
  E_zero_ne_E_one (sub_eq_zero.1 (h ▸ sub_mem_evalSet_comm :))

/-- A variable is not a polynomial identity of `ℤ`, although `0` is one of its values. -/
theorem not_isPolynomialIdentity_ι_int : ¬ IsPolynomialIdentity ℤ (ι ℤ (0 : Fin 1)) := fun h =>
  one_ne_zero ((evalSet_ι ℤ (0 : Fin 1) ▸ h : (Set.univ : Set ℤ) = {0}) ▸ Set.mem_univ (1 : ℤ) :)

/-- The zero polynomial is a polynomial identity of every ring. -/
theorem isPolynomialIdentity_zero (R : Type*) [Ring R] :
    IsPolynomialIdentity R (0 : FreeAlgebra ℤ X) :=
  evalSet_zero R

/-- Every polynomial is a polynomial identity of the zero ring. -/
theorem isPolynomialIdentity_of_subsingleton (R : Type*) [Ring R] [Subsingleton R]
    (f : FreeAlgebra ℤ X) : IsPolynomialIdentity R f :=
  (isPolynomialIdentity_iff R f).2 fun _ => Subsingleton.elim _ _

/-- Polynomial identities pass to subrings: if `S` embeds in `R`, every identity of `R` is one
of `S`. -/
theorem isPolynomialIdentity_of_injective {R S : Type*} [Ring R] [Ring S] (φ : S →+* R)
    (hφ : Function.Injective φ) {f : FreeAlgebra ℤ X} (h : IsPolynomialIdentity R f) :
    IsPolynomialIdentity S f :=
  (isPolynomialIdentity_iff S f).2 fun s => hφ <| by
    rw [map_lift, map_zero, (isPolynomialIdentity_iff R f).1 h]

/-- Polynomial identities pass to quotients: if `R` maps onto `S`, every identity of `R` is one
of `S`. -/
theorem isPolynomialIdentity_of_surjective {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (hφ : Function.Surjective φ) {f : FreeAlgebra ℤ X} (h : IsPolynomialIdentity R f) :
    IsPolynomialIdentity S f := by
  rw [IsPolynomialIdentity, ← image_evalSet_of_surjective φ hφ f, h, Set.image_singleton,
    map_zero]

/-- The free algebra on the same variables has no polynomial identity but zero. -/
theorem isPolynomialIdentity_freeAlgebra_iff (f : FreeAlgebra ℤ X) :
    IsPolynomialIdentity (FreeAlgebra ℤ X) f ↔ f = 0 :=
  ⟨fun h => (h ▸ self_mem_evalSet f : f ∈ ({0} : Set (FreeAlgebra ℤ X))),
    fun h => h ▸ isPolynomialIdentity_zero _⟩

/-! ### The evaluation formula -/

/-- A polynomial is the sum of its monomials: `f = ∑ w, c_w • w`, the word `w` being read as the
product of its letters. -/
theorem eq_sum_coeff_smul (f : FreeAlgebra ℤ X) :
    f = ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      (equivMonoidAlgebraFreeMonoid f).coeff w • FreeMonoid.lift (ι ℤ) w := by
  conv_lhs => rw [← equivMonoidAlgebraFreeMonoid.symm_apply_apply f]
  rfl

/-- The value of `f` at `r` is `∑ w, c_w • r(w)`, where `r(w)` is the product of the values of the
letters of `w`, in their order in the word. -/
theorem lift_eq_sum (R : Type*) [Ring R] (r : X → R) (f : FreeAlgebra ℤ X) :
    lift ℤ r f = ∑ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      (equivMonoidAlgebraFreeMonoid f).coeff w • (w.toList.map r).prod := by
  conv_lhs => rw [eq_sum_coeff_smul f]
  rw [map_sum]
  have key : ∀ w : FreeMonoid X,
      lift ℤ r (FreeMonoid.lift (ι ℤ) w) = (w.toList.map r).prod := fun w => by
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul x w ih =>
      rw [map_mul, map_mul, FreeMonoid.lift_eval_of, lift_ι_apply, ih]
      simp
  exact Finset.sum_congr rfl fun w _ => by rw [map_zsmul, key]

/-! ### Linearity in a variable -/

/-- `x₀ x₁` is linear in `x₀`: the letter `x₀` occurs once, in a word of length two. -/
theorem isLinearIn_ι_mul_ι : IsLinearIn (ι ℤ (0 : Fin 2) * ι ℤ 1) 0 := by
  intro w hw
  simp only [map_mul, equiv_ι, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.mem_support_single] at hw
  rw [hw.1]
  decide

/-- `x₁` is not linear in `x₀`: the letter must occur once, and not merely at most once. -/
theorem not_isLinearIn_ι_one : ¬ IsLinearIn (ι ℤ (1 : Fin 2)) 0 := fun h =>
  absurd (h (FreeMonoid.of 1) (by simp [equiv_ι, MonoidAlgebra.coeff_single])) (by decide)

/-- `x₀ x₀` is not linear in `x₀`. -/
theorem not_isLinearIn_sq : ¬ IsLinearIn (ι ℤ (0 : Fin 1) * ι ℤ 0) 0 := fun h =>
  absurd (h (FreeMonoid.of 0 * FreeMonoid.of 0) (by
    simp [equiv_ι, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single])) (by decide)

/-- `2 x₀² + x₀` is not linear in `x₀`, although one of its monomials is: the condition is on
every monomial. -/
theorem not_isLinearIn_twoSqAdd : ¬ IsLinearIn twoSqAdd 0 := fun h =>
  absurd (h (FreeMonoid.of 0 * FreeMonoid.of 0) (by
    rw [coeff_twoSqAdd, Finsupp.mem_support_iff]
    simp)) (by decide)

/-- The zero polynomial is linear in every variable, having no monomials. -/
theorem isLinearIn_zero [DecidableEq X] (i : X) : IsLinearIn (0 : FreeAlgebra ℤ X) i := by
  intro w hw
  simp at hw

/-- The commutator is linear in each of its two variables. -/
theorem isLinearIn_comm (i : Fin 2) : IsLinearIn comm i := by
  intro w hw
  rcases support_comm w hw with rfl | rfl <;> fin_cases i <;> decide

/-- A sum of polynomials linear in `i` is linear in `i`. -/
theorem isLinearIn_add [DecidableEq X] {f g : FreeAlgebra ℤ X} {i : X} (hf : IsLinearIn f i)
    (hg : IsLinearIn g i) : IsLinearIn (f + g) i := by
  classical
  intro w hw
  rw [map_add, MonoidAlgebra.coeff_add] at hw
  rcases Finset.mem_union.1 (Finsupp.support_add hw) with h | h
  exacts [hf w h, hg w h]

/-- An integer multiple of a polynomial linear in `i` is linear in `i`. -/
theorem isLinearIn_zsmul [DecidableEq X] {f : FreeAlgebra ℤ X} {i : X} (hf : IsLinearIn f i)
    (c : ℤ) : IsLinearIn (c • f) i := by
  intro w hw
  rw [map_zsmul, MonoidAlgebra.coeff_smul] at hw
  exact hf w (Finsupp.support_smul hw)

/-- In a word in which `i` occurs once, the product of the values is additive in the value
given to `i`. -/
theorem prod_map_update_add [DecidableEq X] {R : Type*} [Ring R] (r : X → R) (i : X) (a b : R) :
    ∀ l : List X, l.count i = 1 →
      (l.map (Function.update r i (a + b))).prod =
        (l.map (Function.update r i a)).prod + (l.map (Function.update r i b)).prod
  | [], h => by simp at h
  | x :: l, h => by
    by_cases hx : x = i
    · subst hx
      have hl : ∀ c : R, l.map (Function.update r x c) = l.map r := fun c =>
        List.map_congr_left fun y hy => Function.update_of_ne (fun hyx => by
          subst hyx
          have := List.count_pos_iff.2 hy
          simp only [List.count_cons_self] at h
          omega) _ _
      simp only [List.map_cons, List.prod_cons, Function.update_self, hl, add_mul]
    · have hl : l.count i = 1 := by rwa [List.count_cons_of_ne hx] at h
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne hx,
        prod_map_update_add r i a b l hl, mul_add]

/-- A polynomial linear in the variable `i` is additive in it: its value at `a + b` in the place
of `i` is the sum of its values at `a` and at `b`, the other variables being fixed. -/
theorem lift_update_add_of_isLinearIn [DecidableEq X] {R : Type*} [Ring R] {f : FreeAlgebra ℤ X}
    {i : X} (hf : IsLinearIn f i) (r : X → R) (a b : R) :
    lift ℤ (Function.update r i (a + b)) f =
      lift ℤ (Function.update r i a) f + lift ℤ (Function.update r i b) f := by
  simp only [lift_eq_sum, ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun w hw => by rw [prod_map_update_add r i a b _ (hf w hw)]

/-- A polynomial linear in the variable `i` vanishes when `i` is given the value `0`. -/
theorem lift_update_zero_of_isLinearIn [DecidableEq X] {R : Type*} [Ring R]
    {f : FreeAlgebra ℤ X} {i : X} (hf : IsLinearIn f i) (r : X → R) :
    lift ℤ (Function.update r i 0) f = 0 := by
  have h := lift_update_add_of_isLinearIn hf r 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-! ### Multilinear polynomials -/

/-- A polynomial is multilinear exactly when each letter occurs once in each of its monomials. -/
theorem isMultilinear_iff [DecidableEq X] (f : FreeAlgebra ℤ X) :
    IsMultilinear f ↔
      ∀ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, ∀ i : X, w.toList.count i = 1 :=
  ⟨fun h w hw i => h i w hw, fun h i w hw => h w hw i⟩

/-- The commutator `x₀ x₁ - x₁ x₀` is multilinear. -/
theorem isMultilinear_comm : IsMultilinear comm :=
  fun i => isLinearIn_comm i

/-- In two variables, `x₀` is not multilinear: it is linear in `x₀` and not in `x₁`. -/
theorem not_isMultilinear_ι : ¬ IsMultilinear (ι ℤ (0 : Fin 2)) := fun h =>
  absurd (h 1 (FreeMonoid.of 0) (by simp [equiv_ι, MonoidAlgebra.coeff_single])) (by decide)

/-- In two variables, `x₀` is linear in `x₀`. -/
theorem isLinearIn_ι_self : IsLinearIn (ι ℤ (0 : Fin 2)) 0 := by
  intro w hw
  simp only [equiv_ι, MonoidAlgebra.coeff_single, Finsupp.mem_support_single] at hw
  rw [hw.1]
  decide

/-- The zero polynomial is multilinear. -/
theorem isMultilinear_zero [DecidableEq X] : IsMultilinear (0 : FreeAlgebra ℤ X) :=
  fun i => isLinearIn_zero i

/-- A multilinear polynomial in finitely many variables is homogeneous, of degree the number of
variables: each of its monomials has that length. -/
theorem length_eq_card_of_isMultilinear [DecidableEq X] [Fintype X] {f : FreeAlgebra ℤ X}
    (hf : IsMultilinear f) :
    ∀ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, w.length = Fintype.card X := by
  intro w hw
  have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := (w.toList : Multiset X))
    fun a _ => Finset.mem_univ a
  simp only [Multiset.coe_count, (isMultilinear_iff f).1 hf w hw, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Multiset.coe_card] at h
  exact h.symm

/-- The first Razmyslov polynomial is the single word `x w y z`. -/
theorem razmyslov_one : razmyslov 1 =
    ι ℤ (Sum.inl 0) * ι ℤ (Sum.inr (Sum.inr 1)) * ι ℤ (Sum.inr (Sum.inl 0)) *
      ι ℤ (Sum.inr (Sum.inr 0)) := by
  simp only [razmyslov]
  rw [Fintype.sum_eq_single 1 (fun σ h => absurd ((by decide :
      ∀ τ : Equiv.Perm (Fin (1 ^ 2)), τ = 1) σ) h),
    Fintype.sum_eq_single 0 (fun k h => absurd ((by decide : ∀ j : Fin (1 ^ 2), j = 0) k) h)]
  simp [razmyslovWord, List.finRange_succ, List.insertIdx, mul_assoc]

/-- The first Razmyslov polynomial is multilinear in its four variables. -/
theorem isMultilinear_razmyslov_one : IsMultilinear (razmyslov 1) := by
  intro i w hw
  simp only [razmyslov_one, map_mul, equiv_ι, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_single, Finsupp.mem_support_single] at hw
  rw [hw.1]
  revert i
  decide

/-! ### Monic polynomials -/

/-- The commutator is monic: the word `x₀ x₁`, of the greatest length, has coefficient `1`. -/
theorem monic_comm : Monic comm := by
  refine ⟨FreeMonoid.of 0 * FreeMonoid.of 1, ?_, fun v hv => ?_⟩
  · rw [coeff_comm]
    simp [of_mul_of_ne]
  · rcases support_comm v hv with rfl | rfl <;> decide

/-- `-x₀` is monic: the coefficient `-1` of a monomial of the greatest length counts. -/
theorem monic_neg_ι : Monic (-ι ℤ (0 : Fin 1)) :=
  ⟨FreeMonoid.of 0, by simp [equiv_ι, MonoidAlgebra.coeff_neg, MonoidAlgebra.coeff_single],
    fun v hv => by
      simp only [map_neg, equiv_ι, MonoidAlgebra.coeff_neg, MonoidAlgebra.coeff_single,
        Finsupp.support_neg, Finsupp.mem_support_single] at hv
      rw [hv.1]⟩

/-- The constant polynomial `1` is monic. -/
theorem monic_one : Monic (1 : FreeAlgebra ℤ X) :=
  ⟨1, by simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single], fun v hv => by
    simp only [map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.mem_support_single] at hv
    rw [hv.1]⟩

/-- The zero polynomial is not monic. -/
theorem not_monic_zero : ¬ Monic (0 : FreeAlgebra ℤ X) := by
  rintro ⟨w, hw, -⟩
  simp at hw

/-- A monic polynomial is not zero. -/
theorem ne_zero_of_monic {f : FreeAlgebra ℤ X} (hf : Monic f) : f ≠ 0 :=
  fun h => not_monic_zero (h ▸ hf)

/-- `2 x₀² + x₀` is not monic: its coefficient `1` sits on a word that is not of the greatest
length, and the word of the greatest length has coefficient `2`. -/
theorem not_monic_twoSqAdd : ¬ Monic twoSqAdd := by
  rintro ⟨w, hu, hmax⟩
  have hmem : FreeMonoid.of 0 * FreeMonoid.of 0 ∈
      (equivMonoidAlgebraFreeMonoid twoSqAdd).coeff.support := by
    rw [coeff_twoSqAdd, Finsupp.mem_support_iff]
    simp
  have hle := hmax _ hmem
  rw [coeff_twoSqAdd] at hu
  by_cases h : w = FreeMonoid.of 0 * FreeMonoid.of 0
  · subst h
    simp [Int.isUnit_iff] at hu
  · by_cases h' : w = FreeMonoid.of 0
    · subst h'
      exact absurd hle (by decide)
    · simp [Ne.symm h, Ne.symm h'] at hu

/-- `2 x₀` is not monic: its only coefficient is `2`, which is not `±1`. -/
theorem not_monic_two_mul_ι : ¬ Monic (2 * ι ℤ (0 : Fin 1)) := by
  rintro ⟨w, hu, -⟩
  have h2 : equivMonoidAlgebraFreeMonoid (2 * ι ℤ (0 : Fin 1)) =
      MonoidAlgebra.single (FreeMonoid.of 0) (2 : ℤ) := by
    rw [two_mul, map_add, equiv_ι, ← MonoidAlgebra.single_add]
    rfl
  rw [h2, MonoidAlgebra.coeff_single] at hu
  by_cases h : w = FreeMonoid.of 0
  · subst h
    simp [Int.isUnit_iff] at hu
  · simp [Ne.symm h] at hu

/-- A polynomial is monic exactly when one of its monomials, as long as every other, has
coefficient `1` or `-1`. -/
theorem monic_iff (f : FreeAlgebra ℤ X) :
    Monic f ↔ ∃ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support,
      (∀ v ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, v.length ≤ w.length) ∧
        ((equivMonoidAlgebraFreeMonoid f).coeff w = 1 ∨
          (equivMonoidAlgebraFreeMonoid f).coeff w = -1) :=
  ⟨fun ⟨w, hu, hmax⟩ => ⟨w, Finsupp.mem_support_iff.2 hu.ne_zero, hmax, Int.isUnit_iff.1 hu⟩,
    fun ⟨w, _, hmax, hpm⟩ => ⟨w, Int.isUnit_iff.2 hpm, hmax⟩⟩

/-- A monic polynomial is not a polynomial identity of the free algebra on its variables. -/
theorem not_isPolynomialIdentity_freeAlgebra_of_monic {f : FreeAlgebra ℤ X} (hf : Monic f) :
    ¬ IsPolynomialIdentity (FreeAlgebra ℤ X) f :=
  fun h => ne_zero_of_monic hf ((isPolynomialIdentity_freeAlgebra_iff f).1 h)

/-- Every commutative ring has a monic polynomial identity, the commutator: it is a PI ring. -/
theorem isPIRing_of_commRing (R : Type*) [CommRing R] : IsPIRing R :=
  ⟨2, comm, monic_comm, isPolynomialIdentity_comm R⟩

/-! ### Agreement with the notions of `Canon.Skein.PITheory`

There the polynomials are those in `n` variables, `Canon.Skein.NCPoly n = FreeAlgebra ℤ (Fin n)`. -/

/-- The set of values is the range of `Canon.Skein.polyEval`. -/
theorem evalSet_eq_range_polyEval {n : ℕ} (R : Type*) [Ring R] (p : Canon.Skein.NCPoly n) :
    evalSet R p = Set.range fun r : Fin n → R => Canon.Skein.polyEval p r :=
  rfl

/-- The polynomial identities are those of `Canon.Skein.IsPolynomialIdentity`. -/
theorem isPolynomialIdentity_iff_skein {n : ℕ} (R : Type*) [Ring R] (p : Canon.Skein.NCPoly n) :
    IsPolynomialIdentity R p ↔ Canon.Skein.IsPolynomialIdentity p R :=
  isPolynomialIdentity_iff R p

/-- Linearity in a variable is that of `Canon.Skein.IsLinearIn`. -/
theorem isLinearIn_iff_skein {n : ℕ} (p : Canon.Skein.NCPoly n) (i : Fin n) :
    IsLinearIn p i ↔ Canon.Skein.IsLinearIn p i :=
  Iff.rfl

/-- Multilinearity is that of `Canon.Skein.IsMultilinear`. -/
theorem isMultilinear_iff_skein {n : ℕ} (p : Canon.Skein.NCPoly n) :
    IsMultilinear p ↔ Canon.Skein.IsMultilinear p :=
  Iff.rfl

/-- Monic polynomials are those of `Canon.Skein.IsMonic`, which asks for a monomial with
coefficient `±1` whose length is the greatest length of a monomial. -/
theorem monic_iff_skein {n : ℕ} (p : Canon.Skein.NCPoly n) :
    Monic p ↔ Canon.Skein.IsMonic p := by
  constructor
  · rintro ⟨w, hu, hle⟩
    have hw : w ∈ (Canon.Skein.monomials p).coeff.support :=
      Finsupp.mem_support_iff.2 hu.ne_zero
    exact ⟨w, hw, le_antisymm (Finset.le_sup hw) (Finset.sup_le hle), Int.isUnit_iff.1 hu⟩
  · rintro ⟨w, -, hdeg, hc⟩
    refine ⟨w, Int.isUnit_iff.2 hc, fun v hv => ?_⟩
    have := Finset.le_sup (f := Canon.Skein.monomialDegree) hv
    exact (hdeg ▸ this :)

end PolynomialIdentityBasicSanity
