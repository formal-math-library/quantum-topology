import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.Center
import Canon.Other.Proofs.Lemmas.Skein.Torus.ThreeGenerator.Spanning

/-!
# Independence of the normal monomials in the quantum torus

A linear functional on exponents that is `0`, `1` or `-1` on the slopes of the three generators
bounds the exponents of a word by its length, and at most one exponent attains the bound, with a
unit coefficient. Hence the normal monomials in the three symmetric elements are independent.
-/

noncomputable section

namespace Canon.Skein.Torus.ThreeGenerator

open QuantumTorus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The symmetric elements of slopes `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
def symmetricGenerator : Fin 3 → QuantumTorus R (A ^ 2) :=
  ![symmetricMonomial A 1 0, symmetricMonomial A 0 1, symmetricMonomial A 1 1]

/-- The exponents, of `M` first, of the leading monomials of the three symmetric elements. -/
def exponent : Fin 3 → ℤ × ℤ := ![(0, 1), (1, 0), (1, 1)]

/-- The extreme exponent of a word for a linear functional. -/
def extremeExponent (l : ℤ × ℤ →+ ℤ) (w : List (Fin 3)) : ℤ × ℤ :=
  (w.map fun i => l (exponent i) • exponent i).sum

/-- The symmetric elements are unit multiples of two opposite monomials. -/
lemma symmetricGenerator_eq (i : Fin 3) : ∃ u : Rˣ, symmetricGenerator A i = (u : R) •
    (monomial (A ^ 2) (exponent i).1 (exponent i).2 +
      monomial (A ^ 2) (-(exponent i).1) (-(exponent i).2)) := by
  fin_cases i
  · exact ⟨1, by simp [symmetricGenerator, exponent, symmetricMonomial, weylMonomial_eq]⟩
  · exact ⟨1, by simp [symmetricGenerator, exponent, symmetricMonomial, weylMonomial_eq]⟩
  · exact ⟨A, by simp [symmetricGenerator, exponent, symmetricMonomial, weylMonomial_eq,
      smul_add]⟩

/-- The coefficients of a product with a generator combine the two shifted coefficients. -/
lemma exists_repr_mul_generator (i : Fin 3) : ∀ P : ℤ × ℤ, ∃ u v : Rˣ,
    ∀ y : QuantumTorus R (A ^ 2),
      (monomialBasis (A ^ 2)).repr (y * symmetricGenerator A i) P =
        (u : R) * (monomialBasis (A ^ 2)).repr y (P - exponent i) +
          (v : R) * (monomialBasis (A ^ 2)).repr y (P + exponent i) := by
  rintro ⟨a, b⟩
  obtain ⟨w, hw⟩ := symmetricGenerator_eq A i
  refine ⟨w * (A ^ 2) ^ ((b - (exponent i).2) * (exponent i).1),
    w * (A ^ 2) ^ ((b + (exponent i).2) * -(exponent i).1), fun y => ?_⟩
  rw [hw, mul_smul_comm, map_smul, Finsupp.smul_apply, mul_add, map_add, Finsupp.add_apply,
    repr_mul_monomial, repr_mul_monomial, smul_eq_mul, mul_add, Units.val_mul, Units.val_mul]
  simp only [sub_neg_eq_add, Prod.sub_def, Prod.add_def, mul_assoc]

/-- The coefficient of a word at an exponent. -/
def coefficient (w : List (Fin 3)) : ℤ × ℤ →₀ R :=
  (monomialBasis (A ^ 2)).repr (word (symmetricGenerator A) w)

variable {l : ℤ × ℤ →+ ℤ}

/-- No exponent of a word exceeds its length, and only the extreme exponent attains it. -/
lemma coefficient_ne_zero (hl : ∀ i, |l (exponent i)| ≤ 1) {w : List (Fin 3)} {P : ℤ × ℤ}
    (h : coefficient A w P ≠ 0) :
    l P ≤ w.length ∧
      (l P = w.length → P = extremeExponent l w ∧ ∀ i ∈ w, l (exponent i) ≠ 0) := by
  induction w using List.reverseRecOn generalizing P with
  | nil =>
    have hP : P = 0 := by
      by_contra hP
      simp [coefficient, word, ← monomial_zero_zero, ← monomialBasis_apply,
        Ne.symm (show (0, 0) ≠ P from Ne.symm hP)] at h
    simp [hP, extremeExponent]
  | append_singleton w i ih =>
    obtain ⟨u, v, huv⟩ := exists_repr_mul_generator A i P
    have e : coefficient A (w ++ [i]) P = (u : R) * coefficient A w (P - exponent i) +
        (v : R) * coefficient A w (P + exponent i) := by
      simp only [coefficient, word_append]
      rw [← huv]
      simp [word]
    have hi := abs_le.1 (hl i)
    obtain h1 | h1 : coefficient A w (P - exponent i) ≠ 0 ∨
        coefficient A w (P + exponent i) ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      simp [e, hc] at h
    · obtain ⟨hle, heq⟩ := ih h1
      rw [map_sub] at hle heq
      refine ⟨by simp; linarith, fun hP => ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hP
      have hone : l (exponent i) = 1 := by linarith
      obtain ⟨hP', hw⟩ := heq (by linarith)
      refine ⟨?_, ?_⟩
      · rw [← sub_add_cancel P (exponent i), hP']
        simp [extremeExponent, hone]
      · simp only [List.mem_append, List.mem_singleton]
        rintro j (hj | rfl)
        exacts [hw j hj, by omega]
    · obtain ⟨hle, heq⟩ := ih h1
      rw [map_add] at hle heq
      refine ⟨by simp; linarith, fun hP => ?_⟩
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hP
      have hone : l (exponent i) = -1 := by linarith
      obtain ⟨hP', hw⟩ := heq (by linarith)
      refine ⟨?_, ?_⟩
      · rw [← add_sub_cancel_right P (exponent i), hP', sub_eq_add_neg]
        simp [extremeExponent, hone]
      · simp only [List.mem_append, List.mem_singleton]
        rintro j (hj | rfl)
        exacts [hw j hj, by omega]

/-- The functional takes the length of a word on its extreme exponent. -/
lemma apply_extremeExponent (hl : ∀ i, |l (exponent i)| ≤ 1) {w : List (Fin 3)}
    (hw : ∀ i ∈ w, l (exponent i) ≠ 0) : l (extremeExponent l w) = w.length := by
  induction w with
  | nil => simp [extremeExponent]
  | cons i w ih =>
    have := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have h1 : l (exponent i) * l (exponent i) = 1 := by
      have := abs_le.1 (hl i)
      have := hw i List.mem_cons_self
      obtain h | h : l (exponent i) = 1 ∨ l (exponent i) = -1 := by omega
      all_goals simp [h]
    simp only [extremeExponent, List.map_cons, List.sum_cons, map_add, map_zsmul,
      List.length_cons, Nat.cast_add, Nat.cast_one, smul_eq_mul] at this ⊢
    omega

/-- The extreme exponent of a word has a unit coefficient. -/
lemma isUnit_coefficient (hl : ∀ i, |l (exponent i)| ≤ 1) {w : List (Fin 3)}
    (hw : ∀ i ∈ w, l (exponent i) ≠ 0) : IsUnit (coefficient A w (extremeExponent l w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [coefficient, word, extremeExponent, ← monomial_zero_zero, ← monomialBasis_apply,
      Prod.mk_zero_zero]
  | append_singleton w i ih =>
    have hw' : ∀ j ∈ w, l (exponent j) ≠ 0 := fun j hj => hw j (List.mem_append_left _ hj)
    obtain ⟨u, v, huv⟩ := exists_repr_mul_generator A i (extremeExponent l (w ++ [i]))
    have e : coefficient A (w ++ [i]) (extremeExponent l (w ++ [i])) =
        (u : R) * coefficient A w (extremeExponent l (w ++ [i]) - exponent i) +
          (v : R) * coefficient A w (extremeExponent l (w ++ [i]) + exponent i) := by
      simp only [coefficient, word_append]
      rw [← huv]
      simp [word]
    have hlen := apply_extremeExponent hl hw'
    have hzero : ∀ Q, (w.length : ℤ) < l Q → coefficient A w Q = 0 := fun Q hQ => by
      by_contra hne
      exact absurd (coefficient_ne_zero A hl hne).1 (not_le.2 hQ)
    have hV : extremeExponent l (w ++ [i]) =
        extremeExponent l w + l (exponent i) • exponent i := by
      simp [extremeExponent]
    obtain hone | hone : l (exponent i) = 1 ∨ l (exponent i) = -1 := by
      have := abs_le.1 (hl i)
      have := hw i (by simp)
      omega
    · rw [hone, one_smul] at hV
      rw [e, hV, add_sub_cancel_right, hzero (_ + exponent i + exponent i), mul_zero, add_zero]
      · exact u.isUnit.mul (ih hw')
      · rw [map_add, map_add, hlen, hone]; omega
    · rw [hone, neg_one_smul, ← sub_eq_add_neg] at hV
      rw [e, hV, sub_add_cancel, hzero (_ - exponent i - exponent i), mul_zero, zero_add]
      · exact v.isUnit.mul (ih hw')
      · rw [map_sub, map_sub, hlen, hone]; omega

/-- The extreme exponent of an ordered monomial. -/
lemma extremeExponent_monomialWord (l : ℤ × ℤ →+ ℤ) (m : ℕ × ℕ × ℕ) :
    extremeExponent l (monomialWord m) = (m.1 : ℤ) • (l (exponent 0) • exponent 0) +
      (m.2.1 : ℤ) • (l (exponent 1) • exponent 1) +
      (m.2.2 : ℤ) • (l (exponent 2) • exponent 2) := by
  simp only [extremeExponent, monomialWord, List.map_append, List.map_replicate, List.sum_append,
    List.sum_replicate, natCast_zsmul]

/-- For each normal monomial a functional singles it out among monomials of at most its degree. -/
lemma exists_separating {m : ℕ × ℕ × ℕ} (hm : IsNormal m) : ∃ l : ℤ × ℤ →+ ℤ,
    (∀ i, |l (exponent i)| ≤ 1) ∧ (∀ i ∈ monomialWord m, l (exponent i) ≠ 0) ∧
      ∀ m', (monomialWord m').length ≤ (monomialWord m).length →
        (∀ i ∈ monomialWord m', l (exponent i) ≠ 0) →
        extremeExponent l (monomialWord m') = extremeExponent l (monomialWord m) → m' = m := by
  obtain ⟨a, b, c⟩ := m
  have e : exponent 0 = (0, 1) ∧ exponent 1 = (1, 0) ∧ exponent 2 = (1, 1) := ⟨rfl, rfl, rfl⟩
  simp only [IsNormal] at hm
  obtain rfl | rfl | rfl := hm
  on_goal 1 => refine ⟨AddMonoidHom.fst ℤ ℤ, ?_⟩
  on_goal 2 => refine ⟨AddMonoidHom.snd ℤ ℤ, ?_⟩
  on_goal 3 => refine ⟨AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ, ?_⟩
  all_goals
    refine ⟨fun i => by fin_cases i <;> simp [exponent], ?_, ?_⟩
    · intro i hi
      simp [monomialWord, List.mem_replicate] at hi
      fin_cases i <;> simp_all
    · rintro ⟨a', b', c'⟩ - hall hext
      simp only [monomialWord, List.mem_append, List.mem_replicate, or_imp, forall_and,
        and_imp] at hall
      simp [extremeExponent_monomialWord, e] at hext hall
      simp only [Prod.mk.injEq]
      omega

/-- The normal monomials in the three symmetric elements are independent. -/
theorem linearIndependent_normal :
    LinearIndependent R fun m : {m // IsNormal m} =>
      word (symmetricGenerator A) (monomialWord m.1) := by
  rw [linearIndependent_iff]
  intro c hc
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := c.support.exists_max_image
    (fun m => (monomialWord m.1).length) (Finsupp.support_nonempty_iff.2 hne)
  obtain ⟨l, hl, hw, hsep⟩ := exists_separating m.2
  have h := congrArg (fun y => (monomialBasis (A ^ 2)).repr y
    (extremeExponent l (monomialWord m.1))) hc
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, Finsupp.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at h
  rw [Finsupp.sum, Finset.sum_eq_single m] at h
  · obtain ⟨u, hu⟩ := isUnit_coefficient A hl hw
    rw [show (monomialBasis (A ^ 2)).repr _ _ = _ from hu.symm, Units.mul_left_eq_zero] at h
    exact Finsupp.mem_support_iff.1 hm h
  · intro m' hm' hne'
    by_contra hterm
    have hco : coefficient A (monomialWord m'.1) (extremeExponent l (monomialWord m.1)) ≠ 0 :=
      fun h0 => hterm (by rw [show (monomialBasis (A ^ 2)).repr _ _ = _ from h0, mul_zero])
    obtain ⟨hle, heq⟩ := coefficient_ne_zero A hl hco
    rw [apply_extremeExponent hl hw] at hle heq
    obtain ⟨hP, hall⟩ := heq (le_antisymm hle (by exact_mod_cast hmax m' hm'))
    exact hne' (Subtype.ext (hsep m'.1 (hmax m' hm') hall hP.symm))
  · intro h; exact absurd hm h

/-- An algebra generated by three elements with the cyclic relations and the long relation maps
injectively to the quantum torus by any homomorphism that takes them to the three symmetric
elements. -/
theorem injective_of_relations {B : Type*} [Ring B] [Algebra R B] {x : Fin 3 → B}
    (hgen : Algebra.adjoin R (Set.range x) = ⊤) (h : CyclicRelations A x)
    (hlong : longElement A x = 0) (f : B →ₐ[R] QuantumTorus R (A ^ 2))
    (hf : ∀ i, f (x i) = symmetricGenerator A i) : Function.Injective f := by
  have hword : ∀ w, f (word x w) = word (symmetricGenerator A) w := fun w => by
    simp [word, map_list_prod, Function.comp_def, hf]
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hmem : y ∈ normalSpan R x := by rw [normalSpan_eq_top hgen h hlong]; trivial
  have hset : {y | ∃ m, IsNormal m ∧ word x (monomialWord m) = y} =
      Set.range fun m : {m // IsNormal m} => word x (monomialWord m.1) := by
    ext; simp
  rw [normalSpan, hset, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hc := linearIndependent_iff.1 (linearIndependent_normal A) c <| by
    simpa [Finsupp.linearCombination_apply, map_finsuppSum, hword] using hy
  simp [hc]

end Canon.Skein.Torus.ThreeGenerator
