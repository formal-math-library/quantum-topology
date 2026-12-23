import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# The prism between two vertex labellings of a simplex

For functions of tuples of labels, the alternating sum over the simplices of the prism on a simplex
is a cochain homotopy between evaluation on the upper and on the lower labels.
-/

namespace Canon.FiniteGauge

variable {G A : Type*} [AddCommGroup A]

/-- The coboundary of a function of `(n + 1)`-tuples: the alternating sum over omitted entries. -/
def tupleCoboundary {n : ℕ} (F : (Fin (n + 1) → G) → A) (x : Fin (n + 2) → G) : A :=
  ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) • F (x ∘ j.succAbove)

/-- The vertices `a₀, …, aᵢ, bᵢ, …, bₙ` of the `i`-th simplex of the prism between two labelled
`n`-simplices. -/
def prismVertices {n : ℕ} (a b : Fin (n + 1) → G) (i : Fin (n + 1)) : Fin (n + 2) → G :=
  fun j ↦ if h : (j : ℕ) ≤ (i : ℕ) then a ⟨j, h.trans_lt i.isLt⟩
    else b ⟨(j : ℕ) - 1, by omega⟩

/-- The value of a function of tuples on the prism: `∑ᵢ (-1)ⁱ F(a₀, …, aᵢ, bᵢ, …, bₙ)`. -/
def prismSum {n : ℕ} (F : (Fin (n + 2) → G) → A) (a b : Fin (n + 1) → G) : A :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F (prismVertices a b i)

/-- A function of tuples with its first entry fixed. -/
def headFixed {n : ℕ} (p : G) (F : (Fin (n + 1) → G) → A) : (Fin n → G) → A :=
  fun x ↦ F (Fin.cons p x)

variable {n : ℕ}

theorem prismVertices_zero (a b : Fin (n + 1) → G) :
    prismVertices a b 0 = Fin.cons (a 0) b := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [prismVertices]
  · simp [prismVertices]

theorem prismVertices_succ (a b : Fin (n + 2) → G) (i : Fin (n + 1)) :
    prismVertices a b i.succ = Fin.cons (a 0) (prismVertices (Fin.tail a) (Fin.tail b) i) := by
  funext j
  refine Fin.cases ?_ (fun j ↦ ?_) j
  · simp [prismVertices]
  · simp only [prismVertices, Fin.cons_succ, Fin.val_succ, Fin.tail, Nat.succ_le_succ_iff]
    split_ifs with h
    · rfl
    · congr 1
      ext
      simp
      omega

theorem prismSum_succ (F : (Fin (n + 3) → G) → A) (a b : Fin (n + 2) → G) :
    prismSum F a b = F (Fin.cons (a 0) b) -
      prismSum (headFixed (a 0) F) (Fin.tail a) (Fin.tail b) := by
  rw [prismSum, Fin.sum_univ_succ, prismVertices_zero, sub_eq_add_neg, prismSum,
    ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, prismVertices_succ, headFixed]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ, mul_neg_one, neg_smul]

theorem prismSum_zero (F : (Fin 2 → G) → A) (a b : Fin 1 → G) :
    prismSum F a b = F (Fin.cons (a 0) b) := by
  simp [prismSum, prismVertices_zero]

theorem prismSum_sub (F F' : (Fin (n + 2) → G) → A) (a b : Fin (n + 1) → G) :
    prismSum (fun x ↦ F x - F' x) a b = prismSum F a b - prismSum F' a b := by
  simp [prismSum, smul_sub, Finset.sum_sub_distrib]

theorem tupleCoboundary_cons (F : (Fin (n + 2) → G) → A) (p : G) (x : Fin (n + 2) → G) :
    tupleCoboundary F (Fin.cons p x) = F x - tupleCoboundary (headFixed p F) x := by
  rw [tupleCoboundary, Fin.sum_univ_succ, sub_eq_add_neg, tupleCoboundary,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, headFixed]
    congr 3
    funext k
    refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp

theorem headFixed_tupleCoboundary (F : (Fin (n + 2) → G) → A) (p : G) :
    headFixed p (tupleCoboundary F) = fun x ↦ F x - tupleCoboundary (headFixed p F) x := by
  funext x
  exact tupleCoboundary_cons F p x

theorem tail_comp_succAbove (a : Fin (n + 3) → G) (j : Fin (n + 2)) :
    Fin.tail (a ∘ j.succ.succAbove) = Fin.tail a ∘ j.succAbove := by
  funext k
  simp [Fin.tail, Fin.succ_succAbove_succ]

/-- The prism identity: the prism of a coboundary is the difference of the values at the upper and
lower labels minus the coboundary of the prism. -/
theorem prismSum_tupleCoboundary :
    ∀ {n : ℕ} (F : (Fin (n + 2) → G) → A) (a b : Fin (n + 2) → G),
    prismSum (tupleCoboundary F) a b =
      F b - F a - ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        prismSum F (a ∘ j.succAbove) (b ∘ j.succAbove)
  | 0, F, a, b => by
    have e0 : ∀ x : Fin 1 → G, ∀ p : G, (Fin.cons p x : Fin 2 → G) = ![p, x 0] := by
      intro x p; funext k; fin_cases k <;> rfl
    have e1 : ∀ x : Fin 2 → G, x = ![x 0, x 1] := by
      intro x; funext k; fin_cases k <;> rfl
    rw [prismSum_succ, prismSum_zero, headFixed_tupleCoboundary]
    simp only [tupleCoboundary_cons]
    simp only [tupleCoboundary, prismSum_zero, headFixed, e0, Fin.tail, Function.comp_apply]
    rw [e1 a, e1 b]
    simp
    abel
  | n + 1, F, a, b => by
    have hF : F (Fin.cons (a 0) (Fin.tail a)) = F a := by rw [Fin.cons_self_tail]
    rw [prismSum_succ, headFixed_tupleCoboundary, tupleCoboundary_cons, prismSum_sub,
      prismSum_tupleCoboundary (headFixed (a 0) F) (Fin.tail a) (Fin.tail b)]
    rw [Fin.sum_univ_succ (f := fun j : Fin (n + 3) ↦ (-1 : ℤ) ^ (j : ℕ) •
      prismSum F (a ∘ j.succAbove) (b ∘ j.succAbove))]
    have h0 : prismSum F (a ∘ (0 : Fin (n + 3)).succAbove) (b ∘ (0 : Fin (n + 3)).succAbove) =
        prismSum F (Fin.tail a) (Fin.tail b) := rfl
    have hj : ∀ j : Fin (n + 2),
        (-1 : ℤ) ^ ((j.succ : Fin (n + 3)) : ℕ) •
          prismSum F (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove) =
        (-1 : ℤ) ^ (((j.succ : Fin (n + 3))) : ℕ) •
            headFixed (a 0) F (b ∘ j.succ.succAbove) +
          (-1 : ℤ) ^ (j : ℕ) • prismSum (headFixed (a 0) F) (Fin.tail a ∘ j.succAbove)
            (Fin.tail b ∘ j.succAbove) := by
      intro j
      rw [prismSum_succ, tail_comp_succAbove, tail_comp_succAbove, smul_sub]
      simp [headFixed, pow_succ, sub_eq_add_neg]
    have hb : tupleCoboundary (headFixed (a 0) F) b = headFixed (a 0) F (Fin.tail b) +
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ (((j.succ : Fin (n + 3))) : ℕ) •
          headFixed (a 0) F (b ∘ j.succ.succAbove) := by
      rw [tupleCoboundary, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rfl
    simp only [h0, Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_add_distrib, hb, Fin.val_zero,
      pow_zero, one_smul]
    rw [← hF]
    simp only [headFixed]
    abel

end Canon.FiniteGauge
