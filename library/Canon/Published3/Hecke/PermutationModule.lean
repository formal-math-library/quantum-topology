/-
The permutation modules of the Hecke algebras of type A.
-/
import Canon.Hecke.Tower
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Order

/-!
# Permutation modules of Hecke algebras

The Hecke algebra on `n` strands acts on the words of length `n` in ordered letters by exchanging
neighbouring letters, in a way that depends on their order. Words with the same numbers of letters
span a permutation module.

* `Published3.Hecke.Arrangement`: the words with prescribed numbers of letters.
* `Published3.Hecke.permutationModule`: the action of the Hecke algebra on their span.
-/

noncomputable section

namespace Published3.Hecke

variable {R ι : Type*} [CommRing R] [LinearOrder ι] {n : ℕ} {c : ι → ℕ}

/-- The words of length `n` in which every letter `x` occurs `c x` times. -/
def Arrangement (n : ℕ) (c : ι → ℕ) : Type _ :=
  {s : Fin n → ι // ∀ x, ({k | s k = x} : Finset (Fin n)).card = c x}

namespace Arrangement

/-- The word with the letters at the places `p` and `q` exchanged. -/
def exchange (s : Arrangement n c) (p q : Fin n) : Arrangement n c :=
  ⟨s.1 ∘ Equiv.swap p q, fun x =>
    (Finset.card_equiv (Equiv.swap p q) fun k => by simp).trans (s.2 x)⟩

/-- Exchanging the same two letters twice gives the word back. -/
theorem exchange_exchange (s : Arrangement n c) (p q : Fin n) :
    (s.exchange p q).exchange p q = s :=
  Subtype.ext (funext fun k => by simp [exchange])

/-- The letter at the first of the two places. -/
theorem exchange_left (s : Arrangement n c) (p q : Fin n) : (s.exchange p q).1 p = s.1 q := by
  simp [exchange]

/-- The letter at the second of the two places. -/
theorem exchange_right (s : Arrangement n c) (p q : Fin n) : (s.exchange p q).1 q = s.1 p := by
  simp [exchange]

/-- The other letters stay. -/
theorem exchange_of_ne (s : Arrangement n c) {p q t : Fin n} (hp : t ≠ p) (hq : t ≠ q) :
    (s.exchange p q).1 t = s.1 t := by
  simp [exchange, Equiv.swap_apply_of_ne_of_ne hp hq]

/-- The two ways to reverse the order of three letters. -/
theorem exchange_braid (s : Arrangement n c) {p q t : Fin n} (hpq : p ≠ q) (hpt : p ≠ t)
    (hqt : q ≠ t) : ((s.exchange p q).exchange q t).exchange p q =
      ((s.exchange q t).exchange p q).exchange q t :=
  Subtype.ext (funext fun k => by
    simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all)

/-- Exchanges at four different places commute. -/
theorem exchange_comm (s : Arrangement n c) {p q t u : Fin n} (hpt : p ≠ t) (hpu : p ≠ u)
    (hqt : q ≠ t) (hqu : q ≠ u) : (s.exchange p q).exchange t u = (s.exchange t u).exchange p q :=
  Subtype.ext (funext fun k => by
    simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all)

end Arrangement

/-- The truth values of the comparisons of two letters, in each of the three cases. -/
theorem compare_cases (x y : ι) :
    (x < y ∧ (x < y) = True ∧ (y < x) = False ∧ (x = y) = False ∧ (y = x) = False) ∨
      (x = y ∧ (x < y) = False ∧ (y < x) = False ∧ (x = y) = True ∧ (y = x) = True) ∨
      (y < x ∧ (x < y) = False ∧ (y < x) = True ∧ (x = y) = False ∧ (y = x) = False) := by
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inl ⟨h, by simp [h, h.not_gt, h.ne, h.ne']⟩
  · exact Or.inr (Or.inl ⟨h, by simp [h]⟩)
  · exact Or.inr (Or.inr ⟨h, by simp [h, h.not_gt, h.ne, h.ne']⟩)

variable (a b r : R)

/-- The operator that acts on the letters at the places `p` and `q` of a word `s`: it multiplies `s`
by `r` if the letters are equal, exchanges them if the first one is smaller, and otherwise gives `b`
times the word with the letters exchanged plus `a` times `s`. -/
def exchangeOp (p q : Fin n) : Module.End R (Arrangement n c →₀ R) :=
  Finsupp.linearCombination R fun s =>
    if s.1 p = s.1 q then r • Finsupp.single s 1
    else if s.1 p < s.1 q then Finsupp.single (s.exchange p q) 1
    else b • Finsupp.single (s.exchange p q) 1 + a • Finsupp.single s 1

/-- The image of a word. -/
theorem exchangeOp_single (p q : Fin n) (s : Arrangement n c) :
    exchangeOp a b r p q (Finsupp.single s 1) =
      if s.1 p = s.1 q then r • Finsupp.single s 1
      else if s.1 p < s.1 q then Finsupp.single (s.exchange p q) 1
      else b • Finsupp.single (s.exchange p q) 1 + a • Finsupp.single s 1 := by
  rw [exchangeOp, Finsupp.linearCombination_single, one_smul]

variable {a b r}

/-- The quadratic relation. -/
theorem exchangeOp_sq (h : r ^ 2 = a * r + b) (p q : Fin n) :
    exchangeOp a b r p q * exchangeOp (c := c) a b r p q =
      a • exchangeOp a b r p q + algebraMap R _ b := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply]
  rcases compare_cases (s.1 p) (s.1 q) with ⟨-, h₁, h₂, h₃, h₄⟩ | ⟨-, h₁, h₂, h₃, h₄⟩ |
      ⟨-, h₁, h₂, h₃, h₄⟩ <;>
    simp only [exchangeOp_single, s.exchange_left, s.exchange_right, h₁, h₂, h₃, h₄, if_true,
      if_false, map_add, map_smul, s.exchange_exchange] <;>
    match_scalars <;> first | ring1 | linear_combination h

/-- The braid relation. -/
theorem exchangeOp_braid (h : r ^ 2 = a * r + b) {p q t : Fin n} (hpq : p ≠ q) (hpt : p ≠ t)
    (hqt : q ≠ t) :
    exchangeOp a b r p q * exchangeOp a b r q t * exchangeOp (c := c) a b r p q =
      exchangeOp a b r q t * exchangeOp a b r p q * exchangeOp (c := c) a b r q t := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  have e₁ := fun s : Arrangement n c => s.exchange_of_ne hpt.symm hqt.symm
  have e₂ := fun s : Arrangement n c => s.exchange_of_ne hpq hpt
  have e₃ := s.exchange_braid hpq hpt hqt
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rcases compare_cases (s.1 p) (s.1 q) with ⟨x, x₁, x₂, x₃, x₄⟩ | ⟨x, x₁, x₂, x₃, x₄⟩ |
      ⟨x, x₁, x₂, x₃, x₄⟩ <;>
    rcases compare_cases (s.1 q) (s.1 t) with ⟨y, y₁, y₂, y₃, y₄⟩ | ⟨y, y₁, y₂, y₃, y₄⟩ |
      ⟨y, y₁, y₂, y₃, y₄⟩ <;>
    rcases compare_cases (s.1 p) (s.1 t) with ⟨z, z₁, -, z₂, -⟩ | ⟨z, z₁, -, z₂, -⟩ |
      ⟨z, z₁, -, z₂, -⟩ <;>
    first
    | (exfalso; clear x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ z₁ z₂; order)
    | simp only [exchangeOp_single, Arrangement.exchange_left, Arrangement.exchange_right, e₁, e₂,
        x₁, x₂, x₃, x₄, y₁, y₂, y₃, y₄, z₁, z₂, if_true, if_false, map_add, map_smul,
        Arrangement.exchange_exchange, e₃]
  all_goals
    match_scalars <;> first | ring1 | linear_combination a * h | linear_combination -a * h

/-- Operators at four different places commute. -/
theorem exchangeOp_comm {p q t u : Fin n} (hpt : p ≠ t) (hpu : p ≠ u) (hqt : q ≠ t) (hqu : q ≠ u) :
    exchangeOp a b r p q * exchangeOp (c := c) a b r t u =
      exchangeOp a b r t u * exchangeOp a b r p q := by
  refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
  have e := s.exchange_comm hpt hpu hqt hqu
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rcases compare_cases (s.1 p) (s.1 q) with ⟨-, h₁, -, h₂, -⟩ | ⟨-, h₁, -, h₂, -⟩ |
      ⟨-, h₁, -, h₂, -⟩ <;>
    rcases compare_cases (s.1 t) (s.1 u) with ⟨-, k₁, -, k₂, -⟩ | ⟨-, k₁, -, k₂, -⟩ |
      ⟨-, k₁, -, k₂, -⟩ <;>
    simp only [exchangeOp_single, s.exchange_of_ne hpt hpu, s.exchange_of_ne hqt hqu,
      s.exchange_of_ne hpt.symm hqt.symm, s.exchange_of_ne hpu.symm hqu.symm, h₁, h₂, k₁, k₂,
      if_true, if_false, map_add, map_smul, e] <;>
    module

/-- The **permutation module** of the Hecke algebra on `n` strands with the relation `T² = a T + b`,
for a root `r` of this relation. It is the free module on the words of length `n` in ordered letters
in which every letter `x` occurs `c x` times. The generator `T i` acts on a word through its letters
at the places `i` and `i + 1`. It multiplies the word by `r` if the two letters are equal, and
exchanges them if the first one is smaller; if the first one is larger, it gives `b` times the word
with the two letters exchanged plus `a` times the word itself.

See more: liu-peng-proof-labastida-marino p.14
See more: liu-peng-proof-labastida-marino p.13
Convention: the source has `a = q^(-1/2) - q^(1/2)`, `b = 1` and `r = q^(-1/2)`, with the letters `1, …, N` and the action of the second page; other common choices are `a = q - 1`, `b = r = q`. Places and generators are numbered from `0`. -/
def permutationModule (h : r ^ 2 = a * r + b) (n : ℕ) (c : ι → ℕ) :
    HeckeAlgebraB R a b n →ₐ[R] Module.End R (Arrangement n c →₀ R) :=
  HeckeAlgebraB.lift a b (fun i => exchangeOp a b r ⟨i, by omega⟩ ⟨i + 1, by omega⟩)
    (fun _ => exchangeOp_sq h _ _)
    (fun i j hij => by
      obtain ⟨j, hj⟩ := j
      subst hij
      refine exchangeOp_braid h ?_ ?_ ?_ <;> simp only [ne_eq, Fin.mk.injEq] <;> omega)
    (fun i j hij => by
      refine exchangeOp_comm ?_ ?_ ?_ ?_ <;> simp only [ne_eq, Fin.mk.injEq] <;> omega)

end Published3.Hecke
