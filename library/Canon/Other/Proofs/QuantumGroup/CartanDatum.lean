import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Cartan data

A Cartan datum is a generalised Cartan matrix together with a choice of positive integers that
symmetrise it. It is the combinatorial input of a Drinfeld–Jimbo quantum group, of Lusztig's
algebra `f` and of Khovanov–Lauda–Rouquier algebras.
-/

noncomputable section

open Finsupp

namespace Canon

/-- A Cartan datum on an index set `I`: integers `a i j` forming a generalised Cartan matrix and
positive integers `d i` with `d i * a i j = d j * a j i`.



-/
structure CartanDatum (I : Type*) where
  /-- The entry `⟨h_i, α_j⟩` of the Cartan matrix. -/
  a : I → I → ℤ
  /-- The symmetriser, half the length squared of the simple root. -/
  d : I → ℕ
  d_pos : ∀ i, 0 < d i
  a_self : ∀ i, a i i = 2
  a_nonpos : ∀ ⦃i j⦄, i ≠ j → a i j ≤ 0
  symmetrizable : ∀ i j, (d i : ℤ) * a i j = d j * a j i

namespace CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- The symmetrised entry `i · j = d i * a i j`. -/
def dot (i j : I) : ℤ := D.d i * D.a i j

lemma dot_comm (i j : I) : D.dot i j = D.dot j i := D.symmetrizable i j

@[simp] lemma dot_self (i : I) : D.dot i i = 2 * D.d i := by
  rw [dot, D.a_self, mul_comm]

lemma a_eq_zero_symm {i j : I} (h : D.a i j = 0) : D.a j i = 0 := by
  have := D.symmetrizable i j
  rw [h, mul_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast (D.d_pos j).ne')

/-- The bilinear extension of `i · j` to the root lattice, the free abelian group on `I`.


-/
def form : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ) →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun i => linearCombination ℤ fun j => D.dot i j

@[simp] lemma form_single (i j : I) (m n : ℤ) :
    D.form (single i m) (single j n) = m * (n * D.dot i j) := by
  simp [form, linearCombination_single]

lemma form_comm (x y : I →₀ ℤ) : D.form x y = D.form y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | single i m =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | single j n => simp [D.dot_comm i j]; ring

/-- A Cartan datum is of finite type when the index set is finite and the form on the root
lattice is positive definite.

-/
def IsFiniteType : Prop := Finite I ∧ ∀ x : I →₀ ℤ, x ≠ 0 → 0 < D.form x x

/-- A Cartan datum of a simple Lie algebra: of finite type, non-empty and with connected Dynkin
diagram.


-/
def IsSimple : Prop :=
  D.IsFiniteType ∧ Nonempty I ∧
    ∀ s : Set I, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, D.a i j ≠ 0

/-- A simply-laced Cartan datum: every symmetriser is one and off-diagonal entries are `0` or `-1`.


-/
def IsSimplyLaced : Prop :=
  (∀ i, D.d i = 1) ∧ ∀ i j, i ≠ j → D.a i j = 0 ∨ D.a i j = -1

/-- The simply-laced Cartan datum of a graph without loops and multiple edges: adjacent vertices
give `-1`, distinct non-adjacent vertices give `0`.

-/
def ofGraph [DecidableEq I] (G : SimpleGraph I) [DecidableRel G.Adj] : CartanDatum I where
  a i j := if i = j then 2 else if G.Adj i j then -1 else 0
  d _ := 1
  d_pos _ := one_pos
  a_self i := if_pos rfl
  a_nonpos i j h := by
    rw [if_neg h]
    split_ifs <;> omega
  symmetrizable i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [h, h.symm, G.adj_comm i j]

/-- The Cartan datum of type `A n`, on Mathlib's Cartan matrix.

-/
def typeA (n : ℕ) : CartanDatum (Fin n) where
  a i j := CartanMatrix.A n i j
  d _ := 1
  d_pos _ := one_pos
  a_self i := by simp [CartanMatrix.A]
  a_nonpos i j h := CartanMatrix.A_apply_le_zero_of_ne n i j h
  symmetrizable i j := by
    simp only [Nat.cast_one, one_mul, CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> omega

end CartanDatum

end Canon
