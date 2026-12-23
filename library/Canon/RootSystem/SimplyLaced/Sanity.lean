/-
Tests for simply laced Cartan data and the types `A`, `D`, `E`.
-/
import Canon.RootSystem.SimplyLaced
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.ADEList
import Canon.Lemmas.RootSystem.SimplyLaced
import Canon.Lemmas.RootSystem.SimplyLacedExamples
import Canon.Lemmas.RootSystem.TypeAFinite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for simply laced Cartan data

Examples of type `A_n` for every `n`, `D₄`, `E₈` and the decomposable `A₁ × A₁`; failures:
`B₂`, `G₂`, affine `A₁`, the affine triangle `A₂⁽¹⁾`, affine `D₄` and `A₂` with the square
lengths doubled.  The simply laced data are exactly the data of simple graphs, and those of
type `A`, `D`, `E` exactly the symmetric data of finite type.  With indecomposability added
they are the list `A_n`, `D_n`, `E₆`, `E₇`, `E₈`.
-/

namespace QuantumGroup.CartanDatum.SimplyLacedSanity

open SimplyLacedExamples
open KLRAlgebra

/-- Type `A_n` is simply laced of finite type. -/
theorem isADE_typeA (n : ℕ) : (typeA n).IsADE :=
  ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_A n⟩, isFiniteType_typeA n⟩

/-- Type `D₄` is simply laced of finite type. -/
theorem isADE_typeD4 : typeD4.IsADE := by
  refine ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_D 4⟩, fun β hβ => ?_⟩
  have e : typeD4.rootNorm β * 2 =
      (2 * β 0 - β 1) ^ 2 + (2 * β 2 - β 1) ^ 2 + (2 * β 3 - β 1) ^ 2 + β 1 ^ 2 := by
    simp [rootNorm, form, toWeight, simpleRoot, typeD4, ofSymm, CartanMatrix.D, Fin.sum_univ_four]
    ring
  by_contra h
  push Not at h
  have h1 : β 1 = 0 := by
    nlinarith [sq_nonneg (2 * β 0 - β 1), sq_nonneg (2 * β 2 - β 1), sq_nonneg (2 * β 3 - β 1)]
  rw [h1] at e
  have h0 : β 0 = 0 := by nlinarith [sq_nonneg (β 2), sq_nonneg (β 3)]
  have h2 : β 2 = 0 := by nlinarith [sq_nonneg (β 0), sq_nonneg (β 3)]
  have h3 : β 3 = 0 := by nlinarith [sq_nonneg (β 0), sq_nonneg (β 2)]
  exact hβ (funext fun i => by fin_cases i <;> simp [h0, h1, h2, h3])

/-- Type `E₈` is simply laced of finite type. -/
theorem isADE_typeE8 : typeE8.IsADE := by
  refine ⟨⟨fun _ => rfl, CartanMatrix.isSimplyLaced_E₈⟩, fun β hβ => ?_⟩
  have e : typeE8.rootNorm β * 60 = 30 * (2 * β 1 - β 3) ^ 2 + 30 * (2 * β 0 - β 2) ^ 2 +
      10 * (3 * β 2 - 2 * β 3) ^ 2 + 30 * (2 * β 7 - β 6) ^ 2 + 10 * (3 * β 6 - 2 * β 5) ^ 2 +
      5 * (4 * β 5 - 3 * β 4) ^ 2 + 3 * (5 * β 4 - 4 * β 3) ^ 2 + 2 * β 3 ^ 2 := by
    simp [rootNorm, form, toWeight, simpleRoot, typeE8, ofSymm, CartanMatrix.E₈,
      Fin.sum_univ_eight]
    ring
  by_contra h
  push Not at h
  have sq : ∀ x : ℤ, 0 ≤ x ^ 2 := sq_nonneg
  have h3 : β 3 = 0 := by
    nlinarith [sq (2 * β 1 - β 3), sq (2 * β 0 - β 2), sq (3 * β 2 - 2 * β 3),
      sq (2 * β 7 - β 6), sq (3 * β 6 - 2 * β 5), sq (4 * β 5 - 3 * β 4), sq (5 * β 4 - 4 * β 3)]
  rw [h3] at e
  have h1 : β 1 = 0 := by
    nlinarith [sq (2 * β 0 - β 2), sq (3 * β 2), sq (2 * β 7 - β 6), sq (3 * β 6 - 2 * β 5),
      sq (4 * β 5 - 3 * β 4), sq (5 * β 4)]
  have h2 : β 2 = 0 := by
    nlinarith [sq (2 * β 1), sq (2 * β 0 - β 2), sq (2 * β 7 - β 6), sq (3 * β 6 - 2 * β 5),
      sq (4 * β 5 - 3 * β 4), sq (5 * β 4)]
  have h4 : β 4 = 0 := by
    nlinarith [sq (2 * β 1), sq (2 * β 0 - β 2), sq (3 * β 2), sq (2 * β 7 - β 6),
      sq (3 * β 6 - 2 * β 5), sq (4 * β 5 - 3 * β 4)]
  rw [h1, h2, h4] at e
  have h5 : β 5 = 0 := by
    nlinarith [sq (β 0), sq (2 * β 7 - β 6), sq (3 * β 6 - 2 * β 5)]
  rw [h5] at e
  have h6 : β 6 = 0 := by nlinarith [sq (β 0), sq (2 * β 7 - β 6)]
  rw [h6] at e
  have h0 : β 0 = 0 := by nlinarith [sq (β 7)]
  have h7 : β 7 = 0 := by nlinarith [sq (β 0)]
  exact hβ (funext fun i => by fin_cases i <;> simp [h0, h1, h2, h3, h4, h5, h6, h7])

/-- Several components are allowed: `A₁ × A₁` is of type `A`, `D`, `E`. -/
theorem isADE_twoNodes : twoNodes.IsADE := by
  refine ⟨⟨fun _ => rfl, by decide⟩, fun β hβ => ?_⟩
  have e : twoNodes.rootNorm β = 2 * β 0 ^ 2 + 2 * β 1 ^ 2 := by
    simp [rootNorm, form, toWeight, simpleRoot, twoNodes, ofSymm, Fin.sum_univ_two]
    ring
  by_contra h
  push Not at h
  have h0 : β 0 = 0 := by nlinarith [sq_nonneg (β 1)]
  have h1 : β 1 = 0 := by nlinarith [sq_nonneg (β 0)]
  exact hβ (funext fun i => by fin_cases i <;> simp [h0, h1])

/-- `B₂` and `G₂` are of finite type and are not simply laced. -/
theorem not_isSimplyLaced_typeB2_typeG2 : ¬ typeB2.IsSimplyLaced ∧ ¬ typeG2.IsSimplyLaced :=
  ⟨fun h => absurd (h.1 1) (by decide), fun h => absurd (h.1 1) (by decide)⟩

/-- The affine `A₁`, with Cartan integers `-2`, is not simply laced. -/
theorem not_isSimplyLaced_affineA1 : ¬ affineA1.IsSimplyLaced := fun h =>
  absurd (h.2 (show (0 : Fin 2) ≠ 1 by decide)) (by decide)

/-- With roots of square length `4` the datum of `A₂` is not simply laced in this normalisation. -/
theorem not_isSimplyLaced_doubledA2 : ¬ doubledA2.IsSimplyLaced := fun h =>
  absurd (h.1 0) (by decide)

/-- The affine triangle is simply laced and not of type `A`, `D`, `E`: `α₀ + α₁ + α₂` is
isotropic. -/
theorem isSimplyLaced_affineA2_not_isADE : affineA2.IsSimplyLaced ∧ ¬ affineA2.IsADE :=
  ⟨⟨fun _ => rfl, by decide⟩, fun h =>
    absurd (h.2 ![1, 1, 1] (by decide)) (by
      simp [rootNorm, form, toWeight, simpleRoot, affineA2, ofSymm, Fin.sum_univ_three])⟩

/-- A star with four branches is not of type `A`, `D`, `E`: `2 α₀ + α₁ + ⋯ + α₄` is isotropic. -/
theorem not_isADE_affineD4 : ¬ affineD4.IsADE := fun h =>
  absurd (h.2 ![2, 1, 1, 1, 1] (by decide)) (by
    simp [rootNorm, form, toWeight, simpleRoot, affineD4, ofSymm, Fin.sum_univ_five])

variable {I : Type*}

/-- The datum of a simple graph is simply laced. -/
theorem isSimplyLaced_graphCartanDatum (G : SimpleGraph I) :
    (graphCartanDatum G).IsSimplyLaced := by
  refine ⟨fun _ => rfl, fun i j hij => ?_⟩
  simp only [graphCartanDatum, Matrix.of_apply, graphForm, if_neg hij]
  split_ifs <;> simp

/-- Every simply laced datum is that of its Dynkin graph, so the two notions agree. -/
theorem exists_graph_of_isSimplyLaced (C : CartanDatum I) (h : C.IsSimplyLaced) :
    ∃ G : SimpleGraph I, graphCartanDatum G = C := by
  classical
  refine ⟨SimpleGraph.fromRel fun i j => C.cartan i j ≠ 0, ?_⟩
  obtain ⟨a, d, hd, hn, hp, hs⟩ := C
  obtain rfl : d = fun _ => 1 := funext h.1
  have ha : ∀ i j, a i j = a j i := fun i j => by simpa using hs i j
  unfold graphCartanDatum
  congr 1
  ext i j
  simp only [Matrix.of_apply, graphForm, SimpleGraph.fromRel_adj]
  rcases eq_or_ne i j with rfl | hij
  · simp [hd]
  · obtain h0 | h1 : a i j = 0 ∨ a i j = -1 := h.2 hij
    · simp [hij, h0, ← ha i j]
    · simp [hij, h1]

/-- A graph has a datum of type `A`, `D`, `E` exactly when that datum is of finite type. -/
theorem isADE_graphCartanDatum_iff [Fintype I] (G : SimpleGraph I) :
    (graphCartanDatum G).IsADE ↔ (graphCartanDatum G).IsFiniteType :=
  ⟨fun h => h.2, fun h => ⟨isSimplyLaced_graphCartanDatum G, h⟩⟩

/-- Type `A`, `D`, `E` is the symmetric data of finite type: there the multiple bonds are
excluded by positivity. -/
theorem isADE_iff_isSymmetric [Fintype I] (C : CartanDatum I) :
    C.IsADE ↔ C.IsSymmetric ∧ C.IsFiniteType := by
  classical
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hd, hf⟩ => ⟨⟨hd, fun i j hij => ?_⟩, hf⟩⟩
  by_cases h0 : C.cartan i j = 0
  · exact Or.inl h0
  · exact Or.inr (hf.cartan_eq_neg_one hd hij h0)

/-- The Dynkin diagram of a datum of type `A`, `D`, `E` is a forest: every nonempty set of nodes
has one that is joined to at most one other of the set. -/
theorem exists_leaf_of_isADE [Fintype I] (C : CartanDatum I) (h : C.IsADE) {S : Finset I}
    (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ v → w₂ ≠ v → C.cartan v w₁ = -1 → C.cartan v w₂ = -1 →
      w₁ = w₂ := by
  obtain ⟨v, hv, hu⟩ := h.2.exists_forall_eq_of_cartan_ne_zero hS
  exact ⟨v, hv, fun w₁ a w₂ b c d e f => hu w₁ a w₂ b c d (by simp [e]) (by simp [f])⟩

/-- `D_n` for every `n ≥ 2`, `E₆` and `E₇` are of type `A`, `D`, `E`. -/
theorem isADE_typeD_E6_E7 :
    (∀ m : ℕ, (FiniteTypes.typeD (m + 2)).IsADE) ∧ FiniteTypes.typeE6.IsADE ∧
      FiniteTypes.typeE7.IsADE :=
  ⟨CartanDatum.isADE_typeD, CartanDatum.isADE_typeE6, CartanDatum.isADE_typeE7⟩

/-- `F₄` is of finite type and not of type `A`, `D`, `E`. -/
theorem isFiniteType_not_isADE_typeF4 :
    FiniteTypes.typeF4.IsFiniteType ∧ ¬ FiniteTypes.typeF4.IsADE :=
  CartanDatum.not_isADE_typeF4

/-- The irreducible notion: an indecomposable datum is of type `A`, `D`, `E` exactly when its
symmetrizers are `1` and its diagram is `A_n` with `n ≥ 1`, `D_n` with `n ≥ 4`, `E₆`, `E₇` or
`E₈`. -/
theorem isADE_iff_mem_list [Fintype I] (C : CartanDatum I) (hC : C.IsIndecomposable) :
    C.IsADE ↔ (∀ i, C.d i = 1) ∧
      ((∃ n, 1 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.A n) ∨
      (∃ n, 4 ≤ n ∧ ∃ e : Fin n ≃ I, C.cartan.submatrix e e = CartanMatrix.D n) ∨
      (∃ e : Fin 6 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₆) ∨
      (∃ e : Fin 7 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₇) ∨
      ∃ e : Fin 8 ≃ I, C.cartan.submatrix e e = CartanMatrix.E₈) :=
  isADE_iff_of_isIndecomposable hC

end QuantumGroup.CartanDatum.SimplyLacedSanity
