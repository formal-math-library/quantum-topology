/-
Tests for sign vectors and their face order.
-/
import Canon.Lemmas.Links2.Arrangement.Cells
import Canon.Published2.Arrangement.SignVector
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for sign vectors

The sign vectors of the points of a line cut at two points, cells as convex sets, the face order and
its comparison with the closures of cells, and the number of faces of a sign vector.
-/

namespace Published2.Arrangement.Sanity

open Set Topology

variable {ι E : Type*}

/-! ### Sign vectors -/

/-- The functions `x` and `x - 1` on the real line. -/
noncomputable def line : Fin 2 → ℝ →ᵃ[ℝ] ℝ :=
  ![AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1]

/-- The points `0` and `1` cut the line into five cells. -/
theorem signVector_line :
    signVector line (-1) = ![-1, -1] ∧ signVector line 0 = ![0, -1] ∧
      signVector line (1 / 2) = ![1, -1] ∧ signVector line 1 = ![1, 0] ∧
      signVector line 2 = ![1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> norm_num [signVector, line]

section Module

variable [AddCommGroup E] [Module ℝ E] (f : ι → E →ᵃ[ℝ] ℝ)

/-- Two points have the same sign vector when every function is positive at both or at neither, and
negative at both or at neither. -/
theorem signVector_eq_iff (x y : E) :
    signVector f x = signVector f y ↔
      ∀ i, (0 < f i x ↔ 0 < f i y) ∧ (f i x < 0 ↔ f i y < 0) := by
  refine funext_iff.trans (forall_congr' fun i => ?_)
  simp only [signVector, ← sign_eq_one_iff (a := f i _), ← sign_eq_neg_one_iff (a := f i _)]
  generalize SignType.sign (f i x) = s
  generalize SignType.sign (f i y) = t
  revert s t
  decide

/-- An entry is zero exactly on the hyperplane. -/
theorem signVector_eq_zero_iff (x : E) (i : ι) : signVector f x i = 0 ↔ f i x = 0 :=
  sign_eq_zero_iff

/-- The opposite function has the opposite sign. -/
theorem signVector_neg (x : E) (i : ι) : signVector (-f) x i = -signVector f x i :=
  Left.sign_neg (f i x)

/-- The cells are convex. -/
theorem convex_cell (σ : ι → SignType) : Convex ℝ {x | signVector f x = σ} := by
  intro x hx y hy a b ha hb hab
  refine funext fun i => ?_
  have hxi : SignType.sign (f i x) = σ i := congrFun hx i
  have hyi : SignType.sign (f i y) = σ i := congrFun hy i
  have key : f i (a • x + b • y) = a * f i x + b * f i y := by
    simpa using Convex.combo_affine_apply (f := f i) (x := x) (y := y) hab
  rw [signVector, key]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hyi
  generalize σ i = s at hxi hyi
  cases s
  · have h₁ := sign_eq_zero_iff.1 hxi
    have h₂ := sign_eq_zero_iff.1 hyi
    simp [h₁, h₂]
  · have h₁ := sign_eq_neg_one_iff.1 hxi
    have h₂ := sign_eq_neg_one_iff.1 hyi
    exact sign_neg (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h₁)
      (mul_nonpos_of_nonneg_of_nonpos hb h₂.le))
  · have h₁ := sign_eq_one_iff.1 hxi
    have h₂ := sign_eq_one_iff.1 hyi
    exact sign_pos (add_pos_of_pos_of_nonneg (mul_pos ha h₁) (mul_nonneg hb h₂.le))

end Module

/-! ### The face order -/

/-- The face order is a partial order. -/
theorem isPartialOrder_isFace : IsPartialOrder (ι → SignType) IsFace where
  refl := IsFace.refl
  trans _ _ _ := IsFace.trans
  antisymm _ _ := IsFace.antisymm

/-- The zero vector, which belongs to the points on all hyperplanes, is a face of every other. -/
theorem isFace_zero (σ : ι → SignType) : IsFace 0 σ := fun _ h => absurd rfl h

/-- A sign vector without zeros is a face of itself alone. -/
theorem eq_of_isFace {σ τ : ι → SignType} (hσ : ∀ i, σ i ≠ 0) (h : IsFace σ τ) : σ = τ :=
  funext fun i => h i (hσ i)

/-- Opposite sides of a hyperplane are no faces of each other. -/
theorem not_isFace_opposite :
    ¬ IsFace ![(1 : SignType)] ![-1] ∧ ¬ IsFace ![(-1 : SignType)] ![1] := by
  simp [IsFace]

/-- The hyperplane is a face of both sides, and neither side is a face of the hyperplane. -/
theorem isFace_hyperplane :
    IsFace ![(0 : SignType)] ![1] ∧ IsFace ![(0 : SignType)] ![-1] ∧
      ¬ IsFace ![(1 : SignType)] ![0] ∧ ¬ IsFace ![(-1 : SignType)] ![0] := by
  simp [IsFace]

/-- A sign vector has two faces for each of its entries that is not zero, independently. -/
theorem ncard_isFace [Finite ι] (τ : ι → SignType) :
    {σ | IsFace σ τ}.ncard = 2 ^ {i | τ i ≠ 0}.ncard := by
  have himage : (fun (σ : ι → SignType) => {i | σ i ≠ 0}) '' {σ | IsFace σ τ} =
      𝒫 {i | τ i ≠ 0} := by
    classical
    ext s
    constructor
    · rintro ⟨σ, hσ, rfl⟩ i hi
      exact fun h => hi ((hσ i hi).trans h)
    · intro hs
      refine ⟨fun i => if i ∈ s then τ i else 0, fun i hi => ?_, ?_⟩
      · by_contra h
        exact hi (if_neg fun h' => h (if_pos h'))
      · ext i
        by_cases hi : i ∈ s
        · simpa [hi] using hs hi
        · simp [hi]
  rw [← ncard_powerset _ (toFinite _), ← himage, InjOn.ncard_image]
  intro σ hσ ρ hρ h
  funext i
  by_cases hi : σ i = 0
  · by_contra hne
    exact (h.superset (fun h₀ => hne (hi.trans h₀.symm) : i ∈ {i | ρ i ≠ 0})) hi
  · exact (hσ i hi).trans (hρ i (h.subset hi)).symm

/-- One cell is a face of another exactly when it lies in its closure. -/
theorem isFace_iff_mem_closure [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : ι → E →ᵃ[ℝ] ℝ} (hf : ∀ i, Continuous (f i))
    (x y : E) :
    IsFace (signVector f y) (signVector f x) ↔
      y ∈ closure {z | signVector f z = signVector f x} := by
  rw [← closedCell_eq_closure hf]
  rfl

end Published2.Arrangement.Sanity
