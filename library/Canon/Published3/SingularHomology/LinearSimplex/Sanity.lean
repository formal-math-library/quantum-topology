/-
Tests for linear singular simplices.
-/
import Canon.Published3.SingularHomology.LinearSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Tests for linear singular simplices

The simplex `[v₀, …, v_m]` sends the vertices of the standard simplex to the points `vᵢ`, in their
order, and respects convex combinations (`linearSimplex_vertex`, `linearSimplex_combo`), and no
other map does (`eq_linearSimplex`).  Its image is the convex hull of the points
(`range_linearSimplex`), its faces are the linear simplices on the remaining points
(`linearSimplex_face`), and it is injective exactly when the points are affinely independent
(`injective_linearSimplex_iff`).
-/

namespace Published3.LinearSimplexSanity

open Set Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {S : Set E} {m : ℕ} {v : Fin (m + 1) → E}
  (h : convexHull ℝ (range v) ⊆ S)

/-- The vertices of the standard simplex go to the given points. -/
theorem linearSimplex_vertex (i : Fin (m + 1)) :
    (linearSimplex v h (stdSimplex.vertex i) : E) = v i := by
  simp [linearSimplex, SingularSimplex.affine_apply, Pi.single_apply]

/-- Convex combinations go to convex combinations. -/
theorem linearSimplex_combo (t u w : stdSimplex ℝ (Fin (m + 1))) (a b : ℝ)
    (hw : ∀ i, w i = a * t i + b * u i) :
    (linearSimplex v h w : E) = a • (linearSimplex v h t : E) + b • (linearSimplex v h u : E) := by
  simp [linearSimplex, SingularSimplex.affine_apply, hw, add_smul, mul_smul, sum_add_distrib,
    smul_sum]

/-- A map from the standard simplex that respects convex combinations and sends the vertices to the
points `vᵢ` is the linear simplex. -/
theorem eq_linearSimplex (f : C(stdSimplex ℝ (Fin (m + 1)), S))
    (hf : ∀ (t u w : stdSimplex ℝ (Fin (m + 1))) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∀ i, w i = a * t i + b * u i) → (f w : E) = a • (f t : E) + b • (f u : E))
    (hv : ∀ i, (f (stdSimplex.vertex i) : E) = v i) : f = linearSimplex v h := by
  have key : stdSimplex ℝ (Fin (m + 1)) ⊆
      {x | ∃ hx : x ∈ stdSimplex ℝ (Fin (m + 1)), f ⟨x, hx⟩ = linearSimplex v h ⟨x, hx⟩} := by
    refine (convexHull_rangle_single_eq_stdSimplex ℝ (Fin (m + 1))).symm.subset.trans
      (convexHull_min ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨single_mem_stdSimplex ℝ i, Subtype.ext ((hv i).trans (linearSimplex_vertex h i).symm)⟩
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
      have hw := convex_stdSimplex ℝ _ hx hy ha hb hab
      refine ⟨hw, Subtype.ext ?_⟩
      rw [hf ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hw⟩ a b ha hb hab fun i => rfl, hx', hy',
        ← linearSimplex_combo h ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, hw⟩ a b fun i => rfl]
  exact ContinuousMap.ext fun t => (key t.2).2

/-- The image is the convex hull of the vertices. -/
theorem range_linearSimplex :
    range (fun t => (linearSimplex v h t : E)) = convexHull ℝ (range v) := by
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    exact (linearSimplex (S := convexHull ℝ (range v)) v subset_rfl t).2
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, linearSimplex_vertex h i⟩
  · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ a b ha hb hab
    exact ⟨⟨_, convex_stdSimplex ℝ _ t.2 u.2 ha hb hab⟩,
      linearSimplex_combo h t u _ a b fun i => rfl⟩

/-- The face opposite to the vertex `i` is the linear simplex on the other vertices. -/
theorem linearSimplex_face {v : Fin (m + 2) → E} (h : convexHull ℝ (range v) ⊆ S)
    (i : Fin (m + 2)) (t : stdSimplex ℝ (Fin (m + 1))) :
    linearSimplex v h (stdSimplex.map i.succAbove t) =
      linearSimplex (v ∘ i.succAbove) ((convexHull_mono (range_comp_subset_range _ _)).trans h) t :=
  Subtype.ext (SingularSimplex.affine_map v _ t)

/-- The linear simplex is injective exactly when its vertices are affinely independent. -/
theorem injective_linearSimplex_iff :
    Function.Injective (linearSimplex v h) ↔ AffineIndependent ℝ v := by
  have hc (w : Fin (m + 1) → ℝ) (hw : ∑ i, w i = 1) :
      univ.affineCombination ℝ v w = ∑ i, w i • v i :=
    affineCombination_eq_linear_combination _ _ _ hw
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  constructor
  · intro hi w₁ w₂ h₁ h₂ he
    rw [hc _ h₁, hc _ h₂] at he
    -- a small multiple of `w₁ - w₂`, added to the barycentre, stays in the simplex
    obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε * |w₁ i - w₂ i| ≤ (m + 1 : ℝ)⁻¹ := by
      have hm : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
      have hs : (0 : ℝ) ≤ ∑ i, |w₁ i - w₂ i| := sum_nonneg fun _ _ => abs_nonneg _
      refine ⟨(m + 1 : ℝ)⁻¹ / (1 + ∑ i, |w₁ i - w₂ i|), by positivity, fun i => ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ hm.le
      linarith [single_le_sum (f := fun i => |w₁ i - w₂ i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)]
    have hmem : (fun i => (m + 1 : ℝ)⁻¹ + ε * (w₁ i - w₂ i)) ∈ stdSimplex ℝ (Fin (m + 1)) := by
      refine ⟨fun i => ?_, ?_⟩
      · have := neg_abs_le (ε * (w₁ i - w₂ i))
        rw [abs_mul, abs_of_pos hε] at this
        linarith [hle i]
      · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h₁, h₂]
        simp [show (m + 1 : ℝ) ≠ 0 by positivity]
    have := hi (a₁ := ⟨_, hmem⟩) (a₂ := stdSimplex.barycenter) (Subtype.ext ?_)
    · funext i
      have h3 := congrFun (congrArg Subtype.val this) i
      simpa [hε.ne', sub_eq_zero] using h3
    · show ∑ i, ((m + 1 : ℝ)⁻¹ + ε * (w₁ i - w₂ i)) • v i =
        ∑ i, (stdSimplex.barycenter (𝕜 := ℝ)).val i • v i
      simp [add_smul, sum_add_distrib, mul_smul, sub_smul, ← smul_sum, he]
  · intro hi t u htu
    exact Subtype.ext (hi _ _ t.2.2 u.2.2 (by
      rw [hc _ t.2.2, hc _ u.2.2]
      exact congrArg Subtype.val htu))

/-- Example.  The segment `[1, 3]` of the real line, as a singular simplex of the half-line of the
positive numbers: it runs from `1` to `3`, and its midpoint is `2`. -/
theorem linearSimplex_segment (h : convexHull ℝ (range ![(1 : ℝ), 3]) ⊆ Ioi 0) :
    (linearSimplex ![(1 : ℝ), 3] h (stdSimplex.vertex 0) : ℝ) = 1 ∧
      (linearSimplex ![(1 : ℝ), 3] h (stdSimplex.vertex 1) : ℝ) = 3 ∧
      (linearSimplex ![(1 : ℝ), 3] h stdSimplex.barycenter : ℝ) = 2 := by
  refine ⟨linearSimplex_vertex h 0, linearSimplex_vertex h 1, ?_⟩
  show ∑ i, (stdSimplex.barycenter (𝕜 := ℝ)).val i • ![(1 : ℝ), 3] i = 2
  norm_num [Fin.sum_univ_two]

/-- Non-example.  With equal vertices the simplex is constant, and so not injective. -/
theorem not_injective_linearSimplex (p : E)
    (h : convexHull ℝ (range fun _ : Fin 2 => p) ⊆ S) :
    ¬ Function.Injective (linearSimplex (fun _ : Fin 2 => p) h) := by
  intro hi
  have h1 := hi (a₁ := stdSimplex.vertex 0) (a₂ := stdSimplex.vertex 1)
    (Subtype.ext ((linearSimplex_vertex h 0).trans (linearSimplex_vertex h 1).symm))
  exact absurd (stdSimplex.vertex_injective h1) (by decide)

end Published3.LinearSimplexSanity
