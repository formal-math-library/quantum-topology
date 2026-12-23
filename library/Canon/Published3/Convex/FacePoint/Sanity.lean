/-
Tests of the points inside the faces of one dimension, `Published3.facePoints`.
-/
import Canon.Lemmas.Links3.Convex.FacePoint
import Canon.Published3.Convex.FacePoint
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Published3

open Set Module Topology

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The points inside the faces of dimension zero are the exposed points. -/
theorem facePoints_zero (P : Set E) : facePoints P 0 = P.exposedPoints ℝ := by
  ext x
  rw [mem_exposedPoints_iff_exposed_singleton]
  constructor
  · rintro ⟨F, ⟨-, hF, h0⟩, hx⟩
    rw [Nat.cast_zero, rank_zero_iff, Submodule.subsingleton_iff_eq_bot,
      vectorSpan_eq_bot_iff_subsingleton] at h0
    rwa [h0.eq_singleton_of_mem (intrinsicInterior_subset hx)] at hF
  · exact fun h => ⟨{x}, ⟨singleton_nonempty x, h, by simp⟩, by simp⟩

/-- A convex set is the face of the functional `0` of itself. -/
theorem intrinsicInterior_subset_facePoints (P : Set E) {k : ℕ}
    (hk : Module.rank ℝ (vectorSpan ℝ P) = k) : intrinsicInterior ℝ P ⊆ facePoints P k :=
  fun x hx => ⟨P, ⟨⟨x, intrinsicInterior_subset hx⟩, IsExposed.refl P, hk⟩, hx⟩

end

section Polyhedron

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- A point of a polyhedron at which exactly one defining inequality is an equality is inside a
facet. -/
theorem mem_facePoints_of_one_equality {ι : Type*} [Finite ι] {a : ι → Dual ℝ E} {c : ι → ℝ}
    {x : E} {i : ι} (ha : a i ≠ 0) (hi : a i x = c i) (hj : ∀ j ≠ i, a j x < c j) (k : ℕ) :
    x ∈ facePoints {y | ∀ j, a j y ≤ c j} k ↔ k + 1 = finrank ℝ E := by
  rw [Links.mem_facePoints_iff (T := {a i}), Finset.coe_singleton, finrank_span_singleton ha,
    add_comm]
  · intro j
    by_cases h : j = i
    · exact (h ▸ hi).le
    · exact (hj j h).le
  · intro b hb y hy
    rw [Finset.mem_singleton.1 hb, hi]
    exact hy i
  · have : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → a j y < c j := Filter.eventually_all.2 fun j => by
      by_cases h : j = i
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · filter_upwards [(a j).continuous_of_finiteDimensional.continuousAt.eventually_lt
          continuousAt_const (hj j h)] with y hy _ using hy
    filter_upwards [this] with y hy h j
    by_cases hji : j = i
    · rw [hji, ← hi]
      exact h _ (Finset.mem_singleton_self _)
    · exact (hy j hji).le

end Polyhedron

/-- The faces of the unit cube: a point is inside a face of dimension `k` when exactly `k` of its
coordinates are neither `0` nor `1`. -/
theorem mem_facePoints_cube {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (k : ℕ) :
    x ∈ facePoints (Icc (0 : Fin n → ℝ) 1) k ↔ Fintype.card {i // x i ≠ 0 ∧ x i ≠ 1} = k := by
  classical
  let p : Fin n → Dual ℝ (Fin n → ℝ) := fun i => LinearMap.proj i
  have hV := (LinearMap.iInfKerProjEquiv ℝ (fun _ : Fin n => ℝ) (I := {i | x i ≠ 0 ∧ x i ≠ 1})
    (J := {i | x i ≠ 0 ∧ x i ≠ 1}ᶜ) disjoint_compl_right (by simp)).finrank_eq
  rw [finrank_fintype_fun_eq_card] at hV
  rw [Links.mem_facePoints_iff_finrank (T := (Finset.univ.filter fun i => x i = 0).image (-p) ∪
    (Finset.univ.filter fun i => x i = 1).image p) hx ?_ ?_ ?_, hV]
  · rfl
  · intro a ha y hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at ha
    rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · simpa [p, hi] using hy.1 i
    · simpa [p, hi] using hy.2 i
  · have h : ∀ᶠ y in 𝓝 x, ∀ i, (x i ≠ 0 → 0 < y i) ∧ (x i ≠ 1 → y i < 1) := by
      refine Filter.eventually_all.2 fun i => ?_
      have hc := (continuous_apply (A := fun _ => ℝ) i).continuousAt (x := x)
      refine Filter.Eventually.and ?_ ?_
      · by_cases h : x i = 0
        · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
        · filter_upwards [continuousAt_const.eventually_lt hc
            (lt_of_le_of_ne (hx.1 i) (Ne.symm h))] with y hy _ using hy
      · by_cases h : x i = 1
        · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
        · filter_upwards [hc.eventually_lt continuousAt_const
            (lt_of_le_of_ne (hx.2 i) h)] with y hy _ using hy
    filter_upwards [h] with y hy hT
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases h0 : x i = 0
      · have := hT (-p i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [h0])))
        simpa [p, h0] using this
      · exact ((hy i).1 h0).le
    · by_cases h1 : x i = 1
      · have := hT (p i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [h1])))
        simpa [p, h1] using this
      · exact ((hy i).2 h1).le
  · intro v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply, mem_compl_iff,
      mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro h a (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · simpa [p] using h i (by simp [hi])
      · simpa [p] using h i (by simp [hi])
    · intro h i hi
      by_cases h0 : x i = 0
      · simpa [p] using h (-p i) (Or.inl ⟨i, h0, rfl⟩)
      · exact h (p i) (Or.inr ⟨i, not_not.1 fun h1 => hi ⟨h0, h1⟩, rfl⟩)

end Published3
