/-
Tests for the separation of parts of a link by a 2-sphere.
-/
import Canon.Knot.SplitLink
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Published2.SplittingSphere
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for splitting spheres
-/

namespace Published2.SplittingSphereSanity

open Metric Set SplittingSphere Topology
open scoped Manifold

/-- Property: the order of the two parts does not matter. -/
theorem areSeparated_comm {X : Type*} [TopologicalSpace X] {L A B : Set X} :
    AreSeparated L A B ↔ AreSeparated L B A := by
  have h : ∀ {A B : Set X}, AreSeparated L A B → AreSeparated L B A := fun ⟨c, hc, hL, h⟩ =>
    ⟨c, hc, hL, fun b hb a ha hba => h a ha b hb hba.symm⟩
  exact ⟨h, h⟩

/-- Non-example: two points of one component, or of any path connected part of the link, are not
separated by a sphere in the complement of the link. -/
theorem not_areSeparated_of_isPathConnected {X : Type*} [TopologicalSpace X] {L K : Set X}
    (hK : IsPathConnected K) (hKL : K ⊆ L) {a b : X} (ha : a ∈ K) (hb : b ∈ K) :
    ¬ AreSeparated L {a} {b} := by
  rintro ⟨c, -, hL, h⟩
  exact h a rfl b rfl ((hK.joinedIn a ha b hb).mono fun x hx hS =>
    disjoint_left.1 hL hS (hKL hx))

/-- Example: a round sphere that misses the link separates the part of the link inside it from the
part outside. -/
theorem areSeparated_of_dist {L A B : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hL : ∀ x ∈ L, dist x p ≠ r)
    (hA : ∀ x ∈ A, dist x p < r) (hB : ∀ x ∈ B, r < dist x p) : AreSeparated L A B := by
  obtain ⟨c, hc, hcx, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
    (EuclideanSpace ℝ (Fin 3))
  have hS : ∀ x, x ∈ range (fun y => p + r • c (y, 0)) ↔ dist x p = r := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      beta_reduce
      rw [hcx, Real.exp_zero, one_smul, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
    · intro hx
      refine ⟨⟨r⁻¹ • (x - p), ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, ← dist_eq_norm, hx, norm_inv,
          Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      · simp only [hcx, Real.exp_zero, one_smul, smul_inv_smul₀ hr.ne', add_sub_cancel]
  refine ⟨fun q => p + r • c q, ?_, ?_, fun a ha b hb hab => ?_⟩
  · exact ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p)).isOpenEmbedding.comp hc
  · exact disjoint_left.2 fun x hx hxL => hL x hxL ((hS x).1 hx)
  · obtain ⟨γ, hγ⟩ := hab
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := r)
      (γ.continuous.dist continuous_const : Continuous fun t => dist (γ t) p)
      ⟨0, by rw [γ.source]; exact (hA a ha).le⟩ ⟨1, by rw [γ.target]; exact (hB b hb).le⟩
    exact hγ t ((hS _).2 ht)

/-- Link: a split link has two components that are separated by a sphere, after an isotopy. -/
theorem exists_areSeparated_of_isSplitLink {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsSplitLink) :
    ∃ (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n), L.IsotopicB L' ∧
      AreSeparated (⋃ k, range (L' k)) (range (L' i)) (range (L' j)) := by
  obtain ⟨L', p, r, S, hL, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩ := h
  refine ⟨L', i, j, hL, areSeparated_of_dist (r := r) (p := p) ?_ ?_ ?_ ?_⟩
  · exact dist_nonneg.trans_lt (h1 i hi 0)
  · rintro x hx
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hx
    by_cases hk : k ∈ S
    · exact (h1 k hk t).ne
    · exact (h2 k hk t).ne'
  · rintro _ ⟨t, rfl⟩
    exact h1 i hi t
  · rintro _ ⟨t, rfl⟩
    exact h2 j hj t

end Published2.SplittingSphereSanity
