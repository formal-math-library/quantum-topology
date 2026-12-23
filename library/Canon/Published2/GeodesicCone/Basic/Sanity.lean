import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Published2.GeodesicCone.Basic

/-!
# Tests for straight simplices

The faces of a straight simplex are straight, isometries carry straight simplices to straight
simplices, and in a vector space they are the affine simplices.
-/

namespace Published2.GeodesicCone

open Topology

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

variable (γ : ∀ p : X, (ContinuousMap.const X p).Homotopy (.id X))

/-- The segment from the first vertex to a point of the opposite face goes to the chosen path. -/
theorem straightSimplex_join (x : Fin (n + 2) → X) (s : unitInterval)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex γ x (join (s, z)) = γ (x 0) (s, straightSimplex γ (Fin.tail x) z) := by
  rw [straightSimplex, ← ContinuousMap.comp_apply, isQuotientMap_join.lift_comp]
  rfl

private theorem map_succAbove_apply {m : ℕ} (i : Fin (m + 1)) (z : stdSimplex ℝ (Fin m))
    (j : Fin m) : stdSimplex.map i.succAbove z (i.succAbove j) = z j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Finset.filter_eq']

private theorem map_succAbove_self {m : ℕ} (i : Fin (m + 1)) (z : stdSimplex ℝ (Fin m)) :
    stdSimplex.map i.succAbove z i = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

private theorem join_one (z : stdSimplex ℝ (Fin (n + 1))) :
    join (1, z) = stdSimplex.map (Fin.succAbove 0) z := by
  refine stdSimplex.ext (funext (Fin.cases ?_ fun i => ?_))
  · rw [map_succAbove_self]
    exact sub_self 1
  · exact (one_mul (z i)).trans (map_succAbove_apply 0 z i).symm

private theorem join_succ (i : Fin (n + 2)) (s : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))) :
    join (s, stdSimplex.map i.succAbove z) = stdSimplex.map i.succ.succAbove (join (s, z)) := by
  refine stdSimplex.ext (funext (Fin.cases ?_ fun j => ?_))
  · exact (map_succAbove_apply i.succ (join (s, z)) 0).symm
  · change (s : ℝ) * stdSimplex.map i.succAbove z j = _
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · rw [map_succAbove_self, map_succAbove_self, mul_zero]
    · rw [map_succAbove_apply, ← Fin.succ_succAbove_succ, map_succAbove_apply]
      rfl

private theorem join_zero (z : stdSimplex ℝ (Fin (n + 1))) :
    join (0, z) = stdSimplex.vertex 0 := by
  refine stdSimplex.ext (funext (Fin.cases ?_ fun i => ?_))
  · rw [stdSimplex.vertex_coe, Pi.single_eq_same]
    exact sub_zero 1
  · rw [stdSimplex.vertex_coe, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact zero_mul (z i)

/-- The vertices of a straight simplex. -/
theorem straightSimplex_vertex (x : Fin (n + 1) → X) (i : Fin (n + 1)) :
    straightSimplex γ x (stdSimplex.vertex i) = x i := by
  induction n with
  | zero => exact congrArg x (Subsingleton.elim (α := Fin 1) _ _)
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [← join_zero (stdSimplex.vertex 0), straightSimplex_join]
      exact (γ _).apply_zero _
    | succ i =>
      have h : stdSimplex.vertex i.succ = join (1, stdSimplex.vertex (S := ℝ) i) := by
        rw [join_one, stdSimplex.map_vertex, Fin.zero_succAbove]
      rw [h, straightSimplex_join, ih]
      exact (γ _).apply_one _

/-- The faces of a straight simplex are the straight simplices on its vertices. -/
theorem straightSimplex_map_succAbove (x : Fin (n + 2) → X) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex γ x (stdSimplex.map i.succAbove z) = straightSimplex γ (x ∘ i.succAbove) z := by
  induction n with
  | zero =>
    rw [(inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim z (stdSimplex.vertex 0),
      stdSimplex.map_vertex, straightSimplex_vertex, straightSimplex_vertex]
    rfl
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [← join_one, straightSimplex_join]
      exact (γ _).apply_one _
    | succ i =>
      obtain ⟨⟨s, z⟩, rfl⟩ := isQuotientMap_join.surjective z
      have hx : Fin.tail (x ∘ i.succ.succAbove) = Fin.tail x ∘ i.succAbove :=
        funext fun j => congrArg x (Fin.succ_succAbove_succ i j)
      rw [← join_succ, straightSimplex_join, straightSimplex_join, ih, hx]
      rfl

/-- A map that carries the chosen paths to the chosen paths, such as an isometry with geodesics,
carries straight simplices to straight simplices. -/
theorem map_straightSimplex {Y : Type*} [TopologicalSpace Y]
    (δ : ∀ p : Y, (ContinuousMap.const Y p).Homotopy (.id Y)) (g : X → Y)
    (h : ∀ p s x, g (γ p (s, x)) = δ (g p) (s, g x)) (x : Fin (n + 1) → X)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    g (straightSimplex γ x t) = straightSimplex δ (g ∘ x) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨s, z⟩, rfl⟩ := isQuotientMap_join.surjective t
    rw [straightSimplex_join, straightSimplex_join, h, ih]
    rfl

/-- The straight segments from a point of a real vector space. -/
def segments {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] (p : E) : (ContinuousMap.const E p).Homotopy (.id E) where
  toFun y := (1 - y.1 : ℝ) • p + (y.1 : ℝ) • y.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- In a vector space the straight simplices are affine. -/
theorem straightSimplex_segments {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x : Fin (n + 1) → E)
    (t : stdSimplex ℝ (Fin (n + 1))) : straightSimplex segments x t = ∑ i, t i • x i := by
  induction n with
  | zero =>
    have h : t 0 = 1 := by simp
    rw [Fin.sum_univ_one, h, one_smul]
    rfl
  | succ n ih =>
    obtain ⟨⟨s, z⟩, rfl⟩ := isQuotientMap_join.surjective t
    rw [straightSimplex_join, ih, Fin.sum_univ_succ fun i => join (s, z) i • x i]
    change (1 - s : ℝ) • x 0 + (s : ℝ) • ∑ i, z i • x i.succ =
      (1 - s : ℝ) • x 0 + ∑ i, ((s : ℝ) * z i) • x i.succ
    simp only [Finset.smul_sum, mul_smul]

/-- With geodesics of hyperbolic space, a straight simplex lies in the simplex of the hyperboloid
model with the same vertices, which is their convex hull. -/
theorem straightSimplex_mem_range {m : ℕ}
    (γ : ∀ p : Hyperboloid.sheet m, (ContinuousMap.const _ p).Homotopy (.id _))
    (hγ : ∀ p s x, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      (γ p (s, x) : Fin (m + 1) → ℝ) = a • (p : Fin (m + 1) → ℝ) + b • (x : Fin (m + 1) → ℝ))
    (v : Fin (n + 1) → Hyperboloid.sheet m) (t : stdSimplex ℝ (Fin (n + 1))) :
    straightSimplex γ v t ∈ Set.range (Hyperboloid.straightSimplex v) := by
  obtain ⟨c, hc, h⟩ : ∃ c : Fin (n + 1) → ℝ, (∀ i, 0 ≤ c i) ∧
      (straightSimplex γ v t : Fin (m + 1) → ℝ) = ∑ i, c i • (v i : Fin (m + 1) → ℝ) := by
    induction n with
    | zero => exact ⟨1, fun _ => zero_le_one, by simp; rfl⟩
    | succ n ih =>
      obtain ⟨⟨s, z⟩, rfl⟩ := isQuotientMap_join.surjective t
      obtain ⟨c, hc, h⟩ := ih (Fin.tail v) z
      obtain ⟨a, b, ha, hb, h'⟩ := hγ (v 0) s (straightSimplex γ (Fin.tail v) z)
      refine ⟨Fin.cons a (b • c), Fin.cases ha fun i => mul_nonneg hb (hc i), ?_⟩
      rw [straightSimplex_join, h', h, Finset.smul_sum]
      simp only [← mul_smul]
      exact (Fin.sum_univ_succ fun i => (Fin.cons a (b • c) : Fin (n + 2) → ℝ) i •
        (v i : Fin (m + 1) → ℝ)).symm
  have hy := (straightSimplex γ v t).2.1
  have hC : 0 < ∑ i, c i := by
    refine (Finset.sum_nonneg fun i _ => hc i).lt_of_ne fun h0 => ?_
    have h1 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h0.symm i
      (Finset.mem_univ i)
    simp [h, h1] at hy
  let t' : stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun i => (∑ i, c i)⁻¹ * c i, fun i => mul_nonneg (inv_nonneg.2 hC.le) (hc i), by
      rw [← Finset.mul_sum, inv_mul_cancel₀ hC.ne']⟩
  have ht : ∑ i, t' i • (v i : Fin (m + 1) → ℝ) =
      (∑ i, c i)⁻¹ • (straightSimplex γ v t : Fin (m + 1) → ℝ) := by
    rw [h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  refine ⟨t', Subtype.ext ?_⟩
  change (√(-Hyperboloid.lorentzForm m (∑ i, t' i • (v i : Fin (m + 1) → ℝ))))⁻¹ •
    ∑ i, t' i • (v i : Fin (m + 1) → ℝ) = _
  rw [ht, QuadraticMap.map_smul, hy, smul_eq_mul, mul_neg_one, neg_neg,
    Real.sqrt_mul_self (inv_nonneg.2 hC.le), inv_inv, smul_inv_smul₀ hC.ne']

end Published2.GeodesicCone
