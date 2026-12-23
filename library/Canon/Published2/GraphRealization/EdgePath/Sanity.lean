/-
Tests for the path along an edge path of a graph.
-/
import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Lemmas.Links2.Graph.Examples
import Canon.Published2.GraphRealization.EdgePath
import Mathlib.Topology.Homotopy.Path

/-!
# Tests for the path along an edge path

* The path runs along the edge number `i` of `n` edges in the time from `i / n` to `(i + 1) / n`.
* The inverse edge path has the inverse path, and concatenation is concatenation up to homotopy.
-/

namespace Published2.Graph.EdgePathRealizationSanity

open Realization unitInterval

variable {V L : Type*} {Γ : LinkGraph V L} {x y z : V} {p q : List L}

/-- In the time from `i / n` to `(i + 1) / n` the path runs along the edge number `i`. -/
theorem toPath_extend_div (h : IsEdgePath Γ x p y) {i : ℕ} (hi : i < p.length) (s : I) :
    h.toPath.extend ((i + s) / p.length) = edgePoint Γ p[i] s := by
  have hn : (0 : ℝ) < p.length := Nat.cast_pos.2 (Nat.zero_lt_of_lt hi)
  have hi' : (i : ℝ) + 1 ≤ p.length := by exact_mod_cast hi
  rw [Path.extend_apply _ ⟨div_nonneg (add_nonneg i.cast_nonneg s.2.1) hn.le,
    (div_le_one hn).2 (by linarith [s.2.2])⟩, ← motion_add h hi s]
  exact congrArg (motion Γ x p) (mul_div_cancel₀ _ hn.ne')

/-- Every moment of the path is on one of the edges. -/
theorem exists_eq_div {n : ℕ} (hn : n ≠ 0) (t : I) : ∃ i < n, ∃ s : I, (t : ℝ) = (i + s) / n := by
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  obtain ⟨i, hi, h1, h2⟩ : ∃ i < n, (i : ℝ) ≤ n * t ∧ (n * t : ℝ) ≤ i + 1 := by
    have h := Nat.floor_le (mul_nonneg h0.le t.2.1)
    have h' := Nat.lt_floor_add_one (n * t : ℝ)
    have h'' : (n * t : ℝ) ≤ n := mul_le_of_le_one_right h0.le t.2.2
    rcases lt_or_ge ⌊(n * t : ℝ)⌋₊ n with hlt | hge
    · exact ⟨_, hlt, h, h'.le⟩
    · refine ⟨n - 1, Nat.sub_one_lt hn, ?_, ?_⟩ <;>
        rw [Nat.cast_pred (Nat.pos_of_ne_zero hn)] <;>
        linarith [(Nat.cast_le (α := ℝ)).2 hge]
  exact ⟨i, hi, ⟨n * t - i, by linarith, by linarith⟩, by
    rw [eq_div_iff h0.ne']
    simp
    ring⟩

/-- Example. Halfway along two edges of the triangle is the vertex between them. -/
theorem toPath_triangle :
    (show IsEdgePath triangle 0 [(0, true), (1, true)] 2 from ⟨rfl, rfl, rfl⟩).toPath.extend
      (1 / 2) = vertex triangle 1 := by
  have h : IsEdgePath triangle 0 [(0, true), (1, true)] 2 := ⟨rfl, rfl, rfl⟩
  refine (congrArg h.toPath.extend ?_).trans
    ((toPath_extend_div h (i := 1) one_lt_two 0).trans (edgePoint_zero (Γ := triangle) (1, true)))
  norm_num

/-- The path along an edge path of length zero is constant. -/
theorem toPath_nil (v : V) : (show IsEdgePath Γ v [] v from rfl).toPath = Path.refl (vertex Γ v) :=
  rfl

/-- **The inverse edge path has the inverse path.** -/
theorem toPath_inverse (h : IsEdgePath Γ x p y) : (h.inverse).toPath = h.toPath.symm := by
  ext t
  rcases eq_or_ne p [] with rfl | hp
  · obtain rfl : x = y := h
    rfl
  have hl : (inverse Γ p).length = p.length := by simp [inverse]
  have hn : p.length ≠ 0 := fun h => hp (List.length_eq_zero_iff.1 h)
  obtain ⟨i, hi, s, hs⟩ := exists_eq_div hn t
  have h1 := toPath_extend_div h.inverse (by rwa [hl]) s
  have h2 := toPath_extend_div h (i := p.length - 1 - i) (by omega) (σ s)
  rw [show ((i : ℝ) + s) / (inverse Γ p).length = t by rw [hl, hs], Path.extend_extends'] at h1
  have h3 : ((p.length - 1 - i : ℕ) + (σ s : ℝ)) / p.length = (σ t : ℝ) := by
    rw [coe_symm_eq, coe_symm_eq, hs, Nat.cast_sub (by omega), Nat.cast_pred (by omega)]
    field_simp
    ring
  rw [h3, Path.extend_extends'] at h2
  rw [h1, Path.symm_apply, Function.comp_apply, h2, ← edgePoint_reverse]
  simp [inverse, Γ.reverse_reverse]

/-- **Concatenation.**  The path along two edge paths is homotopic to the path along the first
followed by the path along the second. -/
theorem toPath_append (h₁ : IsEdgePath Γ x p y) (h₂ : IsEdgePath Γ y q z)
    (h : IsEdgePath Γ x (p ++ q) z) : h.toPath.Homotopic (h₁.toPath.trans h₂.toPath) := by
  let f : ℝ → ℝ := fun t =>
    if t ≤ 1 / 2 then p.length * (2 * t) else p.length + q.length * (2 * t - 1)
  have hf : Continuous f := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    rintro t rfl
    norm_num
  have hf1 : ∀ t : I, motion Γ x (p ++ q) (f t) = h₁.toPath.trans h₂.toPath t := by
    intro t
    rw [Path.trans_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos ht]
      simp only [f, if_pos ht]
      exact motion_append_left h₁ h₂ (mul_le_of_le_one_right p.length.cast_nonneg (by linarith))
    · rw [dif_neg ht]
      simp only [f, if_neg ht]
      rw [motion_append_right h₁ h₂ (by nlinarith [q.length.cast_nonneg (α := ℝ)])]
      exact congrArg (motion Γ y q) (add_sub_cancel_left _ _)
  refine ⟨{
    toFun st := motion Γ x (p ++ q) ((1 - st.1) * ((p ++ q).length * st.2) + st.1 * f st.2)
    continuous_toFun := (continuous_motion h).comp (by fun_prop)
    map_zero_left t := by simp [IsEdgePath.toPath]
    map_one_left t := by simp [hf1]
    prop' := ?_ }⟩
  rintro s t (rfl | rfl)
  · simp [f, motion_zero h]
  · have h1 : f 1 = (p ++ q).length := by
      norm_num [f, List.length_append]
    have h2 : (1 - s.1) * ((p ++ q).length * (1 : ℝ)) + s.1 * f 1 = (p ++ q).length := by
      rw [h1]
      ring
    exact ((congrArg (motion Γ x (p ++ q)) h2).trans (motion_length h)).trans h.toPath.target.symm

end Published2.Graph.EdgePathRealizationSanity
