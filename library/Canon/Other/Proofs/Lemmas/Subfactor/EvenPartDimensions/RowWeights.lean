import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.RowLevelGraph

/-!
# Weights of minimal projections and of vertices

An idempotent with scalar corner has the trace of a minimal projection, and the scaled trace of
a minimal projection of a row is the weight of its vertex. On the principal graph these weights
form an eigenvector of the adjacency matrix.

## Main results

* `Canon.Subfactor.exists_isMinimalProjection_of_scalar_corner`
* `Canon.Subfactor.IsRowData.pow_mul_re_trace_eq_vertexWeight`
* `Canon.Subfactor.IsRowData.tsum_mult_vertexWeight`
-/

noncomputable section

open scoped ComplexOrder
open Finset

namespace Canon.Subfactor

universe u

/-- A non-zero idempotent with scalar corner has the range projection of a minimal projection:
they absorb each other. -/
theorem exists_isMinimalProjection_of_scalar_corner {B : Type u} [Ring B] [StarRing B]
    [Algebra ℂ B] [FiniteDimensional ℂ B] [StarModule ℂ B] {φ : B →ₗ[ℂ] ℂ}
    (hφ : ∀ x, x ≠ 0 → 0 < φ (star x * x)) {P : B} (hP : P * P = P) (h0 : P ≠ 0)
    (hc : ∀ x, ∃ c : ℂ, P * x * P = c • P) :
    ∃ e, IsMinimalProjection e ∧ e * P = P ∧ P * e = e := by
  obtain ⟨e, ⟨b, hb⟩, he, hfix⟩ := exists_isStarProjection_mem hφ
    (LinearMap.range (LinearMap.mulLeft ℂ P)) (by
      rintro _ ⟨a, rfl⟩ a'
      exact ⟨a * a', by simp [mul_assoc]⟩)
  simp only [LinearMap.mulLeft_apply] at hb
  have heP : e * P = P := hfix P ⟨1, by simp⟩
  have hPe : P * e = e := by rw [← hb, ← mul_assoc, hP]
  refine ⟨e, ⟨he, fun h => h0 (by rw [← heP, h, zero_mul]), fun q hq hqe => ?_⟩, heP, hPe⟩
  have heq : e * q = q := (mul_eq_right_iff_mul_eq_left he hq).2 hqe
  obtain ⟨c, hc⟩ := hc q
  have hPq : P * q = q := by rw [← heq, ← mul_assoc, hPe]
  rw [hPq] at hc
  have hqc : q = c • e := by
    have := congrArg (· * e) hc
    simp only [smul_mul_assoc, hPe, mul_assoc, hqe] at this
    exact this
  have he0 : e ≠ 0 := fun h => h0 (by rw [← heP, h, zero_mul])
  have h2 := hq.isIdempotentElem.eq
  rw [hqc, smul_mul_smul_comm, he.isIdempotentElem.eq] at h2
  have h3 : c * c = c := smul_left_injective ℂ he0 h2
  rcases eq_or_ne c 0 with rfl | hc0
  · exact Or.inl (by rw [hqc, zero_smul])
  · exact Or.inr (by rw [hqc, mul_left_cancel₀ hc0 (h3.trans (mul_one c).symm), one_smul])

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}
  [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]

namespace IsRowData

variable (h : IsRowData e ι φ τ) {δ : ℝ}

include h

/-- The scaled trace of a minimal projection is the weight of its vertex. -/
theorem pow_mul_re_trace_eq_vertexWeight (hδ : δ ^ 2 * τ = 1) :
    ∀ (k : ℕ) (q : A k) (hq : IsMinimalProjection q),
      δ ^ k * (φ k q).re = vertexWeight (e := e) δ φ h.trace_mul_comm
        (h.foldVertex k q hq).1 (h.foldVertex k q hq).2
  | 0, q, hq => rfl
  | 1, q, hq => rfl
  | k + 2, q, hq => by
    by_cases hI : q ∈ basicIdeal e (k + 2)
    · obtain ⟨hr, v, hv, hv'⟩ := (h.exists_equivalent_reflect hq hI).choose_spec
      rw [foldVertex, dif_pos hI, ← pow_mul_re_trace_eq_vertexWeight hδ k _ hr,
        h.trace_eq_of_partialIsometry hv hv', h.markov, h.trace_map, Complex.re_ofReal_mul]
      linear_combination δ ^ k *
        (φ k (h.exists_equivalent_reflect hq hI).choose).re * hδ
    · rw [h.foldVertex_new hq hI]
      rfl

/-- The weights of the vertices form an eigenvector of the principal graph. -/
theorem tsum_mult_vertexWeight (hδ : δ ^ 2 * τ = 1) (h₀ : IsMinimalProjection (1 : A 0))
    (x : (principalPart e ι h₀).V) :
    ∑' y, ((principalPart e ι h₀).mult x y : ℝ) *
        vertexWeight (e := e) δ φ h.trace_mul_comm y.1 y.2 =
      δ * vertexWeight (e := e) δ φ h.trace_mul_comm x.1 x.2 := by
  classical
  have := h.finite_vertices
  let _ : ∀ k, Fintype (Quotient (equivalenceSetoid e k)) := fun k => Fintype.ofFinite _
  have hup : ∀ k p q, upEdges e ι ⟨k, p⟩ ⟨k + 1, q⟩ + upEdges e ι ⟨k + 1, q⟩ ⟨k, p⟩ =
      edgeCount e ι k p q := fun k p q => by
    simp [upEdges, show ¬ k = k + 1 + 1 by omega]
  have hrestrict : ∀ (s : Finset ℕ) (x : (principalPart e ι h₀).V),
      (∀ j, j ∉ s → j ≠ x.1 + 1 ∧ x.1 ≠ j + 1) →
      ∑' y, ((principalPart e ι h₀).mult x y : ℝ) *
          vertexWeight (e := e) δ φ h.trace_mul_comm y.1 y.2 =
        ∑ j ∈ s, ∑ a, ((upEdges e ι x ⟨j, a⟩ + upEdges e ι ⟨j, a⟩ x : ℕ) : ℝ) *
          vertexWeight (e := e) δ φ h.trace_mul_comm j a := fun s x hs => by
    rw [← Finset.sum_sigma s (fun _ => univ) fun y : (Σ k, Quotient (equivalenceSetoid e k)) =>
      ((upEdges e ι x y + upEdges e ι y x : ℕ) : ℝ) *
        vertexWeight (e := e) δ φ h.trace_mul_comm y.1 y.2]
    refine tsum_eq_sum (α := ℝ) fun y hy => ?_
    obtain ⟨h1, h2⟩ := hs y.1 fun hm => hy (Finset.mem_sigma.2 ⟨hm, mem_univ _⟩)
    show ((upEdges e ι x y + upEdges e ι y x : ℕ) : ℝ) * _ = 0
    rw [show upEdges e ι x y + upEdges e ι y x = 0 by unfold upEdges; rw [dif_neg h1, dif_neg h2],
      Nat.cast_zero, zero_mul]
  match x with
  | ⟨0, p⟩ =>
    refine (hrestrict {1} ⟨0, p⟩ fun j hj => ⟨fun h1 => hj (by simpa using h1),
      show ¬0 = j + 1 by omega⟩).trans ?_
    dsimp only
    rw [sum_singleton, h.delta_mul_vertexWeight_zero φ h.trace_pos h.trace_mul_comm h.trace_map p]
    exact sum_congr rfl fun q _ => by rw [hup]
  | ⟨k + 1, p⟩ =>
    refine (hrestrict {k, k + 2} ⟨k + 1, p⟩ fun j hj => by
      simp only [mem_insert, mem_singleton, not_or] at hj
      exact ⟨hj.2, show ¬k + 1 = j + 1 by omega⟩).trans ?_
    dsimp only
    rw [sum_pair (by omega), h.delta_mul_vertexWeight_succ φ h.trace_pos h.trace_mul_comm
      h.trace_map (fun k r => by rw [h.markov, h.trace_map]) hδ k p]
    congr 1 <;> refine sum_congr rfl fun q _ => ?_
    · rw [add_comm (upEdges _ _ _ _), hup]
    · rw [hup]

end IsRowData

end Canon.Subfactor

end
