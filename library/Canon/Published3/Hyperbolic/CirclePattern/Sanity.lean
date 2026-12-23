/-
Tests for orthogonal circle patterns.
-/
import Canon.Lemmas.Links3.Hyperbolic.PlaneProduct
import Canon.Published3.Hyperbolic.CirclePattern
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.InformationTheory.Hamming

/-!
# Orthogonal circle patterns: tests

Two circles of the plane form a pattern with one edge if they are orthogonal, and one without edges
if their discs are disjoint or tangent. The planes of the faces of the regular ideal octahedron form
a pattern with the graph of the cube. Two circles with two further ones across both of them are
tangent. Four circles are never orthogonal to each other.
-/

namespace Published3.Hyperbolic

open OrientedPlane

/-- Two circles form a pattern with one edge if and only if they are orthogonal, as for the sides of
a right-angled triangle. -/
theorem isCirclePattern_top_iff (c : Fin 2 → ℂ) (r : Fin 2 → {r : ℝ // 0 < r}) :
    IsCirclePattern ⊤ (fun i => hemispherePlane (c i) (r i)) ↔
      (r 0 : ℝ) ^ 2 + (r 1 : ℝ) ^ 2 = dist (c 0) (c 1) ^ 2 := by
  have key : (hemispherePlane (c 0) (r 0)).lorentzProduct (hemispherePlane (c 1) (r 1)) = 0 ↔
      (r 0 : ℝ) ^ 2 + (r 1 : ℝ) ^ 2 = dist (c 0) (c 1) ^ 2 := by
    have h0 := (r 0).2.ne'
    have h1 := (r 1).2.ne'
    rw [lorentzProduct_hemispherePlane, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero,
      Complex.normSq_eq_norm_sq, dist_eq_norm]
  rw [← key]
  refine ⟨fun h => h.orthogonal (by simp), fun h => ⟨fun v w hvw => ?_, fun v w hvw hn => ?_⟩⟩
  · match v, w with
    | 0, 0 => simp at hvw
    | 0, 1 => exact h
    | 1, 0 => exact (lorentzProduct_comm _ _).trans h
    | 1, 1 => simp at hvw
  · exact absurd ((SimpleGraph.top_adj v w).2 hvw) hn

/-- Two circles form a pattern without edges if and only if their discs are disjoint or tangent. -/
theorem isCirclePattern_bot_iff (c : Fin 2 → ℂ) (r : Fin 2 → {r : ℝ // 0 < r}) :
    IsCirclePattern ⊥ (fun i => hemispherePlane (c i) (r i)) ↔
      (r 0 : ℝ) + r 1 ≤ dist (c 0) (c 1) := by
  have h0 := (r 0).2
  have h1 := (r 1).2
  have key : (hemispherePlane (c 0) (r 0)).lorentzProduct (hemispherePlane (c 1) (r 1)) ≤ -1 ↔
      (r 0 : ℝ) + r 1 ≤ dist (c 0) (c 1) := by
    rw [lorentzProduct_hemispherePlane, div_le_iff₀ (by positivity), Complex.normSq_eq_norm_sq,
      ← dist_eq_norm, ← sq_le_sq₀ (by positivity) dist_nonneg]
    constructor <;> intro h <;> linarith
  rw [← key]
  refine ⟨fun h => lorentzProduct_le_neg_one (h.disjoint (by decide) (by simp)),
    fun h => ⟨fun v w hvw => absurd hvw (by simp), fun v w hvw _ => ?_⟩⟩
  -- the circles have a common point outside them
  have ho : ∀ i, 0 < (hemispherePlane (c i) (r i)).side (.mk 0 (r 0 + r 1) (by positivity)) := by
    intro i
    rw [side_hemispherePlane]
    refine div_pos ?_ (mul_pos (mul_pos two_pos (r i).2) (Hyperbolic.UpperHalfSpace.t_pos _))
    change 0 < Complex.normSq (0 - c i) + ((r 0 : ℝ) + r 1) ^ 2 - (r i : ℝ) ^ 2
    have := Complex.normSq_nonneg (0 - c i)
    match i with
    | 0 => nlinarith
    | 1 => nlinarith
  match v, w with
  | 0, 0 => exact absurd rfl hvw
  | 0, 1 => exact side_pos_or_side_pos h (ho 0) (ho 1)
  | 1, 0 => exact side_pos_or_side_pos ((lorentzProduct_comm _ _).trans_le h) (ho 1) (ho 0)
  | 1, 1 => exact absurd rfl hvw

/-- The planes of the eight faces of the regular ideal octahedron are a pattern: a face is
orthogonal to its three neighbours, and tangent to the faces that it meets in one vertex. -/
theorem exists_octahedron : ∃ P : (Fin 3 → ℤˣ) → OrientedPlane,
    IsCirclePattern (.fromRel fun s t => hammingDist s t = 1) P ∧
      ∀ s t, hammingDist s t = 2 → (P s).lorentzProduct (P t) = -1 := by
  have hc : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt two_pos.le]
  have hs : ∀ e : ℤˣ, ((e : ℤ) : ℝ) ^ 2 = 1 := fun e => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
  let P (s : Fin 3 → ℤˣ) : OrientedPlane :=
    { a := (√2)⁻¹ * (1 - (s 2 : ℤ))
      b := ⟨(√2)⁻¹ * (s 0 : ℤ), (√2)⁻¹ * (s 1 : ℤ)⟩
      d := (√2)⁻¹ * (1 + (s 2 : ℤ))
      normSq_sub_mul := by
        rw [Complex.normSq_mk]
        linear_combination ((s 0 : ℤ) ^ 2 + (s 1 : ℤ) ^ 2 + (s 2 : ℤ) ^ 2 - 1 : ℝ) * hc +
          (1 / 2 : ℝ) * (hs (s 0) + hs (s 1) + hs (s 2)) }
  have hsum : ∀ s t : Fin 3 → ℤˣ, (s 0 * t 0 + s 1 * t 1 + s 2 * t 2 : ℤ) =
      3 - 2 * hammingDist s t := by decide
  have hP : ∀ s t, (P s).lorentzProduct (P t) = 1 - hammingDist s t := fun s t => by
    have h := congrArg (Int.cast : ℤ → ℝ) (hsum s t)
    push_cast at h
    simp only [lorentzProduct, P, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination
      ((s 0 : ℤ) * (t 0 : ℤ) + (s 1 : ℤ) * (t 1 : ℤ) + (s 2 : ℤ) * (t 2 : ℤ) - 1 : ℝ) * hc + h / 2
  have ho : ∀ s, 0 < (P s).side (.mk 0 1 one_pos) := fun s => by
    change 0 < ((√2)⁻¹ * (1 - (s 2 : ℤ)) * (Complex.normSq 0 + 1 ^ 2) +
      2 * ((starRingEnd ℂ) (P s).b * 0).re + (√2)⁻¹ * (1 + (s 2 : ℤ))) / (2 * 1)
    rw [map_zero, mul_zero, Complex.zero_re]
    ring_nf
    positivity
  refine ⟨P, ⟨fun s t hst => ?_, fun s t hne hst => ?_⟩, fun s t hst => ?_⟩
  · rw [SimpleGraph.fromRel_adj, hammingDist_comm t, or_self] at hst
    rw [hP, hst.2, Nat.cast_one, sub_self]
  · refine side_pos_or_side_pos ?_ (ho s) (ho t)
    rw [SimpleGraph.fromRel_adj, hammingDist_comm t, or_self, not_and] at hst
    have h2 : 2 ≤ hammingDist s t := by
      have := hammingDist_pos.2 hne
      have := hst hne
      omega
    have h2' : (2 : ℝ) ≤ hammingDist s t := by exact_mod_cast h2
    rw [hP]
    linarith
  · rw [hP, hst]
    norm_num

/-- In a pattern of four circles, each of them orthogonal to the next, the opposite ones are
tangent. -/
theorem lorentzProduct_of_cycleGraph (P : Fin 4 → OrientedPlane)
    (h : IsCirclePattern (SimpleGraph.cycleGraph 4) P) : (P 0).lorentzProduct (P 2) = -1 :=
  lorentzProduct_eq_neg_one (v := P 1) (v' := P 3) (h.orthogonal (by decide))
    (h.orthogonal (by decide)) (h.orthogonal (by decide)) (h.orthogonal (by decide))
    (h.disjoint (by decide) (by decide)) (h.disjoint (by decide) (by decide))

/-- No four circles are orthogonal to each other. -/
theorem not_isCirclePattern_top_four (P : Fin 4 → OrientedPlane) : ¬ IsCirclePattern ⊤ P := by
  intro h
  -- the Gram matrix of the normal vectors is the identity, but its determinant is negative
  let N : Matrix (Fin 4) (Fin 4) ℝ := .of fun i =>
    ![(P i).b.re, (P i).b.im, ((P i).a - (P i).d) / 2, ((P i).a + (P i).d) / 2]
  let J : Matrix (Fin 4) (Fin 4) ℝ := .diagonal ![1, 1, 1, -1]
  have hN : N * J * N.transpose = 1 := by
    ext i j
    have hij : (N * J * N.transpose) i j = (P i).lorentzProduct (P j) := by
      simp [N, J, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four, lorentzProduct]
      ring
    rw [hij, Matrix.one_apply]
    split_ifs with hji
    · subst hji
      have := (P i).normSq_sub_mul
      simp only [Complex.normSq_apply] at this
      simp only [lorentzProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    · exact h.orthogonal ((SimpleGraph.top_adj i j).2 hji)
  have hdet := congrArg Matrix.det hN
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, Matrix.det_diagonal]
    at hdet
  simp only [Fin.prod_univ_four, Matrix.cons_val] at hdet
  nlinarith [sq_nonneg N.det]

end Published3.Hyperbolic
