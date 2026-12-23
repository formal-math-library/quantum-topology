import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.Links2.SuThree.QuantumDimension
import Canon.Published2.PrincipalGraphPair.Perron
import Canon.Published2.SuThree.GraphPair

/-!
# Tests for the pair of principal graphs of `su(3)`

At level `4` the even vertices `(3, 0)` and `(0, 3)`, whose dimension is that of the representation
`(1, 0)`, are dual to each other.
-/

namespace Published2.SuThree.GraphPairSanity

open Published2.PointedGraph Real

/-- Value. At level `4` two of the five even vertices are exchanged. -/
theorem dual_graphPair_four : let P := graphPair 4
    P.dual (.inl ⟨(0, 0), by decide⟩) = .inl ⟨(0, 0), by decide⟩ ∧
      P.dual (.inl ⟨(1, 1), by decide⟩) = .inl ⟨(1, 1), by decide⟩ ∧
      P.dual (.inl ⟨(2, 2), by decide⟩) = .inl ⟨(2, 2), by decide⟩ ∧
      P.dual (.inl ⟨(3, 0), by decide⟩) = .inl ⟨(0, 3), by decide⟩ ∧
      P.dual (.inl ⟨(1, 0), by decide⟩) = .inr ⟨(1, 0), by decide⟩ := by
  decide

/-- Property. There are equally many paths either way around the square of the four graphs. -/
theorem isAssociative_graphPair_four : (graphPair 4).IsAssociative := by
  rw [PrincipalGraphPair.isAssociative_iff]
  decide +kernel

/-- Value. The depth of an even vertex. -/
theorem three_mul_depth (k : ℕ) (l : Vertex k) (hl : l ∈ evenVertices (principalGraph k)) :
    3 * depth (principalGraph k) l =
      (2 * max (l.1.1.val + 2 * l.1.2.val) (2 * l.1.1.val + l.1.2.val) : ℕ) := by
  have h := isLevel_principalGraph k
  rw [h.mem_evenVertices, even_level_iff] at hl
  rw [h.depth_eq, level]
  norm_cast
  omega

/-- Property. With the quantum dimensions as weights the four graphs satisfy the Perron–Frobenius
condition for `[3]`, the quantum dimension of the representation `(1, 0)`. -/
theorem isPerronFrobenius_perronFourGraphs {k : ℕ} (hk : 0 < k) :
    (graphPair k).perronFourGraphs.IsPerronFrobenius
      (1 + 2 * cos (2 * (π / (k + 3)))) (1 + 2 * cos (2 * (π / (k + 3)))) := by
  have hd (l : Vertex k) : perronVector (principalGraph k) (isLevel_principalGraph k).isConnected l =
      sineProduct k l.1.1.val l.1.2.val / (sin (π / (k + 3)) ^ 2 * sin (2 * (π / (k + 3)))) := by
    rw [perronVector_principalGraph, sineProduct, ← add_mul]
    push_cast
    ring_nf
  have h (l : Vertex k) : ∑ m, ((principalGraph k).adj l m : ℝ) *
      perronVector (principalGraph k) (isLevel_principalGraph k).isConnected m =
        (1 + 2 * cos (2 * (π / (k + 3)))) *
          perronVector (principalGraph k) (isLevel_principalGraph k).isConnected l := by
    simp only [hd, ← mul_div_assoc, ← Finset.sum_div, sum_adj_mul_sineProduct]
  have hc (l : Vertex k) :
      perronVector (principalGraph k) (isLevel_principalGraph k).isConnected (conjugate l) =
        perronVector (principalGraph k) (isLevel_principalGraph k).isConnected l := by
    by_cases hl : (l.1.1.val + 2 * l.1.2.val) % 3 = 0
    · simp only [perronVector_principalGraph, conjugate, hl, dite_true, Prod.fst_swap, Prod.snd_swap]
      ring_nf
    · simp [conjugate, hl]
  refine (graphPair k).isPerronFrobenius_fourGraphs _ ?_ ?_ h h
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : 2 * (π / (k + 3)) ≤ π / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith [pi_pos]
    linarith [cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, show 0 ≤ π / (k + 3) by positivity], h4⟩]
  · rintro (l | l) <;> by_cases hl : Even (level l) <;> simp [graphPair, hl, hc]

/-- Value. At level `4` the two vertices that are exchanged have the dimension of `(1, 0)`. -/
theorem upperWeight_four : (graphPair 4).perronFourGraphs.upperWeight ⟨(3, 0), by decide⟩ =
    1 + 2 * cos (2 * π / 7) := by
  refine (perronVector_principalGraph (k := 4) ⟨(3, 0), by decide⟩).trans ?_
  have h1 : 0 < sin (π / 7) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h2 : 0 < sin (2 * (π / 7)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h4 : sin (4 * (π / 7)) = sin (3 * (π / 7)) := by rw [← sin_pi_sub]; congr 1; ring
  have h5 : sin (5 * (π / 7)) = sin (2 * (π / 7)) := by rw [← sin_pi_sub]; congr 1; ring
  have h7 : ((4 : ℕ) : ℝ) + 3 = 7 := by norm_num
  have h3 : ((3 : Fin 5).val : ℝ) = 3 := by norm_num
  rw [h7]
  simp only [h3, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, add_zero]
  rw [show (3 : ℝ) + 1 = 4 by norm_num, show (3 : ℝ) + 2 = 5 by norm_num, h4, h5, sin_three_mul,
    mul_div_assoc 2 π, cos_two_mul, cos_sq']
  generalize sin (2 * (π / 7)) = x at h2 ⊢
  generalize sin (π / 7) = y at h1 ⊢
  field_simp
  ring

end Published2.SuThree.GraphPairSanity
