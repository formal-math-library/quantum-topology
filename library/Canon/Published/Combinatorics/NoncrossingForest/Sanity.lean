/-
Tests for noncrossing forests and trees.
-/
import Canon.Published.Combinatorics.NoncrossingForest
import Canon.Combinatorics.NoncrossingPartition
import Canon.Lemmas.FareySet.Circular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for noncrossing forests and trees

* Stars are noncrossing trees; the two diagonals of a quadrilateral form a forest that is not
  noncrossing; a triangle is not a forest; two points without an edge are a forest, not a tree.
* A noncrossing tree on `n` points has `n - 1` edges, and the connected components of a noncrossing
  forest form a noncrossing partition.
* The edges of a noncrossing forest, drawn as segments between the `n`-th roots of unity in the
  complex plane, meet at most at their ends, and this characterises noncrossing forests among the
  forests.
-/

namespace Published.Combinatorics

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Crossing of two edges, by the numbers of their ends. -/
theorem crosses_iff_lt {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    FareySet.Crosses s(a, b) s(c, d) ↔ a < c ∧ c < b ∧ b < d ∨ c < a ∧ a < d ∧ d < b := by
  simp only [FareySet.crosses_iff, Fin.sbtw_iff]
  omega

/-- A star, all of whose edges go out from one corner of the polygon, is a noncrossing tree. -/
theorem isNoncrossingTree_starGraph (r : Fin n) : IsNoncrossingTree (starGraph r) := by
  refine ⟨⟨isAcyclic_starGraph r, ?_⟩, connected_starGraph r⟩
  intro e he f hf
  induction e with | _ a b
  induction f with | _ c d
  rw [mem_edgeSet, starGraph_adj] at he hf
  simp only [FareySet.crosses_iff, Fin.sbtw_iff]
  omega

/-- A noncrossing tree on `n` points has `n - 1` edges. -/
theorem card_edgeSet_of_isNoncrossingTree (h : IsNoncrossingTree G) :
    Nat.card G.edgeSet + 1 = n := by
  have := (isTree_iff_connected_and_card.1 (⟨h.2, h.1.1⟩ : G.IsTree)).2
  simpa using this

/-- A path that leaves a set of vertices has an edge that leaves it. -/
theorem exists_adj_of_reachable {u v : Fin n} (h : G.Reachable u v) {S : Set (Fin n)} (hu : u ∈ S)
    (hv : v ∉ S) : ∃ x y, G.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ G.Reachable u x := by
  obtain ⟨p⟩ := h
  obtain ⟨e, he, h1, h2⟩ := p.exists_boundary_dart S hu hv
  exact ⟨e.fst, e.snd, e.adj, h1, h2,
    ⟨p.takeUntil e.fst (p.dart_fst_mem_support_of_mem_darts he)⟩⟩

/-- The connected components of a noncrossing forest are the blocks of a noncrossing partition. -/
theorem isNoncrossing_reachableSetoid (h : IsNoncrossingForest G) :
    G.reachableSetoid.IsNoncrossing := by
  intro a b c d hab hbc hcd hac hbd
  by_contra hne
  have hne : ¬ G.Reachable a b := hne
  have hac : G.Reachable a c := hac
  have hbd : G.Reachable b d := hbd
  obtain ⟨x, y, hxy, ⟨hx1, hx2⟩, hy, hcx⟩ := exists_adj_of_reachable hac.symm
    (S := {z | b < z ∧ z < d}) ⟨hbc, hcd⟩ (fun h => hab.not_gt h.1)
  have hax : G.Reachable a x := hac.trans hcx
  have hay : G.Reachable a y := hax.trans hxy.reachable
  have hyb : y ≠ b := fun e => hne (e ▸ hay)
  have hyd : y ≠ d := fun e => hne ((e ▸ hay).trans hbd.symm)
  have hy' : ¬ (b < y ∧ y < d) := hy
  have key : ∀ z w, G.Adj z w → G.Reachable b z → FareySet.Crosses s(x, y) s(z, w) → False :=
    fun z w hzw _ hc => h.2 _ hxy _ hzw hc
  have hne' : ∀ z, G.Reachable b z → z ≠ x ∧ z ≠ y := fun z hz =>
    ⟨fun e => hne (hax.trans (e ▸ hz.symm)), fun e => hne (hay.trans (e ▸ hz.symm))⟩
  obtain ⟨z, w, hzw, hz, hw, hbz⟩ := exists_adj_of_reachable hbd
    (S := {z | sbtw x z y ↔ sbtw x b y}) Iff.rfl (by
      simp only [Set.mem_ofPred_eq, Fin.sbtw_iff]
      omega)
  refine key z w hzw hbz ?_
  have hz1 := hne' z hbz
  have hw1 := hne' w (hbz.trans hzw.reachable)
  simp only [Set.mem_ofPred_eq, Fin.sbtw_iff] at hz hw
  simp only [FareySet.crosses_iff, Fin.sbtw_iff]
  omega

/-- The diagonals of a quadrilateral form a forest. -/
theorem isAcyclic_diagonals : (edge (0 : Fin 4) 2 ⊔ edge 1 3).IsAcyclic := by
  have h0 : (edge (0 : Fin 4) 2).IsAcyclic := by
    simpa using (isAcyclic_bot (V := Fin 4)).sup_edge_of_not_reachable (u := 0) (v := 2) (by
      rw [reachable_bot]
      decide)
  refine h0.sup_edge_of_not_reachable fun ⟨p⟩ => ?_
  cases p with
  | cons h _ => simp [edge_adj] at h

/-- The diagonals of a quadrilateral do not form a noncrossing forest, for they cross. -/
theorem not_isNoncrossingForest_diagonals :
    ¬ IsNoncrossingForest (edge (0 : Fin 4) 2 ⊔ edge 1 3) := by
  intro h
  refine h.2 s(0, 2) (by simp) s(1, 3) (by simp) ?_
  rw [crosses_iff_lt (by decide) (by decide)]
  decide

/-- A triangle is not a noncrossing forest, though no two of its sides cross. -/
theorem not_isNoncrossingForest_triangle : ¬ IsNoncrossingForest (⊤ : SimpleGraph (Fin 3)) :=
  fun h => h.1.cliqueFree le_rfl Finset.univ ⟨by simp [IsClique, Set.Pairwise], by simp⟩

/-- Two points without an edge are a noncrossing forest but not a noncrossing tree. -/
theorem isNoncrossingForest_two_points :
    IsNoncrossingForest (⊥ : SimpleGraph (Fin 2)) ∧ ¬ IsNoncrossingTree (⊥ : SimpleGraph (Fin 2)) :=
  ⟨⟨isAcyclic_bot, by simp⟩, fun h => by simpa using card_edgeSet_of_isNoncrossingTree h⟩

/-- Twice the signed area of a triangle with corners on the unit circle. -/
theorem signedArea_circle (α β γ : ℝ) :
    (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have h : Real.sin ((γ - β) / 2) = Real.sin ((γ + α) / 2) * Real.cos ((β + α) / 2) -
      Real.cos ((γ + α) / 2) * Real.sin ((β + α) / 2) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  rw [Real.cos_sub_cos, Real.cos_sub_cos, Real.sin_sub_sin, Real.sin_sub_sin, h]
  ring

/-- Two segments of the plane meet when the ends of each lie strictly on different sides of the
other. -/
theorem openSegment_inter_nonempty {a b c d : ℂ}
    (h1 : (b - a).re * (c - a).im - (b - a).im * (c - a).re < 0)
    (h2 : 0 < (b - a).re * (d - a).im - (b - a).im * (d - a).re)
    (h3 : 0 < (d - c).re * (a - c).im - (d - c).im * (a - c).re)
    (h4 : (d - c).re * (b - c).im - (d - c).im * (b - c).re < 0) :
    ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  rw [Set.not_disjoint_iff_nonempty_inter]
  set p := (b - a).re * (c - a).im - (b - a).im * (c - a).re with hp
  set q := (b - a).re * (d - a).im - (b - a).im * (d - a).re with hq
  set r := (d - c).re * (a - c).im - (d - c).im * (a - c).re with hr
  set s := (d - c).re * (b - c).im - (d - c).im * (b - c).re with hs
  have e : q - p = r - s := by
    simp only [hp, hq, hr, hs, Complex.sub_re, Complex.sub_im]
    ring
  have hqp : 0 < q - p := by linarith
  refine ⟨(-s / (q - p)) • a + (r / (q - p)) • b,
    ⟨-s / (q - p), r / (q - p), div_pos (by linarith) hqp, div_pos h3 hqp, ?_, rfl⟩,
    ⟨q / (q - p), -p / (q - p), div_pos h2 hqp, div_pos (by linarith) hqp, ?_, ?_⟩⟩
  · rw [← add_div, e, neg_add_eq_sub, div_self (by linarith)]
  · rw [← add_div, ← sub_eq_add_neg, div_self hqp.ne']
  · apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp
      simp only [hp, hq, hr, hs, Complex.sub_re, Complex.sub_im]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp
      simp only [hp, hq, hr, hs, Complex.sub_re, Complex.sub_im]
      ring

/-- Two segments of the plane do not meet when one lies on one side of the other, and not along
it. -/
theorem disjoint_openSegment_of_nonneg {a b c d : ℂ}
    (h1 : 0 ≤ (b - a).re * (c - a).im - (b - a).im * (c - a).re)
    (h2 : 0 ≤ (b - a).re * (d - a).im - (b - a).im * (d - a).re)
    (h3 : (b - a).re * (c - a).im - (b - a).im * (c - a).re ≠ 0 ∨
      (b - a).re * (d - a).im - (b - a).im * (d - a).re ≠ 0) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  rw [Set.disjoint_left]
  rintro x ⟨s, t, hs, ht, hst, rfl⟩ ⟨s', t', hs', ht', hst', h⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im] at hre him
  set p := (b - a).re * (c - a).im - (b - a).im * (c - a).re with hp
  set q := (b - a).re * (d - a).im - (b - a).im * (d - a).re with hq
  have key : s' * p + t' * q = 0 := by
    obtain rfl : s = 1 - t := by linarith
    obtain rfl : s' = 1 - t' := by linarith
    simp only [hp, hq, Complex.sub_re, Complex.sub_im]
    linear_combination (b.re - a.re) * him - (b.im - a.im) * hre
  have hp0 : p = 0 := by nlinarith [mul_nonneg hs'.le h1, mul_nonneg ht'.le h2]
  have hq0 : q = 0 := by nlinarith [mul_nonneg hs'.le h1, mul_nonneg ht'.le h2]
  exact h3.elim (· hp0) (· hq0)

/-- Twice the signed area of a triangle whose corners are roots of unity is positive when they are
numbered in increasing order. -/
theorem signedArea_pos {ζ : Fin n → ℂ}
    (hζ : ∀ k : Fin n, ζ k = Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)) {a b c : Fin n}
    (hab : a < b) (hbc : b < c) :
    0 < (ζ b - ζ a).re * (ζ c - ζ a).im - (ζ b - ζ a).im * (ζ c - ζ a).re := by
  have pos {a b : Fin n} (h : a < b) :
      0 < Real.sin ((2 * Real.pi * b / n - 2 * Real.pi * a / n) / 2) := by
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt b.2
    have h1 : (a : ℝ) < b := by exact_mod_cast h
    have h2 : (b : ℝ) < n := by exact_mod_cast b.2
    have h3 : ((b : ℝ) - a) / n < 1 := by
      rw [div_lt_one hn]
      linarith [(Nat.cast_nonneg (a : ℕ) : (0 : ℝ) ≤ (a : ℕ))]
    rw [show (2 * Real.pi * b / n - 2 * Real.pi * a / n) / 2 = Real.pi * ((b - a) / n) by ring]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (div_pos (by linarith) hn))
      (by nlinarith [Real.pi_pos])
  simp only [hζ, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, signedArea_circle]
  exact mul_pos (mul_pos (mul_pos four_pos (pos hab)) (pos hbc)) (pos (hab.trans hbc))

/-- Two different segments between roots of unity cross, as pairs of numbers, exactly when they meet
in an inner point. -/
theorem crosses_iff_not_disjoint {ζ : Fin n → ℂ}
    (hζ : ∀ k : Fin n, ζ k = Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I)) {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (hne : a ≠ c ∨ b ≠ d) :
    FareySet.Crosses s(a, b) s(c, d) ↔
      ¬ Disjoint (openSegment ℝ (ζ a) (ζ b)) (openSegment ℝ (ζ c) (ζ d)) := by
  let σ (a b c : Fin n) : ℝ := (ζ b - ζ a).re * (ζ c - ζ a).im - (ζ b - ζ a).im * (ζ c - ζ a).re
  have pos {a b c : Fin n} (hab : a < b) (hbc : b < c) : 0 < σ a b c := signedArea_pos hζ hab hbc
  have rot (a b c : Fin n) : σ b c a = σ a b c := by
    simp only [σ, Complex.sub_re, Complex.sub_im]
    ring
  have swap (a b c : Fin n) : σ a c b = -σ a b c := by
    simp only [σ, Complex.sub_re, Complex.sub_im]
    ring
  have left (a b : Fin n) : σ a b a = 0 := by simp [σ]
  have right (a b : Fin n) : σ a b b = 0 := by
    simp only [σ]
    ring
  have out {a b c : Fin n} (hab : a < b) (h : c < a ∨ b < c) : 0 < σ a b c := by
    rcases h with h | h
    · exact (rot c a b).symm ▸ pos h hab
    · exact pos hab h
  have within {a b c : Fin n} (h : a < c) (h' : c < b) : σ a b c < 0 := by
    have := pos h h'
    rw [swap]
    linarith
  rw [crosses_iff_lt hab hcd]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact openSegment_inter_nonempty (within h1 h2) (out hab (.inr h3)) (out hcd (.inl h1))
        (within h2 h3)
    · rw [disjoint_comm]
      exact openSegment_inter_nonempty (within h1 h2) (out hcd (.inr h3)) (out hab (.inl h1))
        (within h2 h3)
  · contrapose!
    intro h
    by_cases hin : a ≤ c ∧ d ≤ b
    · have e (x : Fin n) : σ b a x = -σ a b x := by
        simp only [σ, Complex.sub_re, Complex.sub_im]
        ring
      have h1 : c = a ∨ σ a b c < 0 := hin.1.eq_or_lt.imp Eq.symm (within · (by omega))
      have h2 : d = b ∨ σ a b d < 0 := hin.2.eq_or_lt.imp id (within (by omega))
      rw [openSegment_symm]
      refine disjoint_openSegment_of_nonneg (?_ : 0 ≤ σ b a c) (?_ : 0 ≤ σ b a d)
        (?_ : σ b a c ≠ 0 ∨ σ b a d ≠ 0)
      · rw [e]
        rcases h1 with rfl | h1
        exacts [by rw [left, neg_zero], by linarith]
      · rw [e]
        rcases h2 with rfl | h2
        exacts [by rw [right, neg_zero], by linarith]
      · rw [e, e, neg_ne_zero, neg_ne_zero]
        exact hne.imp (fun h => (h1.resolve_left h.symm).ne) fun h => (h2.resolve_left h.symm).ne
    · have h1 : (c = a ∨ c = b) ∨ 0 < σ a b c := by
        rcases (by omega : (c = a ∨ c = b) ∨ c < a ∨ b < c) with h | h
        exacts [.inl h, .inr (out hab h)]
      have h2 : (d = a ∨ d = b) ∨ 0 < σ a b d := by
        rcases (by omega : (d = a ∨ d = b) ∨ d < a ∨ b < d) with h | h
        exacts [.inl h, .inr (out hab h)]
      refine disjoint_openSegment_of_nonneg (?_ : 0 ≤ σ a b c) (?_ : 0 ≤ σ a b d)
        (?_ : σ a b c ≠ 0 ∨ σ a b d ≠ 0)
      · rcases h1 with (rfl | rfl) | h1
        exacts [(left _ _).ge, (right _ _).ge, h1.le]
      · rcases h2 with (rfl | rfl) | h2
        exacts [(left _ _).ge, (right _ _).ge, h2.le]
      · by_contra! h0
        have h1 := h1.resolve_right h0.1.not_gt
        have h2 := h2.resolve_right h0.2.not_gt
        omega

/-- A forest on the `n`-th roots of unity is noncrossing exactly when its edges, drawn as segments,
are disjoint but for their ends. -/
theorem isNoncrossingForest_iff_disjoint {ζ : Fin n → ℂ}
    (hζ : ∀ k : Fin n, ζ k = Complex.exp ((2 * Real.pi * k / n : ℝ) * Complex.I))
    (hG : G.IsAcyclic) :
    IsNoncrossingForest G ↔ ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (ζ a) (ζ b)) (openSegment ℝ (ζ c) (ζ d)) := by
  have key (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d)) :
      FareySet.Crosses s(a, b) s(c, d) ↔
        ¬ Disjoint (openSegment ℝ (ζ a) (ζ b)) (openSegment ℝ (ζ c) (ζ d)) := by
    wlog h : a < b generalizing a b
    · rw [Sym2.eq_swap, openSegment_symm]
      exact this b a hab.symm (by rwa [Sym2.eq_swap]) (by omega)
    wlog h' : c < d generalizing c d
    · rw [Sym2.eq_swap (a := c), openSegment_symm ℝ (ζ c)]
      exact this d c hcd.symm (by rwa [Sym2.eq_swap (a := d)]) (by omega)
    refine crosses_iff_not_disjoint hζ h h' ?_
    by_contra! e
    exact hne (by rw [e.1, e.2])
  constructor
  · intro h a b c d hab hcd hne
    by_contra hd
    exact h.2 _ hab _ hcd ((key a b c d hab.ne hcd.ne hne).2 hd)
  · refine fun h => ⟨hG, fun e he f hf hc => ?_⟩
    induction e with | _ a b
    induction f with | _ c d
    have hne : s(a, b) ≠ s(c, d) := fun e => by
      rw [e, FareySet.crosses_iff] at hc
      simp only [Fin.sbtw_iff] at hc
      omega
    exact (key a b c d (G.ne_of_adj he) (G.ne_of_adj hf) hne).1 hc (h a b c d he hf hne)

end Published.Combinatorics
