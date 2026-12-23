/-
Tests of strict angle structures.
-/
import Canon.SpineCalculus.AngleStructure
import Canon.KnotResurgence.ThreeDIndex
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Lemmas.KnotResurgence.IndexStructureExamples

/-!
# Tests: strict angle structures

* Every structure comes from values at the three pairs of opposite edges, or quadrilateral types,
  with sum `π` in each tetrahedron and `2π` around each edge counted with multiplicity.
* The figure-eight triangulation has the regular angles and unequal ones; its taut angles, angles
  with wrong sums in the tetrahedra, and angles moved to other pairs are refused.
* The doubled tetrahedron has no strict angle structure.
* Consequences: as many edges as tetrahedra, no edge of valence below three, an index structure.
* For ordered triangulations these are the fully balanced shapes.
-/

noncomputable section

open Finset TuraevViro Real

namespace SpineCalculus.AngleStructureSanity

open GluedTetrahedra IdealExamples

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-! ### Values at the pairs of opposite edges -/

/-- The angles on the edges of the tetrahedra given by values at the pairs of opposite edges. -/
def ofPairs (a : T.Tet → Fin 3 → ℝ) (t : T.Tet) (s : TetEdge) : ℝ :=
  a t s.parameterIndex

/-- An edge from each pair of opposite edges. -/
def pairEdge (j : Fin 3) : TetEdge :=
  ⟨{0, j.succ}, card_pair (Fin.succ_ne_zero j).symm⟩

theorem parameterIndex_pairEdge : ∀ j, (pairEdge j).parameterIndex = j := by
  decide +kernel

/-- The three edges at a vertex carry the three values once each. -/
theorem sum_vertex (f : Fin 3 → ℝ) (a : Fin 4) :
    ∑ s : TetEdge with a ∈ s.1, f s.parameterIndex = ∑ j, f j := by
  have h : ∀ a : Fin 4, (univ.filter fun s : TetEdge => a ∈ s.1).image TetEdge.parameterIndex =
      univ ∧ Set.InjOn TetEdge.parameterIndex ↑(univ.filter fun s : TetEdge => a ∈ s.1) := by
    unfold Set.InjOn
    decide +kernel
  rw [← (h a).1, sum_image (h a).2]

open Classical in
/-- The sum over the edges of tetrahedra in an edge is the sum weighted by the incidences. -/
theorem sum_ofPairs (a : T.Tet → Fin 3 → ℝ) (e : T.Edge) :
    ∑ t, ∑ s : TetEdge with T.edge t s = e, ofPairs a t s =
      ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * a t j := by
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_fiberwise _ TetEdge.parameterIndex]
  refine sum_congr rfl fun j _ => ?_
  rw [filter_filter, sum_congr rfl fun s hs => by rw [ofPairs, (mem_filter.1 hs).2.2], sum_const,
    nsmul_eq_mul]
  rfl

/-- Values at the pairs give a strict angle structure exactly when they lie in `(0, π)`, have sum
`π` in each tetrahedron, and have weighted sum `2π` around each edge. -/
theorem exists_angle_eq_ofPairs (a : T.Tet → Fin 3 → ℝ) :
    (∃ S : StrictAngleStructure T, S.angle = ofPairs a) ↔
      (∀ t j, 0 < a t j ∧ a t j < π) ∧ (∀ t, ∑ j, a t j = π) ∧
        ∀ e : T.Edge, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * a t j = 2 * π := by
  classical
  constructor
  · rintro ⟨⟨α, h, -, hv, he⟩, rfl⟩
    refine ⟨fun t j => ?_, fun t => ?_, fun e => ?_⟩
    · simpa [ofPairs, parameterIndex_pairEdge] using h t (pairEdge j)
    · exact (sum_vertex (a t) 0).symm.trans (hv t 0)
    · rw [← sum_ofPairs]
      convert he e
  · rintro ⟨h, hs, he⟩
    have hopp : ∀ s s' : TetEdge, Disjoint s.1 s'.1 → s.parameterIndex = s'.parameterIndex := by
      decide +kernel
    refine ⟨⟨ofPairs a, fun t s => h t _, fun t s s' d => congrArg (a t) (hopp s s' d),
      fun t v => (sum_vertex (a t) v).trans (hs t), fun e => ?_⟩, rfl⟩
    rw [← he e, ← sum_ofPairs]

/-- Every strict angle structure is given by values at the pairs of opposite edges. -/
theorem eq_ofPairs (S : StrictAngleStructure T) :
    S.angle = ofPairs fun t j => S.angle t (pairEdge j) := by
  have hrep : ∀ s : TetEdge,
      s = pairEdge s.parameterIndex ∨ Disjoint s.1 (pairEdge s.parameterIndex).1 := by
    decide +kernel
  funext t s
  rcases hrep s with e | e
  · exact congrArg _ e
  · exact S.angle_opposite t _ _ e

/-- The values at the pairs of a strict angle structure satisfy the three conditions. -/
theorem pairs_of_strictAngleStructure (S : StrictAngleStructure T) :
    (∀ t j, 0 < S.angle t (pairEdge j) ∧ S.angle t (pairEdge j) < π) ∧
      (∀ t, ∑ j, S.angle t (pairEdge j) = π) ∧
      ∀ e : T.Edge, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * S.angle t (pairEdge j) = 2 * π :=
  (exists_angle_eq_ofPairs _).1 ⟨S, eq_ofPairs S⟩

/-! ### Examples and non-examples -/

/-- Angles of the figure-eight triangulation: `a` in the first tetrahedron, `b` in the second. -/
def figureEightAngles (a b : Fin 3 → ℝ) : figureEight.Tet → TetEdge → ℝ :=
  ofPairs (T := figureEight) fun t : Bool => if t then b else a

/-- The gluing equations of the figure-eight triangulation in the six angles. -/
theorem figureEight_iff (a b : Fin 3 → ℝ) :
    (∃ S : StrictAngleStructure figureEight,
      S.angle = figureEightAngles a b) ↔
      ((∀ j, (0 < a j ∧ a j < π) ∧ 0 < b j ∧ b j < π) ∧
        (a 0 + a 1 + a 2 = π ∧ b 0 + b 1 + b 2 = π) ∧
        2 * a 0 + a 1 + (b 0 + 2 * b 2) = 2 * π ∧ a 1 + 2 * a 2 + (b 0 + 2 * b 1) = 2 * π) := by
  have h2 : ∀ x y z : ℕ, (![x, y, z] : Fin 3 → ℕ) 2 = z := fun _ _ _ => rfl
  rw [figureEightAngles, exists_angle_eq_ofPairs]
  constructor
  · rintro ⟨h, hs, he⟩
    refine ⟨fun j => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using h false j
    · simpa using h true j
    · simpa [Fin.sum_univ_three] using hs false
    · simpa [Fin.sum_univ_three] using hs true
    · have := he (figureEight.edge false ⟨{0, 1}, rfl⟩)
      erw [Fintype.sum_bool] at this
      simp [edgeCount_edges_figureEight, Fin.sum_univ_three, h2] at this
      linarith
    · have := he (figureEight.edge false ⟨{0, 2}, rfl⟩)
      erw [Fintype.sum_bool] at this
      simp [edgeCount_edges_figureEight, Fin.sum_univ_three, h2] at this
      linarith
  · rintro ⟨h, ⟨ha, hb⟩, h0, h1⟩
    refine ⟨fun t j => ?_, fun t => ?_, fun e => ?_⟩
    · cases t
      · simpa using (h j).1
      · simpa using (h j).2
    · cases t <;> simpa [Fin.sum_univ_three]
    · rcases edge_cases e with rfl | rfl <;>
        erw [Fintype.sum_bool] <;>
        simp [edgeCount_edges_figureEight, Fin.sum_univ_three, h2] <;> linarith

/-- The regular ideal tetrahedra: every angle is `π / 3`. -/
theorem exists_regular :
    ∃ S : StrictAngleStructure figureEight, S.angle = fun _ _ => π / 3 := by
  have := pi_pos
  have h : figureEightAngles (fun _ => π / 3) (fun _ => π / 3) = fun _ _ => π / 3 := by
    funext t s
    cases t <;> rfl
  rw [← h, figureEight_iff]
  exact ⟨fun _ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    ⟨by ring, by ring⟩, by ring, by ring⟩

/-- Unequal angles: `π/2, π/4, π/4` and `π/4, π/2, π/4`. -/
theorem exists_unequal :
    (∃ S : StrictAngleStructure figureEight,
      S.angle = figureEightAngles ![π / 2, π / 4, π / 4] ![π / 4, π / 2, π / 4]) := by
  have := pi_pos
  rw [figureEight_iff]
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  · simp; constructor <;> constructor <;> ring

/-- The same angles moved one pair on break the equations around the edges. -/
theorem not_exists_shifted :
    ¬ (∃ S : StrictAngleStructure figureEight,
      S.angle = figureEightAngles ![π / 4, π / 4, π / 2] ![π / 2, π / 4, π / 4]) := by
  rw [figureEight_iff]
  rintro ⟨-, -, h, -⟩
  have := pi_pos
  simp at h
  linarith

/-- Angles with the right sums around the edges but not in the tetrahedra. -/
theorem not_exists_tetSums :
    ¬ (∃ S : StrictAngleStructure figureEight,
      S.angle = figureEightAngles (fun _ => π / 4) fun _ => 5 * π / 12) := by
  rw [figureEight_iff]
  rintro ⟨-, ⟨h, -⟩, -⟩
  have := pi_pos
  linarith

/-- The taut angles `0, π, 0` and `π, 0, 0` satisfy all the equations but are not strict. -/
theorem not_exists_taut :
    (∀ t : Bool, ∑ j, (if t then ![π, 0, 0] else ![0, π, 0]) j = π) ∧
      (∀ e : figureEight.Edge, ∑ t : Bool, ∑ j,
        (figureEight.edgeCount e t j : ℝ) * (if t then ![π, 0, 0] else ![0, π, 0]) j = 2 * π) ∧
      ¬ (∃ S : StrictAngleStructure figureEight,
      S.angle = figureEightAngles ![0, π, 0] ![π, 0, 0]) := by
  have h2 : ∀ x y z : ℕ, (![x, y, z] : Fin 3 → ℕ) 2 = z := fun _ _ _ => rfl
  refine ⟨fun t => by cases t <;> simp [Fin.sum_univ_three], fun e => ?_, ?_⟩
  · rcases edge_cases e with rfl | rfl <;>
      simp [edgeCount_edges_figureEight, Fin.sum_univ_three, h2] <;> ring
  · rw [figureEight_iff]
    rintro ⟨h, -⟩
    simpa using (h 0).1.1

/-- Around every edge of the doubled tetrahedron two equal angles would make `2π`. -/
theorem isEmpty_doubled :
    IsEmpty (StrictAngleStructure doubled) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨-, hs, he⟩ := pairs_of_strictAngleStructure S
  have h0 := he (doubled.edge false ⟨{0, 1}, rfl⟩)
  have h1 := he (doubled.edge false ⟨{0, 2}, rfl⟩)
  have h2 := he (doubled.edge false ⟨{0, 3}, rfl⟩)
  have a := hs false
  have b := hs true
  simp +decide [edgeCount_edges_doubled, TetEdge.parameterIndex, Fin.sum_univ_three]
    at a b h0 h1 h2
  linarith [pi_pos]

/-! ### Consequences -/

/-- There are as many edges as tetrahedra. -/
theorem card_edge_eq_card_tet (S : StrictAngleStructure T) :
    Fintype.card T.Edge = Fintype.card T.Tet := by
  have h := pairs_of_strictAngleStructure S
  obtain ⟨-, hs, he⟩ := h
  have h2 : ∀ t j, ∑ e, (T.edgeCount e t j : ℝ) = 2 := fun t j => by
    exact_mod_cast T.sum_edgeCount t j
  have key : ∑ e : T.Edge, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * S.angle t (pairEdge j) =
      (Fintype.card T.Tet : ℝ) * (2 * π) := by
    rw [sum_comm, sum_congr rfl fun t _ => sum_comm]
    simp [← sum_mul, h2, ← mul_sum, hs]
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at key
  exact_mod_cast mul_right_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero) key

/-- At least three angles meet at every edge. -/
theorem three_le_valence (S : StrictAngleStructure T) (e : T.Edge) :
    3 ≤ ∑ t, ∑ j, T.edgeCount e t j := by
  have h := pairs_of_strictAngleStructure S
  obtain ⟨ht, -, he⟩ := h
  by_contra hlt
  have hb : (∑ t, ∑ j, (T.edgeCount e t j : ℝ)) ≤ 2 := by
    exact_mod_cast Nat.le_of_lt_succ (not_le.1 hlt)
  have hsum : ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (π - S.angle t (pairEdge j)) ≤ 0 := by
    have := he e
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    nlinarith [pi_pos]
  have hzero : ∀ t j, (T.edgeCount e t j : ℝ) = 0 := by
    intro t j
    have hpos : ∀ t j, 0 ≤ (T.edgeCount e t j : ℝ) * (π - S.angle t (pairEdge j)) := fun t j =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(ht t j).2])
    have h1 := single_le_sum (fun j _ => hpos t j) (mem_univ j)
    have h3 := single_le_sum
      (f := fun t => ∑ j, (T.edgeCount e t j : ℝ) * (π - S.angle t (pairEdge j)))
      (fun t _ => sum_nonneg fun j _ => hpos t j) (mem_univ t)
    rcases mul_eq_zero.1 (le_antisymm (h1.trans (h3.trans hsum)) (hpos t j)) with r | r
    · exact r
    · linarith [(ht t j).2]
  have := he e
  simp [hzero] at this

/-- A strict angle structure, in units of `π`, is an index structure. -/
theorem hasIndexStructure (S : StrictAngleStructure T) :
    T.HasIndexStructure := by
  have h := pairs_of_strictAngleStructure S
  exact fun Q =>
    ⟨fun t j => S.angle t (pairEdge j) / π, fun t => by rw [← sum_div, h.2.1, div_self pi_ne_zero],
      fun e => by
        simp only [mul_div_assoc', ← sum_div, h.2.2]
        field_simp,
      fun t => div_pos (h.1 t (Q t)).1 pi_pos⟩

/-- On an ordered triangulation without boundary, matched with `T`, the strict angle structures
are the fully balanced shapes. -/
theorem isFullyBalanced_iff {X : QuantumTeichmuller.OrderedTriangulation} (S : X.Shape)
    (φ : X.Tet ≃ T.Tet) (E : X.Edge ≃ T.Edge) (hE : ∀ t s, E (X.edge t s) = T.edge (φ t) s)
    (hint : ∀ d, X.IsInternalEdge d) :
    S.IsFullyBalanced ↔
      ∃ A : StrictAngleStructure T, A.angle = ofPairs fun t => S.angle (φ.symm t) := by
  classical
  have hw : ∀ d, S.weight d =
      ∑ t, ∑ j, (T.edgeCount (E d) t j : ℝ) * S.angle (φ.symm t) j := fun d => by
    rw [← sum_ofPairs, QuantumTeichmuller.OrderedTriangulation.Shape.weight,
      Fintype.sum_prod_type, ← φ.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun s _ => ?_
    simp [ofPairs, ← hE, E.injective.eq_iff]
  rw [exists_angle_eq_ofPairs]
  constructor
  · intro h
    refine ⟨fun t j => ⟨S.angle_pos _ j, ?_⟩, fun t => S.sum_angle _, fun e => ?_⟩
    · have := S.sum_angle (φ.symm t)
      rw [Fin.sum_univ_three] at this
      have h0 := S.angle_pos (φ.symm t) 0
      have h1 := S.angle_pos (φ.symm t) 1
      have h2 := S.angle_pos (φ.symm t) 2
      fin_cases j <;> simp <;> linarith
    · rw [← E.apply_symm_apply e, ← hw]
      exact (h _).2
  · exact fun h d => ⟨hint d, (hw d).trans (h.2.2 (E d))⟩

end SpineCalculus.AngleStructureSanity

end
