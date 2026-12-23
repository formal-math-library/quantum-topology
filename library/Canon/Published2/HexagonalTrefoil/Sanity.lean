import Canon.Published2.HexagonalTrefoil
import Canon.Diagram.Unknotted.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Polygon
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of the hexagonal trefoil
-/

namespace Published2.HexagonalTrefoilSanity

open Diagram

/-- The family of polygons with the hexagon as its only member. -/
noncomputable abbrev hexagon : (j : Fin 1) → Fin ((fun _ => 5) j + 1) → EuclideanSpace ℝ (Fin 3) :=
  fun _ => hexagonalTrefoil

/-- The coordinates of the points of the hexagon. -/
theorem hexagon_apply (i : Fin 6) (s : ℝ) :
    polygonPoint hexagon (⟨0, i⟩, s) 0 = ![0, -2 * s, -2 + 3 * s, 1, 1 - 2 * s, -1 + s] i ∧
    polygonPoint hexagon (⟨0, i⟩, s) 1 = ![1 - 2 * s, -1 + s, 0, -2 * s, -2 + 3 * s, 1] i ∧
    polygonPoint hexagon (⟨0, i⟩, s) 2 = ![-2 + 3 * s, 1, 1 - 2 * s, -1 + s, 0, -2 * s] i := by
  simp only [polygonPoint_apply]
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [hexagonalTrefoil] <;> ring

/-- The lower passages at the three crossings of the hexagon, seen from above. -/
noncomputable abbrev low : Fin 3 → (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  ![(⟨0, 0⟩, 1 / 2), (⟨0, 4⟩, 1 / 2), (⟨0, 2⟩, 5 / 9)]

/-- The higher passages at the three crossings of the hexagon. -/
noncomputable abbrev high : Fin 3 → (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ :=
  ![(⟨0, 2⟩, 2 / 3), (⟨0, 0⟩, 3 / 4), (⟨0, 4⟩, 2 / 3)]

/-- Two points of the hexagon that lie above each other are equal or the two passages at a
crossing. -/
theorem eq_or_of_shadow_eq {p q : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1)
    (h : polygonShadow (polygonPoint hexagon p) = polygonShadow (polygonPoint hexagon q)) :
    p = q ∨ ∃ c, (p = low c ∧ q = high c) ∨ (p = high c ∧ q = low c) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  obtain ⟨⟨j', i'⟩, t⟩ := q
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : j' = 0 := Subsingleton.elim _ _
  obtain ⟨-, hs0, hs1⟩ := hp
  obtain ⟨-, ht0, ht1⟩ := hq
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [polygonShadow] at hx hy
  rw [(hexagon_apply i s).1, (hexagon_apply i' t).1] at hx
  rw [(hexagon_apply i s).2.1, (hexagon_apply i' t).2.1] at hy
  clear h
  dsimp only at hs0 hs1 ht0 ht1 i i'
  fin_cases i <;> fin_cases i' <;> simp at hx hy 
  all_goals first
    | (exfalso; linarith)
    | (obtain rfl : s = t := by linarith
       exact Or.inl rfl)
    | right
  · obtain rfl : s = 1 / 2 := by linarith
    obtain rfl : t = 2 / 3 := by linarith
    exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · obtain rfl : t = 1 / 2 := by linarith
    obtain rfl : s = 3 / 4 := by linarith
    exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · obtain rfl : s = 2 / 3 := by linarith
    obtain rfl : t = 1 / 2 := by linarith
    exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · obtain rfl : t = 2 / 3 := by linarith
    obtain rfl : s = 5 / 9 := by linarith
    exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  · obtain rfl : s = 1 / 2 := by linarith
    obtain rfl : t = 3 / 4 := by linarith
    exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · obtain rfl : s = 2 / 3 := by linarith
    obtain rfl : t = 5 / 9 := by linarith
    exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩

/-- At a crossing the higher passage lies above the lower one. -/
theorem crossing (c : Fin 3) :
    polygonShadow (polygonPoint hexagon (low c)) = polygonShadow (polygonPoint hexagon (high c)) ∧
      polygonPoint hexagon (low c) 2 < polygonPoint hexagon (high c) 2 := by
  have h (i j : Fin 6) (s t : ℝ)
      (h0 : (![0, -2 * s, -2 + 3 * s, 1, 1 - 2 * s, -1 + s] : Fin 6 → ℝ) i =
        (![0, -2 * t, -2 + 3 * t, 1, 1 - 2 * t, -1 + t] : Fin 6 → ℝ) j)
      (h1 : (![1 - 2 * s, -1 + s, 0, -2 * s, -2 + 3 * s, 1] : Fin 6 → ℝ) i =
        (![1 - 2 * t, -1 + t, 0, -2 * t, -2 + 3 * t, 1] : Fin 6 → ℝ) j)
      (h2 : (![-2 + 3 * s, 1, 1 - 2 * s, -1 + s, 0, -2 * s] : Fin 6 → ℝ) i <
        (![-2 + 3 * t, 1, 1 - 2 * t, -1 + t, 0, -2 * t] : Fin 6 → ℝ) j) :
      polygonShadow (polygonPoint hexagon (⟨0, i⟩, s)) =
          polygonShadow (polygonPoint hexagon (⟨0, j⟩, t)) ∧
        polygonPoint hexagon (⟨0, i⟩, s) 2 < polygonPoint hexagon (⟨0, j⟩, t) 2 := by
    obtain ⟨⟨h3, h4, h5⟩, h6, h7, h8⟩ := And.intro (hexagon_apply i s) (hexagon_apply j t)
    exact ⟨Prod.ext (h3.trans (h0.trans h6.symm)) (h4.trans (h1.trans h7.symm)),
      h5.trans_lt (h2.trans_eq h8.symm)⟩
  fin_cases c
  · exact h 0 2 (1 / 2) (2 / 3) (by simp; norm_num) (by simp) (by simp; norm_num)
  · exact h 4 0 (1 / 2) (3 / 4) (by simp) (by simp; norm_num) (by simp; norm_num)
  · exact h 2 4 (5 / 9) (2 / 3) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)

/-- The hexagon is a simple closed polygon. -/
theorem injOn_hexagon :
    Set.InjOn (polygonPoint hexagon) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) := by
  intro p hp q hq h
  obtain h' | ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := eq_or_of_shadow_eq hp hq (congrArg polygonShadow h)
  · exact h'
  · exact absurd (by rw [h]) (crossing c).2.ne
  · exact absurd (by rw [h]) (crossing c).2.ne'

/-- At each crossing the upper edge passes over the lower one from its right to its left. -/
theorem turn_pos (c : Fin 3) : 0 < polygonTurn hexagon (low c).1 (high c).1 := by
  have h0 : (0 + 1 : Fin 6) = 1 := rfl
  have h2 : (2 + 1 : Fin 6) = 3 := rfl
  have h4 : (4 + 1 : Fin 6) = 5 := rfl
  fin_cases c <;> simp [polygonTurn, hexagonalTrefoil, h0, h2, h4] <;> norm_num

/-- The places of the six passages on the hexagon. -/
theorem places {j : Fin 1} {s : ℝ}
    (hs : s ∈ polygonPlace '' {p : (Σ j : Fin 1, Fin ((fun _ => 5) j + 1)) × ℝ |
      (∃ c, p = low c ∨ p = high c) ∧ p.1.1 = j}) :
    s = 1 / 2 ∨ s = 3 / 4 ∨ s = 23 / 9 ∨ s = 8 / 3 ∨ s = 9 / 2 ∨ s = 14 / 3 := by
  obtain ⟨p, ⟨⟨c, rfl | rfl⟩, -⟩, rfl⟩ := hs <;> fin_cases c <;> simp [polygonPlace] <;> norm_num

/-- The order in which the passages are met. -/
theorem next {S : Set ℝ} (hS : ∀ s ∈ S,
      s = 1 / 2 ∨ s = 3 / 4 ∨ s = 23 / 9 ∨ s = 8 / 3 ∨ s = 9 / 2 ∨ s = 14 / 3) :
    ∀ d : Fin 3 × ZMod 4, IsNextOnCircle S ((5 : ℕ) + 1) (if d.2 = 0 ∨ d.2 = 1 then 1 else -1)
      (if d.2 = 0 ∨ d.2 = 2 then ![1 / 2, 9 / 2, 23 / 9] d.1 else ![8 / 3, 3 / 4, 14 / 3] d.1)
      (if (Example.trefoilEdge d).2 = 0 ∨ (Example.trefoilEdge d).2 = 2 then
          ![1 / 2, 9 / 2, 23 / 9] (Example.trefoilEdge d).1
        else ![8 / 3, 3 / 4, 14 / 3] (Example.trefoilEdge d).1) := by
  have up {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 5)
      (h : ∀ s : ℝ, s = 1 / 2 ∨ s = 3 / 4 ∨ s = 23 / 9 ∨ s = 8 / 3 ∨ s = 9 / 2 ∨ s = 14 / 3 →
        s ≤ x ∨ y ≤ s) :
      IsNextOnCircle S ((5 : ℕ) + 1) 1 x y ∧ IsNextOnCircle S ((5 : ℕ) + 1) (-1) y x := by
    have h' : ∀ s ∈ S, (s ≤ x ∧ y ≤ s + ((5 : ℕ) + 1)) ∨ (y ≤ s ∧ s ≤ x + ((5 : ℕ) + 1)) := by
      intro s hs
      have h0 : 0 ≤ s ∧ s ≤ 5 := by
        rcases hS s hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      push_cast
      exact (h s (hS s hs)).imp (fun hs => ⟨hs, by linarith⟩) fun hs => ⟨hs, by linarith⟩
    exact ⟨isNextOnCircle_up hxy h', isNextOnCircle_down hxy fun s hs => (h' s hs).symm⟩
  have wrap : IsNextOnCircle S ((5 : ℕ) + 1) 1 (14 / 3) (1 / 2) ∧
      IsNextOnCircle S ((5 : ℕ) + 1) (-1) (1 / 2) (14 / 3) := by
    have h' : ∀ s ∈ S, 1 / 2 ≤ s ∧ s ≤ 14 / 3 := by
      intro s hs
      rcases hS s hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨isNextOnCircle_up_wrap (by norm_num) h', isNextOnCircle_down_wrap (by norm_num) h'⟩
  have h1 := up (x := 1 / 2) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
  have h2 := up (x := 3 / 4) (y := 23 / 9) (by norm_num) (by norm_num) (by norm_num) (by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
  have h3 := up (x := 23 / 9) (y := 8 / 3) (by norm_num) (by norm_num) (by norm_num) (by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
  have h4 := up (x := 8 / 3) (y := 9 / 2) (by norm_num) (by norm_num) (by norm_num) (by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
  have h5 := up (x := 9 / 2) (y := 14 / 3) (by norm_num) (by norm_num) (by norm_num) (by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)
  exact fun
    | (0, 0) => h1.1
    | (0, 1) => h4.1
    | (0, 2) => wrap.2
    | (0, 3) => h3.2
    | (1, 0) => h5.1
    | (1, 1) => h2.1
    | (1, 2) => h4.2
    | (1, 3) => h1.2
    | (2, 0) => h3.1
    | (2, 1) => wrap.1
    | (2, 2) => h2.2
    | (2, 3) => h5.2

/-- Example. The hexagon, seen from above, draws the standard diagram of the left-handed trefoil. -/
theorem isDiagramOfPolygons_hexagon : Example.trefoilLeft.IsDiagramOfPolygons hexagon := by
  unfold Example.trefoilLeft
  refine ⟨injOn_hexagon, low, high, fun _ => 1, ?_, fun c => ⟨?_, ?_, (crossing c).1,
    (turn_pos c).ne', ?_⟩, fun p hp q hq hne h => (eq_or_of_shadow_eq hp hq h).resolve_left hne,
    ?_, ?_⟩
  · rintro (x | x) (y | y) h <;> fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> norm_num at h
  · fin_cases c <;> norm_num
  · fin_cases c <;> norm_num
  · simpa [PD.oddOver, PD.overOfOdd] using (crossing c).2
  · have hd (d : Fin 3 × ZMod 4) : dartDirection hexagon low high (fun _ => 1) d =
        if d.2 = 0 ∨ d.2 = 1 then 1 else -1 := dartDirection_of_pos _ _ _ _ d.1 d.2 (turn_pos d.1)
    have hp (d : Fin 3 × ZMod 4) : polygonPlace (dartPassage low high d) =
        if d.2 = 0 ∨ d.2 = 2 then ![1 / 2, 9 / 2, 23 / 9] d.1 else ![8 / 3, 3 / 4, 14 / 3] d.1 := by
      obtain ⟨c, i⟩ := d
      unfold dartPassage
      split_ifs <;> fin_cases c <;> simp [polygonPlace] <;> norm_num
    intro d
    refine ⟨Subsingleton.elim _ _, ?_, ?_⟩
    · rw [hd, hd]
      revert d
      decide
    · rw [hd, hp, hp]
      exact next (fun _ => places) d
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact (hj 0).1 (Subsingleton.elim _ _)

/-- The hexagon is a polygonal knot. -/
theorem isPolygonal_hexagon : Knot.IsPolygonal (polygonCarrier hexagon) := by
  refine ⟨5, hexagonalTrefoil, fun p hp q hq h => ?_, Set.Subset.antisymm ?_ ?_⟩
  · have h1 : (((⟨0, p.1⟩, p.2) : (Σ _ : Fin 1, Fin 6) × ℝ)) = (⟨0, q.1⟩, q.2) :=
      injOn_hexagon ⟨trivial, hp.2⟩ ⟨trivial, hq.2⟩ h
    exact congrArg (fun r : (Σ _ : Fin 1, Fin 6) × ℝ => (r.1.2, r.2)) h1
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(⟨0, p.1⟩, p.2), ⟨trivial, hp.2⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1.2, p.2), ⟨trivial, hp.2⟩, rfl⟩

/-- The hexagon is knotted: no ambient isotopy moves it to the round circle. -/
theorem not_ambientIsotopic_circle : ¬ Knot.AmbientIsotopic (polygonCarrier hexagon)
    {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} :=
  Diagram.Unknotted.not_ambientIsotopic_unknot_of_trefoilLeft isDiagramOfPolygons_hexagon

/-- The hexagon has six edges: no three successive vertices lie on a line. -/
theorem not_collinear (i : Fin 6) : ¬ Collinear ℝ
    {hexagonalTrefoil i, hexagonalTrefoil (i + 1), hexagonalTrefoil (i + 2)} := by
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).1 h
  obtain ⟨a, ha⟩ := hv (hexagonalTrefoil (i + 1)) (by simp)
  obtain ⟨b, hb⟩ := hv (hexagonalTrefoil (i + 2)) (by simp)
  have key (k l : Fin 3) : (hexagonalTrefoil (i + 1) k - hexagonalTrefoil i k) *
      (hexagonalTrefoil (i + 2) l - hexagonalTrefoil i l) =
        (hexagonalTrefoil (i + 1) l - hexagonalTrefoil i l) *
          (hexagonalTrefoil (i + 2) k - hexagonalTrefoil i k) := by
    rw [ha, hb]
    simp
    ring
  have h0 := key 0 1
  clear key ha hb hv h
  fin_cases i <;> simp [hexagonalTrefoil] at h0 <;> norm_num at h0

/-- The cyclic permutation of the coordinates maps each vertex to the next but one. -/
theorem hexagonalTrefoil_add_two (i : Fin 6) (k : Fin 3) :
    hexagonalTrefoil (i + 2) (k + 1) = hexagonalTrefoil i k := by
  fin_cases i <;> fin_cases k <;> rfl

end Published2.HexagonalTrefoilSanity
