import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.StarList

/-!
# Placing a subdivided complex in the complex it subdivides

When every vertex of a subdivision is given its weights at the vertices `0, …, m - 1` of the first
complex, consistently with the starrings, the homeomorphism of the starrings is the linear map
with those weights; in particular an edge goes to the segment between the two vertices' places.
-/

noncomputable section

open Set Finset

namespace Canon.FacetComplex

variable {N m : ℕ} {P : List (List ℚ)}

/-- The weights of the vertices of a subdivision, one list for each vertex, got from the
starrings. -/
def placesOf (m : ℕ) (ops : List (ℕ × List (ℕ × ℚ))) : List (List ℚ) :=
  ops.foldl (fun P o => P ++ [(List.range m).map fun i =>
      (o.2.map fun e => e.2 * (P.getD e.1 []).getD i 0).sum])
    ((List.range m).map fun j => (List.range m).map fun i => if j = i then 1 else 0)

/-- The weight of the vertex `a` at the vertex `i`. -/
def placeAt (P : List (List ℚ)) (i a : ℕ) : ℚ := (P.getD a []).getD i 0

/-- The linear map given by the weights of the vertices. -/
def place (N m : ℕ) (P : List (List ℚ)) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < m then pairing N (fun a => (placeAt P i a : ℝ)) x else 0

/-- The computable conditions on weights: the first `m` vertices are placed at themselves and
the starrings interpolate. -/
def canPlace (N m : ℕ) (P : List (List ℚ)) (L : List ℕ) (ops : List (ℕ × List (ℕ × ℚ))) : Bool :=
  decide (m ≤ N) && L.all (fun t => decide (t < 2 ^ m)) &&
  (List.range m).all fun i =>
    ((List.range m).all fun a => placeAt P i a == if a = i then 1 else 0) &&
    ops.all fun o => placeAt P i o.1 == (o.2.map fun e => e.2 * placeAt P i e.1).sum

/-- The homeomorphism of checked starrings is the linear map of the places. -/
theorem exists_homeomorph_place {L L' : List ℕ} {ops : List (ℕ × List (ℕ × ℚ))}
    (hops : applyStars N ops L = some L') (h : canPlace N m P L ops = true) :
    ∃ e : realization N L' ≃ₜ realization N L, ∀ x, (e x : ℕ → ℝ) = place N m P x := by
  simp only [canPlace, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨hm, hL⟩, hP⟩ := h
  obtain ⟨e, he⟩ := exists_homeomorph_of_applyStars hops
  refine ⟨e, fun x => funext fun i => ?_⟩
  obtain ⟨t, ht, hx⟩ := (e x).2
  have hzero : ∀ a, m ≤ a → (e x : ℕ → ℝ) a = 0 := fun a ha => hx.2.1 a fun hh => by
    have h2 : t < 2 ^ a := (hL t ht).trans_le (Nat.pow_le_pow_right (by omega) ha)
    simp [Nat.testBit_lt_two_pow h2] at hh
  rw [place]
  split_ifs with hi
  · rw [← he _ (fun o ho => by
        have := congrArg (Rat.castHom ℝ) ((hP i hi).2 o ho)
        rw [map_list_sum, List.map_map] at this
        simpa [Function.comp_def] using this) x, pairing,
      Finset.sum_eq_single i (fun a ha hai => ?_) fun hn =>
        absurd (Finset.mem_range.2 (lt_of_lt_of_le hi hm)) hn]
    · simp [(hP i hi).1 i hi]
    · by_cases ham : a < m
      · simp [(hP i hi).1 a ham, hai]
      · simp [hzero a (le_of_not_gt ham)]
  · exact hzero i (le_of_not_gt hi)

/-- The weights with `1 - c` at `a` and `c` at `b`. -/
def edgePoint (a b : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  (if i = a then 1 - c else 0) + if i = b then c else 0

/-- The cell of an edge is the segment between its vertices. -/
theorem mem_cell_edge {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) {x : ℕ → ℝ} :
    x ∈ cell N (maskOf [a, b]) ↔ ∃ c ∈ Set.Icc (0 : ℝ) 1, x = edgePoint a b c := by
  have hsum : ∀ c : ℝ, ∑ i ∈ range N, edgePoint a b c i = 1 := fun c => by
    simp [edgePoint, Finset.sum_add_distrib, ha, hb]
  constructor
  · rintro ⟨h0, hz, h1⟩
    have hout : ∀ i, i ≠ a → i ≠ b → x i = 0 := fun i hia hib => hz i fun hh => by
      simpa [testBit_maskOf, hia, hib] using hh.2
    rw [Finset.sum_eq_add_of_mem a b (Finset.mem_range.2 ha) (Finset.mem_range.2 hb) hab
      fun i _ hi => hout i hi.1 hi.2] at h1
    refine ⟨x b, ⟨h0 b, by linarith [h0 a]⟩, funext fun i => ?_⟩
    rcases eq_or_ne i a with rfl | hia
    · simp [edgePoint, hab]
      linarith
    · rcases eq_or_ne i b with rfl | hib
      · simp [edgePoint, hia]
      · simp [edgePoint, hia, hib, hout i hia hib]
  · rintro ⟨c, ⟨hc0, hc1⟩, rfl⟩
    refine ⟨fun i => ?_, fun i hi => ?_, hsum c⟩
    · unfold edgePoint
      split_ifs <;> linarith
    · have : i ≠ a ∧ i ≠ b := by
        constructor <;> rintro rfl
        · exact hi ⟨ha, by simp [testBit_maskOf]⟩
        · exact hi ⟨hb, by simp [testBit_maskOf]⟩
      simp [edgePoint, this.1, this.2]

/-- The places of the points of an edge. -/
theorem place_edgePoint {a b : ℕ} (ha : a < N) (hb : b < N) (c : ℝ) {i : ℕ} (hi : i < m) :
    place N m P (edgePoint a b c) i = (1 - c) * placeAt P i a + c * placeAt P i b := by
  simp only [place, if_pos hi, pairing, edgePoint, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, ha, hb, if_true]
  ring

end Canon.FacetComplex
