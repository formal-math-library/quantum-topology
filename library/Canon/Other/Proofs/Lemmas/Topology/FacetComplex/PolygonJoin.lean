import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Placement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The join of two polygons is a three-sphere

A polygon with the vertices `(k, 1)`, `k < n`, and `(-1/2, -1)` surrounds the origin of the plane,
so every point of the plane is in exactly one way a combination with non-negative weights of two
neighbouring vertices. Two copies of it in two planes of `ℝ⁴` identify the join of two cycles with
`n + 1` vertices with the unit sphere, radially and linearly on each of its cells.

## Main definitions

* `Canon.FacetComplex.joinFacets`, `Canon.FacetComplex.joinPoint`

## Main results

* `Canon.FacetComplex.exists_homeomorph_joinFacets`
-/

noncomputable section

open Finset

namespace Canon.FacetComplex

variable {n : ℕ}

/-! ### One polygon -/

/-- The point of the plane with the given weights at the vertices of the polygon. -/
def polygonPoint (n : ℕ) (w : ℕ → ℝ) : ℝ × ℝ :=
  (∑ k ∈ range n, (k : ℝ) * w k - w n / 2, ∑ k ∈ range n, w k - w n)

/-- The weight of a point of the plane at the vertex below the axis. -/
def extraWeight (n : ℕ) (u : ℝ × ℝ) : ℝ :=
  max 0 (max (-2 * u.1) (2 * (u.1 - ((n : ℝ) - 1) * u.2) / (2 * n - 3)))

/-- The weights of a point of the plane at the vertices of the polygon. -/
def polygonWeight (n : ℕ) (u : ℝ × ℝ) (k : ℕ) : ℝ :=
  if k < n then
    max 0 (u.2 + extraWeight n u - |u.1 + extraWeight n u / 2 - k * (u.2 + extraWeight n u)|)
  else extraWeight n u

/-- The non-zero weights are at two neighbouring vertices of the polygon. -/
def IsEdgeSupported (n : ℕ) (w : ℕ → ℝ) : Prop :=
  ∃ m ≤ n, ∀ k ≤ n, w k ≠ 0 → k = m ∨ k = (m + 1) % (n + 1)

/-- The weights are continuous. -/
theorem continuous_polygonWeight (n k : ℕ) : Continuous fun u => polygonWeight n u k := by
  have h : Continuous (extraWeight n) := by unfold extraWeight; fun_prop
  unfold polygonWeight
  split <;> fun_prop

/-- The weights are not negative. -/
theorem polygonWeight_nonneg (n : ℕ) (u : ℝ × ℝ) (k : ℕ) : 0 ≤ polygonWeight n u k := by
  unfold polygonWeight extraWeight
  split <;> exact le_max_left _ _

/-- A number between `0` and `(M + 1) q` lies between two successive multiples of `q`. -/
theorem exists_bracket {p q : ℝ} (hp : 0 ≤ p) :
    ∀ {M : ℕ}, p ≤ (M + 1) * q → ∃ m ≤ M, m * q ≤ p ∧ p ≤ (m + 1) * q := by
  intro M
  induction M with
  | zero => exact fun h => ⟨0, le_rfl, by simpa using hp, h⟩
  | succ M ih =>
    intro h
    rcases le_or_gt p ((M + 1) * q) with h' | h'
    · exact (ih h').imp fun m hm => ⟨hm.1.trans M.le_succ, hm.2⟩
    · exact ⟨M + 1, le_rfl, by push_cast; linarith, by simpa using h⟩

/-- A tent at a multiple of `q` is seen only from the neighbouring intervals. -/
theorem tent_apply {p q : ℝ} {m : ℕ} (hq : 0 ≤ q) (h1 : m * q ≤ p) (h2 : p ≤ (m + 1) * q) (k : ℕ) :
    max 0 (q - |p - k * q|) =
      if k = m then (m + 1) * q - p else if k = m + 1 then p - m * q else 0 := by
  rcases lt_trichotomy k m with hk | rfl | hk
  · rw [if_neg hk.ne, if_neg (by omega), max_eq_left]
    have : ((k : ℝ) + 1) ≤ m := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right this hq
    linarith [le_abs_self (p - k * q)]
  · rw [if_pos rfl, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [if_neg hk.ne']
    split_ifs with hk'
    · subst hk'
      push_cast
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left]
      have : ((m : ℝ) + 1 + 1) ≤ k := by exact_mod_cast (by omega : m + 1 + 1 ≤ k)
      have := mul_le_mul_of_nonneg_right this hq
      linarith [neg_abs_le (p - k * q)]

/-- **The weights give back the point, on two neighbouring vertices.** -/
theorem polygonWeight_spec (hn : 2 ≤ n) (u : ℝ × ℝ) :
    IsEdgeSupported n (polygonWeight n u) ∧ polygonPoint n (polygonWeight n u) = u := by
  obtain ⟨p, q⟩ := u
  set β := extraWeight n (p, q) with hβ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * n - 3 := by linarith
  have hβ0 : 0 ≤ β := le_max_left _ _
  have hp0 : 0 ≤ p + β / 2 := by
    have : -2 * p ≤ β := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hpM : p + β / 2 ≤ ((n : ℝ) - 1) * (q + β) := by
    have : 2 * (p - ((n : ℝ) - 1) * q) / (2 * n - 3) ≤ β :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hd] at this
    linarith
  have hq0 : 0 ≤ q + β := by nlinarith
  obtain ⟨m, hm, hm1, hm2⟩ := exists_bracket hp0 (M := n - 2) (q := q + β) (by
    rw [Nat.cast_sub hn]; push_cast; linarith)
  have hm' : m + 1 < n := by omega
  have hw : ∀ k < n, polygonWeight n (p, q) k =
      if k = m then (m + 1) * (q + β) - (p + β / 2)
      else if k = m + 1 then p + β / 2 - m * (q + β) else 0 := fun k hk => by
    rw [polygonWeight, if_pos hk]
    exact tent_apply hq0 hm1 hm2 k
  have hwn : polygonWeight n (p, q) n = β := by rw [polygonWeight, if_neg (lt_irrefl n)]
  refine ⟨?_, ?_⟩
  · rcases hβ0.eq_or_lt with h | h
    · refine ⟨m, by omega, fun k hk hne => ?_⟩
      rcases hk.eq_or_lt with rfl | hk
      · exact absurd (hwn.trans h.symm) hne
      · rw [hw k hk] at hne
        rw [Nat.mod_eq_of_lt (by omega)]
        split_ifs at hne with h1 h2
        · exact .inl h1
        · exact .inr h2
        · exact absurd rfl hne
    have hz : p + β / 2 = 0 ∨ p + β / 2 = ((n : ℝ) - 1) * (q + β) := by
      rcases max_choice (-2 * p) (2 * (p - ((n : ℝ) - 1) * q) / (2 * n - 3)) with h' | h' <;>
        have hb : β = max (-2 * p) (2 * (p - ((n : ℝ) - 1) * q) / (2 * n - 3)) := by
          rw [hβ, extraWeight] at h ⊢
          exact max_eq_right ((lt_max_iff.1 h).resolve_left (lt_irrefl 0)).le
      · left; linarith
      · right
        rw [h', eq_div_iff hd.ne'] at hb
        linarith
    rcases hz with hz | hz
    · refine ⟨n, le_rfl, fun k hk hne => ?_⟩
      rw [Nat.mod_self]
      rcases hk.eq_or_lt with rfl | hk
      · exact .inl rfl
      refine .inr (by_contra fun hk0 => hne ?_)
      rw [polygonWeight, if_pos hk, max_eq_left]
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
      have := mul_le_mul_of_nonneg_right this hq0
      rw [← hβ, hz, zero_sub, abs_neg]
      linarith [le_abs_self ((k : ℝ) * (q + β))]
    · refine ⟨n - 1, by omega, fun k hk hne => ?_⟩
      rw [show (n - 1 + 1) % (n + 1) = n from by
        rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      rcases hk.eq_or_lt with rfl | hk
      · exact .inr rfl
      refine .inl (by_contra fun hk0 => hne ?_)
      rw [polygonWeight, if_pos hk, max_eq_left]
      have : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
        push_cast at this
        linarith
      have := mul_le_mul_of_nonneg_right this hq0
      rw [← hβ, hz]
      linarith [le_abs_self (((n : ℝ) - 1) * (q + β) - k * (q + β))]
  · have hsub : {m, m + 1} ⊆ range n := by
      simp [Finset.insert_subset_iff]; omega
    have hout : ∀ k ∈ range n, k ∉ ({m, m + 1} : Finset ℕ) → polygonWeight n (p, q) k = 0 := by
      intro k hk hk'
      simp at hk'
      rw [hw k (Finset.mem_range.1 hk), if_neg hk'.1, if_neg hk'.2]
    have ha := hw m (by omega)
    have hb := hw (m + 1) hm'
    rw [if_pos rfl] at ha
    rw [if_neg (by omega), if_pos rfl] at hb
    rw [polygonPoint, ← Finset.sum_subset hsub hout, ← Finset.sum_subset hsub (fun k hk hk' => by
      rw [hout k hk hk', mul_zero]), Finset.sum_pair (by omega), Finset.sum_pair (by omega),
      ha, hb, hwn]
    ext <;> simp <;> ring

/-- **Weights at two neighbouring vertices are determined by their point.** -/
theorem polygonWeight_polygonPoint (hn : 2 ≤ n) {w : ℕ → ℝ} (h0 : ∀ k ≤ n, 0 ≤ w k)
    (hs : IsEdgeSupported n w) : ∀ k ≤ n, polygonWeight n (polygonPoint n w) k = w k := by
  obtain ⟨m, hmn, hm⟩ := hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < 2 * n - 3 := by linarith
  have hz : ∀ k ≤ n, k ≠ m → k ≠ (m + 1) % (n + 1) → w k = 0 := fun k hk h1 h2 =>
    by_contra fun h => (hm k hk h).elim h1 h2
  intro k hk
  rcases lt_trichotomy (m + 1) n with hlt | heq | hgt
  · rw [Nat.mod_eq_of_lt (by omega)] at hz
    have ha := h0 m hmn
    have hb := h0 (m + 1) hlt.le
    have hwn : w n = 0 := hz n le_rfl (by omega) (by omega)
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hm1 : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
    have hp : polygonPoint n w = ((m : ℝ) * w m + ((m : ℝ) + 1) * w (m + 1), w m + w (m + 1)) := by
      have hsub : {m, m + 1} ⊆ range n := by simp [Finset.insert_subset_iff]; omega
      have hout : ∀ k ∈ range n, k ∉ ({m, m + 1} : Finset ℕ) → w k = 0 := by
        intro k hk hk'
        simp at hk'
        exact hz k (Finset.mem_range.1 hk).le hk'.1 hk'.2
      rw [polygonPoint, ← Finset.sum_subset hsub hout, ← Finset.sum_subset hsub (fun k hk hk' => by
        rw [hout k hk hk', mul_zero]), Finset.sum_pair (by omega), Finset.sum_pair (by omega), hwn]
      simp
    have hβ : extraWeight n (polygonPoint n w) = 0 := by
      rw [hp, extraWeight, max_eq_left]
      refine max_le (by nlinarith) (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
      nlinarith
    rcases hk.eq_or_lt with rfl | hk
    · rw [polygonWeight, if_neg (lt_irrefl _), hβ, hwn]
    rw [polygonWeight, if_pos hk, hβ, hp]
    simp only [add_zero, zero_div]
    rw [tent_apply (m := m) (by linarith) (by nlinarith) (by nlinarith)]
    split_ifs with h1 h2
    · subst h1; ring
    · subst h2; ring
    · exact (hz k hk.le h1 h2).symm
  · rw [heq, Nat.mod_eq_of_lt (Nat.lt_succ_self n)] at hz
    have hm' : (m : ℝ) = n - 1 := by
      rw [← heq]; push_cast; ring
    have ha := h0 m hmn
    have hb := h0 n le_rfl
    have hp : polygonPoint n w = (((n : ℝ) - 1) * w m - w n / 2, w m - w n) := by
      have h1 : ∀ k ∈ range n, k ≠ m → w k = 0 := fun k hk hk' =>
        hz k (Finset.mem_range.1 hk).le hk' (Finset.mem_range.1 hk).ne
      rw [polygonPoint, Finset.sum_eq_single m (fun k hk hk' => by rw [h1 k hk hk', mul_zero])
        (fun h => absurd (Finset.mem_range.2 (by omega)) h), Finset.sum_eq_single m h1
        (fun h => absurd (Finset.mem_range.2 (by omega)) h), hm']
    have hβ : extraWeight n (polygonPoint n w) = w n := by
      have h2 : 2 * (((n : ℝ) - 1) * w m - w n / 2 - ((n : ℝ) - 1) * (w m - w n)) / (2 * n - 3) =
          w n := by field_simp; ring
      simp only [hp, extraWeight, h2]
      rw [max_eq_right (show -2 * (((n : ℝ) - 1) * w m - w n / 2) ≤ w n by nlinarith),
        max_eq_right hb]
    rcases hk.eq_or_lt with rfl | hk
    · rw [polygonWeight, if_neg (lt_irrefl _), hβ]
    rw [polygonWeight, if_pos hk, hβ, hp]
    simp only [sub_add_cancel]
    rcases eq_or_ne k m with rfl | hne
    · rw [hm', sub_self, abs_zero, sub_zero, max_eq_right ha]
    · rw [hz k hk.le hne hk.ne, max_eq_left]
      have : (k : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        rw [← hm']; exact_mod_cast (by omega : k + 1 ≤ m)
      have := mul_le_mul_of_nonneg_right this ha
      linarith [le_abs_self (((n : ℝ) - 1) * w m - k * w m)]
  · obtain rfl : m = n := by omega
    rw [Nat.mod_self] at hz
    have ha := h0 0 (Nat.zero_le _)
    have hb := h0 m le_rfl
    have hp : polygonPoint m w = (-w m / 2, w 0 - w m) := by
      have h1 : ∀ k ∈ range m, k ≠ 0 → w k = 0 := fun k hk hk' =>
        hz k (Finset.mem_range.1 hk).le (Finset.mem_range.1 hk).ne hk'
      rw [polygonPoint, Finset.sum_eq_single 0 (fun k hk hk' => by rw [h1 k hk hk', mul_zero])
        (fun h => absurd (Finset.mem_range.2 (by omega)) h), Finset.sum_eq_single 0 h1
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      simp [neg_div]
    have hβ : extraWeight m (polygonPoint m w) = w m := by
      have h2 : 2 * (-w m / 2 - ((m : ℝ) - 1) * (w 0 - w m)) / (2 * m - 3) ≤ w m := by
        rw [div_le_iff₀ hd]; nlinarith
      simp only [hp, extraWeight]
      rw [show -2 * (-w m / 2) = w m by ring, max_eq_left h2, max_eq_right hb]
    rcases hk.eq_or_lt with rfl | hk
    · rw [polygonWeight, if_neg (lt_irrefl _), hβ]
    rw [polygonWeight, if_pos hk, hβ, hp]
    simp only [sub_add_cancel, show -w m / 2 + w m / 2 = 0 by ring, zero_sub, abs_neg]
    rcases eq_or_ne k 0 with rfl | hne
    · simp [ha]
    · rw [hz k hk.le hk.ne hne, max_eq_left]
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      have := mul_le_mul_of_nonneg_right this ha
      linarith [le_abs_self ((k : ℝ) * w 0)]

/-- The point only depends on the weights at the vertices. -/
theorem polygonPoint_congr {w w' : ℕ → ℝ} (h : ∀ k ≤ n, w k = w' k) :
    polygonPoint n w = polygonPoint n w' := by
  simp only [polygonPoint, h n le_rfl]
  rw [Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk).le],
    Finset.sum_congr (f := w) rfl fun k hk => h k (Finset.mem_range.1 hk).le]

/-- The point of scaled weights. -/
theorem polygonPoint_smul (n : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    polygonPoint n (fun k => c * w k) = (c * (polygonPoint n w).1, c * (polygonPoint n w).2) := by
  simp only [polygonPoint, mul_sub, Finset.mul_sum, mul_div_assoc', mul_left_comm c]

/-! ### The join -/

/-- The join of two cycles with the vertices `0, …, n` and `n + 1, …, 2 n + 1`: for every pair
of edges the mask of their four ends. -/
def joinFacets (n : ℕ) : List ℕ :=
  (List.range (n + 1)).flatMap fun i => (List.range (n + 1)).map fun j =>
    maskOf [i, (i + 1) % (n + 1), n + 1 + j, n + 1 + (j + 1) % (n + 1)]

/-- Membership in the realisation of the join. -/
theorem mem_realization_joinFacets {x : ℕ → ℝ} :
    x ∈ realization (2 * (n + 1)) (joinFacets n) ↔
      (∀ k, 0 ≤ x k) ∧ (∀ k, 2 * (n + 1) ≤ k → x k = 0) ∧
        ∑ k ∈ range (2 * (n + 1)), x k = 1 ∧ IsEdgeSupported n x ∧
        IsEdgeSupported n fun k => x (n + 1 + k) := by
  constructor
  · rintro ⟨t, ht, h0, hz, h1⟩
    simp only [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, j, hj, rfl⟩ := ht
    refine ⟨h0, fun k hk => hz k fun h => by omega, h1, ⟨i, by omega, fun k hk hne => ?_⟩,
      ⟨j, by omega, fun k hk hne => ?_⟩⟩
    · by_contra hcon
      refine hne (hz k fun h => ?_)
      have := testBit_maskOf.1 h.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · by_contra hcon
      refine hne (hz _ fun h => ?_)
      have := testBit_maskOf.1 h.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      have := Nat.mod_lt (i + 1) (show 0 < n + 1 by omega)
      omega
  · rintro ⟨h0, hz, h1, ⟨i, hi, hA⟩, ⟨j, hj, hB⟩⟩
    refine ⟨_, by
      simp only [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, by omega, j, by omega, rfl⟩, h0, fun k hk => by_contra fun hne => hk ?_, h1⟩
    have hk' : k < 2 * (n + 1) := by
      by_contra h
      exact hne (hz k (by omega))
    refine ⟨hk', testBit_maskOf.2 ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases lt_or_ge k (n + 1) with h | h
    · rcases hA k (by omega) hne with h' | h' <;> omega
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases hB l (by omega) hne with h' | h' <;> omega

/-- The point of `ℝ⁴` with the given weights on the join: two combinations of the points of the
planes of the polygons. -/
def joinPoint (n : ℕ) (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let a := polygonPoint n x
  let b := polygonPoint n fun k => x (n + 1 + k)
  !₂[a.1, b.1, a.2 - b.2, -(a.2 + b.2)]

/-- The weights on the join of a point of `ℝ⁴`. -/
def joinWeight (n : ℕ) (v : EuclideanSpace ℝ (Fin 4)) (k : ℕ) : ℝ :=
  if k ≤ n then polygonWeight n (v 0, (v 2 - v 3) / 2) k
  else if k < 2 * (n + 1) then polygonWeight n (v 1, (-v 2 - v 3) / 2) (k - (n + 1)) else 0

/-- The point only depends on the weights at the vertices of the join. -/
theorem joinPoint_congr {x y : ℕ → ℝ} (h : ∀ k < 2 * (n + 1), x k = y k) :
    joinPoint n x = joinPoint n y := by
  simp only [joinPoint]
  rw [polygonPoint_congr (w := x) fun k hk => h k (by omega),
    polygonPoint_congr (w := fun k => x (n + 1 + k)) fun k hk => h _ (by omega)]

/-- The point of scaled weights. -/
theorem joinPoint_smul (n : ℕ) (c : ℝ) (x : ℕ → ℝ) :
    joinPoint n (fun k => c * x k) = c • joinPoint n x := by
  ext i
  fin_cases i <;> simp [joinPoint, polygonPoint_smul] <;> ring

/-- The weights of a point give it back. -/
theorem joinPoint_joinWeight (hn : 2 ≤ n) (v : EuclideanSpace ℝ (Fin 4)) :
    joinPoint n (joinWeight n v) = v := by
  have hA : polygonPoint n (joinWeight n v) = (v 0, (v 2 - v 3) / 2) :=
    (polygonPoint_congr fun k hk => if_pos hk).trans (polygonWeight_spec hn _).2
  have hB : polygonPoint n (fun k => joinWeight n v (n + 1 + k)) =
      (v 1, (-v 2 - v 3) / 2) :=
    (polygonPoint_congr fun k hk => by
      rw [joinWeight, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]).trans
      (polygonWeight_spec hn _).2
  ext i
  fin_cases i <;> simp [joinPoint, hA, hB] <;> ring

/-- Non-negative weights on a cell of the join are those of their point. -/
theorem joinWeight_joinPoint (hn : 2 ≤ n) {x : ℕ → ℝ} (h0 : ∀ k, 0 ≤ x k)
    (hA : IsEdgeSupported n x) (hB : IsEdgeSupported n fun k => x (n + 1 + k))
    (hz : ∀ k, 2 * (n + 1) ≤ k → x k = 0) : joinWeight n (joinPoint n x) = x := by
  funext k
  have h1 : ∀ a b : ℝ, (a - b - -(a + b)) / 2 = a := fun a b => by ring
  have h2 : ∀ a b : ℝ, (-(a - b) - -(a + b)) / 2 = b := fun a b => by ring
  simp only [joinWeight, joinPoint, PiLp.toLp_apply, Matrix.cons_val, h1, h2, Prod.mk.eta]
  split_ifs with hk hk'
  · exact polygonWeight_polygonPoint hn (fun k _ => h0 k) hA k hk
  · rw [polygonWeight_polygonPoint hn (fun k _ => h0 _) hB _ (by omega),
      Nat.add_sub_cancel' (by omega)]
  · exact (hz k (by omega)).symm

/-- **The join of two cycles is a three-sphere**: a point of the sphere goes to the weights of the
cell of the join on whose cone it lies. -/
theorem exists_homeomorph_joinFacets (hn : 2 ≤ n) :
    ∃ e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        realization (2 * (n + 1)) (joinFacets n),
      ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (x : realization (2 * (n + 1)) (joinFacets n)) (c : ℝ),
        0 < c → joinPoint n x = c • (v : EuclideanSpace ℝ (Fin 4)) → e v = x := by
  set S := fun v => ∑ k ∈ range (2 * (n + 1)), joinWeight n v k
  have hnn : ∀ v k, 0 ≤ joinWeight n v k := fun v k => by
    unfold joinWeight
    split_ifs <;> first | exact polygonWeight_nonneg _ _ _ | exact le_rfl
  have hS : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 → 0 < S v := fun v hv =>
    (Finset.sum_nonneg fun k _ => hnn v k).lt_of_ne fun h => hv <| by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn v k).1 h.symm
      rw [← joinPoint_joinWeight hn v, joinPoint_congr (y := fun k => 0 * (1 : ℕ → ℝ) k)
        fun k hk => by rw [zero_mul]; exact hall k (Finset.mem_range.2 hk), joinPoint_smul,
        zero_smul]
  have hv : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (v : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    fun v h => by
      have h1 : ‖(v : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 →
      (fun k => (S v)⁻¹ * joinWeight n v k) ∈ realization (2 * (n + 1)) (joinFacets n) := by
    intro v hv
    rw [mem_realization_joinFacets]
    refine ⟨fun k => mul_nonneg (inv_nonneg.2 (hS v hv).le) (hnn v k), fun k hk => ?_, ?_, ?_, ?_⟩
    · rw [joinWeight, if_neg (by omega), if_neg (by omega), mul_zero]
    · rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (hS v hv).ne'
    · obtain ⟨m, hm, hsupp⟩ := (polygonWeight_spec hn (v 0, (v 2 - v 3) / 2)).1
      refine ⟨m, hm, fun k hk hne => hsupp k hk fun h => hne ?_⟩
      simp only [joinWeight, if_pos hk, h, mul_zero]
    · obtain ⟨m, hm, hsupp⟩ := (polygonWeight_spec hn (v 1, (-v 2 - v 3) / 2)).1
      refine ⟨m, hm, fun k hk hne => hsupp k hk fun h => hne ?_⟩
      show _ * joinWeight n v (n + 1 + k) = 0
      rw [joinWeight, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, h, mul_zero]
  let F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      realization (2 * (n + 1)) (joinFacets n) := fun v => ⟨_, hmem v (hv v)⟩
  have hF : ∀ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (x : realization (2 * (n + 1)) (joinFacets n)) (c : ℝ),
      0 < c → joinPoint n x = c • (v : EuclideanSpace ℝ (Fin 4)) → F v = x := by
    intro v x c hc h
    obtain ⟨h0, hz, h1, ⟨i, hi, hA⟩, ⟨j, hj, hB⟩⟩ := mem_realization_joinFacets.1 x.2
    have hw : joinWeight n (v : EuclideanSpace ℝ (Fin 4)) = fun k => c⁻¹ * (x : ℕ → ℝ) k := by
      have := joinWeight_joinPoint hn (x := fun k => c⁻¹ * (x : ℕ → ℝ) k)
        (fun k => mul_nonneg (inv_nonneg.2 hc.le) (h0 k))
        ⟨i, hi, fun k hk hne => hA k hk fun h => hne (by simp only [h, mul_zero])⟩
        ⟨j, hj, fun k hk hne => hB k hk fun h => hne (by simp only [h, mul_zero])⟩
        fun k hk => by simp only [hz k hk, mul_zero]
      rwa [joinPoint_smul, h, inv_smul_smul₀ hc.ne'] at this
    refine Subtype.ext (funext fun k => ?_)
    simp only [F, S, hw, ← Finset.mul_sum, h1, mul_one, inv_inv, ← mul_assoc,
      mul_inv_cancel₀ hc.ne', one_mul]
  have hbij : Function.Bijective F := by
    refine ⟨fun v v' h => ?_, fun x => ?_⟩
    · have key : ∀ u, joinPoint n (F u : ℕ → ℝ) =
          (S (u : EuclideanSpace ℝ (Fin 4)))⁻¹ • (u : EuclideanSpace ℝ (Fin 4)) := fun u => by
        rw [show (F u : ℕ → ℝ) = fun k => (S u)⁻¹ * joinWeight n u k from rfl, joinPoint_smul,
          joinPoint_joinWeight hn]
      have h' := key v
      rw [h, key v'] at h'
      have hn' := congrArg norm h'
      rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 v'.2,
        mul_one, mul_one, Real.norm_of_nonneg (inv_nonneg.2 (hS _ (hv v)).le),
        Real.norm_of_nonneg (inv_nonneg.2 (hS _ (hv v')).le)] at hn'
      rw [hn'] at h'
      exact Subtype.ext ((smul_right_injective _ (inv_ne_zero (hS _ (hv v)).ne')) h').symm
    · obtain ⟨h0, hz, h1, hA, hB⟩ := mem_realization_joinFacets.1 x.2
      have hne : joinPoint n x ≠ 0 := fun h => by
        have hx := joinWeight_joinPoint hn h0 hA hB hz
        rw [h] at hx
        have : (x : ℕ → ℝ) = 0 := by
          rw [← hx]
          funext k
          simp [joinWeight, polygonWeight, extraWeight]
        rw [this] at h1
        simp at h1
      refine ⟨⟨‖joinPoint n x‖⁻¹ • joinPoint n x, by simp [norm_smul, hne]⟩,
        hF _ x ‖joinPoint n x‖ (norm_pos_iff.2 hne) ?_⟩
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
  have hcont : Continuous F := by
    have hw : ∀ k, Continuous fun v : EuclideanSpace ℝ (Fin 4) => joinWeight n v k := fun k => by
      have h1 := continuous_polygonWeight n k
      have h2 := continuous_polygonWeight n (k - (n + 1))
      unfold joinWeight
      split_ifs
      · exact h1.comp (by fun_prop)
      · exact h2.comp (by fun_prop)
      · exact continuous_const
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine Continuous.mul (Continuous.inv₀ ?_ fun v => (hS _ (hv v)).ne') ((hw k).comp
      continuous_subtype_val)
    exact continuous_finsetSum _ fun i _ => (hw i).comp continuous_subtype_val
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hcont, hF⟩

end Canon.FacetComplex

end
