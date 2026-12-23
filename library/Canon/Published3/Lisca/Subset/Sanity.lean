/-
Tests of Lisca's subsets of the diagonal lattice.
-/
import Canon.Published3.Lisca.Subset
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Lisca's subsets of the diagonal lattice, tested

The three subsets of `𝐃³` of Lisca's list are linear, the first is standard, and their invariants
are `-3`, `-2` and `-1`. Linear subsets are linearly independent, and the standard ones are those
whose intersection graph is the path through `v₁`, …, `vₙ` in this order.
-/

namespace Published3.Lisca.SubsetSanity

variable {n : ℕ}

/-- The subset `e₁ - e₂`, `e₂ - e₃`, `-e₂ - e₁` of `𝐃³` is standard, and its invariant is `-3`. -/
theorem firstTriple : IsStandardSubset ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] ∧
    excess ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]] = -3 :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- The subset `e₁ - e₂`, `e₂ - e₃`, `e₁ + e₂ + e₃` of `𝐃³` is linear but not standard, and its
invariant is `-2`. -/
theorem secondTriple : IsLinearSubset ![![1, -1, 0], ![0, 1, -1], ![1, 1, 1]] ∧
    ¬ IsStandardSubset ![![1, -1, 0], ![0, 1, -1], ![1, 1, 1]] ∧
      excess ![![1, -1, 0], ![0, 1, -1], ![1, 1, 1]] = -2 :=
  ⟨⟨by decide, by decide, by decide⟩, fun h => absurd (h.neighbour 1 2 rfl) (by decide), by decide⟩

/-- The subset `e₁ + e₂ + e₃`, `-e₁ - e₂ + e₃`, `e₁ - e₂` of `𝐃³` is linear, and its invariant is
`-1`. -/
theorem thirdTriple : IsLinearSubset ![![1, 1, 1], ![-1, -1, 1], ![1, -1, 0]] ∧
    excess ![![1, 1, 1], ![-1, -1, 1], ![1, -1, 0]] = -1 :=
  ⟨⟨by decide, by decide, by decide⟩, by decide⟩

/-- The invariant is negative exactly when the sum of the `-vᵢ · vᵢ` is less than `3 n`. -/
theorem excess_neg_iff (v : Fin n → Fin n → ℤ) : excess v < 0 ↔ ∑ i, v i ⬝ᵥ v i < 3 * n := by
  rw [excess, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  omega

/-- Standard subsets are the linear subsets whose intersection graph is the path `1`, …, `n`. -/
theorem isStandardSubset_iff (v : Fin n → Fin n → ℤ) :
    IsStandardSubset v ↔ IsLinearSubset v ∧ intersectionGraph v = SimpleGraph.pathGraph n := by
  refine ⟨fun h => ⟨⟨h.square_le, fun i j hij => Or.inr (h.neighbour i j hij), h.orthogonal⟩, ?_⟩,
    fun ⟨h, h1⟩ => ⟨h.square_le, fun i j hij => ?_, h.orthogonal⟩⟩
  · have key (i j : Fin n) (hij : i < j) : -(v i ⬝ᵥ v j) = 1 ↔ (i : ℕ) + 1 = j := by
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h1 | h1
      · exact iff_of_true (h.neighbour i j h1) h1
      · exact iff_of_false (by rw [h.orthogonal i j h1]; exact zero_ne_one) h1.ne
    ext i j
    rw [SimpleGraph.pathGraph_adj]
    rcases lt_trichotomy i j with hij | rfl | hij
    · refine (and_iff_right hij.ne).trans ((key i j hij).trans (or_iff_left fun h2 => ?_).symm)
      exact absurd (Fin.lt_def.mp hij) (by omega)
    · exact iff_of_false (fun h2 => h2.1 rfl) (by omega)
    · rw [or_comm]
      refine (and_iff_right hij.ne').trans ?_
      rw [dotProduct_comm]
      refine (key j i hij).trans (or_iff_left fun h2 => ?_).symm
      exact absurd (Fin.lt_def.mp hij) (by omega)
  · exact (h1 ▸ SimpleGraph.pathGraph_adj.mpr (Or.inl hij) : (intersectionGraph v).Adj i j).2

/-- Two vectors are linked when they have a basis vector in common. -/
theorem isLinked_iff (v w : Fin n → ℤ) : IsLinked v w ↔ ∃ i, v i ≠ 0 ∧ w i ≠ 0 := by
  constructor
  · rintro ⟨e, he, hv, hw⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hv)
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hw)
    by_cases hij : i = j
    · exact ⟨i, left_ne_zero_of_mul hi, hij ▸ left_ne_zero_of_mul hj⟩
    · have h1 : e i * e i + e j * e j ≤ e ⬝ᵥ e := by
        rw [← Finset.sum_pair (f := fun l => e l * e l) hij]
        exact Finset.sum_le_univ_sum_of_nonneg fun l => mul_self_nonneg (e l)
      have h2 := mul_self_pos.mpr (right_ne_zero_of_mul hi)
      have h3 := mul_self_pos.mpr (right_ne_zero_of_mul hj)
      omega
  · rintro ⟨i, hv, hw⟩
    exact ⟨Pi.single i 1, by simp, by simpa using hv, by simpa using hw⟩

/-- A sum with at most one nonzero term, equal to `c ≥ 0`, is at most `c`. -/
theorem sum_ite_le (S : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] {c : ℤ} (hc : 0 ≤ c)
    (hP : ∀ i j, P i → P j → i = j) : ∑ i ∈ S, (if P i then c else 0) ≤ c := by
  by_cases h : ∃ i ∈ S, P i
  · obtain ⟨i, hi, hPi⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => if_neg fun hPj => hj (hP j i hPj hPi),
      if_pos hPi]
  · rw [Finset.sum_eq_zero fun i hi => if_neg fun hPi => h ⟨i, hi, hPi⟩]
    exact hc

/-- The vectors of a linear subset are linearly independent. -/
theorem linearIndependent {v : Fin n → Fin n → ℤ} (h : IsLinearSubset v) :
    LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! h0
  obtain ⟨i₀, hi₀⟩ := h0
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |g i|) ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => |g i| = |g m|) id
    ⟨m, by simp⟩
  rw [Finset.mem_filter_univ] at hj
  have hpos : 0 < |g j| := by
    rw [hj]
    exact (abs_pos.mpr hi₀).trans_le (hm i₀ (Finset.mem_univ _))
  have hle (i : Fin n) : |g i| ≤ |g j| := hj ▸ hm i (Finset.mem_univ _)
  have hlt (i : Fin n) (hij : i < j) : |g i| ≤ |g j| - 1 := by
    refine Int.le_sub_one_of_lt ((hle i).lt_of_ne fun h1 => hij.not_ge (hmin i ?_))
    rw [Finset.mem_filter_univ, h1, hj]
  have hone (i j : Fin n) (hij : (i : ℕ) + 1 = j) : |v i ⬝ᵥ v j| ≤ 1 := by
    rcases h.neighbour i j hij with h1 | h1 <;> rw [← abs_neg, h1] <;> simp
  have hdot := congrArg (· ⬝ᵥ v j) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at hdot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hdot
  have hterm (i : Fin n) (hi : i ∈ Finset.univ.erase j) : |g i * (v i ⬝ᵥ v j)| ≤
      (if (i : ℕ) + 1 = j then |g j| - 1 else 0) + if (j : ℕ) + 1 = i then |g j| else 0 := by
    rw [abs_mul]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hij | hij
    · rw [if_neg (c := (j : ℕ) + 1 = i) (by omega), add_zero]
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h1 | h1
      · rw [if_pos h1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hone i j h1)).trans (hlt i hij)
      · rw [if_neg h1.ne, neg_eq_zero.mp (h.orthogonal i j h1), abs_zero, mul_zero]
    · rw [if_neg (c := (i : ℕ) + 1 = j) (by omega), zero_add, dotProduct_comm]
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h1 | h1
      · rw [if_pos h1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hone j i h1)).trans (hle i)
      · rw [if_neg h1.ne, neg_eq_zero.mp (h.orthogonal j i h1), abs_zero, mul_zero]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_add_distrib] at hsum
  have h1 := sum_ite_le (Finset.univ.erase j) (fun i => (i : ℕ) + 1 = j) (c := |g j| - 1) (by omega)
    fun i i' h h' => Fin.ext (by omega)
  have h2 := sum_ite_le (Finset.univ.erase j) (fun i => (j : ℕ) + 1 = i) (c := |g j|) hpos.le
    fun i i' h h' => Fin.ext (by omega)
  have h3 : g j * (v j ⬝ᵥ v j) = -∑ i ∈ Finset.univ.erase j, g i * (v i ⬝ᵥ v j) :=
    eq_neg_of_add_eq_zero_left hdot
  have h4 : |g j| * 2 ≤ |g j * (v j ⬝ᵥ v j)| := by
    have h5 := h.square_le j
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (by omega) (le_abs_self _)) hpos.le
  rw [h3, abs_neg] at h4
  omega

/-- A set is irreducible when none of its nonempty proper subsets contains, with each element, all
elements of the set that are linked to it. -/
theorem isIrreducible_iff (S : Set (Fin n → ℤ)) : IsIrreducible S ↔
    ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, ∀ w ∈ S, IsLinked v w → w ∈ T) → T = S := by
  constructor
  · rintro h T hT ⟨v, hv⟩ hc
    refine hT.antisymm fun w hw => ?_
    have h1 := h v (hT hv) w hw
    clear hw
    induction h1 with
    | refl => exact hv
    | tail _ hbc ih => exact hc _ ih _ hbc.1 hbc.2
  · intro h v hv w hw
    have h1 := h {u ∈ S | Relation.ReflTransGen (fun a b => b ∈ S ∧ IsLinked a b) v u}
      (Set.sep_subset _ _) ⟨v, hv, .refl⟩ fun a ha b hb hab => ⟨hb, ha.2.tail ⟨hb, hab⟩⟩
    exact (h1.symm ▸ hw : w ∈ {u ∈ S | _}).2

/-- The subset `e₁ - e₂`, `e₂ - e₃`, `-e₂ - e₁` of `𝐃³` is irreducible: all its elements contain
`e₂`. -/
theorem isIrreducible_firstTriple :
    IsIrreducible (Set.range ![![1, -1, 0], ![0, 1, -1], ![-1, -1, 0]]) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  refine .single ⟨⟨j, rfl⟩, (isLinked_iff _ _).mpr ⟨1, ?_⟩⟩
  revert i j
  decide

/-- The linear subset `2 e₁`, `2 e₂` of `𝐃²` is not irreducible. -/
theorem not_isIrreducible : IsLinearSubset ![![2, 0], ![0, 2]] ∧
    ¬ IsIrreducible (Set.range ![![2, 0], ![0, 2]]) := by
  refine ⟨⟨by decide, by decide, by decide⟩, fun h => ?_⟩
  have h1 := (isIrreducible_iff _).mp h {![2, 0]} (Set.singleton_subset_iff.mpr ⟨0, rfl⟩)
    (Set.singleton_nonempty _) (by
      rintro _ rfl _ ⟨i, rfl⟩ hi
      rw [isLinked_iff] at hi
      revert i
      decide)
  have h2 : ![0, 2] ∈ ({![2, 0]} : Set (Fin 2 → ℤ)) := h1 ▸ ⟨1, rfl⟩
  exact absurd (congrFun h2 0) (by decide)

end Published3.Lisca.SubsetSanity
