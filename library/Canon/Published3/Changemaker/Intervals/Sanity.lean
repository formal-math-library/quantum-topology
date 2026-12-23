/-
Tests for the relations of two intervals of a linear lattice.
-/
import Canon.Published3.Changemaker.Intervals
import Canon.Published3.Changemaker.LinearLattice.Sanity

/-!
# Tests for the relations of two intervals of a linear lattice

The product of the classes of two intervals is `-1` when they are consecutive and `0` when they are
distant; when they share an endpoint, it is one more than the sum of `a_v - 2` over the common
generators.  Two intervals abut exactly when they have a place in common at which the chain of
generators is cut; so of three different intervals that abut a fourth one some two abut.  Two
intervals that meet and share no endpoint differ by two distant intervals.
-/

namespace Published3.IntervalsSanity

open Matrix Lisca.LinearLatticeSanity LinearLatticeSumSanity

variable {m : ℕ} {n : Fin m → ℕ}

/-- The generators `x_i, …, x_j` of the summand `L_s`. -/
abbrev run (s : Fin m) (i j : Fin (n s)) : Finset (Σ s, Fin (n s)) :=
  (Finset.Icc i j).map (Function.Embedding.sigmaMk s)

/-- An interval has only one pair of ends. -/
theorem isIntervalFromTo_run_iff {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j) :
    IsIntervalFromTo (run s i j) s k l ↔ i = k ∧ j = l := by
  constructor
  · rintro ⟨hkl, e⟩
    have e' := Finset.map_injective _ e
    have h1 := Finset.mem_Icc.1 (e' ▸ Finset.left_mem_Icc.2 hij)
    have h2 := Finset.mem_Icc.1 (e' ▸ Finset.right_mem_Icc.2 hij)
    have h3 := Finset.mem_Icc.1 (e'.symm ▸ Finset.left_mem_Icc.2 hkl)
    have h4 := Finset.mem_Icc.1 (e'.symm ▸ Finset.right_mem_Icc.2 hkl)
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨hij, rfl⟩

/-- An interval lies in one summand only. -/
theorem eq_of_isIntervalFromTo_run {s t : Fin m} {i j : Fin (n s)} {k l : Fin (n t)} (hij : i ≤ j)
    (h : IsIntervalFromTo (run s i j) t k l) : s = t := by
  have hi : (⟨s, i⟩ : Σ s, Fin (n s)) ∈ run s i j :=
    Finset.mem_map.2 ⟨i, Finset.left_mem_Icc.2 hij, rfl⟩
  rw [h.2] at hi
  obtain ⟨p, -, hp⟩ := Finset.mem_map.1 hi
  exact (congrArg Sigma.fst hp).symm

/-! ### The product of two intervals -/

/-- The product of two runs of a chain in which all weights are two. -/
theorem sum_chain_two {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) :
    ∑ u ∈ Finset.Icc i j, ∑ v ∈ Finset.Icc k l,
        ((if u = v then 2 else 0) - (if u + 1 = v ∨ v + 1 = u then 1 else 0) : ℤ) =
      (if i = k then 1 else 0) + (if j = l then 1 else 0) - (if i = l + 1 then 1 else 0) -
        if k = j + 1 then 1 else 0 := by
  have h : ∀ u : ℕ, ∑ v ∈ Finset.Icc k l,
      ((if u = v then 2 else 0) - (if u + 1 = v ∨ v + 1 = u then 1 else 0) : ℤ) =
        (if u = k then 1 else 0) + (if u = l then 1 else 0) - (if u + 1 = k then 1 else 0) -
          if u = l + 1 then 1 else 0 := by
    intro u
    induction l, hkl using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      split_ifs <;> omega
    | succ l hkl ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hkl), ih]
      split_ifs <;> omega
  simp only [h]
  induction j, hij using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    split_ifs <;> omega
  | succ j hij ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hij), ih]
    split_ifs <;> omega

/-- The product of the classes of two sets of generators is the sum of the products. -/
theorem vertexSum_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (T T' : Finset ι) : vertexSum T ⬝ᵥ M *ᵥ vertexSum T' = ∑ u ∈ T, ∑ v ∈ T', M u v := by
  simp only [dotProduct, mulVec, vertexSum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- **The product of the classes of two intervals** of one summand, by their ends: the sum of
`a_v - 2` over the common generators, with `1` more for each common endpoint and `1` less for each
end of one that is followed by the other. -/
theorem form_run (a : (s : Fin m) → Fin (n s) → ℤ) {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j)
    (hkl : k ≤ l) :
    vertexSum (run s i j) ⬝ᵥ linearLatticeSum a *ᵥ vertexSum (run s k l) =
      ∑ v ∈ run s i j ∩ run s k l, (a v.1 v.2 - 2) +
        ((if i = k then 1 else 0) + (if j = l then 1 else 0) - (if (i : ℕ) = l + 1 then 1 else 0) -
          if (k : ℕ) = j + 1 then 1 else 0) := by
  have key := sum_chain_two (i := i) (j := j) (k := k) (l := l) hij hkl
  rw [← Fin.map_valEmbedding_Icc, ← Fin.map_valEmbedding_Icc] at key
  simp only [Finset.sum_map, Fin.valEmbedding_apply, ← Fin.ext_iff] at key
  rw [vertexSum_dotProduct, ← key, ← Finset.map_inter]
  simp only [Finset.sum_map, Function.Embedding.sigmaMk_apply, linearLatticeSum_same,
    linearLattice_apply]
  rw [← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  change _ = (if u ∈ Finset.Icc k l then a s u - 2 else 0) + _
  rw [← Finset.sum_ite_eq (Finset.Icc k l) u fun _ => a s u - 2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> omega

/-- Consecutive intervals have the product `-1`. -/
theorem form_of_consecutive (a : (s : Fin m) → Fin (n s) → ℤ) {T T' : Finset (Σ s, Fin (n s))}
    (h : ConsecutiveIntervals T T') :
    vertexSum T ⬝ᵥ linearLatticeSum a *ᵥ vertexSum T' = -1 := by
  obtain ⟨s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩ := h
  have hd : run s i j ∩ run s k l = ∅ := by
    rw [← Finset.map_inter, Finset.map_eq_empty]
    ext v
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  rw [form_run a hij hkl, hd, Finset.sum_empty]
  split_ifs <;> omega

/-- Intervals with a common endpoint have a positive product when the weights are at least two: it
is one more than the sum of `a_v - 2` over the common generators. -/
theorem form_of_shareEndpoint (a : (s : Fin m) → Fin (n s) → ℤ) {T T' : Finset (Σ s, Fin (n s))}
    (h : IntervalsShareEndpoint T T') :
    vertexSum T ⬝ᵥ linearLatticeSum a *ᵥ vertexSum T' = ∑ v ∈ T ∩ T', (a v.1 v.2 - 2) + 1 := by
  obtain ⟨hne, s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩ := h
  have hne' : ¬ (i = k ∧ j = l) := fun e => hne (by rw [e.1, e.2])
  rw [form_run a hij hkl]
  congr 1
  split_ifs <;> omega

/-- Distant intervals are orthogonal. -/
theorem form_of_distant (a : (s : Fin m) → Fin (n s) → ℤ) {T T' : Finset (Σ s, Fin (n s))}
    (h : DistantIntervals T T') : vertexSum T ⬝ᵥ linearLatticeSum a *ᵥ vertexSum T' = 0 := by
  obtain ⟨s, t, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩ := h
  rcases eq_or_ne s t with rfl | hst
  · have h := h rfl
    have hd : run s i j ∩ run s k l = ∅ := by
      rw [← Finset.map_inter, Finset.map_eq_empty]
      ext v
      simp only [Finset.mem_inter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [form_run a hij hkl, hd, Finset.sum_empty]
    split_ifs <;> omega
  · rw [vertexSum_dotProduct]
    simp only [Finset.sum_map, Function.Embedding.sigmaMk_apply, linearLatticeSum_ne a hst,
      Finset.sum_const_zero]

/-! ### The relations by the ends of the intervals -/

/-- Two intervals of one summand are consecutive when one begins right after the other ends. -/
theorem consecutive_run_iff {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j) (hkl : k ≤ l) :
    ConsecutiveIntervals (run s i j) (run s k l) ↔ (i : ℕ) = l + 1 ∨ (k : ℕ) = j + 1 := by
  constructor
  · rintro ⟨t, i', j', k', l', h1, h2, h⟩
    obtain rfl := eq_of_isIntervalFromTo_run hij h1
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hij).1 h1
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hkl).1 h2
    exact h
  · exact fun h => ⟨s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩

/-- Two intervals of one summand share an endpoint when they have exactly one end in common, the
first or the last one. -/
theorem shareEndpoint_run_iff {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j) (hkl : k ≤ l) :
    IntervalsShareEndpoint (run s i j) (run s k l) ↔ i = k ∧ j ≠ l ∨ i ≠ k ∧ j = l := by
  have hne : run s i j ≠ run s k l ↔ ¬ (i = k ∧ j = l) := by
    rw [Ne, ← isIntervalFromTo_run_iff hij]
    exact not_congr ⟨fun e => ⟨hkl, e⟩, And.right⟩
  constructor
  · rintro ⟨h0, t, i', j', k', l', h1, h2, h⟩
    obtain rfl := eq_of_isIntervalFromTo_run hij h1
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hij).1 h1
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hkl).1 h2
    have := hne.1 h0
    tauto
  · exact fun h => ⟨hne.2 (by tauto), s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, by tauto⟩

/-- Two intervals of one summand are distant when a generator lies between them. -/
theorem distant_run_iff {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j) (hkl : k ≤ l) :
    DistantIntervals (run s i j) (run s k l) ↔ ∃ v, j < v ∧ v < k ∨ l < v ∧ v < i := by
  constructor
  · rintro ⟨t, t', i', j', k', l', h1, h2, h⟩
    obtain rfl := eq_of_isIntervalFromTo_run hij h1
    obtain rfl := eq_of_isIntervalFromTo_run hkl h2
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hij).1 h1
    obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hkl).1 h2
    rcases h rfl with h | h
    · exact ⟨⟨j + 1, by omega⟩, Or.inl ⟨Fin.lt_def.2 (by simp), Fin.lt_def.2 h⟩⟩
    · exact ⟨⟨l + 1, by omega⟩, Or.inr ⟨Fin.lt_def.2 (by simp), Fin.lt_def.2 h⟩⟩
  · exact fun ⟨v, h⟩ => ⟨s, s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, fun _ => by omega⟩

/-- Two different intervals of one summand abut when they are cut out of the chain of generators at
a common place, before the generator with the number `p`. -/
theorem abutting_of_cut {s : Fin m} {i j k l : Fin (n s)} (hij : i ≤ j) (hkl : k ≤ l)
    (hne : run s i j ≠ run s k l) (p : ℕ) (h : (i : ℕ) = p ∨ (j : ℕ) + 1 = p)
    (h' : (k : ℕ) = p ∨ (l : ℕ) + 1 = p) : AbuttingIntervals (run s i j) (run s k l) := by
  have hne' : ¬ (i = k ∧ j = l) := fun e => hne (by rw [e.1, e.2])
  refine (or_congr (consecutive_run_iff hij hkl) (shareEndpoint_run_iff hij hkl)).2 ?_
  omega

/-- The order of two abutting intervals does not matter, and they are different. -/
theorem abutting_symm {T T' : Finset (Σ s, Fin (n s))} (h : AbuttingIntervals T T') :
    AbuttingIntervals T' T ∧ T ≠ T' := by
  rcases h with ⟨s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩ |
    ⟨hne, s, i, j, k, l, ⟨hij, rfl⟩, ⟨hkl, rfl⟩, h⟩
  · have hne : run s i j ≠ run s k l := fun e => by
      have e' := (isIntervalFromTo_run_iff hij).1 ⟨hkl, e⟩
      omega
    exact ⟨Or.inl ((consecutive_run_iff hkl hij).2 h.symm), hne⟩
  · exact ⟨Or.inr ⟨hne.symm, s, k, l, i, j, ⟨hkl, rfl⟩, ⟨hij, rfl⟩, h.imp Eq.symm Eq.symm⟩, hne⟩

/-- **Of three different intervals that abut a fourth one some two abut.** -/
theorem exists_abutting {T T₁ T₂ T₃ : Finset (Σ s, Fin (n s))} (h₁ : AbuttingIntervals T T₁)
    (h₂ : AbuttingIntervals T T₂) (h₃ : AbuttingIntervals T T₃) (h₁₂ : T₁ ≠ T₂) (h₁₃ : T₁ ≠ T₃)
    (h₂₃ : T₂ ≠ T₃) :
    AbuttingIntervals T₁ T₂ ∨ AbuttingIntervals T₁ T₃ ∨ AbuttingIntervals T₂ T₃ := by
  have key : ∀ {U}, AbuttingIntervals T U → ∃ s i j k l, IsIntervalFromTo T s i j ∧
      IsIntervalFromTo U s k l ∧ (((k : ℕ) = i ∨ (l : ℕ) + 1 = i) ∨
        ((k : ℕ) = j + 1 ∨ (l : ℕ) + 1 = j + 1)) := by
    rintro U (⟨s, i, j, k, l, h, h', e⟩ | ⟨-, s, i, j, k, l, h, h', e⟩)
    · exact ⟨s, i, j, k, l, h, h', by omega⟩
    · exact ⟨s, i, j, k, l, h, h', by omega⟩
  obtain ⟨s, i, j, k₁, l₁, ⟨hij, rfl⟩, ⟨hkl₁, rfl⟩, e₁⟩ := key h₁
  obtain ⟨t, i', j', k₂, l₂, h, ⟨hkl₂, rfl⟩, e₂⟩ := key h₂
  obtain rfl := eq_of_isIntervalFromTo_run hij h
  obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hij).1 h
  obtain ⟨t, i', j', k₃, l₃, h, ⟨hkl₃, rfl⟩, e₃⟩ := key h₃
  obtain rfl := eq_of_isIntervalFromTo_run hij h
  obtain ⟨rfl, rfl⟩ := (isIntervalFromTo_run_iff hij).1 h
  rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
  · exact Or.inl (abutting_of_cut hkl₁ hkl₂ h₁₂ _ e₁ e₂)
  · rcases e₃ with e₃ | e₃
    · exact Or.inr (Or.inl (abutting_of_cut hkl₁ hkl₃ h₁₃ _ e₁ e₃))
    · exact Or.inr (Or.inr (abutting_of_cut hkl₂ hkl₃ h₂₃ _ e₂ e₃))
  · rcases e₃ with e₃ | e₃
    · exact Or.inr (Or.inr (abutting_of_cut hkl₂ hkl₃ h₂₃ _ e₂ e₃))
    · exact Or.inr (Or.inl (abutting_of_cut hkl₁ hkl₃ h₁₃ _ e₁ e₃))
  · exact Or.inl (abutting_of_cut hkl₁ hkl₂ h₁₂ _ e₁ e₂)

/-- **Two intervals that meet and share no endpoint** differ by a pair of distant intervals. -/
theorem exists_distant_union {s : Fin m} {i j k l : Fin (n s)}
    (h : (run s i j ∩ run s k l).Nonempty) (h1 : i ≠ k) (h2 : j ≠ l) :
    ∃ U V, DistantIntervals U V ∧
      run s i j \ run s k l ∪ run s k l \ run s i j = U ∪ V := by
  obtain ⟨v, hv⟩ := h
  rw [← Finset.map_inter] at hv
  obtain ⟨v, hv, -⟩ := Finset.mem_map.1 hv
  simp only [Finset.mem_inter, Finset.mem_Icc] at hv
  have main : ∀ a b c d : Fin (n s), a < b → b ≤ v → v ≤ c → c < d →
      (∀ w, (i ≤ w ∧ w ≤ j) ∧ ¬ (k ≤ w ∧ w ≤ l) ∨ (k ≤ w ∧ w ≤ l) ∧ ¬ (i ≤ w ∧ w ≤ j) ↔
        a ≤ w ∧ w < b ∨ c < w ∧ w ≤ d) →
      ∃ U V, DistantIntervals U V ∧
        run s i j \ run s k l ∪ run s k l \ run s i j = U ∪ V := by
    intro a b c d hab hbv hvc hcd hw
    refine ⟨run s a ⟨b - 1, by omega⟩, run s ⟨c + 1, by omega⟩ d, (distant_run_iff
      (Fin.le_def.2 (by simp; omega)) (Fin.le_def.2 (by simp; omega))).2 ⟨v, Or.inl
        ⟨Fin.lt_def.2 (by simp; omega), Fin.lt_def.2 (by simp; omega)⟩⟩, ?_⟩
    rw [← Finset.map_union, ← Finset.map_sdiff, ← Finset.map_sdiff, ← Finset.map_union]
    congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc]
    rw [hw]
    simp only [Fin.le_def]
    omega
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2
  · exact main i k j l h1 (by omega) (by omega) h2 fun w => by omega
  · exact main i k l j h1 (by omega) (by omega) h2 fun w => by omega
  · exact main k i j l h1 (by omega) (by omega) h2 fun w => by omega
  · exact main k i l j h1 (by omega) (by omega) h2 fun w => by omega

/-! ### Values in a sum of two linear lattices with four generators each -/

/-- `{x₀, x₁}` and `{x₂, x₃}` are consecutive; `{x₀, x₁}` is not consecutive with the interval
`{x₁, x₂}`, nor with intervals of the other summand. -/
theorem consecutive_examples :
    ConsecutiveIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 2⟩, ⟨0, 3⟩} ∧
      ¬ ConsecutiveIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 1⟩, ⟨0, 2⟩} ∧
      ¬ ConsecutiveIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨1, 2⟩, ⟨1, 3⟩} := by
  decide +kernel

/-- `{x₀, x₁}` and `{x₀, x₁, x₂}` share the endpoint `x₀`; `{x₀, x₁}` and `{x₁, x₂}` share none. -/
theorem shareEndpoint_examples :
    IntervalsShareEndpoint (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩} ∧
      ¬ IntervalsShareEndpoint (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 1⟩, ⟨0, 2⟩} := by
  decide +kernel

/-- `{x₁}` abuts `{x₂, x₃}` and `{x₁, x₂}`; it does not abut `{x₀, x₁, x₂}` or `{x₃}`. -/
theorem abutting_examples :
    AbuttingIntervals (n := fun _ : Fin 2 => 4) {⟨0, 1⟩} {⟨0, 2⟩, ⟨0, 3⟩} ∧
      AbuttingIntervals (n := fun _ : Fin 2 => 4) {⟨0, 1⟩} {⟨0, 1⟩, ⟨0, 2⟩} ∧
      ¬ AbuttingIntervals (n := fun _ : Fin 2 => 4) {⟨0, 1⟩} {⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩} ∧
      ¬ AbuttingIntervals (n := fun _ : Fin 2 => 4) {⟨0, 1⟩} {⟨0, 3⟩} := by
  decide +kernel

/-- `{x₀, x₁}` and `{x₃}` are distant, as are intervals of different summands; `{x₀, x₁}` and
`{x₂, x₃}` are not. -/
theorem distant_examples :
    DistantIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 3⟩} ∧
      DistantIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨1, 1⟩, ⟨1, 2⟩} ∧
      ¬ DistantIntervals (n := fun _ : Fin 2 => 4) {⟨0, 0⟩, ⟨0, 1⟩} {⟨0, 2⟩, ⟨0, 3⟩} := by
  decide +kernel

end Published3.IntervalsSanity
