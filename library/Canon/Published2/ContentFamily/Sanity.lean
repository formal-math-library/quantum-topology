import Canon.Lemmas.Links2.ContentFamily
import Canon.Published.Young.StandardTableau
import Canon.Published2.ContentFamily
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests of content vectors and their families

The contents of a standard tableau are a content vector, and with three entries there are no others.
All content vectors together are a family, and so is the joint spectrum of the Jucys–Murphy elements
on a unitary representation.
-/

namespace Published2.ContentFamilySanity

section

open scoped InnerProductSpace

/-- Property. The joint spectrum of the Jucys–Murphy elements is a family of content vectors. Here
`x i` and `s i` are the operators on a unitary representation `V` of the Jucys–Murphy elements, the
first of which is `0`, and of the adjacent transpositions. -/
theorem isContentFamily_spectrum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (x s : Fin n → V →ₗ[ℂ] V) (h0 : ∀ i : Fin n, (i : ℕ) = 0 → x i = 0)
    (hs : ∀ i v, s i (s i v) = v)
    (hb : ∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ∀ v,
      s i (s j (s i v)) = s j (s i (s j v)))
    (hx : ∀ i j : Fin n, (i : ℕ) + 1 = j → ∀ v, s i (x i v) + v = x j (s i v))
    (hc : ∀ i j k : Fin n, (i : ℕ) + 1 = j → k ≠ i → k ≠ j → ∀ v, s i (x k v) = x k (s i v))
    (hs' : ∀ i, (s i).IsSymmetric) (hx' : ∀ i, (x i).IsSymmetric) :
    IsContentFamily {a : Fin n → ℤ | ∃ v ≠ 0, ∀ i, x i v = (a i : ℂ) • v} := by
  have hxs (i j : Fin n) (hij : (i : ℕ) + 1 = j) (v : V) : x i (s i v) = s i (x j v) - v := by
    have h := congrArg (s i) (hx i j hij (s i v))
    rw [map_add, hs, hs] at h
    rw [← h, add_sub_cancel_right]
  -- the eigenvectors for different eigenvalues are orthogonal
  have horth (i : Fin n) (c d : ℤ) (v w : V) (hv : x i v = (c : ℂ) • v) (hw : x i w = (d : ℂ) • w)
      (hcd : c ≠ d) : ⟪v, w⟫_ℂ = 0 := by
    have h := hx' i v w
    rw [hv, hw, inner_smul_left, inner_smul_right, map_intCast] at h
    have h1 : ((c : ℂ) - d) * ⟪v, w⟫_ℂ = 0 := by rw [sub_mul, h, sub_self]
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (by exact_mod_cast hcd))
  have hsign (a : Fin n → ℤ) (v : V) (ha : ∀ i, x i v = (a i : ℂ) • v) (i j : Fin n)
      (hij : (i : ℕ) + 1 = j) (e : ℤ) (he : e = 1 ∨ e = -1) (h : a j = a i + e) :
      s i v = (e : ℂ) • v := by
    have he2 : (e : ℂ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have h1 : x i (s i v - (e : ℂ) • v) = (a j : ℂ) • (s i v - (e : ℂ) • v) := by
      rw [map_sub, map_smul, hxs i j hij, ha j, map_smul, ha i, h]
      push_cast
      have h5 := congrArg (fun c : ℂ => c • v) he2
      simp only [one_smul, mul_smul] at h5
      nth_rw 2 [← h5]
      module
    have h2 := horth i _ _ _ _ h1 (ha i) (by omega)
    have h3 : s i (s i v - (e : ℂ) • v) = -(e : ℂ) • (s i v - (e : ℂ) • v) := by
      rw [map_sub, map_smul, hs]
      have h5 := congrArg (fun c : ℂ => c • v) he2
      simp only [one_smul, mul_smul] at h5
      nth_rw 1 [← h5]
      module
    have h4 := hs' i (s i v - (e : ℂ) • v) v
    rw [h3, inner_smul_left, h2, mul_zero] at h4
    have h5 : ⟪s i v - (e : ℂ) • v, s i v - (e : ℂ) • v⟫_ℂ = 0 := by
      rw [inner_sub_right, ← h4, inner_smul_right, h2, mul_zero, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h5)
  have hne : ∀ a : Fin n → ℤ, (∃ v ≠ 0, ∀ i, x i v = (a i : ℂ) • v) →
      ∀ i j : Fin n, (i : ℕ) + 1 = j → a i ≠ a j := by
    rintro a ⟨v, hv, ha⟩ i j hij hne
    have h1 : v = (a i : ℂ) • s i v - x i (s i v) := by
      rw [hxs i j hij, ha j, map_smul, hne, sub_sub_cancel]
    have h2 : ⟪v, v⟫_ℂ = 0 := by
      nth_rw 1 [h1]
      rw [inner_sub_left, hx' i, ha i, inner_smul_left, inner_smul_right, map_intCast,
        sub_self]
    exact hv (inner_self_eq_zero.1 h2)
  refine isContentFamily_of_local ?_ hne ?_ ?_
  · rintro a ⟨v, hv, ha⟩ i hi
    have h := ha i
    rw [h0 i hi, LinearMap.zero_apply] at h
    exact_mod_cast (smul_eq_zero.1 h.symm).resolve_right hv
  · rintro a ⟨v, hv, ha⟩ i j k hij hjk h hik
    obtain ⟨e, he, h⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ a j = a i + e := ⟨a j - a i, by omega, by omega⟩
    have h1 := hsign a v ha i j hij e he h
    have h2 := hsign a v ha j k hjk (-e) (by omega) (by omega)
    have h3 := hb i j k hij hjk v
    rw [h1, map_smul, h2, map_smul, map_smul, h1, map_smul, map_smul, h2, smul_smul, smul_smul,
      smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h3
    have h4 := (smul_eq_zero.1 h3).resolve_right hv
    rcases he with rfl | rfl <;> norm_num at h4
  · rintro a ⟨v, hv, ha⟩ i j hij h1 h2
    have hij' : i ≠ j := fun h => by subst h; omega
    refine ⟨((a j : ℂ) - a i) • s i v - v, fun hw => ?_, fun k => ?_⟩
    · have h3 : ((a j : ℂ) - a i) • s i v = v := sub_eq_zero.1 hw
      have h4 : ((a j : ℂ) - a i) • v = s i v := by
        have := congrArg (s i) h3
        rwa [map_smul, hs] at this
      rw [← h4, smul_smul] at h3
      have h5 : (((a j : ℂ) - a i) * (a j - a i) - 1) • v = 0 := by
        rw [sub_smul, h3, one_smul, sub_self]
      have h6 : ((a j - a i - 1) * (a j - a i + 1) : ℤ) = 0 := by
        have := (smul_eq_zero.1 h5).resolve_right hv
        have h7 : (((a j - a i) * (a j - a i) - 1 : ℤ) : ℂ) = 0 := by push_cast; exact this
        linear_combination Int.cast_eq_zero.1 h7
      rcases mul_eq_zero.1 h6 with h | h
      · exact h1 (by omega)
      · exact h2 (by omega)
    · by_cases hki : k = i
      · subst hki
        rw [map_sub, map_smul, hxs k j hij, ha j, map_smul, ha k, Function.comp_apply,
          Equiv.swap_apply_left]
        module
      by_cases hkj : k = j
      · subst hkj
        rw [map_sub, map_smul, ← hx i k hij, ha i, map_smul, ha k, Function.comp_apply,
          Equiv.swap_apply_right]
        module
      · rw [map_sub, map_smul, ← hc i j k hij hki hkj, ha k, map_smul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hki hkj]
        module

end

/-- The exchange of two neighbours keeps the order of all other pairs of places. -/
private theorem swap_lt_swap {n : ℕ} {i j x y : Fin n} (hij : (i : ℕ) + 1 = j) (hxy : x < y)
    (h : x = i → y ≠ j) : Equiv.swap i j x < Equiv.swap i j y := by
  have h' : (x : ℕ) = i → (y : ℕ) ≠ j := fun h1 h2 => h (Fin.ext h1) (Fin.ext h2)
  rw [Fin.lt_def] at hxy ⊢
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

/-- Property. The set of all content vectors is a family, the largest one. -/
theorem isContentFamily_setOf_isContentVector (n : ℕ) :
    IsContentFamily {a : Fin n → ℤ | IsContentVector a} := by
  refine ⟨fun a ha => ha, fun a (ha : IsContentVector a) i j hij h1 h2 => ?_⟩
  -- the first two entries are not exchanged
  have hi : (i : ℕ) ≠ 0 := fun hi => by
    obtain ⟨p, hp, h⟩ := ha.exists_before j (by omega)
    rw [Fin.lt_def] at hp
    obtain rfl : p = i := Fin.ext (by omega)
    omega
  have h0 (q : Fin n) : (Equiv.swap i j q : ℕ) = 0 ↔ (q : ℕ) = 0 := by
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4 <;> simp only [Fin.ext_iff] at * <;> omega
  refine ⟨fun q hq => ha.first_eq_zero _ ((h0 q).2 hq), fun q hq => ?_, fun p q hpq h => ?_⟩
  · obtain ⟨p, hp, h⟩ := ha.exists_before (Equiv.swap i j q) (mt (h0 q).1 hq)
    refine ⟨Equiv.swap i j p, ?_, by simpa using h⟩
    simpa using swap_lt_swap hij hp fun h3 h4 => by
      rw [h3, h4] at h
      omega
  · have hlt := swap_lt_swap hij hpq fun h3 h4 => by
      subst h3 h4
      exact ha.ne_next hij (by simpa using h.symm)
    obtain ⟨⟨r, h3, h4, h5⟩, t, h6, h7, h8⟩ := ha.exists_between _ _ hlt h
    have key {r : Fin n} (h3 : Equiv.swap i j p < r) (h4 : r < Equiv.swap i j q)
        (h5 : a r = a (Equiv.swap i j q) - 1 ∨ a r = a (Equiv.swap i j q) + 1) :
        p < Equiv.swap i j r ∧ Equiv.swap i j r < q := by
      have h : a (Equiv.swap i j p) = a (Equiv.swap i j q) := h
      constructor
      · simpa using swap_lt_swap hij h3 fun h6 h7 => by
          rw [← h, h6, h7] at h5
          omega
      · simpa using swap_lt_swap hij h4 fun h6 h7 => by
          rw [h6, h7] at h5
          omega
    obtain ⟨h9, h10⟩ := key h3 h4 (.inl h5)
    obtain ⟨h11, h12⟩ := key h6 h7 (.inr h8)
    exact ⟨⟨_, h9, h10, by simpa using h5⟩, _, h11, h12, by simpa using h8⟩

/-- Example. The content vectors with three entries are the sequences of contents of the four
standard tableaux with three boxes. -/
theorem isContentVector_three_iff (a : Fin 3 → ℤ) : IsContentVector a ↔
    a = ![0, 1, 2] ∨ a = ![0, 1, -1] ∨ a = ![0, -1, 1] ∨ a = ![0, -1, -2] := by
  constructor
  · intro h
    have h0 := h.first_eq_zero 0 rfl
    obtain ⟨p, hp, h1⟩ := h.exists_before 1 (by decide)
    obtain ⟨r, hr, h2⟩ := h.exists_before 2 (by decide)
    obtain rfl : p = 0 := (by decide : ∀ p : Fin 3, p < 1 → p = 0) p hp
    have h3 := h.ne_next (i := 1) (j := 2) rfl
    have h4 := h.ne_next_next (i := 0) (k := 2) rfl
    have h5 : a r = a 0 ∨ a r = a 1 := by
      obtain rfl | rfl := (by decide : ∀ r : Fin 3, r < 2 → r = 0 ∨ r = 1) r hr <;> simp
    have key (b : Fin 3 → ℤ) (e1 : a 0 = b 0) (e2 : a 1 = b 1) (e3 : a 2 = b 2) : a = b :=
      funext fun i => by fin_cases i <;> assumption
    obtain h | h | h | h : (a 1 = 1 ∧ a 2 = 2) ∨ (a 1 = 1 ∧ a 2 = -1) ∨ (a 1 = -1 ∧ a 2 = 1) ∨
        (a 1 = -1 ∧ a 2 = -2) := by omega
    exacts [.inl (key _ h0 h.1 h.2), .inr (.inl (key _ h0 h.1 h.2)),
      .inr (.inr (.inl (key _ h0 h.1 h.2))), .inr (.inr (.inr (key _ h0 h.1 h.2)))]
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide, by decide⟩

/-- Example. The sequence of contents of a square of four boxes. -/
theorem isContentVector_square : IsContentVector (![0, 1, -1, 0] : Fin 4 → ℤ) :=
  ⟨by decide, by decide, by decide⟩

/-- Property. The contents of the boxes `1, …, n` of a standard tableau are a content vector. -/
theorem isContentVector_content {n : ℕ} {μ : YoungDiagram}
    (t : Published.Young.StandardTableau μ.cells n) :
    IsContentVector fun i => Published.Young.content (t.1.symm i) := by
  have hmem {i j : ℕ} (c : μ.cells) (h1 : i ≤ c.1.1) (h2 : j ≤ c.1.2) : (i, j) ∈ μ.cells :=
    μ.isLowerSet (Prod.mk_le_mk.2 ⟨h1, h2⟩) c.2
  -- the entries grow to the right and downwards
  have hle (c d : μ.cells) (h1 : c.1.1 ≤ d.1.1) (h2 : c.1.2 ≤ d.1.2) : t.1 c ≤ t.1 d := by
    let e : μ.cells := ⟨(c.1.1, d.1.2), hmem d h1 le_rfl⟩
    refine le_trans (b := t.1 e) ?_ ?_
    · rcases h2.eq_or_lt with h | h
      · exact (congrArg t.1 (Subtype.ext (Prod.ext rfl h) : c = e)).le
      · exact (t.2.1 c e rfl h).le
    · rcases h1.eq_or_lt with h | h
      · exact (congrArg t.1 (Subtype.ext (Prod.ext h rfl) : e = d)).le
      · exact (t.2.2 e d rfl h).le
  have hlt (c d : μ.cells) (h1 : c.1.1 ≤ d.1.1) (h2 : c.1.2 ≤ d.1.2) (h : c.1 ≠ d.1) :
      t.1 c < t.1 d := (hle c d h1 h2).lt_of_ne fun h3 => h (congrArg _ (t.1.injective h3))
  -- the boxes above and on the left of a given one
  have hup (q : Fin n) (h : 0 < (t.1.symm q).1.1) : ∃ r < q,
      (t.1.symm r).1 = ((t.1.symm q).1.1 - 1, (t.1.symm q).1.2) := by
    let d : μ.cells := ⟨_, hmem (t.1.symm q) (Nat.sub_le _ 1) le_rfl⟩
    refine ⟨t.1 d, ?_, by simp [d]⟩
    simpa using hlt d (t.1.symm q) (Nat.sub_le _ 1) le_rfl fun h1 => by
      have := congrArg Prod.fst h1
      simp only [d] at this
      omega
  have hleft (q : Fin n) (h : 0 < (t.1.symm q).1.2) : ∃ r < q,
      (t.1.symm r).1 = ((t.1.symm q).1.1, (t.1.symm q).1.2 - 1) := by
    let d : μ.cells := ⟨_, hmem (t.1.symm q) le_rfl (Nat.sub_le _ 1)⟩
    refine ⟨t.1 d, ?_, by simp [d]⟩
    simpa using hlt d (t.1.symm q) le_rfl (Nat.sub_le _ 1) fun h1 => by
      have := congrArg Prod.snd h1
      simp only [d] at this
      omega
  simp only [Published.Young.content]
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun p q hpq h => ?_⟩
  · have h1 : (t.1.symm q).1.1 = 0 := by
      by_contra h
      obtain ⟨r, hr, -⟩ := hup q (Nat.pos_of_ne_zero h)
      exact absurd (Fin.lt_def.1 hr) (by omega)
    have h2 : (t.1.symm q).1.2 = 0 := by
      by_contra h
      obtain ⟨r, hr, -⟩ := hleft q (Nat.pos_of_ne_zero h)
      exact absurd (Fin.lt_def.1 hr) (by omega)
    omega
  · by_cases h1 : (t.1.symm q).1.1 = 0
    · have h2 : (t.1.symm q).1.2 ≠ 0 := fun h2 => by
        let o : Fin n := ⟨0, by omega⟩
        have h3 := hle (t.1.symm q) (t.1.symm o) (by omega) (by omega)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.le_def] at h3
        exact hq (Nat.le_zero.1 h3)
      obtain ⟨r, hr, h3⟩ := hleft q (Nat.pos_of_ne_zero h2)
      exact ⟨r, hr, .inl (by rw [h3]; simp only; omega)⟩
    · obtain ⟨r, hr, h3⟩ := hup q (Nat.pos_of_ne_zero h1)
      exact ⟨r, hr, .inr (by rw [h3]; simp only; omega)⟩
  · have h1 : (t.1.symm p).1.1 < (t.1.symm q).1.1 := by
      by_contra h1
      have h2 := hle (t.1.symm q) (t.1.symm p) (by omega) (by omega)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
      exact absurd hpq h2.not_gt
    obtain ⟨r, hr, h3⟩ := hleft q (by omega)
    obtain ⟨s, hs, h4⟩ := hup q (by omega)
    refine ⟨⟨r, ?_, hr, by rw [h3]; simp only; omega⟩, s, ?_, hs, by rw [h4]; simp only; omega⟩
    · simpa using hlt (t.1.symm p) (t.1.symm r) (by rw [h3]; simp only; omega)
        (by rw [h3]; simp only; omega) fun h5 => by
          have := congrArg Prod.fst (h5.trans h3)
          simp only at this
          omega
    · simpa using hlt (t.1.symm p) (t.1.symm s) (by rw [h4]; simp only; omega)
        (by rw [h4]; simp only; omega) fun h5 => by
          have := congrArg Prod.snd (h5.trans h4)
          simp only at this
          omega

/-- Non-example. The sequences `0, 2` and `2, 0` arise from each other by an exchange, but they are
no content vectors. -/
theorem not_isContentFamily_pair :
    ¬ IsContentFamily ({![0, 2], ![2, 0]} : Set (Fin 2 → ℤ)) := fun h =>
  absurd ((h.isContentVector _ (Or.inl rfl)).exists_before 1 (by decide)) (by decide)

/-- Non-example. The content vector `0, 1, -1` alone: its last two entries may be exchanged. -/
theorem not_isContentFamily_singleton : ¬ IsContentFamily {(![0, 1, -1] : Fin 3 → ℤ)} := fun h =>
  absurd (congrFun (h.swap_mem _ rfl 1 2 rfl (by decide) (by decide)) 1) (by decide)

end Published2.ContentFamilySanity
