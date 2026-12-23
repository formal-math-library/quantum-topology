/-
Tests for root systems with a small orbit.
-/
import Canon.Published2.ClassicalRoots.Sanity
import Canon.Published2.SmallOrbit
import Mathlib.Tactic.FieldSimp

/-!
# Tests for root systems with a small orbit

For the types `A`, `D` and `G₂` the reflection in a root maps roots to roots and the orbit to
itself, the orbit is a single orbit, and two distinct elements of it differ by a root or are
opposite. The three types exclude each other. The coordinates of the plates of Bourbaki are
examples.
-/

namespace Published2.SmallOrbitSanity

open SmallOrbit ClassicalRoots

/-! ### Simplices -/

section Simplex

variable {V : Type} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} {n : ℕ}
  {e : Fin (n + 1) → V} {c : ℚ}

/-- The square of a vertex of a simplex. -/
theorem simplex_self (h : ∑ i, e i = 0) (hc : ∀ i j, i ≠ j → B (e i) (e j) = c) (i : Fin (n + 1)) :
    B (e i) (e i) = -n * c := by
  have h0 : ∑ j, B (e i) (e j) = 0 := by rw [← map_sum, h, map_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => hc i j (Finset.ne_of_mem_erase hj).symm] at h0
  simp at h0
  linear_combination h0

/-- The reflection in the difference of two vertices exchanges them and fixes the others. -/
theorem simplex_reflection (h : ∑ i, e i = 0) (h0 : c ≠ 0)
    (hc : ∀ i j, i ≠ j → B (e i) (e j) = c) {i j : Fin (n + 1)} (hij : i ≠ j) :
    B (e i - e j) (e i - e j) ≠ 0 ∧ ∀ k,
      e k - (2 * B (e k) (e i - e j) / B (e i - e j) (e i - e j)) • (e i - e j) =
        e (Equiv.swap i j k) := by
  have h1 : B (e i - e j) (e i - e j) = -2 * (n + 1) * c := by
    simp only [map_sub, LinearMap.sub_apply, simplex_self h hc, hc i j hij, hc j i hij.symm]
    ring
  have h2 : (-2 * (n + 1) * c : ℚ) ≠ 0 := by
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    simp [this, h0]
  refine ⟨h1 ▸ h2, fun k => ?_⟩
  rw [h1]
  rcases eq_or_ne k i with rfl | hi
  · have h3 : 2 * B (e k) (e k - e j) / (-2 * (n + 1) * c) = 1 := by
      rw [div_eq_one_iff_eq h2, map_sub, simplex_self h hc, hc k j hij]
      ring
    rw [h3, Equiv.swap_apply_left]
    simp
  · rcases eq_or_ne k j with rfl | hj
    · have h3 : 2 * B (e k) (e i - e k) / (-2 * (n + 1) * c) = -1 := by
        rw [div_eq_iff h2, map_sub, simplex_self h hc, hc k i hi]
        ring
      rw [h3, Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj, map_sub, hc k i hi, hc k j hj]
      simp

/-- The reflection in a multiple of a vertex of a triangle exchanges the other two up to sign. -/
theorem triangle_reflection {e : Fin 3 → V} (h : ∑ i, e i = 0) (h0 : c ≠ 0)
    (hc : ∀ i j, i ≠ j → B (e i) (e j) = c) (i : Fin 3) (s : ℤˣ) :
    B (s • (3 • e i)) (s • (3 • e i)) ≠ 0 ∧ ∀ k,
      e k - (2 * B (e k) (s • (3 • e i)) / B (s • (3 • e i)) (s • (3 • e i))) • s • (3 • e i) =
        -e (Equiv.swap (i + 1) (i + 2) k) := by
  have h1 : B (e i) (e i) = -2 * c := simplex_self (n := 2) h hc i
  obtain ⟨q, hq, hs⟩ : ∃ q : ℚ, q ≠ 0 ∧ s • (3 • e i) = q • e i := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨3, by norm_num, by rw [one_smul]; module⟩
    · exact ⟨-3, by norm_num, by rw [Units.neg_smul, one_smul]; module⟩
  have h2 : B (q • e i) (q • e i) = -2 * q ^ 2 * c := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h1]
    ring
  have h3 : e 0 + e 1 + e 2 = 0 := by rw [← h, Fin.sum_univ_three]
  rw [hs, h2]
  refine ⟨by simp [hq, h0], fun k => ?_⟩
  have h4 : (2 * B (e k) (q • e i) / (-2 * q ^ 2 * c)) * q = -(B (e k) (e i) / c) := by
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [smul_smul, h4]
  rcases eq_or_ne k i with rfl | hk
  · rw [(by decide : ∀ k : Fin 3, Equiv.swap (k + 1) (k + 2) k = k) k, h1, mul_div_assoc,
      div_self h0]
    module
  · have h5 : e i + e k + e (Equiv.swap (i + 1) (i + 2) k) = 0 := by
      rw [← h3]
      fin_cases i <;> fin_cases k <;>
        first | exact absurd rfl hk | (simp <;> abel)
    rw [hc k i hk, div_self h0, neg_smul, one_smul, sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← h5]
    abel

/-! ### Frames -/

/-- The reflection in `±e_i ± e_j` exchanges `e_i` and `e_j` up to sign and fixes the others. -/
theorem frame_reflection {ι : Type} [DecidableEq ι] {e : ι → V} (h0 : c ≠ 0)
    (hc : ∀ i, B (e i) (e i) = c) (ho : B.iIsOrtho e) {i j : ι} (hij : i ≠ j) (s t : ℤˣ) :
    B (s • e i + t • e j) (s • e i + t • e j) ≠ 0 ∧ ∀ k,
      e k - (2 * B (e k) (s • e i + t • e j) / B (s • e i + t • e j) (s • e i + t • e j)) •
        (s • e i + t • e j) =
        (if k = i ∨ k = j then -(s * t) else 1 : ℤˣ) • e (Equiv.swap i j k) := by
  have h1 : B (s • e i + t • e j) (s • e i + t • e j) = 2 * c := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [Units.smul_def, hc, ho hij, ho hij.symm] <;> ring
  rw [h1]
  refine ⟨by simp [h0], fun k => ?_⟩
  rcases eq_or_ne k i with rfl | hi
  · rw [Equiv.swap_apply_left]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [Units.smul_def, hc, ho hij, h0]
  · rcases eq_or_ne k j with rfl | hj
    · rw [Equiv.swap_apply_right]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or t with rfl | rfl <;>
        simp [Units.smul_def, hc, ho hij.symm, h0]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
      simp [Units.smul_def, ho hi, ho hj, hi, hj]

/-- A reflection respects sums and signs. -/
theorem reflection_add (α x y : V) (s t : ℤˣ) :
    (s • x + t • y) - (2 * B (s • x + t • y) α / B α α) • α =
      s • (x - (2 * B x α / B α α) • α) + t • (y - (2 * B y α / B α α) • α) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp only [Units.smul_def, Units.val_one, Units.val_neg, one_smul, neg_smul, map_add, map_neg,
      LinearMap.add_apply, LinearMap.neg_apply] <;>
    module

/-- A reflection respects signs. -/
theorem reflection_smul (α x : V) (s : ℤˣ) :
    s • x - (2 * B (s • x) α / B α α) • α = s • (x - (2 * B x α / B α α) • α) := by
  simpa using reflection_add (B := B) α x 0 s 1

end Simplex

variable {V : Type} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} {R X : Set V}

/-! ### Type `A` -/

/-- Property. The reflection in a root maps roots to roots and the orbit to itself. -/
theorem isTypeA_reflection (h : IsTypeA B R X) {α : V} (hα : α ∈ R) : B α α ≠ 0 ∧
    (∀ y ∈ R, y - (2 * B y α / B α α) • α ∈ R) ∧ ∀ x ∈ X, x - (2 * B x α / B α α) • α ∈ X := by
  obtain ⟨n, e, c, -, h0, hs, hc, rfl, rfl⟩ := h
  obtain ⟨i, j, hij, rfl⟩ := hα
  obtain ⟨h1, h2⟩ := simplex_reflection hs h0 hc hij
  refine ⟨h1, ?_, ?_⟩
  · rintro _ ⟨k, l, hkl, rfl⟩
    refine ⟨_, _, (Equiv.swap i j).injective.ne hkl, ?_⟩
    have := reflection_add (B := B) (e i - e j) (e k) (e l) 1 (-1)
    simpa only [Units.neg_smul, one_smul, ← sub_eq_add_neg, h2] using this
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, (h2 k).symm⟩

/-- Property. Two distinct elements of the orbit differ by a root. -/
theorem isTypeA_sub_mem (h : IsTypeA B R X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    x - y ∈ R := by
  obtain ⟨n, e, c, -, -, -, -, rfl, rfl⟩ := h
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i, j, fun h => hxy (h ▸ rfl), rfl⟩

/-- Property. The orbit is a single orbit: a set that is stable under the reflections in the roots
and contains an element of the orbit contains all of them. -/
theorem isTypeA_orbit (h : IsTypeA B R X) {S : Set V}
    (hS : ∀ y ∈ S, ∀ α ∈ R, y - (2 * B y α / B α α) • α ∈ S) {x : V} (hx : x ∈ X) (hxS : x ∈ S) :
    X ⊆ S := by
  obtain ⟨n, e, c, -, h0, hs, hc, rfl, rfl⟩ := h
  obtain ⟨i, rfl⟩ := hx
  rintro _ ⟨j, rfl⟩
  rcases eq_or_ne i j with rfl | hij
  · exact hxS
  · have := hS _ hxS _ ⟨i, j, hij, rfl⟩
    rwa [(simplex_reflection hs h0 hc hij).2, Equiv.swap_apply_left] at this

/-! ### Type `D` -/

/-- Property. The reflection in a root maps roots to roots and the orbit to itself. -/
theorem isTypeD_reflection (h : IsTypeD B R X) {α : V} (hα : α ∈ R) : B α α ≠ 0 ∧
    (∀ y ∈ R, y - (2 * B y α / B α α) • α ∈ R) ∧ ∀ x ∈ X, x - (2 * B x α / B α α) • α ∈ X := by
  obtain ⟨n, e, a, -, h0, ha, ho, rfl, rfl⟩ := h
  obtain ⟨i, j, hij, s, t, rfl⟩ := hα
  obtain ⟨h1, h2⟩ := frame_reflection h0 ha ho hij s t
  refine ⟨h1, ?_, ?_⟩
  · rintro _ ⟨k, l, hkl, u, v, rfl⟩
    have := reflection_add (B := B) (s • e i + t • e j) (e k) (e l) u v
    rw [h2, h2, smul_smul, smul_smul] at this
    exact ⟨_, _, (Equiv.swap i j).injective.ne hkl, _, _, this⟩
  · rintro _ ⟨k, u, rfl⟩
    exact ⟨_, _, (reflection_smul _ _ u).trans (by rw [h2, smul_smul])⟩

/-- Property. Two distinct elements of the orbit differ by a root or are opposite. -/
theorem isTypeD_sub_mem (h : IsTypeD B R X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    x - y ∈ R ∨ x = -y := by
  obtain ⟨n, e, a, -, -, -, -, rfl, rfl⟩ := h
  obtain ⟨i, s, rfl⟩ := hx
  obtain ⟨j, t, rfl⟩ := hy
  rcases eq_or_ne i j with rfl | hij
  · right
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp_all
  · exact Or.inl ⟨i, j, hij, s, -t, by rw [Units.neg_smul, sub_eq_add_neg]⟩

/-- Property. The orbit is a single orbit. -/
theorem isTypeD_orbit (h : IsTypeD B R X) {S : Set V}
    (hS : ∀ y ∈ S, ∀ α ∈ R, y - (2 * B y α / B α α) • α ∈ S) {x : V} (hx : x ∈ X) (hxS : x ∈ S) :
    X ⊆ S := by
  obtain ⟨n, e, a, hn, h0, ha, ho, rfl, rfl⟩ := h
  -- one reflection leads from one direction to another one, with any sign
  have key : ∀ i j, i ≠ j → ∀ s t : ℤˣ, s • e i ∈ S → t • e j ∈ S := by
    intro i j hij s t hs
    have h1 := hS _ hs _ ⟨i, j, hij, 1, -(s * t), rfl⟩
    rw [reflection_smul, (frame_reflection h0 ha ho hij _ _).2, Equiv.swap_apply_left,
      if_pos (Or.inl rfl), smul_smul] at h1
    simpa [← mul_assoc] using h1
  obtain ⟨i, s, rfl⟩ := hx
  rintro _ ⟨j, t, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have h1 : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_two.trans_lt (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    exact ⟨k, by simpa using hk⟩
  exact key k j hk.2 1 t (key i k hk.1.symm s 1 hxS)

/-! ### Type `G₂` -/

/-- Property. The reflection in a root maps roots to roots and the short roots to short roots. -/
theorem isTypeG₂_reflection (h : IsTypeG₂ B R X) {α : V} (hα : α ∈ R) : B α α ≠ 0 ∧
    (∀ y ∈ R, y - (2 * B y α / B α α) • α ∈ R) ∧ ∀ x ∈ X, x - (2 * B x α / B α α) • α ∈ X := by
  obtain ⟨e, c, h0, hs, hc, rfl, rfl⟩ := h
  -- a reflection permutes the vectors `e i` up to a common sign
  obtain ⟨h1, σ, u, h2⟩ : B α α ≠ 0 ∧ ∃ (σ : Equiv.Perm (Fin 3)) (u : ℤˣ), ∀ k,
      e k - (2 * B (e k) α / B α α) • α = u • e (σ k) := by
    rcases hα with ⟨i, j, hij, rfl⟩ | ⟨i, s, rfl⟩
    · obtain ⟨h1, h2⟩ := simplex_reflection (n := 2) hs h0 hc hij
      exact ⟨h1, _, 1, fun k => (h2 k).trans (one_smul _ _).symm⟩
    · obtain ⟨h1, h2⟩ := triangle_reflection hs h0 hc i s
      exact ⟨h1, _, -1, fun k => (h2 k).trans (by rw [Units.neg_smul, one_smul])⟩
  have h3 : ∀ x ∈ typeA e, x - (2 * B x α / B α α) • α ∈ typeA e := by
    rintro _ ⟨k, l, hkl, rfl⟩
    have := reflection_add (B := B) α (e k) (e l) 1 (-1)
    simp only [Units.neg_smul, one_smul, ← sub_eq_add_neg, h2] at this
    rw [this]
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨_, _, σ.injective.ne hkl, by simp⟩
    · exact ⟨_, _, σ.injective.ne hkl.symm, by simp only [Units.neg_smul, one_smul]; abel⟩
  refine ⟨h1, ?_, h3⟩
  rintro y (hy | ⟨i, s, rfl⟩)
  · exact Or.inl (h3 y hy)
  · refine Or.inr ⟨σ i, s * u, ?_⟩
    have h4 : 3 • e i - (2 * B (3 • e i) α / B α α) • α =
        3 • (e i - (2 * B (e i) α / B α α) • α) := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      module
    rw [reflection_smul, h4, h2, smul_comm 3 u, smul_smul]

/-- Property. Two distinct short roots differ by a root or are opposite. -/
theorem isTypeG₂_sub_mem (h : IsTypeG₂ B R X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    x - y ∈ R ∨ x = -y := by
  obtain ⟨e, c, h0, hs, hc, rfl, rfl⟩ := h
  obtain ⟨i, j, hij, rfl⟩ := hx
  obtain ⟨k, l, hkl, rfl⟩ := hy
  -- the three vectors have sum zero in every order
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → e i + e j + e k = 0 := by
    intro i j k hij hik hjk
    rw [← hs, (by decide : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Finset.univ = {i, j, k}) i j k
      hij hik hjk, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]
  rcases eq_or_ne i k with rfl | hik
  · exact Or.inl (Or.inl ⟨l, j, fun h => hxy (h ▸ rfl), by abel⟩)
  rcases eq_or_ne j l with rfl | hjl
  · exact Or.inl (Or.inl ⟨i, k, hik, by abel⟩)
  rcases eq_or_ne i l with rfl | hil
  · rcases eq_or_ne j k with rfl | hjk
    · exact Or.inr (neg_sub _ _).symm
    · refine Or.inl (Or.inr ⟨i, 1, ?_⟩)
      rw [one_smul, eq_comm, ← sub_eq_zero, ← key i j k hij hik hjk]
      module
  · rcases eq_or_ne j k with rfl | hjk
    · refine Or.inl (Or.inr ⟨j, -1, ?_⟩)
      rw [Units.neg_smul, one_smul, ← sub_eq_zero, ← key i j l hij hil hjl]
      module
    · exact absurd hkl ((by decide : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ l → i ≠ l → j ≠ k →
        ¬ k ≠ l) i j k l hij hik hjl hil hjk)

/-- Property. The short roots form a single orbit. -/
theorem isTypeG₂_orbit (h : IsTypeG₂ B R X) {S : Set V}
    (hS : ∀ y ∈ S, ∀ α ∈ R, y - (2 * B y α / B α α) • α ∈ S) {x : V} (hx : x ∈ X) (hxS : x ∈ S) :
    X ⊆ S := by
  obtain ⟨e, c, h0, hs, hc, rfl, rfl⟩ := h
  have key : ∀ i j k l : Fin 3, k ≠ l → e i - e j ∈ S →
      e (Equiv.swap k l i) - e (Equiv.swap k l j) ∈ S := by
    intro i j k l hkl hij
    have h1 := hS _ hij _ (Or.inl ⟨k, l, hkl, rfl⟩)
    have h2 := reflection_add (B := B) (e k - e l) (e i) (e j) 1 (-1)
    simp only [Units.neg_smul, one_smul, ← sub_eq_add_neg,
      (simplex_reflection (n := 2) hs h0 hc hkl).2] at h2
    rwa [h2] at h1
  obtain ⟨i, j, hij, rfl⟩ := hx
  rintro _ ⟨k, l, hkl, rfl⟩
  obtain ⟨m, hm, hmS⟩ : ∃ m, m ≠ k ∧ e k - e m ∈ S := by
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨j, hij.symm, hxS⟩
    · have := key i j i k hik hxS
      rw [Equiv.swap_apply_left] at this
      exact ⟨_, fun h => hij (by simpa using congrArg (Equiv.swap i k) h.symm), this⟩
  rcases eq_or_ne m l with rfl | hml
  · exact hmS
  · have := key k m m l hml hmS
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hm.symm hkl] at this

/-! ### The types are different -/

/-- Non-example. The orbit of type `D` contains orthogonal vectors, and that of type `A` does
not. -/
theorem not_isTypeA_of_isTypeD (h : IsTypeD B R X) : ¬ IsTypeA B R X := by
  obtain ⟨n, e, a, hn, h0, ha, ho, -, rfl⟩ := h
  rintro ⟨m, f, c, hm, hc0, hs, hc, -, hX⟩
  have hf (k : Fin n) : e k ∈ Set.range f := by
    rw [← hX]
    exact ⟨k, 1, (one_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := hf ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := hf ⟨1, by omega⟩
  have h1 : B (f i) (f j) = 0 := by
    rw [hi, hj]
    exact ho (by simp)
  rcases eq_or_ne i j with rfl | hij
  · rw [simplex_self hs hc] at h1
    simp_all
  · exact hc0 ((hc i j hij).symm.trans h1)

/-- The products of two short roots of type `G₂` are never zero. -/
theorem isTypeG₂_ne_zero (h : IsTypeG₂ B R X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) : B x y ≠ 0 := by
  obtain ⟨e, c, h0, hs, hc, rfl, rfl⟩ := h
  obtain ⟨i, j, hij, rfl⟩ := hx
  obtain ⟨k, l, hkl, rfl⟩ := hy
  have hB (i j : Fin 3) : B (e i) (e j) = c * (if i = j then -2 else 1 : ℤ) := by
    split_ifs with h
    · rw [← h, simplex_self (n := 2) hs hc i]
      push_cast
      ring
    · simp [hc i j h]
  have h1 : B (e i - e j) (e k - e l) = c * ((if i = k then -2 else 1) - (if i = l then -2 else 1) -
      ((if j = k then -2 else 1) - (if j = l then -2 else 1)) : ℤ) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hB, hB, hB, hB]
    push_cast
    ring
  rw [h1]
  exact mul_ne_zero h0 (Int.cast_ne_zero.2 ((by decide : ∀ i j k l : Fin 3, i ≠ j → k ≠ l →
    (if i = k then -2 else 1) - (if i = l then -2 else 1) -
      ((if j = k then -2 else 1) - (if j = l then -2 else 1)) ≠ (0 : ℤ)) i j k l hij hkl))

/-- Non-example. The orbit of type `D` contains orthogonal vectors, and that of type `G₂` does
not. -/
theorem not_isTypeG₂_of_isTypeD (h : IsTypeD B R X) : ¬ IsTypeG₂ B R X := by
  intro h'
  obtain ⟨n, e, a, hn, h0, ha, ho, -, rfl⟩ := h
  exact isTypeG₂_ne_zero h' (x := e ⟨0, by omega⟩) (y := e ⟨1, by omega⟩)
    ⟨_, 1, (one_smul _ _).symm⟩ ⟨_, 1, (one_smul _ _).symm⟩ (ho (by simp))

/-- Non-example. Distinct short roots of type `G₂` have different products, and distinct elements of
the orbit of type `A` do not. -/
theorem not_isTypeA_of_isTypeG₂ (h : IsTypeG₂ B R X) : ¬ IsTypeA B R X := by
  obtain ⟨e, c, h0, hs, hc, rfl, -⟩ := h
  rintro ⟨n, f, d, -, -, -, hd, -, hX⟩
  have hf {x y : V} (hx : x ∈ typeA e) (hy : y ∈ typeA e) (hxy : x ≠ y) : B x y = d := by
    obtain ⟨i, rfl⟩ := hX ▸ hx
    obtain ⟨j, rfl⟩ := hX ▸ hy
    exact hd i j fun h => hxy (h ▸ rfl)
  have h1 : B (e 0 - e 1) (e 0 - e 1) = -6 * c := by
    simp only [map_sub, LinearMap.sub_apply, simplex_self (n := 2) hs hc, hc 0 1 (by decide),
      hc 1 0 (by decide)]
    push_cast
    ring
  have h2 : B (e 0 - e 1) (e 0 - e 2) = -3 * c := by
    simp only [map_sub, LinearMap.sub_apply, simplex_self (n := 2) hs hc, hc 0 2 (by decide),
      hc 1 0 (by decide), hc 1 2 (by decide)]
    push_cast
    ring
  have h3 : B (e 0 - e 1) (e 1 - e 0) = 6 * c := by
    rw [← neg_sub (e 0) (e 1), map_neg, h1]
    ring
  have h4 := hf ⟨0, 1, by decide, rfl⟩ ⟨0, 2, by decide, rfl⟩ fun h => h0 (by
    rw [← h, h1] at h2
    linarith)
  have h5 := hf ⟨0, 1, by decide, rfl⟩ ⟨1, 0, by decide, rfl⟩ fun h => h0 (by
    rw [← h, h1] at h3
    linarith)
  exact h0 (by linarith)

/-- Non-example. A single vector is no orbit of type `A`: there is no type `A₀`. -/
theorem not_isTypeA_empty : ¬ IsTypeA (LinearMap.mul ℚ ℚ) ∅ {0} := by
  rintro ⟨n, e, c, hn, -, -, -, h, -⟩
  have h1 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    simp [Fin.ext_iff]
    omega
  have h2 : e 0 - e (Fin.last n) ∈ (∅ : Set ℚ) := h ▸ ⟨_, _, h1, rfl⟩
  exact h2

/-- Non-example. The empty set is no root system of type `D`. -/
theorem not_isTypeD_empty : ¬ IsTypeD (LinearMap.mul ℚ ℚ) ∅ ∅ := by
  rintro ⟨n, e, a, hn, -, -, -, -, h⟩
  have h1 : e ⟨0, by omega⟩ ∈ (∅ : Set ℚ) := h ▸ ⟨_, 1, (one_smul _ _).symm⟩
  exact h1

/-! ### Examples in coordinates -/

section Coordinates

open Matrix

/-- Example. The vectors `±2` and `±1` of the line. -/
theorem isRankOne_two : IsRankOne ℚ ({2, -2} : Set ℚ) {1, -1} :=
  ⟨2, 1 / 2, by norm_num, by norm_num, rfl, by norm_num⟩

/-- Non-example. The vector zero is no orbit of type `A₁`. -/
theorem not_isRankOne_zero : ¬ IsRankOne ℚ ({2, -2} : Set ℚ) {0} := by
  rintro ⟨α, c, hα, hc, -, h⟩
  have : c • α ∈ ({0} : Set ℚ) := h ▸ Or.inl rfl
  exact smul_ne_zero hc hα this

/-- Example. The differences of the standard basis vectors, with the orbit of the vector with the
coordinates `n / (n + 1), -1 / (n + 1), …, -1 / (n + 1)`. -/
theorem isTypeA_standard {n : ℕ} (hn : 1 ≤ n) : IsTypeA (dotProductBilin ℚ ℚ)
    (typeA fun i : Fin (n + 1) => (Pi.single i 1 : Fin (n + 1) → ℚ))
    (Set.range fun i => Pi.single i 1 - fun _ => 1 / (n + 1 : ℚ)) := by
  have hn' : (n + 1 : ℚ) ≠ 0 := by positivity
  refine ⟨n, fun i => Pi.single i 1 - fun _ => 1 / (n + 1 : ℚ), -(1 / (n + 1)), hn,
    neg_ne_zero.2 (div_ne_zero one_ne_zero hn'), ?_, fun i j hij => ?_, by simp [typeA], rfl⟩
  · ext j
    simp [Finset.sum_apply, Pi.single_apply, hn']
  · have h : (n + 1) * (1 / (n + 1 : ℚ)) = 1 := mul_one_div_cancel hn'
    generalize 1 / (n + 1 : ℚ) = q at h ⊢
    have h' : (fun _ : Fin (n + 1) => q) ⬝ᵥ (fun _ => q) = q := by
      simp [dotProduct, ← mul_assoc, h]
    simp [hij, h']

/-- Example. The standard basis vectors and their opposites. -/
theorem isTypeD_standard {n : ℕ} (hn : 3 ≤ n) : IsTypeD (dotProductBilin ℚ ℚ)
    (typeD fun i : Fin n => (Pi.single i 1 : Fin n → ℚ))
    {x | ∃ i, ∃ s : ℤˣ, x = s • Pi.single i 1} := by
  refine ⟨n, fun i => Pi.single i 1, 1, hn, one_ne_zero, fun i => ?_, fun i j hij => ?_, rfl, rfl⟩
  · simp
  · change (Pi.single i 1 : Fin n → ℚ) ⬝ᵥ Pi.single j 1 = 0
    simp [hij]

/-- Example. The differences of three standard basis vectors as short roots. -/
theorem isTypeG₂_standard : IsTypeG₂ (dotProductBilin ℚ ℚ)
    ({![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1],
      ![2, -1, -1], ![-2, 1, 1], ![-1, 2, -1], ![1, -2, 1], ![-1, -1, 2], ![1, 1, -2]} :
        Set (Fin 3 → ℚ))
    {![1, -1, 0], ![-1, 1, 0], ![1, 0, -1], ![-1, 0, 1], ![0, 1, -1], ![0, -1, 1]} := by
  refine ⟨![![2 / 3, -1 / 3, -1 / 3], ![-1 / 3, 2 / 3, -1 / 3], ![-1 / 3, -1 / 3, 2 / 3]], -1 / 3,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | (simp [dotProduct, Fin.sum_univ_three]; norm_num)
  · ext x
    simp [typeA, Fin.exists_fin_succ]
    norm_num
    tauto
  · have h (a b c : ℚ) : 3 • ![a, b, c] = ![3 * a, 3 * b, 3 * c] := by
      ext i
      fin_cases i <;> simp
    ext x
    simp [Fin.exists_fin_succ, ClassicalRootsSanity.exists_sign, h, -nsmul_eq_mul]
    norm_num
    tauto

end Coordinates

end Published2.SmallOrbitSanity
