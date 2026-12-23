/-
A torus with two discs as a spine of the 3-sphere without two balls.
-/
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.NumberedComplex

/-!
# A torus with two discs

The boundary of the product of two triangles is a 3-sphere, made of two solid tori.  Without a ball
in each of them it collapses onto their common boundary, a torus, with a disc in each.  The corners
are the pairs of corners of the triangles, so that a point has a matrix of weights; a point of the
torus with the two discs is given by the sums of its rows and of its columns.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace SpineModels

/-- The tetrahedra in the products of three edges with a triangle, where `f i j` is the label of a
pair of corners. -/
def prisms (f : ℕ → ℕ → ℕ) : List ℕ := [(0, 1), (0, 2), (1, 2)].flatMap fun (a, b) =>
  [digits [f a 0, f a 1, f a 2, f b 2], digits [f a 0, f a 1, f b 1, f b 2],
    digits [f a 0, f b 0, f b 1, f b 2]]

/-- The tetrahedra of the boundary of the product of two triangles, without a ball in each solid
torus. -/
def twicePunctured : List ℕ := (prisms (3 * · + ·)).tail ++ (prisms fun i j => i + 3 * j).tail ++
  shell [0, 1, 2, 5, 9, 10, 11, 12] ++ shell [0, 3, 6, 7, 13, 14, 15, 16]

/-- The triangles of the torus and of two discs on it. -/
def torusDiscs : List ℕ := digits [0, 1, 2] :: digits [0, 3, 6] ::
  [(0, 1), (0, 2), (1, 2)].flatMap fun (a, b) => [(0, 1), (0, 2), (1, 2)].flatMap fun (c, d) =>
    [digits [3 * a + c, 3 * a + d, 3 * b + d], digits [3 * a + c, 3 * b + c, 3 * b + d]]

/-- Steps that clear away the two solid tori. -/
def torusSteps : List ℕ :=
  ([[9], [10], [11], [12], [13], [14], [15], [16], [0, 1, 5], [0, 4, 5], [3, 4, 5], [0, 3, 7],
    [0, 4, 7], [1, 4, 7], [1, 4, 8], [3, 4, 8], [1, 5, 8], [2, 5, 8], [0, 5, 8], [0, 3, 8],
    [3, 7, 8], [6, 7, 8], [0, 7, 8], [0, 1, 8]] : List (List ℕ)).map digits

/-- The 3-sphere without two balls. -/
def twicePuncturedSphere : SimplicialComplex ℝ (Fin 17 → ℝ) := realise (numbered 17 twicePunctured)

/-- A torus with two discs. -/
def oneSpine : SimplicialComplex ℝ (Fin 17 → ℝ) := realise (numbered 17 torusDiscs)

theorem lt_of_mem_twicePunctured : ∀ t ∈ twicePunctured, t < 2 ^ 17 := by decide +kernel

theorem lt_of_mem_torusDiscs : ∀ t ∈ torusDiscs, t < 2 ^ 9 := by decide +kernel

set_option maxRecDepth 100000 in
theorem isSpine_oneSpine : twicePuncturedSphere.IsSpine oneSpine.space := by
  refine isSpine_numbered (I := 2 ^ 9 - 1) (k := 5) (t := digits [0, 9, 10, 11]) (x := 0)
    lt_of_mem_twicePunctured (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨_, _, finite_faces_realise _, rfl,
      rfl, reflTransGen_collapse_numbered torusSteps lt_of_mem_twicePunctured (by decide +kernel)⟩
    fun p hp => ?_
  obtain ⟨t, ht, -, h1, h⟩ := mem_space_numbered_iff.1 hp
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  refine ⟨i, ?_, hi⟩
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact lt_of_testBit (lt_of_mem_torusDiscs t ht) (h i hi)

/-- The zeros of a matrix of nine entries for a point of the torus with two discs.  The other
entries form a staircase, and all are in the first row, or all are in the first column, or a row and
a column are zero. -/
def HasZeros (z : Fin 9 → Prop) : Prop :=
  (z 1 ∧ z 2 ∨ z 3 ∧ z 6) ∧ (z 2 ∨ z 3 ∧ z 4 ∧ z 6 ∧ z 7) ∧ (z 1 ∧ z 2 ∧ z 4 ∧ z 5 ∨ z 6) ∧
    (z 2 ∧ z 5 ∨ z 6 ∧ z 7) ∧
      ((z 3 ∧ z 4 ∧ z 5) ∧ z 6 ∧ z 7 ∧ z 8 ∨ (z 1 ∧ z 4 ∧ z 7) ∧ z 2 ∧ z 5 ∧ z 8 ∨
        (z 0 ∧ z 1 ∧ z 2 ∨ z 3 ∧ z 4 ∧ z 5 ∨ z 6 ∧ z 7 ∧ z 8) ∧
          (z 0 ∧ z 3 ∧ z 6 ∨ z 1 ∧ z 4 ∧ z 7 ∨ z 2 ∧ z 5 ∧ z 8))

set_option maxRecDepth 100000 in
theorem hasZeros_iff : ∀ b : Fin 9 → Bool,
    HasZeros (b · = false) ↔ ∃ t ∈ torusDiscs, ∀ i, b i → t.testBit i := by
  unfold HasZeros
  decide +kernel

/-- The coordinates of the nine corners. -/
def nine (x : Fin 17 → ℝ) (i : Fin 9) : ℝ := x (Fin.castLE (by decide) i)

theorem mem_oneSpine_iff {x : Fin 17 → ℝ} : x ∈ oneSpine.space ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ (∀ i : Fin 17, 9 ≤ (i : ℕ) → x i = 0) ∧
      HasZeros (nine x · = 0) := by
  have key := hasZeros_iff fun i => decide (nine x i ≠ 0)
  simp only [decide_eq_false_iff_not, not_not, decide_eq_true_eq] at key
  rw [key]
  refine mem_space_numbered_iff.trans
    ⟨fun ⟨t, ht, h0, h1, h⟩ => ⟨h0, h1, fun i hi => ?_, t, ht, fun i => h _⟩,
      fun ⟨h0, h1, h, t, ht, h'⟩ => ⟨t, ht, h0, h1, fun i hi => ?_⟩⟩
  · by_contra hn
    exact hi.not_gt (lt_of_testBit (lt_of_mem_torusDiscs t ht) (h i hn))
  · obtain hi' | hi' := lt_or_ge (i : ℕ) 9
    exacts [h' ⟨i, hi'⟩ hi, absurd (h i hi') hi]

/-- The sums of the rows and of the columns. -/
def margins (m : Fin 9 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![m 0 + m 1 + m 2, m 3 + m 4 + m 5, m 6 + m 7 + m 8],
    ![m 0 + m 3 + m 6, m 1 + m 4 + m 7, m 2 + m 5 + m 8])

/-- Entries of a staircase are given by the sums of rows and columns. -/
theorem corner_sums {m : Fin 9 → ℝ} (h : ∀ i, 0 ≤ m i) (hz : HasZeros (m · = 0)) :
    m 0 = min (m 0 + m 1 + m 2) (m 0 + m 3 + m 6) ∧
    m 0 + m 1 = min (m 0 + m 1 + m 2) (m 0 + m 3 + m 6 + (m 1 + m 4 + m 7)) ∧
    m 0 + m 3 = min (m 0 + m 1 + m 2 + (m 3 + m 4 + m 5)) (m 0 + m 3 + m 6) ∧
    m 0 + m 1 + m 3 + m 4 =
      min (m 0 + m 1 + m 2 + (m 3 + m 4 + m 5)) (m 0 + m 3 + m 6 + (m 1 + m 4 + m 7)) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hz
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, e'⟩ | ⟨e, e'⟩ := h₁
    · rw [min_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith
  · obtain e | ⟨e, e', e'', e3⟩ := h₂
    · rw [min_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith
  · obtain ⟨e, e', e'', e3⟩ | e := h₃
    · rw [min_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith
  · obtain ⟨e, e'⟩ | ⟨e, e'⟩ := h₄
    · rw [min_eq_left (by linarith)]; linarith
    · rw [min_eq_right (by linarith)]; linarith

theorem margins_injective {m m' : Fin 9 → ℝ} (h : ∀ i, 0 ≤ m i) (hz : HasZeros (m · = 0))
    (h' : ∀ i, 0 ≤ m' i) (hz' : HasZeros (m' · = 0)) (e : margins m = margins m') : m = m' := by
  obtain ⟨hr, hc⟩ := Prod.mk.inj e
  have r0 := congrFun hr 0
  have r1 := congrFun hr 1
  have r2 := congrFun hr 2
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  simp only [Matrix.cons_val] at r0 r1 r2 c0 c1 c2
  obtain ⟨e₁, e₂, e₃, e₄⟩ := corner_sums h hz
  obtain ⟨e₁', e₂', e₃', e₄'⟩ := corner_sums h' hz'
  rw [r0, c0] at e₁ e₂ e₃ e₄
  rw [r1] at e₃ e₄
  rw [c1] at e₂ e₄
  funext i
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> linarith

theorem exists_margins {r s : Fin 3 → ℝ} (hr : r ∈ stdSimplex ℝ (Fin 3))
    (hs : s ∈ stdSimplex ℝ (Fin 3))
    (h : r 1 = 0 ∧ r 2 = 0 ∨ s 1 = 0 ∧ s 2 = 0 ∨ (∃ i, r i = 0) ∧ ∃ i, s i = 0) :
    ∃ m : Fin 9 → ℝ, (∀ i, 0 ≤ m i) ∧ HasZeros (m · = 0) ∧ margins m = (r, s) := by
  obtain ⟨hr, hr1⟩ := hr
  obtain ⟨hs, hs1⟩ := hs
  rw [Fin.sum_univ_three] at hr1 hs1
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have key : ∀ a b c d e f g i j : ℝ,
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g → 0 ≤ i → 0 ≤ j →
      a + b + c = r 0 → d + e + f = r 1 → g + i + j = r 2 →
      a + d + g = s 0 → b + e + i = s 1 → c + f + j = s 2 →
      (b = 0 ∧ c = 0 ∨ d = 0 ∧ g = 0) → (c = 0 ∨ d = 0 ∧ e = 0 ∧ g = 0 ∧ i = 0) →
      (b = 0 ∧ c = 0 ∧ e = 0 ∧ f = 0 ∨ g = 0) → (c = 0 ∧ f = 0 ∨ g = 0 ∧ i = 0) →
      ∃ m : Fin 9 → ℝ, (∀ i, 0 ≤ m i) ∧ HasZeros (m · = 0) ∧ margins m = (r, s) := by
    intro a b c d e f g i j ha hb hc hd he hf hg hi hj hr₀ hr₁ hr₂ hs₀ hs₁ hs₂ h₁ h₂ h₃ h₄
    refine ⟨![a, b, c, d, e, f, g, i, j], fun k => ?_, ⟨h₁, h₂, h₃, h₄, ?_⟩, Prod.ext ?_ ?_⟩
    · fin_cases k <;> assumption
    · have hz : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 :=
        fun _ _ _ _ => ⟨by linarith, by linarith, by linarith⟩
      have hr₃ : (∃ k, r k = 0) → a + b + c = 0 ∨ d + e + f = 0 ∨ g + i + j = 0 := fun ⟨k, hk⟩ => by
        fin_cases k
        exacts [.inl (hr₀.trans hk), .inr (.inl (hr₁.trans hk)), .inr (.inr (hr₂.trans hk))]
      have hs₃ : (∃ k, s k = 0) → a + d + g = 0 ∨ b + e + i = 0 ∨ c + f + j = 0 := fun ⟨k, hk⟩ => by
        fin_cases k
        exacts [.inl (hs₀.trans hk), .inr (.inl (hs₁.trans hk)), .inr (.inr (hs₂.trans hk))]
      exact h.imp (.imp (hz hd he hf <| hr₁.trans ·) (hz hg hi hj <| hr₂.trans ·)) (.imp
        (.imp (hz hb he hi <| hs₁.trans ·) (hz hc hf hj <| hs₂.trans ·)) (.imp
          (.imp (hz ha hb hc) (.imp (hz hd he hf) (hz hg hi hj)) <| hr₃ ·)
          (.imp (hz ha hd hg) (.imp (hz hb he hi) (hz hc hf hj)) <| hs₃ ·)))
    · funext k
      fin_cases k <;> assumption
    · funext k
      fin_cases k <;> assumption
  rcases le_total (r 0) (s 0) with h₁ | h₁
  · rcases le_total (r 0 + r 1) (s 0) with h₂ | h₂
    · apply key (r 0) 0 0 (r 1) 0 0 (s 0 - r 0 - r 1) (s 1) (s 2) <;> first | linarith | simp
    · rcases le_total (r 0 + r 1) (s 0 + s 1) with h₃ | h₃
      · apply key (r 0) 0 0 (s 0 - r 0) (r 0 + r 1 - s 0) 0 0 (s 0 + s 1 - r 0 - r 1) (s 2) <;>
          first | linarith | simp
      · apply key (r 0) 0 0 (s 0 - r 0) (s 1) (r 0 + r 1 - s 0 - s 1) 0 0 (r 2) <;>
          first | linarith | simp
  · rcases le_total (s 0 + s 1) (r 0) with h₂ | h₂
    · apply key (s 0) (s 1) (r 0 - s 0 - s 1) 0 0 (r 1) 0 0 (r 2) <;> first | linarith | simp
    · rcases le_total (r 0 + r 1) (s 0 + s 1) with h₃ | h₃
      · apply key (s 0) (r 0 - s 0) 0 0 (r 1) 0 0 (s 0 + s 1 - r 0 - r 1) (s 2) <;>
          first | linarith | simp
      · apply key (s 0) (r 0 - s 0) 0 0 (s 0 + s 1 - r 0) (r 0 + r 1 - s 0 - s 1) 0 0 (r 2) <;>
          first | linarith | simp

theorem sum_margins (m : Fin 9 → ℝ) : ∑ i, (margins m).1 i = ∑ i, m i := by
  simp only [margins, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- The sums of rows and columns of a point of the torus with two discs. -/
theorem margins_mem {m : Fin 9 → ℝ} (h : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1)
    (hz : HasZeros (m · = 0)) :
    (margins m).1 ∈ stdSimplex ℝ (Fin 3) ∧ (margins m).2 ∈ stdSimplex ℝ (Fin 3) ∧
      ((margins m).1 1 = 0 ∧ (margins m).1 2 = 0 ∨ (margins m).2 1 = 0 ∧ (margins m).2 2 = 0 ∨
        (∃ i, (margins m).1 i = 0) ∧ ∃ i, (margins m).2 i = 0) := by
  have hs : m 0 + m 1 + m 2 + (m 3 + m 4 + m 5) + (m 6 + m 7 + m 8) = 1 :=
    (Fin.sum_univ_three _).symm.trans ((sum_margins m).trans h1)
  have h3 : ∀ {i j k}, 0 ≤ m i + m j + m k := fun {i j k} =>
    add_nonneg (add_nonneg (h i) (h j)) (h k)
  have hadd : ∀ {i j k}, m i = 0 ∧ m j = 0 ∧ m k = 0 → m i + m j + m k = 0 := fun ⟨e, e', e''⟩ => by
    rw [e, e', e'', add_zero, add_zero]
  refine ⟨⟨fun i => by fin_cases i <;> exact h3, (sum_margins m).trans h1⟩,
    ⟨fun i => by fin_cases i <;> exact h3, (Fin.sum_univ_three _).trans (Eq.trans ?_ hs)⟩,
    hz.2.2.2.2.imp (.imp hadd hadd) (.imp (.imp hadd hadd) (.imp ?_ ?_))⟩
  · change m 0 + m 3 + m 6 + (m 1 + m 4 + m 7) + (m 2 + m 5 + m 8) = _
    ring
  · rintro (h | h | h)
    exacts [⟨0, hadd h⟩, ⟨1, hadd h⟩, ⟨2, hadd h⟩]
  · rintro (h | h | h)
    exacts [⟨0, hadd h⟩, ⟨1, hadd h⟩, ⟨2, hadd h⟩]

end SpineModels

end
