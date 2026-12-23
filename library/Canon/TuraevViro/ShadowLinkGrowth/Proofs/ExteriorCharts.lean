/-
Charts of the octahedral model of the exterior of a fundamental shadow link.
-/
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorModel
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic.FinCases
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The charts of the octahedral model

At a point of a cell choose an order `e` of the coordinates: `e 2` is the one that can vanish,
`e 0` the one that can be `1/2` and `{e 0, e 1}` the pair that can add up to `5/6`.  The four
cells that meet there are the layers and their images across the face at the corner `e 0`, and
`(5/6 - q (e 0) - q (e 1), ± q (e 2), ± (1/2 - q (e 0)))`, with the signs naming the four, is a
chart into the half-space.

## Main definitions

* `FundamentalShadowLink.CellFrame`: a point of a cell with an order of the coordinates.
* `FundamentalShadowLink.CellFrame.param`: the inverse of its chart.

## Main results

* `FundamentalShadowLink.CellFrame.isOpenEmbedding_param`.
* `FundamentalShadowLink.exists_cellFrame`: every point of a cell has one.
* `FundamentalShadowLink.CellFrame.param_mem_cellBoundary_iff`.
-/

noncomputable section

open Set Topology

namespace FundamentalShadowLink

/-- The coordinates of a cell at which only `e 2` may vanish, only `e 0` may be `1/2` and only
`{e 0, e 1}` may add up to `5/6`. -/
def IsStrictAt (e : Equiv.Perm (Fin 4)) (r : Fin 4 → ℝ) : Prop :=
  (∀ n, n ≠ e 2 → 0 < r n) ∧ (∀ n, n ≠ e 0 → r n < 1 / 2) ∧
    ∀ m n, m ≠ n → ¬(m = e 0 ∧ n = e 1) → ¬(m = e 1 ∧ n = e 0) → r m + r n < 5 / 6

/-- The other coordinates beside one that is above `5/12`. -/
theorem OctCell.lt_of_five_twelfths_lt (q : OctCell) {i n : Fin 4} (hi : 5 / 12 < q.1 i)
    (hn : n ≠ i) : q.1 n < 5 / 12 := by
  linarith [q.2.1.2 n i hn]

/-- Every point of a cell has such an order. -/
theorem exists_isStrictAt (q : OctCell) : ∃ e, IsStrictAt e q.1 := by
  classical
  have ord : ∀ i b k : Fin 4, i ≠ b → i ≠ k → b ≠ k →
      ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = b ∧ e 2 = k := by decide
  have other : ∀ i k : Fin 4, ∃ b, b ≠ i ∧ b ≠ k := by decide
  have four : ∀ a c : Fin 4, a ≠ c → ∃ d f : Fin 4, d ≠ a ∧ d ≠ c ∧ f ≠ a ∧ f ≠ c ∧ d ≠ f ∧
      ({a, c, d, f} : Finset (Fin 4)) = Finset.univ := by decide
  have sum4 : ∀ a c d f : Fin 4, a ≠ c → d ≠ a → d ≠ c → f ≠ a → f ≠ c → d ≠ f →
      ({a, c, d, f} : Finset (Fin 4)) = Finset.univ →
        q.1 a + q.1 c + q.1 d + q.1 f = 1 := by
    intro a c d f h1 h2 h3 h4 h5 h6 h
    have hs := q.2.2
    rw [show (∑ n, q.1 n) = ∑ n ∈ ({a, c, d, f} : Finset (Fin 4)), q.1 n by rw [h],
      Finset.sum_insert (by simp [h1, h2.symm, h4.symm]),
      Finset.sum_insert (by simp [h3.symm, h5.symm]), Finset.sum_pair h6] at hs
    linarith
  -- two pairs adding up to `5/6` are equal
  have pair : ∀ a c m n : Fin 4, a ≠ c → m ≠ n → q.1 a + q.1 c = 5 / 6 →
      q.1 m + q.1 n = 5 / 6 → (m = a ∧ n = c) ∨ (m = c ∧ n = a) := by
    intro a c m n hac hmn hA hM
    obtain ⟨d, f, hd, hd', hf, hf', hdf, hu⟩ := four a c hac
    have hs := sum4 a c d f hac hd hd' hf hf' hdf hu
    have mem : ∀ x : Fin 4, x = a ∨ x = c ∨ x = d ∨ x = f := fun x => by
      have h := Finset.mem_univ x
      rw [← hu] at h
      simpa using h
    have := (q.2.1.1 a).2
    have := (q.2.1.1 c).2
    have := (q.2.1.1 d).1
    have := (q.2.1.1 f).1
    rcases mem m with rfl | rfl | rfl | rfl <;> rcases mem n with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hmn
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, rfl⟩
      | linarith
  -- the special coordinates
  obtain ⟨i, k, hik, hk, hi, hP⟩ : ∃ i k, i ≠ k ∧ (∀ n, q.1 n = 0 → n = k) ∧
      (∀ n, q.1 n = 1 / 2 → n = i) ∧ ∀ a c, a ≠ c → q.1 a + q.1 c = 5 / 6 →
        (i = a ∨ i = c) ∧ k ≠ a ∧ k ≠ c := by
    by_cases hZ : ∃ n, q.1 n = 0
    · obtain ⟨k, hk⟩ := hZ
      have hk' : ∀ n, q.1 n = 0 → n = k := fun n hn => by
        by_contra h
        have := q.sixth_le_add h
        rw [hk, hn] at this
        norm_num at this
      have hkP : ∀ a c, a ≠ c → q.1 a + q.1 c = 5 / 6 → k ≠ a ∧ k ≠ c := fun a c _ h => by
        constructor <;> intro e <;> rw [← e] at h <;> linarith [(q.2.1.1 a).2, (q.2.1.1 c).2]
      by_cases hH : ∃ n, q.1 n = 1 / 2
      · obtain ⟨i, hi⟩ := hH
        refine ⟨i, k, fun e => by subst e; linarith, hk', fun n hn => q.eq_of_eq_half hn hi,
          fun a c hac h => ⟨?_, hkP a c hac h⟩⟩
        by_contra hne
        push Not at hne
        obtain ⟨d, f, hd, hd', hf, hf', hdf, hu⟩ := four a c hac
        have hs := sum4 a c d f hac hd hd' hf hf' hdf hu
        have hi' := Finset.mem_univ i
        rw [← hu] at hi'
        simp [hne] at hi'
        have := (q.2.1.1 a).2
        have := (q.2.1.1 c).2
        have := (q.2.1.1 d).1
        have := (q.2.1.1 f).1
        rcases hi' with hi' | hi' <;> rw [hi'] at hi <;> linarith
      · push Not at hH
        by_cases hB : ∃ a c, a ≠ c ∧ q.1 a + q.1 c = 5 / 6
        · obtain ⟨a, c, hac, h⟩ := hB
          refine ⟨a, k, (hkP a c hac h).1.symm, hk', fun n hn => absurd hn (hH n),
            fun a' c' hne h' => ⟨?_, hkP a' c' hne h'⟩⟩
          rcases pair a' c' a c hne hac h' h with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · push Not at hB
          obtain ⟨i, -, hi⟩ := other k k
          exact ⟨i, k, hi, hk', fun n hn => absurd hn (hH n),
            fun a c hac h => absurd h (hB a c hac)⟩
    · push Not at hZ
      by_cases hB : ∃ a c, a ≠ c ∧ q.1 a + q.1 c = 5 / 6
      · obtain ⟨a, c, hac, h⟩ := hB
        obtain ⟨d, f, hd, hd', hf, hf', hdf, hu⟩ := four a c hac
        have hs := sum4 a c d f hac hd hd' hf hf' hdf hu
        obtain ⟨i, hia, hi⟩ : ∃ i, (i = a ∨ i = c) ∧ ∀ n, q.1 n = 1 / 2 → n = i := by
          by_cases hH : ∃ n, q.1 n = 1 / 2
          · obtain ⟨i, hi⟩ := hH
            refine ⟨i, ?_, fun n hn => q.eq_of_eq_half hn hi⟩
            have hi' := Finset.mem_univ i
            rw [← hu] at hi'
            simp at hi'
            rcases hi' with hi' | hi' | hi' | hi'
            · exact Or.inl hi'
            · exact Or.inr hi'
            · rw [hi'] at hi
              linarith [(q.2.1.1 f).1]
            · rw [hi'] at hi
              linarith [(q.2.1.1 d).1]
          · push Not at hH
            exact ⟨a, Or.inl rfl, fun n hn => absurd hn (hH n)⟩
        refine ⟨i, d, ?_, fun n hn => absurd hn (hZ n), hi, fun a' c' hne h' => ?_⟩
        · rcases hia with rfl | rfl
          exacts [hd.symm, hd'.symm]
        · rcases pair a c a' c' hac hne h h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hia, hd, hd'⟩
          · exact ⟨hia.symm, hd', hd⟩
      · push Not at hB
        obtain ⟨i, hi⟩ : ∃ i, ∀ n, q.1 n = 1 / 2 → n = i := by
          by_cases hH : ∃ n, q.1 n = 1 / 2
          · obtain ⟨i, hi⟩ := hH
            exact ⟨i, fun n hn => q.eq_of_eq_half hn hi⟩
          · push Not at hH
            exact ⟨0, fun n hn => absurd hn (hH n)⟩
        obtain ⟨k, hk, -⟩ := other i i
        exact ⟨i, k, hk.symm, fun n hn => absurd hn (hZ n), hi,
          fun a c hac h => absurd h (hB a c hac)⟩
  obtain ⟨b, hbi, hbk, hb⟩ : ∃ b, b ≠ i ∧ b ≠ k ∧ ∀ a c, a ≠ c → q.1 a + q.1 c = 5 / 6 →
      (a = i ∧ c = b) ∨ (a = b ∧ c = i) := by
    by_cases hB : ∃ a c, a ≠ c ∧ q.1 a + q.1 c = 5 / 6
    · obtain ⟨a, c, hac, h⟩ := hB
      obtain ⟨hia, hka, hkc⟩ := hP a c hac h
      rcases hia with rfl | rfl
      · exact ⟨c, hac.symm, hkc.symm, fun a' c' hne h' => pair _ _ _ _ hac hne h h'⟩
      · exact ⟨a, hac, hka.symm, fun a' c' hne h' => (pair _ _ _ _ hac hne h h').symm⟩
    · push Not at hB
      obtain ⟨b, h1, h2⟩ := other i k
      exact ⟨b, h1, h2, fun a c hac h => absurd h (hB a c hac)⟩
  obtain ⟨e, e0, e1, e2⟩ := ord i b k hbi.symm hik hbk
  refine ⟨e, fun n hn => ?_, fun n hn => ?_, fun m n hmn h1 h2 => ?_⟩
  · exact lt_of_le_of_ne (q.2.1.1 n).1 fun h => hn (e2 ▸ hk n h.symm)
  · exact lt_of_le_of_ne (q.2.1.1 n).2 fun h => hn (e0 ▸ hi n h)
  · refine lt_of_le_of_ne (q.2.1.2 m n hmn) fun h => ?_
    rcases hb m n hmn h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 ⟨e0.symm, e1.symm⟩
    · exact h2 ⟨e1.symm, e0.symm⟩

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- A point of a cell with an order of the coordinates as above. -/
structure CellFrame where
  /-- The point. -/
  base : Fin g × OctCell × Bool
  /-- The order. -/
  order : Equiv.Perm (Fin 4)
  strict : IsStrictAt order base.2.1.1

/-- Every point of a cell has such an order. -/
theorem exists_cellFrame (x : Fin g × OctCell × Bool) :
    ∃ C : CellFrame (g := g), C.base = x := by
  obtain ⟨e, he⟩ := exists_isStrictAt x.2.1
  exact ⟨⟨x, e, he⟩, rfl⟩

namespace CellFrame

variable (C : CellFrame (g := g))

/-- The coordinates with given chart coordinates. -/
def coords (y : Fin 3 → ℝ) (n : Fin 4) : ℝ :=
  ![1 / 2 - |y 2|, 1 / 3 + |y 2| - y 0, |y 1|, 1 / 6 + y 0 - |y 1|] (C.order.symm n)

/-- The four cells that meet at the point. -/
def cellAt (σ τ : Bool) (r : OctCell) : Fin g × OctCell × Bool :=
  let x := (C.base.1, r, xor C.base.2.2 σ)
  if τ then D.acrossCell x (C.order 0) else x

/-- The coordinates in the four cells. -/
def signed (σ τ : Bool) (r : OctCell) : Fin 3 → ℝ :=
  ![5 / 6 - r.1 (C.order 0) - r.1 (C.order 1),
    if σ then -r.1 (C.order 2) else r.1 (C.order 2),
    if τ then -(1 / 2 - r.1 (C.order 0)) else 1 / 2 - r.1 (C.order 0)]

/-- The domain of the inverse chart. -/
def domain : Set (EuclideanHalfSpace 3) :=
  {y | IsStrictAt C.order (C.coords fun n => y.1 n) ∧
    (C.base.2.1.1 (C.order 0) = 1 / 2 → |y.1 2| < 1 / 12) ∧
    (C.base.2.1.1 (C.order 0) ≠ 1 / 2 → 0 < y.1 2)}

theorem coords_apply (y : Fin 3 → ℝ) (n : Fin 4) :
    C.coords y (C.order n) =
      ![1 / 2 - |y 2|, 1 / 3 + |y 2| - y 0, |y 1|, 1 / 6 + y 0 - |y 1|] n := by
  simp [coords]

theorem coords_mem {y : Fin 3 → ℝ} (h0 : 0 ≤ y 0) (h : IsStrictAt C.order (C.coords y)) :
    ((∀ n, 0 ≤ C.coords y n ∧ C.coords y n ≤ 1 / 2) ∧
      ∀ m n, m ≠ n → C.coords y m + C.coords y n ≤ 5 / 6) ∧ ∑ n, C.coords y n = 1 := by
  refine ⟨⟨fun n => ⟨?_, ?_⟩, fun m n hmn => ?_⟩, ?_⟩
  · by_cases hn : n = C.order 2
    · subst hn
      rw [C.coords_apply]
      exact abs_nonneg _
    · exact (h.1 n hn).le
  · by_cases hn : n = C.order 0
    · subst hn
      rw [C.coords_apply]
      simp
    · exact (h.2.1 n hn).le
  · by_cases h1 : m = C.order 0 ∧ n = C.order 1
    · rw [h1.1, h1.2, C.coords_apply, C.coords_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    by_cases h2 : m = C.order 1 ∧ n = C.order 0
    · rw [h2.1, h2.2, C.coords_apply, C.coords_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    exact (h.2.2 m n hmn h1 h2).le
  · rw [← Equiv.sum_comp C.order, Fin.sum_univ_four]
    simp only [C.coords_apply]
    simp
    ring

/-- The point of the cells at chart coordinates. -/
def cell (y : C.domain) : OctCell :=
  ⟨C.coords fun n => y.1.1 n, C.coords_mem y.1.2 y.2.1⟩

theorem continuous_cell : Continuous C.cell := by
  have hy : ∀ m : Fin 3, Continuous fun y : C.domain => y.1.1 m := fun m =>
    (PiLp.continuous_apply 2 _ m).comp (continuous_subtype_val.comp continuous_subtype_val)
  refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
  show Continuous fun y : C.domain => C.coords (fun m => y.1.1 m) n
  obtain ⟨j, rfl⟩ := C.order.surjective n
  simp only [C.coords_apply]
  fin_cases j <;> simp <;> fun_prop

/-- The inverse of the chart. -/
def param (y : C.domain) : D.CellSpace :=
  if 0 ≤ y.1.1 1 then
    if 0 ≤ y.1.1 2 then D.cellMk (C.cellAt D false false (C.cell y))
    else D.cellMk (C.cellAt D false true (C.cell y))
  else if 0 ≤ y.1.1 2 then D.cellMk (C.cellAt D true false (C.cell y))
    else D.cellMk (C.cellAt D true true (C.cell y))

theorem cellMk_cellAt_not {σ τ : Bool} {r : OctCell} (h : r.1 (C.order 2) = 0) :
    D.cellMk (C.cellAt D σ τ r) = D.cellMk (C.cellAt D (!σ) τ r) := by
  have h0 : SameCellPoint (C.base.1, r, xor C.base.2.2 σ) (C.base.1, r, xor C.base.2.2 !σ) :=
    ⟨rfl, rfl, Or.inr ⟨_, h⟩⟩
  refine D.mk_cell_eq_iff.2 (Or.inl ?_)
  cases τ
  · exact h0
  · exact D.sameCellPoint_acrossCell h0 _

theorem cellMk_cellAt_true {σ : Bool} {r : OctCell} (h : r.1 (C.order 0) = 1 / 2) :
    D.cellMk (C.cellAt D σ true r) = D.cellMk (C.cellAt D σ false r) :=
  (Quot.sound (r := D.CellGlued)
    (Or.inr ⟨C.order 0, h, rfl⟩ : D.CellGlued (C.cellAt D σ false r) (C.cellAt D σ true r))).symm

theorem cellAt_layer_not (σ τ : Bool) (r : OctCell) :
    (C.cellAt D (!σ) τ r).2.2 = !(C.cellAt D σ τ r).2.2 := by
  cases τ
  · simp [cellAt]
  · simp only [cellAt, acrossCell, flipLayer, Bool.xor_not, if_true]
    split_ifs <;> rfl

theorem continuous_cellAt (σ τ : Bool) : Continuous (C.cellAt D σ τ) := by
  cases τ
  · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  · exact (D.continuous_acrossCell _).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem continuous_param : Continuous (C.param D) := by
  have hc : ∀ σ τ, Continuous fun y => D.cellMk (C.cellAt D σ τ (C.cell y)) := fun σ τ =>
    D.continuous_cellMk.comp ((C.continuous_cellAt D σ τ).comp C.continuous_cell)
  have hy : ∀ m : Fin 3, Continuous fun y : C.domain => y.1.1 m := fun m =>
    (PiLp.continuous_apply 2 _ m).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hin : ∀ σ, Continuous fun y : C.domain => if 0 ≤ y.1.1 2 then
      D.cellMk (C.cellAt D σ false (C.cell y)) else D.cellMk (C.cellAt D σ true (C.cell y)) :=
    fun σ => Continuous.if_le (hc σ false) (hc σ true) continuous_const (hy 2) fun y h =>
      (C.cellMk_cellAt_true D (by
        show C.coords _ (C.order 0) = _
        rw [C.coords_apply]
        simp [← h])).symm
  refine Continuous.if_le (hin false) (hin true) continuous_const (hy 1) fun y h => ?_
  have h0 : (C.cell y).1 (C.order 2) = 0 := by
    show C.coords _ (C.order 2) = _
    rw [C.coords_apply]
    simp [← h]
  simp only [C.cellMk_cellAt_not D (σ := false) h0, Bool.not_false]

/-- A cell with given coordinates is the cell at them. -/
theorem cell_eq {σ τ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ τ r = fun n => y.1.1 n) : C.cell y = r := by
  refine Subtype.ext (funext fun n => ?_)
  show C.coords (fun m => y.1.1 m) n = r.1 n
  obtain ⟨j, rfl⟩ := C.order.surjective n
  have e : ∀ m, y.1.1 m = C.signed σ τ r m := fun m => (congrFun h m).symm
  rw [C.coords_apply]
  simp only [e]
  have hi := (r.2.1.1 (C.order 0)).2
  have hk := (r.2.1.1 (C.order 2)).1
  have hs := r.2.2
  rw [← Equiv.sum_comp C.order, Fin.sum_univ_four] at hs
  have a2 : |if σ then -r.1 (C.order 2) else r.1 (C.order 2)| = r.1 (C.order 2) := by
    cases σ <;> simp [abs_of_nonneg hk]
  have a0 : |if τ then -(1 / 2 - r.1 (C.order 0)) else 1 / 2 - r.1 (C.order 0)| =
      1 / 2 - r.1 (C.order 0) := by
    cases τ <;> simp only [Bool.false_eq_true, if_true, if_false, abs_neg] <;>
      exact abs_of_nonneg (by linarith)
  fin_cases j <;> simp [signed, a2] at a0 a2 ⊢ <;> linarith

/-- The cells at the chart coordinates have these coordinates. -/
theorem param_eq {σ τ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ τ r = fun n => y.1.1 n) : C.param D y = D.cellMk (C.cellAt D σ τ r) := by
  have hr := C.cell_eq h
  have h1 : y.1.1 1 = if σ then -r.1 (C.order 2) else r.1 (C.order 2) :=
    (congrFun h 1).symm.trans (by simp [signed])
  have h2 : y.1.1 2 = if τ then -(1 / 2 - r.1 (C.order 0)) else 1 / 2 - r.1 (C.order 0) :=
    (congrFun h 2).symm.trans (by simp [signed])
  have hτ : (if 0 ≤ y.1.1 2 then false else true) = τ ∨ r.1 (C.order 0) = 1 / 2 := by
    have hi := (r.2.1.1 (C.order 0)).2
    cases τ <;> simp only [Bool.false_eq_true, if_true, if_false] at h2
    · left
      rw [if_pos (by linarith)]
    · by_cases h' : r.1 (C.order 0) = 1 / 2
      · exact Or.inr h'
      · left
        rw [if_neg (fun h'' => h' (by linarith))]
  have hσ : (if 0 ≤ y.1.1 1 then false else true) = σ ∨ r.1 (C.order 2) = 0 := by
    have hk := (r.2.1.1 (C.order 2)).1
    cases σ <;> simp only [Bool.false_eq_true, if_true, if_false] at h1
    · left
      rw [if_pos (by linarith)]
    · by_cases h' : r.1 (C.order 2) = 0
      · exact Or.inr h'
      · left
        rw [if_neg (fun h'' => h' (by linarith))]
  have key : C.param D y = D.cellMk (C.cellAt D (if 0 ≤ y.1.1 1 then false else true)
      (if 0 ≤ y.1.1 2 then false else true) r) := by
    rw [param, hr]
    split_ifs <;> rfl
  rw [key]
  generalize (if 0 ≤ y.1.1 1 then false else true) = σ' at hσ ⊢
  generalize (if 0 ≤ y.1.1 2 then false else true) = τ' at hτ ⊢
  have e1 : D.cellMk (C.cellAt D σ' τ' r) = D.cellMk (C.cellAt D σ τ' r) := by
    rcases hσ with hσ | hσ
    · rw [hσ]
    · cases σ' <;> cases σ <;> first | rfl | exact C.cellMk_cellAt_not D hσ
  rw [e1]
  rcases hτ with hτ | hτ
  · rw [hτ]
  · cases τ' <;> cases τ <;>
      first | rfl | exact C.cellMk_cellAt_true D hτ | exact (C.cellMk_cellAt_true D hτ).symm

theorem exists_signed (y : C.domain) :
    ∃ σ τ, C.signed σ τ (C.cell y) = fun n => y.1.1 n := by
  refine ⟨decide (y.1.1 1 < 0), decide (y.1.1 2 < 0), ?_⟩
  have e : ∀ n, (C.cell y).1 n = C.coords (fun m => y.1.1 m) n := fun n => rfl
  funext n
  fin_cases n
  · simp [signed, e, C.coords_apply]; ring
  · by_cases h : y.1.1 1 < 0
    · simp [signed, e, C.coords_apply, h, abs_of_neg h]
    · simp [signed, e, C.coords_apply, h, abs_of_nonneg (not_lt.1 h)]
  · by_cases h : y.1.1 2 < 0
    · simp [signed, e, C.coords_apply, h, abs_of_neg h]
    · simp [signed, e, C.coords_apply, h, abs_of_nonneg (not_lt.1 h)]

/-- In the domain a point is across only near the face at the corner. -/
theorem five_twelfths_lt {σ : Bool} {r : OctCell} {y : C.domain}
    (h : C.signed σ true r = fun n => y.1.1 n) :
    C.base.2.1.1 (C.order 0) = 1 / 2 ∧ 5 / 12 < r.1 (C.order 0) := by
  have h2 : y.1.1 2 = -(1 / 2 - r.1 (C.order 0)) :=
    (congrFun h 2).symm.trans (by simp [signed])
  have hi := (r.2.1.1 (C.order 0)).2
  have hc : C.base.2.1.1 (C.order 0) = 1 / 2 := by
    by_contra hc
    linarith [y.2.2.2 hc]
  exact ⟨hc, by linarith [(abs_lt.1 (y.2.2.1 hc)).1]⟩

/-- Only the four cells lie over the chart coordinates. -/
theorem exists_cellAt {x : Fin g × OctCell × Bool} {y : C.domain}
    (h : D.cellMk x = C.param D y) :
    ∃ σ τ r, x = C.cellAt D σ τ r ∧ C.signed σ τ r = fun n => y.1.1 n := by
  obtain ⟨σ, τ, hy⟩ := C.exists_signed y
  set r := C.cell y
  have hzero : ∀ n, r.1 n = 0 → n = C.order 2 := fun n hn => by
    by_contra hne
    exact (y.2.1.1 n hne).ne' hn
  have hhalf : ∀ n, r.1 n = 1 / 2 → n = C.order 0 := fun n hn => by
    by_contra hne
    exact (y.2.1.2.1 n hne).ne hn
  -- the points that differ from the four cells in the layer
  have same : ∀ τ' x', SameCellPoint (C.cellAt D σ τ' r) x' →
      C.signed σ τ' r = (fun n => y.1.1 n) →
      ∃ σ' τ'' r', x' = C.cellAt D σ' τ'' r' ∧ C.signed σ' τ'' r' = fun n => y.1.1 n := by
    rintro τ' ⟨w, p, c⟩ ⟨h1, h2, h3⟩ hy'
    obtain ⟨σ', hσ'⟩ : ∃ σ', (C.cellAt D σ' τ' r).2.2 = c := by
      by_cases hc : (C.cellAt D σ τ' r).2.2 = c
      · exact ⟨σ, hc⟩
      · exact ⟨!σ, by rw [C.cellAt_layer_not D]; exact (Bool.eq_not.2 (Ne.symm hc)).symm⟩
    refine ⟨σ', τ', r, ?_, ?_⟩
    · refine Prod.ext (h1.symm.trans ?_) (Prod.ext (h2.symm.trans ?_) hσ'.symm) <;>
        cases τ' <;> rfl
    · rw [← hy']
      by_cases hσ : σ' = σ
      · rw [hσ]
      have hz : r.1 (C.order 2) = 0 := by
        rcases h3 with h3 | ⟨n, hn⟩
        · exfalso
          change (C.cellAt D σ τ' r).2.2 = c at h3
          rw [← hσ', Bool.eq_not.2 hσ, C.cellAt_layer_not D] at h3
          simp at h3
        · cases τ'
          · obtain rfl := hzero n hn
            exact hn
          · have hn' : r.1 ((D.gluing (C.base.1, C.order 0)).symm n) = 0 := hn
            rw [hzero _ hn'] at hn'
            exact hn'
      funext n
      fin_cases n <;> simp [signed, hz]
  rcases D.mk_cell_eq_iff.1 ((C.param_eq D hy).symm.trans h.symm) with hs | ⟨j, hj, hs⟩
  · exact same τ x hs hy
  · cases τ
    · obtain rfl := hhalf j hj
      exact same true x hs (by rw [← hy]; funext n; fin_cases n <;> simp [signed,
        show r.1 (C.order 0) = 1 / 2 from hj])
    · obtain ⟨m, rfl⟩ := (D.gluing (C.base.1, C.order 0)).surjective j
      have hm : r.1 m = 1 / 2 := (permCell_symm_apply _ _ _).symm.trans hj
      obtain rfl := hhalf m hm
      have e : D.acrossCell (C.cellAt D σ true r) (D.gluing (C.base.1, C.order 0) (C.order 0)) =
          C.cellAt D σ false r :=
        D.acrossCell_acrossCell (C.base.1, r, xor C.base.2.2 σ) (C.order 0)
      rw [e] at hs
      exact same false x hs (by rw [← hy]; funext n; fin_cases n <;> simp [signed, hm])

/-- The four cells are different where the chart has them. -/
theorem signed_eq_of_cellAt_eq {σ σ' τ τ' : Bool} {r r' : OctCell} {y y' : C.domain}
    (h : C.cellAt D σ τ r = C.cellAt D σ' τ' r') (hy : C.signed σ τ r = fun n => y.1.1 n)
    (hy' : C.signed σ' τ' r' = fun n => y'.1.1 n) : C.signed σ τ r = C.signed σ' τ' r' := by
  have mixed : ∀ {σ σ' r r'} {y y' : C.domain}, C.cellAt D σ false r = C.cellAt D σ' true r' →
      C.signed σ false r = (fun n => y.1.1 n) → C.signed σ' true r' = (fun n => y'.1.1 n) →
      False := by
    intro σ σ' r r' y y' h hy hy'
    obtain ⟨hc, hr'⟩ := C.five_twelfths_lt hy'
    have h1 := congrArg Prod.fst h
    have h2' : (C.cellAt D σ false r).2.1 = (C.cellAt D σ' true r').2.1 :=
      congrArg (fun x => x.2.1) h
    have hr : 5 / 12 < r.1 (C.order 0) := by
      have : y.1.1 2 = 1 / 2 - r.1 (C.order 0) :=
        (congrFun hy 2).symm.trans (by simp [signed])
      linarith [(abs_lt.1 (y.2.2.1 hc)).2]
    simp only [cellAt, Bool.false_eq_true, if_false, if_true] at h2' h1
    have hg : r.1 (D.gluing (C.base.1, C.order 0) (C.order 0)) = r'.1 (C.order 0) := by
      rw [h2']
      exact permCell_symm_apply _ _ _
    have hfix : D.gluing (C.base.1, C.order 0) (C.order 0) = C.order 0 := by
      by_contra hne
      linarith [r.lt_of_five_twelfths_lt hr hne]
    exact D.partner_ne (C.base.1, C.order 0)
      (Prod.ext h1.symm ((D.gluing_apply _).symm.trans hfix))
  cases τ <;> cases τ'
  · simp only [cellAt, Bool.false_eq_true, if_false, Prod.mk.injEq, Bool.xor_right_inj] at h
    rw [h.2.1, h.2.2]
  · exact (mixed h hy hy').elim
  · exact (mixed h.symm hy' hy).elim
  · have h' : C.cellAt D σ false r = C.cellAt D σ' false r' := by
      have := congrArg (fun x => D.acrossCell x (D.gluing (C.base.1, C.order 0) (C.order 0))) h
      simpa only [cellAt, if_true, Bool.false_eq_true, if_false,
        D.acrossCell_acrossCell (C.base.1, r, xor C.base.2.2 σ) (C.order 0),
        D.acrossCell_acrossCell (C.base.1, r', xor C.base.2.2 σ') (C.order 0)] using this
    simp only [cellAt, Bool.false_eq_true, if_false, Prod.mk.injEq, Bool.xor_right_inj] at h'
    rw [h'.2.1, h'.2.2]

theorem injective_param : Function.Injective (C.param D) := by
  intro y y' h
  obtain ⟨σ, τ, hy⟩ := C.exists_signed y
  obtain ⟨σ', τ', r', e, hy'⟩ :=
    C.exists_cellAt D ((C.param_eq D hy).symm.trans h)
  have := C.signed_eq_of_cellAt_eq D e hy hy'
  rw [hy, hy'] at this
  exact Subtype.ext (Subtype.ext (PiLp.ext fun n => congrFun this n))

theorem continuous_signed (σ τ : Bool) : Continuous (C.signed σ τ) := by
  refine continuous_pi fun n => ?_
  have h := OctCell.continuous_coord
  fin_cases n
  · exact ((continuous_const.sub (h _)).sub (h _))
  · cases σ
    · exact h (C.order 2)
    · exact (h (C.order 2)).neg
  · cases τ
    · exact continuous_const.sub (h _)
    · exact (continuous_const.sub (h _)).neg

theorem isOpen_domain : IsOpen C.domain := by
  have hy : ∀ m : Fin 3, Continuous fun y : EuclideanHalfSpace 3 => y.1 m := fun m =>
    (PiLp.continuous_apply 2 _ m).comp continuous_subtype_val
  have hc : ∀ n, Continuous fun y : EuclideanHalfSpace 3 => C.coords (fun m => y.1 m) n := by
    intro n
    obtain ⟨j, rfl⟩ := C.order.surjective n
    simp only [C.coords_apply]
    fin_cases j <;> simp <;> fun_prop
  simp only [domain, IsStrictAt, ofPred_and, ofPred_forall]
  refine ((isOpen_iInter_of_finite fun n => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (hc n)).inter ((isOpen_iInter_of_finite fun n =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (hc n) continuous_const).inter
      (isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun n =>
        isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
          isOpen_iInter_of_finite fun _ => isOpen_lt ((hc m).add (hc n)) continuous_const))).inter
    ((isOpen_iInter_of_finite fun _ => isOpen_lt (hy 2).abs continuous_const).inter
      (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hy 2)))

theorem isOpenMap_param : IsOpenMap (C.param D) := by
  intro W hW
  rw [← D.isQuotientMap_cellMk.isOpen_preimage]
  -- chart coordinates of points of the cells
  let S : Bool → Bool → Set OctCell := fun σ τ =>
    {r | ∃ y ∈ W, C.signed σ τ r = fun n => y.1.1 n}
  have hS : ∀ σ τ, IsOpen (S σ τ) := by
    intro σ τ
    obtain ⟨O, hO, hOW⟩ := C.isOpen_domain.isOpenMap_subtype_val W hW |>
      fun h => (Topology.IsInducing.subtypeVal.isOpen_iff.1 h)
    let toE : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    have e : S σ τ = (toE ∘ C.signed σ τ) ⁻¹' O := by
      ext r
      constructor
      · rintro ⟨y, hy, h⟩
        show toE (C.signed σ τ r) ∈ O
        have : toE (C.signed σ τ r) = y.1.1 := by rw [h]
        rw [this]
        exact (Set.ext_iff.1 hOW y.1).2 ⟨y, hy, rfl⟩
      · intro hr
        have h0 : 0 ≤ (toE (C.signed σ τ r)) 0 := by
          simp [toE, signed]
          linarith [r.2.1.2 _ _ (C.order.injective.ne (show (0 : Fin 4) ≠ 1 by decide))]
        obtain ⟨y, hy, hyz⟩ := (Set.ext_iff.1 hOW ⟨_, h0⟩).1 hr
        exact ⟨y, hy, by rw [hyz]⟩
    rw [e]
    exact hO.preimage ((PiLp.continuous_toLp 2 _).comp (C.continuous_signed σ τ))
  have hcell : ∀ (σ : Bool) (s : Set OctCell), IsOpen s →
      IsOpen {x : Fin g × OctCell × Bool | x.1 = C.base.1 ∧ x.2.2 = xor C.base.2.2 σ ∧
        x.2.1 ∈ s} := fun σ s hs =>
    ((isOpen_discrete {C.base.1}).preimage continuous_fst).inter
      (((isOpen_discrete {xor C.base.2.2 σ}).preimage
        (continuous_snd.comp continuous_snd)).inter
        (hs.preimage (continuous_fst.comp continuous_snd)))
  have hpre : D.cellMk ⁻¹' (C.param D '' W) = ⋃ σ, ⋃ τ : Bool, C.cellAt D σ τ '' S σ τ := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨σ, τ, r, rfl, hr⟩ := C.exists_cellAt D h.symm
      exact ⟨σ, τ, r, ⟨y, hy, hr⟩, rfl⟩
    · rintro ⟨σ, τ, r, ⟨y, hy, hr⟩, rfl⟩
      exact ⟨y, hy, C.param_eq D hr⟩
  rw [hpre]
  refine isOpen_iUnion fun σ => isOpen_iUnion fun τ => ?_
  have himage : C.cellAt D σ false '' S σ τ =
      {x | x.1 = C.base.1 ∧ x.2.2 = xor C.base.2.2 σ ∧ x.2.1 ∈ S σ τ} := by
    ext ⟨v, r, c⟩
    simp only [cellAt, mem_image, Bool.false_eq_true, if_false, Prod.mk.injEq, mem_ofPred_eq]
    exact ⟨fun ⟨r', hr', h1, h2, h3⟩ => ⟨h1.symm, h3.symm, h2 ▸ hr'⟩,
      fun ⟨h1, h3, h2⟩ => ⟨r, h2, h1.symm, rfl, h3.symm⟩⟩
  cases τ
  · rw [himage]
    exact hcell σ _ (hS σ _)
  · -- the cells across the face are carried to those on this side by one gluing
    let j := D.gluing (C.base.1, C.order 0) (C.order 0)
    have : C.cellAt D σ true '' S σ true = (fun x => D.acrossCell x j) ⁻¹'
        {x | x.1 = C.base.1 ∧ x.2.2 = xor C.base.2.2 σ ∧ x.2.1 ∈ S σ true} ∩
        {x | x.1 = (D.partner (C.base.1, C.order 0)).1} := by
      rw [← himage]
      ext x
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r, hr, (D.acrossCell_acrossCell (C.base.1, r, _) (C.order 0)).symm⟩, rfl⟩
      · rintro ⟨⟨r, hr, h⟩, hx⟩
        refine ⟨r, hr, ?_⟩
        have h2 := congrArg (fun z => D.acrossCell z (C.order 0)) h
        refine h2.trans ?_
        obtain ⟨w, p, c⟩ := x
        simp only [mem_ofPred_eq] at hx
        subst hx
        have h3 := D.acrossCell_acrossCell ((D.partner (C.base.1, C.order 0)).1, p, c) j
        have hj : j = (D.partner (C.base.1, C.order 0)).2 := D.gluing_apply _
        have h4 : D.gluing ((D.partner (C.base.1, C.order 0)).1, j) j = C.order 0 := by
          rw [hj, D.gluing_apply, D.partner_partner]
        rwa [h4] at h3
    rw [this]
    exact ((hcell σ _ (hS σ _)).preimage (D.continuous_acrossCell j)).inter
      ((isOpen_discrete {(D.partner (C.base.1, C.order 0)).1}).preimage continuous_fst)

/-- **The inverse chart is an open embedding.** -/
theorem isOpenEmbedding_param : IsOpenEmbedding (C.param D) :=
  .of_continuous_injective_isOpenMap (C.continuous_param D) (C.injective_param D)
    (C.isOpenMap_param D)

/-- The chart coordinates of the point of the frame. -/
def centre : C.domain :=
  ⟨⟨WithLp.toLp 2 (C.signed false false C.base.2.1), by
      simp [signed]
      linarith [C.base.2.1.2.1.2 _ _ (C.order.injective.ne (show (0 : Fin 4) ≠ 1 by decide))]⟩, by
    have hr : (C.coords fun n => C.signed false false C.base.2.1 n) = C.base.2.1.1 := by
      funext n
      obtain ⟨j, rfl⟩ := C.order.surjective n
      have hi := (C.base.2.1.2.1.1 (C.order 0)).2
      have hk := (C.base.2.1.2.1.1 (C.order 2)).1
      have hs := C.base.2.1.2.2
      rw [← Equiv.sum_comp C.order, Fin.sum_univ_four] at hs
      rw [C.coords_apply]
      fin_cases j <;> simp [signed, abs_of_nonneg hk,
        abs_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ - C.base.2.1.1 (C.order 0) by linarith)] <;> linarith
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · show IsStrictAt C.order (C.coords fun n => C.signed false false C.base.2.1 n)
      rw [hr]
      exact C.strict
    · show |C.signed false false C.base.2.1 2| < 1 / 12
      simp [signed, h]
    · show 0 < C.signed false false C.base.2.1 2
      simp [signed]
      have := (C.base.2.1.2.1.1 (C.order 0)).2
      exact lt_of_le_of_ne (by linarith) fun e => h (by linarith)⟩

theorem param_centre : C.param D C.centre = D.cellMk C.base := by
  refine (C.param_eq D (σ := false) (τ := false) (r := C.base.2.1) rfl).trans ?_
  simp [cellAt]

/-- The boundary is at the chart coordinate `0`. -/
theorem param_mem_cellBoundary_iff (y : C.domain) :
    C.param D y ∈ D.cellBoundary ↔ y.1.1 0 = 0 := by
  obtain ⟨σ, τ, hy⟩ := C.exists_signed y
  rw [C.param_eq D hy, D.cellMk_mem_cellBoundary_iff]
  have h0 : y.1.1 0 = 5 / 6 - (C.cell y).1 (C.order 0) - (C.cell y).1 (C.order 1) :=
    (congrFun hy 0).symm.trans (by simp [signed])
  have hcoord : ∀ n, (C.cellAt D σ τ (C.cell y)).2.1.1 n = (C.cell y).1
      (if τ then (D.gluing (C.base.1, C.order 0)).symm n else n) := fun n => by
    cases τ <;> rfl
  constructor
  · rintro ⟨m, n, hmn, h⟩
    rw [hcoord, hcoord] at h
    by_cases hp : 5 / 6 - (C.cell y).1 (C.order 0) - (C.cell y).1 (C.order 1) = 0
    · exact h0.trans hp
    exfalso
    generalize hm' : (if τ then (D.gluing (C.base.1, C.order 0)).symm m else m) = m' at h
    generalize hn' : (if τ then (D.gluing (C.base.1, C.order 0)).symm n else n) = n' at h
    have hne : m' ≠ n' := by
      subst hm' hn'
      cases τ
      · simpa using hmn
      · simpa using hmn
    by_cases h1 : m' = C.order 0 ∧ n' = C.order 1
    · exact hp (by rw [← h1.1, ← h1.2]; linarith)
    by_cases h2 : m' = C.order 1 ∧ n' = C.order 0
    · exact hp (by rw [← h2.1, ← h2.2]; linarith)
    exact (y.2.1.2.2 m' n' hne h1 h2).ne h
  · intro hy0
    obtain ⟨f, hf⟩ : ∃ f : Equiv.Perm (Fin 4), ∀ n,
        (C.cellAt D σ τ (C.cell y)).2.1.1 (f n) = (C.cell y).1 n :=
      ⟨if τ then D.gluing (C.base.1, C.order 0) else 1, fun n => by
        cases τ
        · rfl
        · exact permCell_symm_apply _ _ _⟩
    refine ⟨f (C.order 0), f (C.order 1),
      f.injective.ne (C.order.injective.ne (by decide)), ?_⟩
    rw [hf, hf]
    linarith

end CellFrame

end FundamentalShadowLink

end
