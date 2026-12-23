/-
Tests for noncrossing bands.
-/
import Canon.Published2.NoncrossingBands
import Canon.Lemmas.Links2.CircleArcs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Order.Circular.ZMod
import Mathlib.Tactic

/-!
# Tests for noncrossing bands

* Example: every noncrossing pairing of `n` arcs in a row, with equal positive widths for the two
  arcs of a pair, gives bands on the circle whose length is the sum of the widths.
* Non-example: four arcs in a row cannot be paired crosswise.
* Properties: the widths add up to the length of the circle, each arc is shorter than the circle,
  and the number of arcs is even.
-/

namespace Published2.NoncrossingBandsSanity

open Set MeasureTheory NoncrossingChords CircleArcs

variable {L : ℝ} [hL : Fact (0 < L)]

/-! ### Cyclic order on the circle -/

/-- Points of the circle are in cyclic order as their coordinates are. -/
theorem sbtw_coe_iff {x y z : ℝ} (hx : x ∈ Ico 0 L) (hy : y ∈ Ico 0 L) (hz : z ∈ Ico 0 L) :
    sbtw (x : AddCircle L) y z ↔ x < y ∧ y < z ∨ y < z ∧ z < x ∨ z < x ∧ x < y := by
  have h1 : toIcoMod hL.out z y = if z ≤ y then y else y + L := by
    split_ifs with h
    · exact (toIcoMod_eq_iff hL.out).2 ⟨⟨h, by linarith [hz.1, hy.2]⟩, 0, by simp⟩
    · exact (toIcoMod_eq_iff hL.out).2 ⟨⟨by linarith [hz.2, hy.1], by linarith⟩, -1, by simp⟩
  have h2 : toIocMod hL.out z x = if z < x then x else x + L := by
    split_ifs with h
    · exact (toIocMod_eq_iff hL.out).2 ⟨⟨h, by linarith [hz.1, hx.2]⟩, 0, by simp⟩
    · exact (toIocMod_eq_iff hL.out).2 ⟨⟨by linarith [hz.2, hx.1], by linarith⟩, -1, by simp⟩
  have h3 : sbtw (x : AddCircle L) y z ↔ ¬ btw (z : AddCircle L) y x := sbtw_iff_not_btw
  rw [h3, QuotientAddGroup.btw_coe_iff, h1, h2, not_le]
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  split_ifs with h h' h' <;> constructor <;> intro H
  all_goals first
    | (right; right; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (left; constructor <;> linarith)
    | (rcases H with H | H | H <;> linarith [H.1, H.2])

/-! ### Properties -/

section Properties

variable {ι : Type*} [Finite ι] (B : NoncrossingBands L ι)

/-- Property. Each arc is shorter than the circle, as there is another one. -/
theorem width_lt (i : ι) : B.width i < L := by
  by_contra h
  obtain ⟨t, ht, e⟩ : B.start (B.opposite i) - B.start i ∈
      ((↑) : ℝ → AddCircle L) '' Ico 0 (0 + L) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ _
  rw [zero_add] at ht
  refine B.opposite_ne i ((B.existsUnique_arc (B.start (B.opposite i))).unique
    ⟨0, ⟨le_rfl, B.width_pos _⟩, by simp⟩ ⟨t, ⟨ht.1, ht.2.trans_le (not_lt.1 h)⟩, ?_⟩)
  rw [e, add_sub_cancel]

/-- The total length of an arc. -/
private theorem volume_arc (i : ι) :
    MeasurableSet {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x} ∧
      volume {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x} =
        ENNReal.ofReal (B.width i) := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (B.start i)
  have hw := width_lt B i
  have he : {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x} =
      ((↑) : ℝ → AddCircle L) '' Ico a (a + B.width i) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [← ha]; rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y - a, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [← ha]
      exact congrArg ((↑) : ℝ → AddCircle L) (add_sub_cancel a y)
  have hm : MeasurableSet (((↑) : ℝ → AddCircle L) '' Ico a (a + B.width i)) := by
    refine measurableSet_Ico.image_of_continuousOn_injOn
      (AddCircle.continuous_mk' L).continuousOn fun x hx y hy h => ?_
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) ⟨hx.1, by linarith [hx.2]⟩
      ⟨hy.1, by linarith [hy.2]⟩).1 h
  rw [he]
  refine ⟨hm, ?_⟩
  rw [AddCircle.add_projection_respects_measure L (a + B.width i - L) hm]
  have h2 : ((↑) : ℝ → AddCircle L) ⁻¹' (((↑) : ℝ → AddCircle L) '' Ico a (a + B.width i)) ∩
      Ioc (a + B.width i - L) (a + B.width i - L + L) = Ico a (a + B.width i) := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, h⟩, hx⟩
      rwa [(AddCircle.coe_eq_coe_iff_of_mem_Ioc hx
        ⟨by linarith [hy.1], by linarith [hy.2]⟩).1 h.symm]
    · exact fun hx => ⟨mem_image_of_mem _ hx, by linarith [hx.1], by linarith [hx.2]⟩
  rw [h2, Real.volume_Ico, add_sub_cancel_left]

/-- Property. The lengths of the arcs add up to the length of the circle. -/
theorem sum_width {ι : Type*} [Fintype ι] (B : NoncrossingBands L ι) : ∑ i, B.width i = L := by
  have hd : Pairwise (Function.onFun Disjoint fun i =>
      {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x}) := fun i j hij =>
    disjoint_left.2 fun x hx hy => hij ((B.existsUnique_arc x).unique hx hy)
  have h1 : volume (⋃ i, {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x}) =
      ∑ i, ENNReal.ofReal (B.width i) := by
    rw [measure_iUnion hd fun i => (volume_arc B i).1, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (volume_arc B i).2
  have h2 : ⋃ i, {x | ∃ t ∈ Ico 0 (B.width i), B.start i + (t : ℝ) = x} = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 (B.existsUnique_arc x).exists
  rw [h2, AddCircle.measure_univ,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => (B.width_pos i).le] at h1
  exact ((ENNReal.ofReal_eq_ofReal_iff hL.out.le
    (Finset.sum_nonneg fun i _ => (B.width_pos i).le)).1 h1).symm

end Properties

/-- Property. The number of arcs is even. -/
theorem even_card {ι : Type*} [Fintype ι] (B : NoncrossingBands L ι) : Even (Fintype.card ι) := by
  classical
  have h := Equiv.Perm.card_fixedPoints_modEq (f := (B.opposite : Function.End ι)) (p := 2) (n := 1)
    (funext fun i => B.involutive i)
  have h0 : IsEmpty (Function.fixedPoints B.opposite) := ⟨fun i => B.opposite_ne i i.2⟩
  rw [Fintype.card_eq_zero (α := Function.fixedPoints B.opposite)] at h
  exact even_iff_two_dvd.2 (Nat.modEq_zero_iff_dvd.1 h)

/-! ### Arcs in a row -/

section Row

variable {n : ℕ} {w : Fin n → ℝ}

/-- Example. Every noncrossing pairing of arcs in a row, with equal widths for paired arcs, gives
noncrossing bands on the circle whose length is the sum of the widths. -/
theorem exists_noncrossingBands (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = L) {σ : Fin n → Fin n}
    (hσ : Function.Involutive σ) (hne : ∀ i, σ i ≠ i) (hwσ : ∀ i, w (σ i) = w i)
    (hc : IsNoncrossing fun i => s(i, σ i)) :
    ∃ B : NoncrossingBands L (Fin n), B.width = w ∧ B.opposite = σ ∧
      ∀ i, B.start i = (place w i : ℝ) := by
  refine ⟨⟨fun i => (place w i : ℝ), w, hw, existsUnique_arc hw hsum, σ, hσ, hne, hwσ, ?_⟩,
    rfl, rfl, fun _ => rfl⟩
  have hm : ∀ i, place w i ∈ Ico 0 L := fun i => by
    simpa using place_add_mem hw hsum (left_mem_Ico.2 (hw i))
  have hlt : ∀ {i j}, place w i < place w j → i < j := lt_of_place_lt hw
  have hb : ∀ i j k : Fin n,
      sbtw ((place w i : ℝ) : AddCircle L) (place w j : ℝ) (place w k : ℝ) → sbtw i j k :=
    fun i j k h => by
      rw [sbtw_coe_iff (hm i) (hm j) (hm k)] at h
      rw [Fin.sbtw_iff]
      exact h.imp (And.imp hlt hlt) (Or.imp (And.imp hlt hlt) (And.imp hlt hlt))
  intro i j a b x y h1 h2 h3 h4
  rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc i j _ _ _ _ rfl rfl (hb _ _ _ h3) (hb _ _ _ h4)
  · exact hc i j _ _ _ _ rfl Sym2.eq_swap (hb _ _ _ h3) (hb _ _ _ h4)
  · exact hc i j _ _ _ _ Sym2.eq_swap rfl (hb _ _ _ h3) (hb _ _ _ h4)
  · exact hc i j _ _ _ _ Sym2.eq_swap Sym2.eq_swap (hb _ _ _ h3) (hb _ _ _ h4)

/-- The pairs of an involution are noncrossing if no two of them have alternating members. -/
private theorem isNoncrossing_pairs {σ : Fin n → Fin n} (hσ : Function.Involutive σ)
    (h : ∀ a x, sbtw a x (σ a) → ¬ sbtw (σ a) (σ x) a) : IsNoncrossing fun i => s(i, σ i) := by
  have key : ∀ {i a b}, s(i, σ i) = s(a, b) → b = σ a := fun {i a b} e => by
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hσ i).symm
  intro i j a b x y h1 h2
  rw [key h1, key h2]
  exact h a x

/-- Example. Two bands, one inside the other: arcs of the lengths `1, 2, 2, 1`, the outer ones and
the inner ones joined. -/
theorem exists_nested [Fact ((0 : ℝ) < 6)] :
    ∃ B : NoncrossingBands 6 (Fin 4), B.width = ![1, 2, 2, 1] ∧ B.opposite = ![3, 2, 1, 0] := by
  have hw : ∀ i, (0 : ℝ) < ![1, 2, 2, 1] i := fun i => by fin_cases i <;> norm_num
  obtain ⟨B, h1, h2, -⟩ := exists_noncrossingBands (L := 6) (w := ![1, 2, 2, 1])
    (σ := ![3, 2, 1, 0]) hw (by simp [Fin.sum_univ_succ]; norm_num)
    (fun i => by fin_cases i <;> rfl) (by decide)
    (fun i => by fin_cases i <;> rfl)
    (isNoncrossing_pairs (fun i => by fin_cases i <;> rfl) (by simp only [Fin.sbtw_iff]; decide))
  exact ⟨B, h1, h2⟩

/-- Non-example. Of four arcs in a row the first is not paired with the third. -/
theorem opposite_ne_two (B : NoncrossingBands L (Fin 4)) {x : Fin 4 → ℝ} (hx : StrictMono x)
    (h0 : 0 ≤ x 0) (h3 : x 3 < L) (hB : ∀ i, B.start i = (x i : ℝ)) : B.opposite 0 ≠ 2 := by
  intro h
  have hm : ∀ i, x i ∈ Ico 0 L := fun i =>
    ⟨h0.trans (hx.monotone (Fin.zero_le i)), (hx.monotone (Fin.le_last i)).trans_lt h3⟩
  have h1 : B.opposite 1 = 3 := by
    have e0 : B.opposite 1 ≠ 0 := fun e => by
      have h4 := B.involutive 1
      rw [e, h] at h4
      exact absurd h4 (by decide)
    have e2 : B.opposite 1 ≠ 2 := fun e => by
      have h4 := B.involutive.injective (e.trans h.symm)
      exact absurd h4 (by decide)
    have e1 := B.opposite_ne 1
    generalize B.opposite 1 = k at *
    fin_cases k <;> simp_all
  refine B.isNoncrossing 0 1 (B.start 0) (B.start 2) (B.start 1) (B.start 3) (by simp only [h])
    (by simp only [h1]) ?_ ?_ <;> rw [hB, hB, hB, sbtw_coe_iff (hm _) (hm _) (hm _)]
  · exact .inl ⟨hx (by decide), hx (by decide)⟩
  · exact .inr (.inr ⟨hx (by decide), hx (by decide)⟩)

end Row

end Published2.NoncrossingBandsSanity
