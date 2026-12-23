import Canon.Lemmas.Skein.BigonCaps
import Canon.Lemmas.Skein.BigonStraightStrands
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Published5.IdentityTangle
import Canon.Skein.BigonParallelArcs

/-!
# Tests of identity tangles

* For each number `n` there is exactly one identity tangle with `n` strands, and identity tangles
  with different numbers of strands are different.
* The `k` parallel arcs of the library, without their states, are the identity tangle with `k`
  strands, and the empty tangle is the one without strands.
* Parallel strands whose heights change are the identity tangle exactly when their ends have the
  same order of heights at both levels; so two strands that exchange their heights are none.
* An arc that returns to its level is not an identity tangle.
-/

namespace Published5

namespace IdentityTangleSanity

open Set Skein
open Skein.Bigon (straightBand)
open scoped Manifold ContDiff

/-- The strip `[0, 1] × ℝ` of the levels and places. -/
abbrev Strip : Type :=
  Icc (0 : ℝ) 1 × ℝ

/-- The isotopy class of a tangle. -/
def classOf (T : LevelTangle) : LevelTangle.Class :=
  Quot.mk _ T

/-- Two tangles have the same class exactly when they are isotopic. -/
theorem classOf_eq_iff {T T' : LevelTangle} : classOf T = classOf T' ↔ T.IsotopicB T' :=
  ⟨fun h => KRel.isotopicB_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- Two wide strands: the first one at the place `0` and the height `0`, the second one at the place
`1` and the height `1`, with bands of the width `4 / 5`. -/
noncomputable def wideTangle : LevelTangle :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) fun j : Fin 2 => straightBand (j : ℕ) (j : ℕ) (2 / 5),
      bandEnds (fun j : Fin 2 => straightBand (j : ℕ) (j : ℕ) (2 / 5)) fun _ _ => ()),
    ⟨0, 2, _, _, fun _ _ => (), Bigon.isTangleParam_straightBand (by norm_num) fun i j hij => by
      linarith [Bigon.one_le_abs_sub hij], rfl, rfl⟩⟩

/-- Straight strands may be as wide as the distance of their heights allows. -/
theorem isStraightTangle_wideTangle : IsStraightTangle 2 wideTangle :=
  ⟨fun j => (j : ℕ), fun j => (j : ℕ), 2 / 5, by norm_num,
    fun i j hij => by linarith [Bigon.one_le_abs_sub hij],
    Bigon.bandSystemSet_straightBand (fun j : Fin 2 => ((j : ℕ) : ℝ)) (fun j => (j : ℕ))
      (by norm_num)⟩

/-- Two tangles of `n` straight strands are isotopic when the heights of their strands are in the
same order. -/
theorem isotopicB_of_strictMono {n : ℕ} {y h y' h' : Fin n → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hgap : ∀ i j, i < j → 2 * r < h j - h i)
    (hgap' : ∀ i j, i < j → 2 * r' < h' j - h' i) {T T' : LevelTangle}
    (hT : T.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) fun j => straightBand (y j) (h j) r)
    (hT' : T'.1.1 =
      bandSystemSet (fun i : Fin 0 => i.elim0) fun j => straightBand (y' j) (h' j) r') :
    T.IsotopicB T' := by
  have habs : ∀ {h : Fin n → ℝ} {r : ℝ}, (∀ i j, i < j → 2 * r < h j - h i) →
      ∀ i j, i ≠ j → 2 * r < |h i - h j| := fun {h r} hgap i j hij => by
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [abs_sub_comm]
      exact (hgap i j h1).trans_le (le_abs_self _)
    · exact (hgap j i h1).trans_le (le_abs_self _)
  let a : ℝ → Fin n → ℝ × ℝ → Strip × ℝ := fun u j =>
    straightBand ((1 - u) * y j + u * y' j) ((1 - u) * h j + u * h' j) ((1 - u) * r + u * r')
  have ha : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary Strip) (fun i : Fin 0 => i.elim0) (a u) := by
    intro u hu
    have hc : ∀ {x x' : ℝ}, 0 < x → 0 < x' → 0 < (1 - u) * x + u * x' := fun {x x'} hx hx' => by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · have h1 := mul_nonneg (sub_nonneg.2 hu.2) hx.le
        have h2 := mul_pos h0 hx'
        linarith
    refine Bigon.isTangleParam_straightBand (hc hr hr') (habs fun i j hij => ?_)
    have h1 := hc (sub_pos.2 (hgap i j hij)) (sub_pos.2 (hgap' i j hij))
    linarith
  have ha0 : a 0 = fun j => straightBand (y j) (h j) r := by
    funext j
    simp [a]
  have ha1 : a 1 = fun j => straightBand (y' j) (h' j) r' := by
    funext j
    simp [a]
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq (ha0 ▸ ha 0 ⟨le_rfl, zero_le_one⟩) hT
  obtain ⟨σ', hσ'⟩ := T'.exists_labels_of_bands_eq (ha1 ▸ ha 1 ⟨zero_le_one, le_rfl⟩) hT'
  refine ⟨0, n, fun _ i => i.elim0, a, σ, ⟨fun i => i.elim0, fun j => ?_⟩, ha, ?_, ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
        (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2.1) (univ ×ˢ bandRect) :=
      contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
        fun p hp => hp.2.1
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × ℝ × ℝ => (1 - p.1) * y j + p.1 * y' j) := ContDiff.contMDiff (by fun_prop)
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * h j + p.1 * h' j + ((1 - p.1) * r + p.1 * r') * p.2.2) :=
      ContDiff.contMDiff (by fun_prop)
    exact (h1.prodMk h2.contMDiffOn).prodMk h3.contMDiffOn
  · rw [ha0]
    exact Prod.ext hT hσ
  · rw [ha1, Subsingleton.elim σ σ']
    exact Prod.ext hT' hσ'

/-- Straight strands can be numbered by increasing height. -/
theorem exists_sorted {n : ℕ} (y h : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ i j, i ≠ j → 2 * r < |h i - h j|) :
    ∃ π : Equiv.Perm (Fin n), (∀ i j, i < j → 2 * r < h (π j) - h (π i)) ∧
      bandSystemSet (fun i : Fin 0 => i.elim0) (fun j => straightBand (y (π j)) (h (π j)) r) =
        bandSystemSet (fun i : Fin 0 => i.elim0) fun j => straightBand (y j) (h j) r := by
  refine ⟨Tuple.sort h, fun i j hij => ?_, ?_⟩
  · have h1 : h (Tuple.sort h i) ≤ h (Tuple.sort h j) := Tuple.monotone_sort h hij.le
    have h2 := hgap _ _ fun h' => hij.ne' ((Tuple.sort h).injective h')
    rwa [abs_of_nonneg (sub_nonneg.2 h1)] at h2
  · rw [Bigon.bandSystemSet_straightBand (fun j => y (Tuple.sort h j))
      (fun j => h (Tuple.sort h j)) hr, Bigon.bandSystemSet_straightBand y h hr]
    ext q
    exact (Tuple.sort h).exists_congr_left.trans (exists_congr fun j => by simp)

/-- Any two tangles of `n` straight strands are isotopic, wherever the strands are and whatever the
order of their heights is. -/
theorem isotopicB_of_straight {n : ℕ} {y h y' h' : Fin n → ℝ} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hgap : ∀ i j, i ≠ j → 2 * r < |h i - h j|)
    (hgap' : ∀ i j, i ≠ j → 2 * r' < |h' i - h' j|) {T T' : LevelTangle}
    (hT : T.1.1 = {q | ∃ j, q.1.2 = y j ∧ |q.2 - h j| ≤ r})
    (hT' : T'.1.1 = {q | ∃ j, q.1.2 = y' j ∧ |q.2 - h' j| ≤ r'}) :
    T.IsotopicB T' := by
  obtain ⟨π, h1, h2⟩ := exists_sorted y h hr hgap
  obtain ⟨π', h1', h2'⟩ := exists_sorted y' h' hr' hgap'
  exact isotopicB_of_strictMono hr hr' h1 h1'
    (hT.trans ((Bigon.bandSystemSet_straightBand y h hr).symm.trans h2.symm))
    (hT'.trans ((Bigon.bandSystemSet_straightBand y' h' hr').symm.trans h2'.symm))

/-! ### The order of the heights -/

/-- Two points over one side of the strip lie over one component of its boundary. -/
theorem connectedComponentIn_boundary_eq {p q : Strip} {x : ℝ} (hx : x = 0 ∨ x = 1)
    (hp : (p.1 : ℝ) = x) (hq : (q.1 : ℝ) = x) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary Strip) p =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary Strip) q := by
  have h1 : IsPreconnected (Prod.mk p.1 '' (univ : Set ℝ)) :=
    isPreconnected_univ.image _ (by fun_prop)
  refine connectedComponentIn_eq (h1.subset_connectedComponentIn ⟨p.2, trivial, rfl⟩ ?_
    ⟨q.2, trivial, Prod.ext (Subtype.ext (hp.trans hq.symm)) rfl⟩)
  rintro _ ⟨y, -, rfl⟩
  exact (mem_boundary_strip_iff _).2 (hx.imp hp.trans hp.trans)

/-- A continuous function on the unit interval with the values `0` and `1` is constant. -/
theorem eq_of_zero_or_one {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ∨ f u = 1) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : f u = f v := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f u = 0 → f v = 1 → False := by
    intro u hu v hv hu0 hv1
    obtain ⟨w, hw, hw'⟩ := (isPreconnected_Icc.image f hf).Icc_subset ⟨u, hu, hu0⟩ ⟨v, hv, hv1⟩
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
    rcases h w hw with h' | h' <;> linarith
  rcases h u hu with h1 | h1 <;> rcases h v hv with h2 | h2
  · rw [h1, h2]
  · exact (key u hu v hv h1 h2).elim
  · exact (key v hv u hu h2 h1).elim
  · rw [h1, h2]

/-- In the set `B` there are two strands from the left side of the strip to its right side, and the
one that is lower on the left is higher on the right. -/
def IsExchanged (B : Set (Strip × ℝ)) : Prop :=
  ∃ p q p' q' : Strip × ℝ, Joined B p q ∧ Joined B p' q' ∧ ¬ Joined B p p' ∧
    (p.1.1 : ℝ) = 0 ∧ (p'.1.1 : ℝ) = 0 ∧ (q.1.1 : ℝ) = 1 ∧ (q'.1.1 : ℝ) = 1 ∧
    p.2 < p'.2 ∧ q'.2 < q.2

/-- An isotopy keeps the order of the heights on each side of the strip. -/
theorem IsExchanged.of_isotopicB {T T' : LevelTangle} (h : T.IsotopicB T')
    (hT : IsExchanged T.1.1) : IsExchanged T'.1.1 := by
  obtain ⟨N, M, c, a, σ, hsm, hpar, h0, h1⟩ := h
  have hB0 : T.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst h0
  have hB1 : T'.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst h1
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [hB0] at hT
  rw [hB1]
  -- an end of the tangle and the way it takes during the isotopy
  have hend : ∀ {x : Strip × ℝ} {y : ℝ}, x ∈ bandSystemSet (c 0) (a 0) → (y = 0 ∨ y = 1) →
      (x.1.1 : ℝ) = y → ∃ (i : Fin M) (z : ℝ × ℝ), z ∈ bandRect ∧ a 0 i z = x ∧
        ContinuousOn (fun u => a u i z) (Icc 0 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ((a u i z).1.1 : ℝ) = y := by
    intro x y hx hy hxy
    obtain ⟨i, t, ht, s, hs, hts⟩ := (hpar 0 h00).exists_end_of_mem_boundary hx (by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_strip_iff _).2 (hy.imp hxy.trans hxy.trans), trivial⟩)
    have hz : (t, s) ∈ bandRect := ⟨by rcases ht with rfl | rfl <;> norm_num, hs⟩
    have hcont : ContinuousOn (fun u => a u i (t, s)) (Icc 0 1) :=
      (hsm.2 i).continuousOn.comp (f := fun u : ℝ => (u, (t, s)))
        (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨mem_univ _, hz⟩
    refine ⟨i, (t, s), hz, hts, hcont, fun u hu => ?_⟩
    have h1 := eq_of_zero_or_one
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).comp_continuousOn hcont)
      (fun u hu => (mem_boundary_strip_iff _).1 ((hpar u hu).2.1 i t ht s hs).1) hu h00
    exact h1.trans ((congrArg (fun x : Strip × ℝ => (x.1.1 : ℝ)) hts).trans hxy)
  -- the heights of two strands on one side keep their order
  have hord : ∀ {i j : Fin M} {z w : ℝ × ℝ} {y : ℝ}, i ≠ j → (y = 0 ∨ y = 1) → z ∈ bandRect →
      w ∈ bandRect → ContinuousOn (fun u => a u i z) (Icc 0 1) →
      ContinuousOn (fun u => a u j w) (Icc 0 1) →
      (∀ u ∈ Icc (0 : ℝ) 1, ((a u i z).1.1 : ℝ) = y) →
      (∀ u ∈ Icc (0 : ℝ) 1, ((a u j w).1.1 : ℝ) = y) →
      (a 0 i z).2 < (a 0 j w).2 → (a 1 i z).2 < (a 1 j w).2 := by
    intro i j z w y hij hy hz hw hcz hcw hyz hyw hlt
    by_contra hcon
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one
      ((continuous_snd.comp_continuousOn hcz).sub (continuous_snd.comp_continuousOn hcw))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨(sub_neg.2 hlt).le, sub_nonneg.2 (not_lt.1 hcon)⟩)
    have hb : ∀ {k : Fin M} {x : ℝ × ℝ}, x ∈ bandRect → ((a u k x).1.1 : ℝ) = y →
        a u k x ∈ bandSystemSet (c u) (a u) ∧
          a u k x ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary (Strip × ℝ) := by
      intro k x hx hxy
      refine ⟨Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩), ?_⟩
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_strip_iff _).2 (hy.imp hxy.trans hxy.trans), trivial⟩
    have h1 := (hpar u hu).2.2.2 _ (hb hz (hyz u hu)).1 _ (hb hw (hyw u hu)).1
      (hb hz (hyz u hu)).2 (hb hw (hyw u hu)).2
      (connectedComponentIn_boundary_eq hy (hyz u hu) (hyw u hu)) (sub_eq_zero.1 hu')
    exact hij ((hpar u hu).1.2.2.2.1 i j z hz w hw h1).1
  obtain ⟨p, q, p', q', hpq, hpq', hpp', hp0, hp'0, hq1, hq'1, hlt, hlt'⟩ := hT
  obtain ⟨i, z, hz, rfl, hcz, hyz⟩ := hend hpq.mem_left (Or.inl rfl) hp0
  obtain ⟨i₂, w, hw, rfl, hcw, hyw⟩ := hend hpq.mem_right (Or.inr rfl) hq1
  obtain ⟨j, z', hz', rfl, hcz', hyz'⟩ := hend hpq'.mem_left (Or.inl rfl) hp'0
  obtain ⟨j₂, w', hw', rfl, hcw', hyw'⟩ := hend hpq'.mem_right (Or.inr rfl) hq'1
  have hsame : ∀ {u : ℝ} (_ : u ∈ Icc (0 : ℝ) 1) {k l : Fin M} {x y : ℝ × ℝ}, x ∈ bandRect →
      y ∈ bandRect → Joined (bandSystemSet (c u) (a u)) (a u k x) (a u l y) → k = l := by
    intro u hu k l x y hx hy hxy
    obtain ⟨v, hv, e⟩ := (hpar u hu).mem_arc_of_joined ⟨x, hx, rfl⟩ hxy
    exact ((hpar u hu).1.2.2.2.1 k l v hv y hy e).1
  obtain rfl := hsame h00 hz hw hpq
  obtain rfl := hsame h00 hz' hw' hpq'
  have hij : i ≠ j := fun h =>
    hpp' ((hpar 0 h00).joined_of_mem_arc ⟨z, hz, rfl⟩ ⟨z', hz', by rw [h]⟩)
  exact ⟨a 1 i z, a 1 i w, a 1 j z', a 1 j w',
    (hpar 1 h11).joined_of_mem_arc ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩,
    (hpar 1 h11).joined_of_mem_arc ⟨z', hz', rfl⟩ ⟨w', hw', rfl⟩,
    fun h => hij (hsame h11 hz hz' h), hyz 1 h11, hyz' 1 h11, hyw 1 h11, hyw' 1 h11,
    hord hij (Or.inl rfl) hz hz' hcz hcz' hyz hyz' hlt,
    hord hij.symm (Or.inr rfl) hw' hw hcw' hcw hyw' hyw hlt'⟩

/-- Straight strands are not exchanged. -/
theorem not_isExchanged_of_isStraightTangle {n : ℕ} {T : LevelTangle}
    (hT : IsStraightTangle n T) : ¬ IsExchanged T.1.1 := by
  obtain ⟨y, h, r, hr, hgap, hT⟩ := hT
  have hpar := Bigon.isTangleParam_straightBand (y := y) hr hgap
  rw [hT.trans (Bigon.bandSystemSet_straightBand y h hr).symm]
  rintro ⟨p, q, p', q', hpq, hpq', hpp', -, -, -, -, hlt, hlt'⟩
  -- the strand through a point and its height
  have hstr : ∀ {p q : Strip × ℝ},
      Joined (bandSystemSet (fun i : Fin 0 => i.elim0) fun j => straightBand (y j) (h j) r) p q →
      ∃ j, p ∈ straightBand (y j) (h j) r '' bandRect ∧ |p.2 - h j| ≤ r ∧ |q.2 - h j| ≤ r := by
    intro p q hpq
    rcases hpq.mem_left with ⟨i, -⟩ | hp
    · exact i.elim0
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    have hh : ∀ x ∈ straightBand (y j) (h j) r '' bandRect, |x.2 - h j| ≤ r := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : |z.2| ≤ 1 := abs_le.2 hz.2
      simp only [straightBand, verticalBand, add_sub_cancel_left, abs_mul, abs_of_pos hr]
      nlinarith
    exact ⟨j, hj, hh p hj, hh q (hpar.mem_arc_of_joined hj hpq)⟩
  obtain ⟨i, hi, hpi, hqi⟩ := hstr hpq
  obtain ⟨j, hj, hpj, hqj⟩ := hstr hpq'
  have hij : i ≠ j := fun hij => hpp' (hpar.joined_of_mem_arc (j := i) hi (hij ▸ hj))
  have h1 := hgap i j hij
  rw [abs_le] at hpi hqi hpj hqj
  rcases lt_abs.1 h1 with h1 | h1 <;> linarith

/-- The tangle of `n` parallel strands at the places `y`, whose heights change from `hl` at the
inputs to `hr` at the outputs. -/
noncomputable def slopingTangle {n : ℕ} {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) : LevelTangle :=
  Bigon.levelTangle y hl hr hy hL hR fun _ _ => ()

/-- Parallel strands at constant heights are straight strands. -/
theorem isStraightTangle_slopingTangle {n : ℕ} {y h : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |h i - h j|) : IsStraightTangle n (slopingTangle hy hL hL) := by
  refine ⟨y, h, 1 / 4, by norm_num, fun i j hij => by linarith [hL i j hij], ?_⟩
  ext q
  refine (Bigon.mem_bandSystemSet_levelBand y h h _ q).trans (exists_congr fun j => ?_)
  rw [sub_self, zero_mul, add_zero]

/-- **Parallel strands whose heights may change are the identity tangle exactly when their ends have
the same order of heights at the inputs and at the outputs.** -/
theorem isIdentityTangle_slopingTangle_iff {n : ℕ} {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) :
    IsIdentityTangle n (classOf (slopingTangle hy hL hR)) ↔ ∀ i j, hl i < hl j → hr i < hr j := by
  constructor
  · rintro ⟨T₀, h0, h1⟩ i j hij
    replace h1 := classOf_eq_iff.1 h1
    by_contra hcon
    have hne : i ≠ j := fun h => hij.ne (congrArg hl h)
    have hlt : hr j < hr i := (not_lt.1 hcon).lt_of_ne fun h => by
      have := hR i j hne
      rw [h, sub_self, abs_zero] at this
      norm_num at this
    have hpar := Bigon.isTangleParam_levelBand hy hL hR fun i : Fin 0 => i.elim0
    have hrect : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t, (0 : ℝ)) ∈ bandRect := fun ht =>
      ⟨ht, by norm_num⟩
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine not_isExchanged_of_isStraightTangle h0 (IsExchanged.of_isotopicB h1.symm
      ⟨_, _, _, _, hpar.joined_of_mem_arc (j := i) ⟨_, hrect h00, rfl⟩ ⟨_, hrect h11, rfl⟩,
        hpar.joined_of_mem_arc (j := j) ⟨_, hrect h00, rfl⟩ ⟨_, hrect h11, rfl⟩, fun hj => ?_,
        Bigon.path_fst_coe _ h00, Bigon.path_fst_coe _ h00, Bigon.path_fst_coe _ h11,
        Bigon.path_fst_coe _ h11, ?_, ?_⟩)
    · obtain ⟨v, hv, e⟩ := hpar.mem_arc_of_joined ⟨_, hrect h00, rfl⟩ hj
      exact hne (hpar.1.2.2.2.1 i j v hv _ (hrect h00) e).1
    · simpa [Bigon.levelBand, verticalBand] using hij
    · simpa [Bigon.levelBand, verticalBand] using hlt
  · intro h
    have hgap : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
        1 ≤ |((1 - u) * hl i + u * hr i) - ((1 - u) * hl j + u * hr j)| := by
      intro u hu
      have key : ∀ i j, hl i < hl j →
          1 ≤ ((1 - u) * hl j + u * hr j) - ((1 - u) * hl i + u * hr i) := by
        intro i j hij
        have hne : i ≠ j := fun h => hij.ne (congrArg hl h)
        have h1 := hL i j hne
        have h2 := hR i j hne
        rw [abs_of_neg (sub_neg.2 hij)] at h1
        rw [abs_of_neg (sub_neg.2 (h i j hij))] at h2
        nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h2),
          mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h1)]
      intro i j hij
      rcases lt_trichotomy (hl i) (hl j) with h1 | h1 | h1
      · rw [abs_sub_comm]
        exact (key i j h1).trans (le_abs_self _)
      · have h2 := hL i j hij
        rw [h1, sub_self, abs_zero] at h2
        norm_num at h2
      · exact (key j i h1).trans (le_abs_self _)
    refine ⟨slopingTangle hy hL hL, isStraightTangle_slopingTangle hy hL,
      classOf_eq_iff.2 ⟨0, n, fun _ i => i.elim0,
      fun u => Bigon.levelBand y hl fun j => (1 - u) * hl j + u * hr j, fun _ _ => (),
      ⟨fun i => i.elim0, fun j => ?_⟩,
      fun u hu => Bigon.isTangleParam_levelBand hy hL (hgap u hu) _, ?_, ?_⟩⟩
    · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
          (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2.1) (univ ×ˢ bandRect) :=
        contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
          fun p hp => hp.2.1
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ =>
          hl j + ((1 - p.1) * hl j + p.1 * hr j - hl j) * p.2.1 + 1 / 4 * p.2.2) :=
        ContDiff.contMDiff (by fun_prop)
      exact (h1.prodMk contMDiffOn_const).prodMk h2.contMDiffOn
    · have h1 : Bigon.levelBand y hl hl =
          Bigon.levelBand y hl fun j => (1 - 0) * hl j + 0 * hr j :=
        congrArg _ (funext fun j => by simp)
      exact congrArg (fun a => (bandSystemSet (fun i : Fin 0 => i.elim0) a,
        bandEnds a fun _ _ => ())) h1
    · have h1 : Bigon.levelBand y hl hr =
          Bigon.levelBand y hl fun j => (1 - 1) * hl j + 1 * hr j :=
        congrArg _ (funext fun j => by simp)
      exact congrArg (fun a => (bandSystemSet (fun i : Fin 0 => i.elim0) a,
        bandEnds a fun _ _ => ())) h1

/-- Two strands that exchange their heights are not the identity tangle, although their diagram
consists of two parallel segments. -/
theorem not_isIdentityTangle_exchanged (hy : Function.Injective ![(0 : ℝ), 1])
    (hL : ∀ i j, i ≠ j → 1 ≤ |![(0 : ℝ), 1] i - ![(0 : ℝ), 1] j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |![(1 : ℝ), 0] i - ![(1 : ℝ), 0] j|) :
    ¬ IsIdentityTangle 2 (classOf (slopingTangle hy hL hR)) := by
  rw [isIdentityTangle_slopingTangle_iff]
  intro h
  have h1 := h 0 1 (by simp)
  norm_num at h1

/-! ### The identity tangle with `n` strands -/

/-- The tangle of `n` parallel strands: the strand `j` has the place `j` and the height `j`. -/
noncomputable def flatTangle (n : ℕ) : LevelTangle :=
  slopingTangle (y := fun j : Fin n => ((j : ℕ) : ℝ)) (fun _ _ h => Fin.ext (Nat.cast_injective h))
    (fun _ _ h => Bigon.one_le_abs_sub h) (fun _ _ h => Bigon.one_le_abs_sub h)

/-- The tangles that are made of `n` straight strands are all isotopic. -/
theorem isotopicB_of_isStraightTangle {n : ℕ} {T T' : LevelTangle} (hT : IsStraightTangle n T)
    (hT' : IsStraightTangle n T') : T.IsotopicB T' := by
  obtain ⟨y, h, r, hr, hgap, hT⟩ := hT
  obtain ⟨y', h', r', hr', hgap', hT'⟩ := hT'
  exact isotopicB_of_straight hr hr' hgap hgap' hT hT'

/-- **For each number `n` there is exactly one identity tangle with `n` strands.** -/
theorem existsUnique_isIdentityTangle (n : ℕ) : ∃! t, IsIdentityTangle n t := by
  refine ⟨classOf (flatTangle n), ⟨_, isStraightTangle_slopingTangle _ _, rfl⟩, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact classOf_eq_iff.2 (isotopicB_of_isStraightTangle hT (isStraightTangle_slopingTangle _ _))

/-- Identity tangles with different numbers of strands are different. -/
theorem strands_unique {n n' : ℕ} {t : LevelTangle.Class} (h : IsIdentityTangle n t)
    (h' : IsIdentityTangle n' t) : n = n' := by
  obtain ⟨T, ⟨y, g, r, hr, hgap, hT⟩, rfl⟩ := h
  obtain ⟨T', ⟨y', g', r', hr', hgap', hT'⟩, hTT⟩ := h'
  obtain ⟨k, m, c, a, σ, -, hpar, h0, h1⟩ := (classOf_eq_iff.1 hTT).symm
  obtain ⟨-, ρ, -, hρ, -⟩ := (Bigon.isTangleParam_straightBand (y := y) hr
    hgap).exists_bijective_band_eq (hpar 0 ⟨le_rfl, zero_le_one⟩)
    ((Bigon.bandSystemSet_straightBand y g hr).trans (hT.symm.trans (congrArg Prod.fst h0)))
  obtain ⟨-, ρ', -, hρ', -⟩ := (Bigon.isTangleParam_straightBand (y := y') hr'
    hgap').exists_bijective_band_eq (hpar 1 ⟨zero_le_one, le_rfl⟩)
    ((Bigon.bandSystemSet_straightBand y' g' hr').trans (hT'.symm.trans (congrArg Prod.fst h1)))
  have h2 := Fintype.card_of_bijective hρ
  have h3 := Fintype.card_of_bijective hρ'
  simp only [Fintype.card_fin] at h2 h3
  rw [h2, h3]

/-- The identity tangle without strands is the class of the empty tangle. -/
theorem isIdentityTangle_zero_iff {T : LevelTangle} (hT : T.1.1 = ∅) {n : ℕ} :
    IsIdentityTangle n (classOf T) ↔ n = 0 := by
  have h0 : IsIdentityTangle 0 (classOf T) := by
    refine ⟨T, ⟨fun i => i.elim0, fun i => i.elim0, 1, one_pos, fun i => i.elim0, ?_⟩, rfl⟩
    rw [hT]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro q ⟨j, -⟩
    exact j.elim0
  exact ⟨fun h => strands_unique h h0, fun h => h ▸ h0⟩

/-- The `k` parallel arcs of the library, without their states, are the identity tangle with `k`
strands. -/
theorem isIdentityTangle_parallelArcs {k : ℕ} (η μ : Fin k → ℤˣ) {T : LevelTangle}
    (hT : T.1.1 = (Bigon.parallelArcs.tangle η μ).1.1) : IsIdentityTangle k (classOf T) :=
  ⟨T, ⟨fun j => (j : ℕ), fun j => (j : ℕ), 1 / 4, by norm_num,
    fun i j hij => by linarith [Bigon.one_le_abs_sub hij], hT⟩, rfl⟩

/-! ### Tangles that return -/

/-- A nonempty identity tangle has an input. -/
theorem exists_input {n : ℕ} {T : LevelTangle} (hT : IsIdentityTangle n (classOf T))
    (hne : T.1.1.Nonempty) : ∃ q ∈ T.1.1, (q.1.1 : ℝ) = 0 := by
  obtain ⟨T₀, ⟨y, h, r, hr, -, hT₀⟩, hcl⟩ := hT
  obtain ⟨N, M, c, a, σ, hsm, hpar, h0, h1⟩ := classOf_eq_iff.1 hcl
  have hB0 : T₀.1.1 = bandSystemSet (c 0) (a 0) := congrArg Prod.fst h0
  have hB1 : T.1.1 = bandSystemSet (c 1) (a 1) := congrArg Prod.fst h1
  have hne0 : (bandSystemSet (c 0) (a 0)).Nonempty := by
    obtain ⟨q, hq⟩ := hne
    rw [hB1] at hq
    rcases hq with ⟨i, -⟩ | hq
    · exact ⟨_, Or.inl ⟨i, 0, 0, by simp, rfl⟩⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hq
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨j, (0, 0), ⟨by simp, by simp⟩, rfl⟩)⟩
  obtain ⟨q, hq⟩ := hne0
  rw [← hB0, hT₀] at hq
  obtain ⟨j, -⟩ := hq
  -- the input of the strand `j`
  have hq0 : (((⟨0, by simp⟩, y j), h j) : Strip × ℝ) ∈ bandSystemSet (c 0) (a 0) := by
    rw [← hB0, hT₀]
    exact ⟨j, rfl, by simpa using hr.le⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨i, t, ht, s, hs, hts⟩ := (hpar 0 h00).exists_end_of_mem_boundary hq0 (by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(mem_boundary_strip_iff _).2 (Or.inl rfl), trivial⟩)
  have hrect : (t, s) ∈ bandRect := by
    refine ⟨?_, hs⟩
    rcases ht with rfl | rfl <;> norm_num
  -- the end stays at one level during the isotopy
  have hcont : ContinuousOn (fun u => ((a u i (t, s)).1.1 : ℝ)) (Icc 0 1) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).comp_continuousOn
      ((hsm.2 i).continuousOn.comp (f := fun u : ℝ => (u, (t, s)))
        (continuous_id.prodMk continuous_const).continuousOn fun u _ => ⟨mem_univ _, hrect⟩)
  have hside := eq_of_zero_or_one hcont (fun u hu =>
    (mem_boundary_strip_iff _).1 ((hpar u hu).2.1 i t ht s hs).1) h11 h00
  exact ⟨a 1 i (t, s), hB1 ▸ Or.inr (mem_iUnion.2 ⟨i, _, hrect, rfl⟩),
    hside.trans (congrArg (fun x : Strip × ℝ => (x.1.1 : ℝ)) hts)⟩

/-- An arc from an output to an output is not an identity tangle. -/
theorem not_isIdentityTangle_rightCapTangle (n : ℕ) :
    ¬ IsIdentityTangle n (classOf (Bigon.rightCapTangle fun _ => ())) := by
  intro h
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + t * (1 - t) := fun t ht => by
    have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    linarith
  obtain ⟨q, hq, hq0⟩ := exists_input h ⟨((⟨1, by simp⟩, -8), -1 / 2),
    (Bigon.mem_rightCapTangle_bands _ _).2 ⟨0, by simp, by norm_num [Bigon.capX_one],
      by norm_num [Bigon.capY_apply], by norm_num [Bigon.capH_one]⟩⟩
  obtain ⟨t, ht, h1, -⟩ := (Bigon.mem_rightCapTangle_bands _ q).1 hq
  rw [hq0, Bigon.capX_one] at h1
  exact (one_div_pos.2 (hpos t ht)).ne h1

end IdentityTangleSanity

end Published5
