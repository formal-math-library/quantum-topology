import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat.Widening.Agreement
import Canon.Lemmas.FlatTangle.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for flat tangles

The vertical tangle `FlatTangle.vert n` of `2 n` straight strands: its points, its place among the
flat `(n, n)`-tangles, and its behaviour under the flip and under composition.
-/

namespace FlatTangleSanity

open Set FlatTangle
open scoped ContDiff

section Vert

/-- The points of the vertical tangle: the abscissa is one of `1, …, 2 n` and the height lies
between `0` and `1`. -/
theorem mem_vert_iff (n : ℕ) (x : ℝ × ℝ) :
    x ∈ vert n ↔ ∃ k : ℕ, k < 2 * n ∧ x.1 = (k : ℝ) + 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hx
    exact ⟨k, k.2, rfl, hs.1, hs.2⟩
  · rintro ⟨k, hk, h1, h0, h2⟩
    exact mem_iUnion.2 ⟨⟨k, hk⟩, x.2, ⟨h0, h2⟩, Prod.ext h1.symm rfl⟩

/-- With no strands the vertical tangle is empty. -/
theorem vert_zero : vert 0 = ∅ := by
  ext x
  rw [mem_vert_iff]
  simp

/-- The first strand of `Vert₂` starts at the point `(1, 0)` of the bottom line: the ends of
the arcs belong to the tangle. -/
theorem bottom_mem_vert_one : ((1 : ℝ), (0 : ℝ)) ∈ vert 1 :=
  (mem_vert_iff 1 _).2 ⟨0, by norm_num, by norm_num, le_rfl, zero_le_one⟩

/-- `Vert₂` has two strands: the second one ends at the point `(2, 1)` of the top line. -/
theorem top_second_mem_vert_one : ((2 : ℝ), (1 : ℝ)) ∈ vert 1 :=
  (mem_vert_iff 1 _).2 ⟨1, by norm_num, by norm_num, zero_le_one, le_rfl⟩

/-- The strands stand over `1, …, 2 n`, not over `0`. -/
theorem zero_notMem_vert_one : ((0 : ℝ), (0 : ℝ)) ∉ vert 1 := by
  rw [mem_vert_iff]
  rintro ⟨k, -, h, -⟩
  have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact this.ne h

/-- `Vert₂` has only two strands: nothing stands over `3`. -/
theorem three_notMem_vert_one : ((3 : ℝ), (1 / 2 : ℝ)) ∉ vert 1 := by
  rw [mem_vert_iff]
  rintro ⟨k, hk, h, -⟩
  have hk' : (k : ℝ) + 1 ≤ 2 := by
    have : (k : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (by omega : k < 1 + 1)
    linarith
  have h3 : (3 : ℝ) = (k : ℝ) + 1 := h
  linarith

/-- The strands stay in the strip between the two boundary lines. -/
theorem above_notMem_vert_one : ((1 : ℝ), (2 : ℝ)) ∉ vert 1 := by
  rw [mem_vert_iff]
  rintro ⟨k, -, -, -, h⟩
  norm_num at h

/-- The vertical tangle meets the two boundary lines exactly in the `2 n` marked points of each
line. -/
theorem vert_inter_boundary (n : ℕ) :
    vert n ∩ {x | x.2 = 0 ∨ x.2 = 1} = markedPoints n n := by
  ext x
  constructor
  · rintro ⟨hx, h01⟩
    obtain ⟨k, hk, h1, -, -⟩ := (mem_vert_iff n x).1 hx
    rcases h01 with h0 | h0
    · exact ⟨k, Or.inl ⟨hk, Prod.ext h1 h0⟩⟩
    · exact ⟨k, Or.inr ⟨hk, Prod.ext h1 h0⟩⟩
  · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
    · exact ⟨(mem_vert_iff n _).2 ⟨k, hk, rfl, le_rfl, zero_le_one⟩, Or.inl rfl⟩
    · exact ⟨(mem_vert_iff n _).2 ⟨k, hk, rfl, zero_le_one, le_rfl⟩, Or.inr rfl⟩

/-- The `2 n` straight vertical arcs `s ↦ (i, s)`, for `i = 1, …, 2 n`, with no closed
component, as a parametrised flat `(n, n)`-tangle. -/
noncomputable def vertEmbedding (n : ℕ) : FlatTangleEmbedding n n where
  nA := 2 * n
  nL := 0
  arc i s := (((i : ℕ) : ℝ) + 1, s)
  loop j := j.elim0
  smooth_arc _ := contDiff_const.prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    have h1 : ((i : ℕ) : ℝ) + 1 = ((i' : ℕ) : ℝ) + 1 := congrArg Prod.fst h
    exact ⟨Fin.ext (Nat.cast_injective (add_right_cancel h1)), congrArg Prod.snd h⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl rfl⟩
      · exact ⟨⟨k, hk⟩, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, rfl⟩⟩
  vertical _ := ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The picture of the parametrised vertical tangle is `Vert₂ₙ`. -/
theorem vertEmbedding_image (n : ℕ) : (vertEmbedding n).image = vert n := by
  have h : (⋃ j : Fin (vertEmbedding n).nL, range ((vertEmbedding n).loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  rw [FlatTangleEmbedding.image, h, union_empty]
  rfl

/-- Example: `Vert₂ₙ` is a flat `(n, n)`-tangle. -/
theorem isFlatTangle_vert (n : ℕ) : IsFlatTangle n n (vert n) :=
  ⟨vertEmbedding n, vertEmbedding_image n⟩

/-- Non-example: `Vert₂` is not a flat `(1, 0)`-tangle: it meets the bottom line, where a
`(1, 0)`-tangle has no endpoint. -/
theorem not_isFlatTangle_one_zero_vert_one : ¬ IsFlatTangle 1 0 (vert 1) := by
  rintro ⟨p, hp⟩
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ p.image := by
    rw [hp]
    exact bottom_mem_vert_one
  have hmarked : ((1 : ℝ), (0 : ℝ)) ∉ markedPoints 1 0 := by
    rintro ⟨k, ⟨hk, -⟩ | ⟨-, h⟩⟩
    · omega
    · exact zero_ne_one (congrArg Prod.snd h)
  rcases hmem with h | h
  · obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 h
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · subst h0
      exact hmarked ((p.ends _).2 ⟨i, Or.inl he⟩)
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · subst h1
      exact hmarked ((p.ends _).2 ⟨i, Or.inr he⟩)
    · have := (p.arc_mem i s ⟨h0, h1⟩).1
      rw [he] at this
      exact lt_irrefl _ this
  · obtain ⟨j, s, he⟩ := mem_iUnion.1 h
    have := (p.loop_mem j s).1
    rw [he] at this
    exact lt_irrefl _ this

/-- The flip of the strip, which exchanges the two boundary lines, carries the vertical tangle
to itself. -/
theorem flip_vert (n : ℕ) : flip (vert n) = vert n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n y).1 hy
    exact (mem_vert_iff n _).2 ⟨k, hk, h1, sub_nonneg.2 h2, by simpa using h0⟩
  · intro hx
    obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n x).1 hx
    refine ⟨(x.1, 1 - x.2), (mem_vert_iff n _).2 ⟨k, hk, h1, sub_nonneg.2 h2, by simpa using h0⟩,
      Prod.ext rfl ?_⟩
    simp

/-- The vertical tangle is an identity for the composition of flat tangles: stacked on itself
it gives itself. -/
theorem comp_vert_vert (n : ℕ) : comp (vert n) (vert n) = vert n := by
  ext x
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n y).1 hy
      exact (mem_vert_iff n _).2 ⟨k, hk, h1, by positivity, by
        show y.2 / 2 ≤ 1
        linarith⟩
    · obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n y).1 hy
      exact (mem_vert_iff n _).2 ⟨k, hk, h1, by positivity, by
        show (y.2 + 1) / 2 ≤ 1
        linarith⟩
  · intro hx
    obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n x).1 hx
    rcases le_total x.2 (1 / 2) with h | h
    · refine Or.inl ⟨(x.1, 2 * x.2), (mem_vert_iff n _).2 ⟨k, hk, h1, by positivity, by
        show 2 * x.2 ≤ 1
        linarith⟩, Prod.ext rfl ?_⟩
      show 2 * x.2 / 2 = x.2
      ring
    · refine Or.inr ⟨(x.1, 2 * x.2 - 1), (mem_vert_iff n _).2 ⟨k, hk, h1, by
        show 0 ≤ 2 * x.2 - 1
        linarith, by
        show 2 * x.2 - 1 ≤ 1
        linarith⟩, Prod.ext rfl ?_⟩
      show (2 * x.2 - 1 + 1) / 2 = x.2
      ring

/-- The vertical tangle has no closed component: every point lies on a strand, which reaches
the bottom line. -/
theorem isCircleFree_vert (n : ℕ) : HasNoCircles (vert n) := by
  refine Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
  obtain ⟨k, hk, h1, h0, h2⟩ := (mem_vert_iff n x).1 hx
  have hsub : (fun s : ℝ => ((k : ℝ) + 1, s)) '' Icc 0 1 ⊆ vert n := by
    rintro _ ⟨s, hs, rfl⟩
    exact (mem_vert_iff n _).2 ⟨k, hk, rfl, hs.1, hs.2⟩
  have hconn : IsPreconnected ((fun s : ℝ => ((k : ℝ) + 1, s)) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (by fun_prop)
  have hxs : x ∈ (fun s : ℝ => ((k : ℝ) + 1, s)) '' Icc 0 1 :=
    ⟨x.2, ⟨h0, h2⟩, Prod.ext h1.symm rfl⟩
  exact ⟨((k : ℝ) + 1, 0), hconn.subset_connectedComponentIn hxs hsub
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, Or.inl rfl⟩

end Vert

end FlatTangleSanity

namespace FlatTangleSpaceSanity

open Set FlatTangle Real
open scoped ContDiff

/-! ### Points of the space of flat tangles -/

/-- `Vert₂ₙ` as a point of the space of flat `(n, n)`-tangles. -/
noncomputable def vertTangle (n : ℕ) : FlatTangle n n :=
  ⟨vert n, FlatTangleSanity.isFlatTangle_vert n⟩

/-- Example: `Vert₄` is a point of the space of flat `(2, 2)`-tangles. -/
theorem exists_carrier_eq_vert_two : ∃ T : FlatTangle 2 2, T.carrier = vert 2 :=
  ⟨vertTangle 2, rfl⟩

/-- Degenerate case: the empty picture is a point of the space of flat `(0, 0)`-tangles. -/
theorem exists_carrier_eq_empty : ∃ T : FlatTangle 0 0, T.carrier = ∅ :=
  ⟨vertTangle 0, FlatTangleSanity.vert_zero⟩

/-- Non-example: `Vert₂`, which has two ends on the bottom line, is not a point of the space of
flat `(1, 0)`-tangles, whose members have no end there. -/
theorem not_exists_carrier_eq_vert_one : ¬ ∃ T : FlatTangle 1 0, T.carrier = vert 1 :=
  fun ⟨T, h⟩ => FlatTangleSanity.not_isFlatTangle_one_zero_vert_one (h ▸ T.isFlatTangle)

/-- A point of the space is a picture: two points with the same picture are equal. -/
theorem eq_of_carrier_eq {m n : ℕ} (T T' : FlatTangle m n) (h : T.carrier = T'.carrier) :
    T = T' :=
  FlatTangle.ext h

/-- Every point of the space is the picture of finitely many arcs and circles embedded in the
strip. -/
theorem exists_image_eq_carrier {m n : ℕ} (T : FlatTangle m n) :
    ∃ p : FlatTangleEmbedding m n, p.image = T.carrier :=
  T.isFlatTangle

/-- The points of a flat `(m, n)`-tangle on the two boundary lines are exactly the marked points:
`2 n` on the bottom line and `2 m` on the top line. -/
theorem carrier_inter_boundary {m n : ℕ} (T : FlatTangle m n) :
    T.carrier ∩ {x | x.2 = 0 ∨ x.2 = 1} = markedPoints m n :=
  Set.ext fun x => mem_and_boundary_iff_mem_markedPoints T.isFlatTangle x

/-! ### A round circle and its translates -/

/-- The circle of radius `1 / 4` about `(c, 1 / 2)`, run through once on each unit interval. -/
noncomputable def circleLoop (c s : ℝ) : ℝ × ℝ :=
  (c + cos (2 * π * s) / 4, 1 / 2 + sin (2 * π * s) / 4)

/-- The circle about `(c, 1 / 2)` as a parametrised flat `(0, 0)`-tangle: no arc, one circle. -/
noncomputable def circleEmbedding (c : ℝ) : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 1
  arc i := i.elim0
  loop _ := circleLoop c
  smooth_arc i := i.elim0
  smooth_loop _ := by
    unfold circleLoop
    fun_prop
  periodic _ s := by
    simp only [circleLoop, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  immersion_arc i := i.elim0
  immersion_loop _ s := by
    have hd : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 * π)
    have h1 : HasDerivAt (fun s => (circleLoop c s).1) (-sin (2 * π * s) * (2 * π) / 4) s :=
      (hd.cos.div_const 4).const_add c
    have h2 : HasDerivAt (fun s => (circleLoop c s).2) (cos (2 * π * s) * (2 * π) / 4) s :=
      (hd.sin.div_const 4).const_add (1 / 2)
    rw [h1.deriv, h2.deriv]
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have hp : (0 : ℝ) < 2 * π := by positivity
    have hs : sin (2 * π * s) = 0 := by
      have h' : sin (2 * π * s) * (2 * π) = 0 := by linarith [hcon.1]
      exact (mul_eq_zero.1 h').resolve_right hp.ne'
    have hc : cos (2 * π * s) = 0 := by
      have h' : cos (2 * π * s) * (2 * π) = 0 := by linarith [hcon.2]
      exact (mul_eq_zero.1 h').resolve_right hp.ne'
    have h := sin_sq_add_cos_sq (2 * π * s)
    rw [hs, hc] at h
    norm_num at h
  arc_inj i := i.elim0
  loop_inj j j' s s' h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    simp only [circleLoop, Prod.mk.injEq] at h
    have hc : cos (2 * π * s) = cos (2 * π * s') := by linarith [h.1]
    have hs : sin (2 * π * s) = sin (2 * π * s') := by linarith [h.2]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have h0 : (2 * π) * (s - s' - k) = 0 := by linear_combination hk
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    refine ⟨-k, ?_⟩
    push_cast
    linarith
  arc_ne_loop i := i.elim0
  arc_mem i := i.elim0
  loop_mem _ s := by
    simp only [circleLoop, mem_Ioo]
    constructor <;> linarith [neg_one_le_sin (2 * π * s), sin_le_one (2 * π * s)]
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, -⟩ | ⟨hk, -⟩⟩ <;> omega
    · rintro ⟨i, -⟩
      exact i.elim0
  vertical i := i.elim0

/-- The picture of the parametrised circle is the round circle. -/
theorem circleEmbedding_image (c : ℝ) : (circleEmbedding c).image = range (circleLoop c) := by
  refine Subset.antisymm ?_ fun x hx => mem_union_right _ (mem_iUnion.2 ⟨(0 : Fin 1), hx⟩)
  rintro x (hx | hx)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨_, hx⟩ := mem_iUnion.1 hx
    exact hx

/-- The round circle about `(c, 1 / 2)` as a point of the space of flat `(0, 0)`-tangles. -/
noncomputable def circleTangle (c : ℝ) : FlatTangle 0 0 :=
  ⟨range (circleLoop c), circleEmbedding c, circleEmbedding_image c⟩

/-- Points are tangles, not classes of tangles up to isotopy: a circle and its translate by `1`
are different points of the space of flat `(0, 0)`-tangles. -/
theorem circleTangle_zero_ne_circleTangle_one : circleTangle 0 ≠ circleTangle 1 := fun h => by
  have h0 : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ (circleTangle 0).carrier :=
    ⟨0, by simp [circleLoop]⟩
  rw [h] at h0
  obtain ⟨s, hs⟩ := h0
  have hx : 1 + cos (2 * π * s) / 4 = 1 / 4 := congrArg Prod.fst hs
  linarith [neg_one_le_cos (2 * π * s)]

/-! ### The arcs and circles as maps of the unit interval -/

/-- The picture drawn by a family of maps of the unit interval. -/
def picture (x : Σ k : ℕ × ℕ,
    (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) : Set (ℝ × ℝ) :=
  (⋃ i, range (x.2.1 i)) ∪ ⋃ j, range (x.2.2 j)

/-- The maps of the unit interval draw the picture of the tangle: nothing is lost by restricting
the arcs and the periodic circles to the unit interval. -/
theorem picture_toMaps {m n : ℕ} (p : FlatTangleEmbedding m n) : picture p.toMaps = p.image := by
  have ha : ∀ i, range (p.toMaps.2.1 i) = p.arc i '' Icc 0 1 := fun i => by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  have hl : ∀ j, range (p.toMaps.2.2 j) = range (p.loop j) := fun j => by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨y, hy, he⟩ := (p.periodic j).exists_mem_Ico₀ one_pos s
      exact ⟨⟨y, hy.1, hy.2.le⟩, he.symm⟩
  unfold picture FlatTangleEmbedding.image
  congr 1
  · exact iUnion_congr ha
  · exact iUnion_congr hl

/-- Two parametrised flat tangles with the same maps of the unit interval have the same
picture. -/
theorem image_eq_of_toMaps_eq {m n : ℕ} (p q : FlatTangleEmbedding m n)
    (h : p.toMaps = q.toMaps) : p.image = q.image := by
  rw [← picture_toMaps, h, picture_toMaps]

/-- Value: a parametrised flat `(m, n)`-tangle has `n + m` arc maps. -/
theorem toMaps_fst_fst {m n : ℕ} (p : FlatTangleEmbedding m n) : p.toMaps.1.1 = n + m :=
  FlatTangleEmbedding.nA_eq_add p

/-- Its picture has no closed component exactly when there is no circle map. -/
theorem isCircleFree_image_iff_toMaps {m n : ℕ} (p : FlatTangleEmbedding m n) :
    HasNoCircles p.image ↔ p.toMaps.1.2 = 0 :=
  isCircleFree_image_iff_nL_eq_zero p

/-- Value: the vertical tangle `Vert₂` gives two arc maps and no circle map. -/
theorem toMaps_vertEmbedding_one : (FlatTangleSanity.vertEmbedding 1).toMaps.1 = (2, 0) :=
  rfl

/-- Value: the `i`-th arc map of the vertical tangle is the straight strand over `i + 1`. -/
theorem toMaps_vertEmbedding_apply (n : ℕ) (i : Fin (2 * n)) (t : unitInterval) :
    (FlatTangleSanity.vertEmbedding n).toMaps.2.1 i t = (((i : ℕ) : ℝ) + 1, (t : ℝ)) :=
  rfl

/-- Value: a round circle gives no arc map and one circle map. -/
theorem toMaps_circleEmbedding (c : ℝ) : (circleEmbedding c).toMaps.1 = (0, 1) :=
  rfl

/-- The space of parametrised flat tangles carries the topology of its maps of the unit interval,
and the space of flat tangles the one that makes taking the picture continuous. -/
theorem continuous_toMaps_and_image (m n : ℕ) :
    Continuous (FlatTangleEmbedding.toMaps : FlatTangleEmbedding m n → _) ∧
      Continuous fun p : FlatTangleEmbedding m n => (⟨p.image, p, rfl⟩ : FlatTangle m n) :=
  ⟨continuous_induced_dom, continuous_coinduced_rng⟩

end FlatTangleSpaceSanity

namespace FlatTangleFlipSanity

open Set FlatTangle
open scoped ContDiff

/-! ### The flip `W` -/

/-- `W` is an involution: flipping a picture twice gives it back. -/
theorem flip_flip (T : Set (ℝ × ℝ)) : flip (flip T) = T := by
  show (fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' ((fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' T) = T
  rw [image_image]
  simp

/-- `W : B̂ᵐₙ → B̂ⁿₘ`: the flip of a flat `(m, n)`-tangle is a flat `(n, m)`-tangle, and
conversely. -/
theorem isFlatTangle_flip_iff {m n : ℕ} {T : Set (ℝ × ℝ)} :
    IsFlatTangle n m (flip T) ↔ IsFlatTangle m n T :=
  ⟨fun h => flip_flip T ▸ (isFlatTangle_flip_and_isCircleFree_iff h).1,
    fun h => (isFlatTangle_flip_and_isCircleFree_iff h).1⟩

/-- The flip exchanges the two boundary lines: the flip of a flat `(m, n)`-tangle meets them in
the `2 m` marked points of the bottom line and the `2 n` marked points of the top line. -/
theorem flip_inter_boundary {m n : ℕ} {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T) :
    flip T ∩ {x | x.2 = 0 ∨ x.2 = 1} = markedPoints n m :=
  Set.ext fun x => mem_and_boundary_iff_mem_markedPoints (isFlatTangle_flip_iff.2 h) x

/-- The flips of all the spaces of flat tangles form an involution `W : B̂ᵐₙ → B̂ⁿₘ` by
continuous maps. -/
theorem exists_continuous_flip_involutive :
    ∃ W : ∀ m n : ℕ, FlatTangle m n → FlatTangle n m, (∀ m n, Continuous (W m n)) ∧
      (∀ m n T, (W m n T).carrier = flip T.carrier) ∧ ∀ m n T, W n m (W m n T) = T := by
  choose W hWc hW using fun m n : ℕ => exists_continuous_flip (m := m) (n := n)
  exact ⟨W, hWc, hW, fun m n T => FlatTangle.ext (by rw [hW, hW, flip_flip])⟩

/-! ### Two strands with a bump -/

/-- A smooth bump: `0` for `u ≤ 1/8` and for `1/2 ≤ u`, and `1` at `u = 1/4`. -/
noncomputable def bump (u : ℝ) : ℝ :=
  Real.smoothTransition (8 * u - 1) * (1 - Real.smoothTransition (8 * u - 3))

theorem bump_of_le {u : ℝ} (h : u ≤ 1 / 8) : bump u = 0 := by
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem bump_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : bump u = 0 := by
  rw [bump, Real.smoothTransition.one_of_one_le (x := 8 * u - 3) (by linarith), sub_self, mul_zero]

theorem bump_quarter : bump (1 / 4) = 1 := by
  rw [bump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Two strands from `(1, 0)` to `(1, 1)` and from `(2, 0)` to `(2, 1)`, both pushed to the right
by `bump (lam * s) / 2` at height `s`: for `lam ≥ 1` the bump sits at heights between
`1 / (8 lam)` and `1 / (2 lam)`, in the lower half of the strip. -/
noncomputable def bumpEmbedding (lam : ℝ) (hlam : 1 ≤ lam) : FlatTangleEmbedding 1 1 where
  nA := 2
  nL := 0
  arc i s := (((i : ℕ) : ℝ) + 1 + bump (lam * s) / 2, s)
  loop j := j.elim0
  smooth_arc i := (contDiff_const.add
    ((contDiff_bump.comp (contDiff_const.mul contDiff_id)).div_const 2)).prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    have h2 : s = s' := congrArg Prod.snd h
    subst h2
    have h1 : ((i : ℕ) : ℝ) + 1 + bump (lam * s) / 2 = ((i' : ℕ) : ℝ) + 1 + bump (lam * s) / 2 :=
      congrArg Prod.fst h
    have h3 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
    exact ⟨Fin.ext (Nat.cast_injective h3), rfl⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    have h0 : bump 0 = 0 := bump_of_le (by norm_num)
    have h1 : bump lam = 0 := bump_of_ge (by linarith)
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl (by simp [h0])⟩
      · exact ⟨⟨k, hk⟩, Or.inr (by simp [h1])⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, by simp [h0]⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, by simp [h1]⟩⟩
  vertical i := by
    have hpos : 0 < lam := by linarith
    refine ⟨1 / (8 * lam), by positivity, fun s hs => ?_⟩
    have hs1 : lam * s ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hs.2 hpos.le
      rwa [show lam * (1 / (8 * lam)) = 1 / 8 by field_simp] at this
    have hs8 : s ≤ 1 / 8 := by
      refine hs.2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hs2 : 1 / 2 ≤ lam * (1 - s) := by nlinarith
    have h0 : bump (lam * 0) = 0 := bump_of_le (by norm_num)
    have h1 : bump (lam * 1) = 0 := bump_of_ge (by linarith)
    simp only [bump_of_le hs1, bump_of_ge hs2, h0, h1, and_self]

/-- The picture of the two strands with a bump. -/
def bumpPicture (lam : ℝ) : Set (ℝ × ℝ) :=
  {x | x.2 ∈ Icc (0 : ℝ) 1 ∧
    (x.1 = 1 + bump (lam * x.2) / 2 ∨ x.1 = 2 + bump (lam * x.2) / 2)}

theorem bumpEmbedding_image (lam : ℝ) (hlam : 1 ≤ lam) :
    (bumpEmbedding lam hlam).image = bumpPicture lam := by
  have h : (⋃ j : Fin (bumpEmbedding lam hlam).nL, range ((bumpEmbedding lam hlam).loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  rw [FlatTangleEmbedding.image, h, union_empty]
  ext x
  constructor
  · intro hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    refine ⟨hs, ?_⟩
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have : (i : ℕ) < 2 := i.2
      omega
    rcases hi with hi | hi
    · left
      show ((i : ℕ) : ℝ) + 1 + bump (lam * s) / 2 = 1 + bump (lam * s) / 2
      rw [hi]; norm_num
    · right
      show ((i : ℕ) : ℝ) + 1 + bump (lam * s) / 2 = 2 + bump (lam * s) / 2
      rw [hi]; norm_num
  · rintro ⟨hs, h1 | h1⟩
    · refine mem_iUnion.2 ⟨(⟨0, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((0 : ℕ) : ℝ) + 1 + bump (lam * x.2) / 2 = x.1
      rw [h1]; norm_num
    · refine mem_iUnion.2 ⟨(⟨1, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((1 : ℕ) : ℝ) + 1 + bump (lam * x.2) / 2 = x.1
      rw [h1]; norm_num

/-- Example: the two strands with a bump form a flat `(1, 1)`-tangle. -/
theorem isFlatTangle_bumpPicture {lam : ℝ} (hlam : 1 ≤ lam) : IsFlatTangle 1 1 (bumpPicture lam) :=
  ⟨bumpEmbedding lam hlam, bumpEmbedding_image lam hlam⟩


/-- Example: the flip moves the bump from the lower to the upper half of the strip, so the flip of
this flat `(1, 1)`-tangle is another flat `(1, 1)`-tangle. -/
theorem flip_bumpPicture_ne : flip (bumpPicture 1) ≠ bumpPicture 1 := by
  intro h
  have h1 : ((3 / 2 : ℝ), (1 / 4 : ℝ)) ∈ bumpPicture 1 := by
    refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    show (3 / 2 : ℝ) = 1 + bump (1 * (1 / 4)) / 2
    rw [one_mul, bump_quarter]
    norm_num
  have h2 : ((3 / 2 : ℝ), (3 / 4 : ℝ)) ∈ flip (bumpPicture 1) :=
    ⟨_, h1, Prod.ext rfl (by norm_num)⟩
  rw [h] at h2
  obtain ⟨-, h3 | h3⟩ := h2
  · have h4 : (3 / 2 : ℝ) = 1 + bump (1 * (3 / 4)) / 2 := h3
    rw [bump_of_ge (by norm_num)] at h4
    norm_num at h4
  · have h4 : (3 / 2 : ℝ) = 2 + bump (1 * (3 / 4)) / 2 := h3
    rw [bump_of_ge (by norm_num)] at h4
    norm_num at h4

/-! ### Composition -/

/-- The points of a flat tangle lie in the strip. -/
theorem snd_mem_Icc {m n : ℕ} {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T) {x : ℝ × ℝ}
    (hx : x ∈ T) : x.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨p, rfl⟩ := h
  rcases hx with hx | hx
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · obtain ⟨k, ⟨-, hk⟩ | ⟨-, hk⟩⟩ := (p.ends (p.arc i s)).2 ⟨i, Or.inl (by rw [h0])⟩ <;>
        rw [hk] <;> simp
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · obtain ⟨k, ⟨-, hk⟩ | ⟨-, hk⟩⟩ := (p.ends (p.arc i s)).2 ⟨i, Or.inr (by rw [h1])⟩ <;>
        rw [hk] <;> simp
    · exact Ioo_subset_Icc_self (p.arc_mem i s ⟨h0, h1⟩)
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact Ioo_subset_Icc_self (p.loop_mem j s)

/-- The ends of `ba`: for a flat `(m, n)`-tangle `a` and a flat `(k, m)`-tangle `b`, the picture
`ba` meets the boundary lines in the `2 n` bottom marked points, which come from `a`, and the
`2 k` top marked points, which come from `b`. -/
theorem comp_inter_boundary {k m n : ℕ} {a b : Set (ℝ × ℝ)} (ha : IsFlatTangle m n a)
    (hb : IsFlatTangle k m b) : comp b a ∩ {x | x.2 = 0 ∨ x.2 = 1} = markedPoints k n := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, h01⟩
    · have hy2 := snd_mem_Icc ha hy
      have h0 : y.2 = 0 := by
        rcases h01 with h | h
        · have h' : y.2 / 2 = 0 := h
          linarith
        · have h' : y.2 / 2 = 1 := h
          linarith [hy2.2]
      obtain ⟨j, ⟨hj, hyj⟩ | ⟨-, hyj⟩⟩ :=
        (mem_and_boundary_iff_mem_markedPoints ha y).1 ⟨hy, Or.inl h0⟩
      · exact ⟨j, Or.inl ⟨hj, by rw [hyj]; simp⟩⟩
      · rw [hyj] at h0
        norm_num at h0
    · have hy2 := snd_mem_Icc hb hy
      have h1 : y.2 = 1 := by
        rcases h01 with h | h
        · have h' : (y.2 + 1) / 2 = 0 := h
          linarith [hy2.1]
        · have h' : (y.2 + 1) / 2 = 1 := h
          linarith
      obtain ⟨j, ⟨-, hyj⟩ | ⟨hj, hyj⟩⟩ :=
        (mem_and_boundary_iff_mem_markedPoints hb y).1 ⟨hy, Or.inr h1⟩
      · rw [hyj] at h1
        norm_num at h1
      · exact ⟨j, Or.inr ⟨hj, by rw [hyj]; norm_num⟩⟩
  · rintro ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
    · have hmem : (((j : ℝ) + 1, (0 : ℝ)) : ℝ × ℝ) ∈ a :=
        ((mem_and_boundary_iff_mem_markedPoints ha _).2 ⟨j, Or.inl ⟨hj, rfl⟩⟩).1
      exact ⟨Or.inl ⟨_, hmem, by simp⟩, Or.inl rfl⟩
    · have hmem : (((j : ℝ) + 1, (1 : ℝ)) : ℝ × ℝ) ∈ b :=
        ((mem_and_boundary_iff_mem_markedPoints hb _).2 ⟨j, Or.inr ⟨hj, rfl⟩⟩).1
      exact ⟨Or.inr ⟨_, hmem, by norm_num⟩, Or.inr rfl⟩

/-- Example of a composition of flat tangles: the vertical tangle stacked on top of the two
strands with a bump is the picture with the bump compressed into the lower quarter. -/
theorem comp_vert_bumpPicture : comp (vert 1) (bumpPicture 1) = bumpPicture 2 := by
  ext x
  constructor
  · rintro (⟨y, ⟨hy, hy1⟩, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine ⟨⟨by show 0 ≤ y.2 / 2; linarith [hy.1], by show y.2 / 2 ≤ 1; linarith [hy.2]⟩, ?_⟩
      have e : (2 : ℝ) * (y.2 / 2) = 1 * y.2 := by ring
      show y.1 = 1 + bump (2 * (y.2 / 2)) / 2 ∨ y.1 = 2 + bump (2 * (y.2 / 2)) / 2
      rw [e]
      exact hy1
    · obtain ⟨j, hj, h1, h0, h2⟩ := (FlatTangleSanity.mem_vert_iff 1 y).1 hy
      refine ⟨⟨by show 0 ≤ (y.2 + 1) / 2; linarith, by show (y.2 + 1) / 2 ≤ 1; linarith⟩, ?_⟩
      show y.1 = 1 + bump (2 * ((y.2 + 1) / 2)) / 2 ∨ y.1 = 2 + bump (2 * ((y.2 + 1) / 2)) / 2
      rw [bump_of_ge (by linarith), h1]
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · left; norm_num
      · right; norm_num
  · rintro ⟨hx, hx1⟩
    rcases le_total x.2 (1 / 2) with h | h
    · refine Or.inl ⟨(x.1, 2 * x.2), ⟨⟨by show 0 ≤ 2 * x.2; linarith [hx.1], by
        show 2 * x.2 ≤ 1
        linarith⟩, ?_⟩, Prod.ext rfl (by show 2 * x.2 / 2 = x.2; ring)⟩
      show x.1 = 1 + bump (1 * (2 * x.2)) / 2 ∨ x.1 = 2 + bump (1 * (2 * x.2)) / 2
      rw [one_mul]
      exact hx1
    · rw [bump_of_ge (by linarith)] at hx1
      refine Or.inr ⟨(x.1, 2 * x.2 - 1), (FlatTangleSanity.mem_vert_iff 1 _).2 ?_,
        Prod.ext rfl (by show (2 * x.2 - 1 + 1) / 2 = x.2; ring)⟩
      rcases hx1 with h1 | h1
      · exact ⟨0, by norm_num, by rw [h1]; norm_num, by show 0 ≤ 2 * x.2 - 1; linarith, by
          show 2 * x.2 - 1 ≤ 1
          linarith [hx.2]⟩
      · exact ⟨1, by norm_num, by rw [h1]; norm_num, by show 0 ≤ 2 * x.2 - 1; linarith, by
          show 2 * x.2 - 1 ≤ 1
          linarith [hx.2]⟩

/-- The composite of the example is again a flat `(1, 1)`-tangle. -/
theorem isFlatTangle_comp_vert_bumpPicture : IsFlatTangle 1 1 (comp (vert 1) (bumpPicture 1)) := by
  rw [comp_vert_bumpPicture]
  exact isFlatTangle_bumpPicture one_le_two

/-- In `ba` the tangle `b` is on top: with the vertical tangle on top the bump of the example
lies in the lower half of the strip, with the vertical tangle below it does not, so the two
composites differ. -/
theorem comp_bumpPicture_vert_ne :
    comp (bumpPicture 1) (vert 1) ≠ comp (vert 1) (bumpPicture 1) := by
  intro h
  have h1 : ((3 / 2 : ℝ), (1 / 8 : ℝ)) ∈ comp (vert 1) (bumpPicture 1) := by
    rw [comp_vert_bumpPicture]
    refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    show (3 / 2 : ℝ) = 1 + bump (2 * (1 / 8)) / 2
    rw [show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num, bump_quarter]
    norm_num
  rw [← h] at h1
  rcases h1 with ⟨y, hy, he⟩ | ⟨y, ⟨hy, -⟩, he⟩
  · obtain ⟨j, hj, hj1, -, -⟩ := (FlatTangleSanity.mem_vert_iff 1 y).1 hy
    have e1 : y.1 = 3 / 2 := congrArg Prod.fst he
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl <;> rw [e1] at hj1 <;> norm_num at hj1
  · have e2 : (y.2 + 1) / 2 = 1 / 8 := congrArg Prod.snd he
    linarith [hy.1]

end FlatTangleFlipSanity

/-!
# Tests for parametrised flat tangles, their pictures and flat tangles

* Laws: the arcs of a flat tangle meet the boundary lines perpendicularly and cross them, are
  disjoint from each other and from the circles and have no double point; the picture is compact and meets the two
  boundary lines exactly in the marked points; the numbers of ends are read off the picture.
* Examples: a round circle; a cap, which is a flat `(0, 1)`-tangle and not a flat
  `(1, 0)`-tangle, and its flip, a cup; the cap as maps of the unit interval.
* Non-examples: the whole plane, and the empty picture for one pair of marked points on each line.
* Circle-free pictures: the cap and the empty picture are, a round circle is not.
-/

namespace FlatTangleEmbeddingSanity

open Set FlatTangle Real Topology
open scoped ContDiff

variable {m n : ℕ}

/-- A differentiable function that is constant on an interval has derivative zero at each of its
points, the end points included. -/
theorem deriv_eq_zero_of_const_on_Icc {a b c : ℝ} {f : ℝ → ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hf : Differentiable ℝ f) (hconst : ∀ s ∈ Icc a b, f s = f c) : deriv f c = 0 := by
  have h1 : HasDerivWithinAt f (deriv f c) (Icc a b) c := (hf c).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Icc a b) c :=
    (hasDerivWithinAt_const c (Icc a b) (f c)).congr (fun s hs => hconst s hs) rfl
  exact (uniqueDiffOn_Icc hab c hc).eq_deriv _ h1 h2

/-- Every arc of a flat tangle meets the two boundary lines perpendicularly: at both of its ends
the horizontal component of its velocity vanishes. -/
theorem deriv_fst_arc_zero (p : FlatTangleEmbedding m n) (i : Fin p.nA) :
    deriv (fun s => (p.arc i s).1) 0 = 0 ∧ deriv (fun s => (p.arc i s).1) 1 = 0 := by
  obtain ⟨ε, hε, h⟩ := p.vertical i
  have hdiff : Differentiable ℝ fun s => (p.arc i s).1 :=
    (contDiff_fst.comp (p.smooth_arc i)).differentiable (by simp)
  refine ⟨deriv_eq_zero_of_const_on_Icc hε ⟨le_rfl, hε.le⟩ hdiff fun s hs => (h s hs).1,
    deriv_eq_zero_of_const_on_Icc (sub_lt_self 1 hε) ⟨(sub_lt_self 1 hε).le, le_rfl⟩ hdiff
      fun s hs => ?_⟩
  have := (h (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
  rwa [sub_sub_cancel] at this

/-- Every arc of a flat tangle crosses the boundary lines: at both of its ends the vertical
component of its velocity does not vanish. -/
theorem deriv_snd_arc_ne_zero (p : FlatTangleEmbedding m n) (i : Fin p.nA) :
    deriv (fun s => (p.arc i s).2) 0 ≠ 0 ∧ deriv (fun s => (p.arc i s).2) 1 ≠ 0 :=
  ⟨(p.immersion_arc i 0 ⟨le_rfl, zero_le_one⟩).resolve_left
      (not_not.2 (deriv_fst_arc_zero p i).1),
    (p.immersion_arc i 1 ⟨zero_le_one, le_rfl⟩).resolve_left
      (not_not.2 (deriv_fst_arc_zero p i).2)⟩

/-- A flat tangle meets the two boundary lines exactly in the marked points: the ends of its
arcs. -/
theorem image_inter_boundary (p : FlatTangleEmbedding m n) :
    p.image ∩ {x | x.2 = 0 ∨ x.2 = 1} = markedPoints m n :=
  Set.ext fun x => mem_and_boundary_iff_mem_markedPoints ⟨p, rfl⟩ x

/-- Different arcs of a flat tangle are disjoint. -/
theorem disjoint_arc (p : FlatTangleEmbedding m n) {i i' : Fin p.nA} (h : i ≠ i') :
    Disjoint (p.arc i '' Icc 0 1) (p.arc i' '' Icc 0 1) :=
  Set.disjoint_left.2 fun _ ⟨s, hs, hx⟩ ⟨s', hs', hx'⟩ =>
    h (p.arc_inj i i' s hs s' hs' (hx.trans hx'.symm)).1

/-- The arcs of a flat tangle are disjoint from its circles. -/
theorem disjoint_arc_loop (p : FlatTangleEmbedding m n) (i : Fin p.nA) (j : Fin p.nL) :
    Disjoint (p.arc i '' Icc 0 1) (range (p.loop j)) :=
  Set.disjoint_left.2 fun _ ⟨s, hs, hx⟩ ⟨s', hx'⟩ => p.arc_ne_loop i j s hs s' (hx.trans hx'.symm)

/-- An arc of a flat tangle has no double point. -/
theorem injOn_arc (p : FlatTangleEmbedding m n) (i : Fin p.nA) : InjOn (p.arc i) (Icc 0 1) :=
  fun s hs s' hs' h => (p.arc_inj i i s hs s' hs' h).2

/-- The embedding is proper: the picture of a flat tangle is compact. -/
theorem isCompact_image (p : FlatTangleEmbedding m n) : IsCompact p.image := by
  have hl : ∀ j, range (p.loop j) = p.loop j '' Icc 0 1 := fun j => by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨y, hy, he⟩ := (p.periodic j).exists_mem_Ico₀ one_pos s
      exact ⟨y, ⟨hy.1, hy.2.le⟩, he.symm⟩
    · rintro ⟨s, -, rfl⟩
      exact ⟨s, rfl⟩
  refine IsCompact.union (isCompact_iUnion fun i => isCompact_Icc.image (p.smooth_arc i).continuous)
    (isCompact_iUnion fun j => ?_)
  rw [hl]
  exact isCompact_Icc.image (p.smooth_loop j).continuous

/-- Example with a closed component: a round circle in the open strip is a flat
`(0, 0)`-tangle. -/
theorem isFlatTangle_range_circleLoop (c : ℝ) :
    IsFlatTangle 0 0 (range (FlatTangleSpaceSanity.circleLoop c)) :=
  ⟨FlatTangleSpaceSanity.circleEmbedding c, FlatTangleSpaceSanity.circleEmbedding_image c⟩

/-- Non-example: the whole plane is not a flat `(0, 0)`-tangle: it meets the bottom line, where a
`(0, 0)`-tangle has no point. -/
theorem not_isFlatTangle_univ : ¬ IsFlatTangle 0 0 univ := fun h => by
  obtain ⟨k, ⟨hk, -⟩ | ⟨hk, -⟩⟩ :=
    (mem_and_boundary_iff_mem_markedPoints h ((0 : ℝ), (0 : ℝ))).1 ⟨mem_univ _, Or.inl rfl⟩ <;>
  omega

/-- Non-example: the empty picture is not a flat `(1, 1)`-tangle: the marked points are
missing. -/
theorem not_isFlatTangle_one_one_empty : ¬ IsFlatTangle 1 1 ∅ := fun h =>
  ((mem_and_boundary_iff_mem_markedPoints h ((1 : ℝ), (0 : ℝ))).2
    ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩).1

/-- The numbers of ends on the two lines are read off the picture: a set is a flat
`(m, n)`-tangle for at most one pair `(m, n)`. -/
theorem eq_of_isFlatTangle {m' n' : ℕ} {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T)
    (h' : IsFlatTangle m' n' T) : m = m' ∧ n = n' := by
  have hbot : ∀ a b k : ℕ, ((k : ℝ) + 1, (0 : ℝ)) ∈ markedPoints a b ↔ k < 2 * b := by
    intro a b k
    constructor
    · rintro ⟨k', ⟨hk', he⟩ | ⟨-, he⟩⟩
      · have hk : k = k' := by exact_mod_cast add_right_cancel (Prod.mk.inj he).1
        omega
      · exact absurd (Prod.mk.inj he).2 zero_ne_one
    · intro hk
      exact ⟨k, Or.inl ⟨hk, rfl⟩⟩
  have htop : ∀ a b k : ℕ, ((k : ℝ) + 1, (1 : ℝ)) ∈ markedPoints a b ↔ k < 2 * a := by
    intro a b k
    constructor
    · rintro ⟨k', ⟨-, he⟩ | ⟨hk', he⟩⟩
      · exact absurd (Prod.mk.inj he).2 one_ne_zero
      · have hk : k = k' := by exact_mod_cast add_right_cancel (Prod.mk.inj he).1
        omega
    · intro hk
      exact ⟨k, Or.inr ⟨hk, rfl⟩⟩
  have key : ∀ x, x ∈ markedPoints m n ↔ x ∈ markedPoints m' n' := fun x => by
    rw [← mem_and_boundary_iff_mem_markedPoints h, ← mem_and_boundary_iff_mem_markedPoints h']
  have hn : ∀ k : ℕ, k < 2 * n ↔ k < 2 * n' := fun k => by rw [← hbot m n k, ← hbot m' n' k, key]
  have hm : ∀ k : ℕ, k < 2 * m ↔ k < 2 * m' := fun k => by rw [← htop m n k, ← htop m' n' k, key]
  constructor
  · have h1 := hm (2 * m)
    have h2 := hm (2 * m')
    omega
  · have h1 := hn (2 * n)
    have h2 := hn (2 * n')
    omega

/-! ### A cap: a flat `(0, 1)`-tangle -/


/-- A smooth cut-off: `1` on `[3/8, 5/8]`, `0` outside `(1/4, 3/4)`, between `0` and `1`
everywhere. -/
noncomputable def cut (s : ℝ) : ℝ :=
  Real.smoothTransition (8 * s - 2) * Real.smoothTransition (6 - 8 * s)

/-- The abscissa of the cap, less one: `0` for `s ≤ 1/4`, `s` on `[3/8, 5/8]` and `1` for
`3/4 ≤ s`. -/
noncomputable def capShift (s : ℝ) : ℝ :=
  cut s * s + (1 - cut s) * Real.smoothTransition (4 * s - 3 / 2)

/-- The cap: the arc from `(1, 0)` to `(2, 0)` which leaves both points vertically and has its top
`(3/2, 1/2)` at the parameter `1/2`. -/
noncomputable def capArc (s : ℝ) : ℝ × ℝ :=
  (1 + capShift s, 2 * s * (1 - s))

theorem cut_nonneg (s : ℝ) : 0 ≤ cut s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cut_le_one (s : ℝ) : cut s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem cut_of_le {s : ℝ} (h : s ≤ 1 / 4) : cut s = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem cut_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : cut s = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (x := 6 - 8 * s) (by linarith), mul_zero]

theorem cut_of_mem {s : ℝ} (h : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) : cut s = 1 := by
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith [h.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h.2]), one_mul]

theorem capShift_of_le {s : ℝ} (h : s ≤ 1 / 4) : capShift s = 0 := by
  rw [capShift, cut_of_le h, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem capShift_of_ge {s : ℝ} (h : 3 / 4 ≤ s) : capShift s = 1 := by
  rw [capShift, cut_of_ge h, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem capShift_of_mem {s : ℝ} (h : s ∈ Icc (3 / 8 : ℝ) (5 / 8)) : capShift s = s := by
  rw [capShift, cut_of_mem h]
  ring

theorem capShift_lt {s : ℝ} (h : s < 1 / 2) : capShift s < 1 / 2 := by
  rcases le_total s (3 / 8) with h1 | h1
  · rw [capShift, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    rcases le_total s 0 with h0 | h0
    · rw [cut_of_le (by linarith), zero_mul]
      norm_num
    · have := mul_le_mul_of_nonneg_right (cut_le_one s) h0
      linarith
  · rw [capShift_of_mem ⟨h1, by linarith⟩]
    exact h

theorem capShift_gt {s : ℝ} (h : 1 / 2 < s) : 1 / 2 < capShift s := by
  rcases le_total s (5 / 8) with h1 | h1
  · rw [capShift_of_mem ⟨by linarith, h1⟩]
    exact h
  · rw [capShift, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    rcases le_total s 1 with h0 | h0
    · have := mul_le_mul_of_nonneg_right (cut_le_one s) (sub_nonneg.2 h0)
      have e : cut s * s + (1 - cut s) = 1 - cut s * (1 - s) := by ring
      rw [e]
      linarith
    · rw [cut_of_ge (by linarith)]
      norm_num

theorem contDiff_capShift : ContDiff ℝ ∞ capShift := by
  have h1 : ContDiff ℝ ∞ cut :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  exact (h1.mul contDiff_id).add ((contDiff_const.sub h1).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem deriv_capShift_half : deriv capShift (1 / 2) = 1 := by
  have h : capShift =ᶠ[𝓝 (1 / 2)] id := by
    filter_upwards [Icc_mem_nhds (show (3 / 8 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 5 / 8 by norm_num)] with s hs
    exact capShift_of_mem hs
  rw [h.deriv_eq]
  exact deriv_id _

/-- The cap as a parametrised flat `(0, 1)`-tangle: one arc, no circle, both ends on the bottom
line. -/
noncomputable def capEmbedding : FlatTangleEmbedding 0 1 where
  nA := 1
  nL := 0
  arc _ := capArc
  loop j := j.elim0
  smooth_arc _ := (contDiff_const.add contDiff_capShift).prodMk
    ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := by
    by_cases hs : s = 1 / 2
    · left
      subst hs
      have h1 : deriv (fun s => (capArc s).1) (1 / 2) = 1 := by
        show deriv (fun s => 1 + capShift s) (1 / 2) = 1
        rw [deriv_const_add, deriv_capShift_half]
      rw [h1]
      exact one_ne_zero
    · right
      have hy : HasDerivAt (fun s : ℝ => (capArc s).2) (2 * (1 - s) + 2 * s * (0 - 1)) s := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        exact h1.mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
      rw [hy.deriv]
      intro h0
      apply hs
      linarith
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have hx : 1 + capShift s = 1 + capShift s' := congrArg Prod.fst h
    have hy : 2 * s * (1 - s) = 2 * s' * (1 - s') := congrArg Prod.snd h
    have hfac : (s - s') * (1 - s - s') = 0 := by linear_combination hy / 2
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 := capShift_lt (show s < 1 / 2 by linarith)
        have h3 := capShift_gt (show 1 / 2 < s' by linarith)
        linarith
      · have h2 := capShift_lt (show s' < 1 / 2 by linarith)
        have h3 := capShift_gt (show 1 / 2 < s by linarith)
        linarith
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  loop_mem j := j.elim0
  arc_mem _ s hs := by
    show 2 * s * (1 - s) ∈ Ioo (0 : ℝ) 1
    have h1 := mul_pos hs.1 (sub_pos.2 hs.2)
    constructor
    · linarith
    · nlinarith [sq_nonneg (s - 1 / 2)]
  ends x := by
    have h0 : capArc 0 = ((1 : ℝ), (0 : ℝ)) := by
      simp [capArc, capShift_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
    have h1 : capArc 1 = ((2 : ℝ), (0 : ℝ)) := by
      rw [capArc, capShift_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
      norm_num
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, -⟩⟩
      · have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl
        · exact ⟨0, Or.inl (by rw [h0]; norm_num)⟩
        · exact ⟨0, Or.inr (by rw [h1]; norm_num)⟩
      · omega
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨0, Or.inl ⟨by norm_num, by rw [h0]; norm_num⟩⟩
      · exact ⟨1, Or.inl ⟨by norm_num, by rw [h1]; norm_num⟩⟩
  vertical _ := by
    refine ⟨1 / 4, by norm_num, fun s hs => ⟨?_, ?_⟩⟩
    · show 1 + capShift s = 1 + capShift 0
      rw [capShift_of_le hs.2, capShift_of_le (by norm_num)]
    · show 1 + capShift (1 - s) = 1 + capShift 1
      rw [capShift_of_ge (by linarith [hs.2]), capShift_of_ge (by norm_num)]

/-- The picture of the cap. -/
def capPicture : Set (ℝ × ℝ) := capArc '' Icc 0 1

theorem capEmbedding_image : capEmbedding.image = capPicture := by
  have h : (⋃ j : Fin capEmbedding.nL, range (capEmbedding.loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  rw [FlatTangleEmbedding.image, h, union_empty]
  exact (iUnion_const _ : (⋃ _ : Fin 1, capArc '' Icc 0 1) = capArc '' Icc 0 1)

/-- Example with different numbers of ends on the two lines: the cap is a flat
`(0, 1)`-tangle, with two ends on the bottom line and none on the top line. -/
theorem isFlatTangle_capPicture : IsFlatTangle 0 1 capPicture :=
  ⟨capEmbedding, capEmbedding_image⟩

/-- Value: the top of the cap is the point `(3/2, 1/2)`. -/
theorem top_mem_capPicture : ((3 / 2 : ℝ), (1 / 2 : ℝ)) ∈ capPicture := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [capArc, capShift_of_mem ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Non-example: the cap is not a flat `(1, 0)`-tangle: the two lines are not interchangeable. -/
theorem not_isFlatTangle_one_zero_capPicture : ¬ IsFlatTangle 1 0 capPicture := fun h => by
  have := eq_of_isFlatTangle h isFlatTangle_capPicture
  omega

/-- Example: the flip of the cap, a cup, is a flat `(1, 0)`-tangle. -/
theorem isFlatTangle_flip_capPicture : IsFlatTangle 1 0 (flip capPicture) :=
  FlatTangleFlipSanity.isFlatTangle_flip_iff.2 isFlatTangle_capPicture

/-- Value: the cap meets the two boundary lines in its two ends `(1, 0)` and `(2, 0)`. -/
theorem capPicture_inter_boundary :
    capPicture ∩ {x | x.2 = 0 ∨ x.2 = 1} = {((1 : ℝ), (0 : ℝ)), ((2 : ℝ), (0 : ℝ))} := by
  rw [← capEmbedding_image, image_inter_boundary]
  ext x
  constructor
  · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, -⟩⟩
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    · omega
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨1, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- Value, with different numbers of ends on the two lines: as maps of the unit interval the cap,
a flat `(0, 1)`-tangle, is one arc map and no circle map; the arc map runs from `(1, 0)` to
`(2, 0)` on the bottom line, and the maps draw the cap. -/
theorem toMaps_capEmbedding :
    capEmbedding.toMaps.1 = (1, 0) ∧
      (∀ i, capEmbedding.toMaps.2.1 i 0 = ((1 : ℝ), (0 : ℝ)) ∧
        capEmbedding.toMaps.2.1 i 1 = ((2 : ℝ), (0 : ℝ))) ∧
      FlatTangleSpaceSanity.picture capEmbedding.toMaps = capPicture := by
  refine ⟨rfl, fun _ => ⟨?_, ?_⟩, ?_⟩
  · show capArc 0 = ((1 : ℝ), (0 : ℝ))
    simp [capArc, capShift_of_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  · show capArc 1 = ((2 : ℝ), (0 : ℝ))
    rw [capArc, capShift_of_ge (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
    norm_num
  · rw [FlatTangleSpaceSanity.picture_toMaps, capEmbedding_image]

/-! ### Circle-free pictures -/

/-- Example: the cap is circle-free. -/
theorem isCircleFree_capPicture : HasNoCircles capPicture := by
  rw [← capEmbedding_image, isCircleFree_image_iff_nL_eq_zero]
  rfl

/-- The flip of a flat tangle is circle-free exactly when the tangle is. -/
theorem isCircleFree_flip_iff {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T) :
    HasNoCircles (flip T) ↔ HasNoCircles T :=
  (isFlatTangle_flip_and_isCircleFree_iff h).2

/-- Non-example: a round circle is not circle-free. -/
theorem not_isCircleFree_range_circleLoop (c : ℝ) :
    ¬ HasNoCircles (range (FlatTangleSpaceSanity.circleLoop c)) := fun h => by
  rw [← FlatTangleSpaceSanity.circleEmbedding_image, isCircleFree_image_iff_nL_eq_zero] at h
  exact one_ne_zero h

/-- Degenerate case: the empty picture is circle-free. -/
theorem isCircleFree_empty : HasNoCircles ∅ := by
  ext x
  simp [discardCircles]

end FlatTangleEmbeddingSanity

/-!
# Tests for the composition of flat tangles: the listed composites

* Closure without gluing: a flat `(k, 0)`-tangle stacked on a flat `(0, n)`-tangle is a flat
  `(k, n)`-tangle (`isFlatTangle_comp_of_zero`); so `b W(b)` is a flat `(n, n)`-tangle for every
  crossingless matching `b` of `2 n` points (`isFlatTangle_comp_flip`), and circle-free when `b`
  is.
* Closure with gluing, for the crossingless matching `a` of two points (a cup): `W(a)a` is one
  circle, the stadium (`comp_flip_cupPicture`, `exists_one_circle_comp_flip_cupPicture`); the two
  ends of the cup are glued to the two ends of the cap, and a circle appears although both
  pictures are circle-free.
* Order: `W(a)a` and `a W(a)` are different pictures.
* Closure with gluing, in general: a flat `(k, m)`-tangle stacked on a flat `(m, n)`-tangle is a
  flat `(k, n)`-tangle (`isFlatTangle_comp`), so that the composition is defined on the spaces
  of flat tangles (`exists_comp`); `W(b)a` is a flat `(0, 0)`-tangle for all crossingless
  matchings `a`, `b` of `2 n` points (`isFlatTangle_comp_flip_of_isFlatTangle`); and `W` reverses
  the order of a composition (`flip_comp`).
-/

namespace FlatTangleCompSanity

open Set FlatTangle Real Topology
open scoped ContDiff

/-- The compression of the strip onto its lower half, which carries `a` in `ba`. -/
noncomputable def lower (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 / 2)

/-- The compression of the strip onto its upper half, which carries `b` in `ba`. -/
noncomputable def upper (x : ℝ × ℝ) : ℝ × ℝ := (x.1, (x.2 + 1) / 2)

/-- `ba` is the lower compression of `a` together with the upper compression of `b`. -/
theorem comp_eq_lower_union_upper (b a : Set (ℝ × ℝ)) : comp b a = lower '' a ∪ upper '' b :=
  rfl

theorem lower_injective : Function.Injective lower := fun x y h => by
  have h1 : (lower x).1 = (lower y).1 := by rw [h]
  have h2 : (lower x).2 = (lower y).2 := by rw [h]
  exact Prod.ext h1 (by have h3 : x.2 / 2 = y.2 / 2 := h2; linarith)

theorem upper_injective : Function.Injective upper := fun x y h => by
  have h1 : (upper x).1 = (upper y).1 := by rw [h]
  have h2 : (upper x).2 = (upper y).2 := by rw [h]
  exact Prod.ext h1 (by have h3 : (x.2 + 1) / 2 = (y.2 + 1) / 2 := h2; linarith)

theorem iUnion_fin_append {α : Type*} {a b : ℕ} (f : Fin a → Set α) (g : Fin b → Set α) :
    (⋃ i, Fin.append f g i) = (⋃ i, f i) ∪ ⋃ i, g i := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hi⟩
    | right i => exact Or.inr ⟨i, by simpa using hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd b i, by simpa using hi⟩
    · exact ⟨Fin.natAdd a i, by simpa using hi⟩

/-- The arcs of a flat tangle without ends on the top line stay below the top line. -/
theorem snd_arc_lt_one {n : ℕ} (p : FlatTangleEmbedding 0 n) (i : Fin p.nA) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (p.arc i s).2 < 1 := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · obtain ⟨k, ⟨-, hk⟩ | ⟨hk', -⟩⟩ := (p.ends (p.arc i s)).2 ⟨i, Or.inl (by rw [h0])⟩
    · rw [hk]; norm_num
    · omega
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · obtain ⟨k, ⟨-, hk⟩ | ⟨hk', -⟩⟩ := (p.ends (p.arc i s)).2 ⟨i, Or.inr (by rw [h1])⟩
    · rw [hk]; norm_num
    · omega
  · exact (p.arc_mem i s ⟨h0, h1⟩).2

/-- The arcs of a flat tangle without ends on the bottom line stay above the bottom line. -/
theorem snd_arc_pos {k : ℕ} (q : FlatTangleEmbedding k 0) (i : Fin q.nA) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < (q.arc i s).2 := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · obtain ⟨j, ⟨hj', -⟩ | ⟨-, hj⟩⟩ := (q.ends (q.arc i s)).2 ⟨i, Or.inl (by rw [h0])⟩
    · omega
    · rw [hj]; norm_num
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · obtain ⟨j, ⟨hj', -⟩ | ⟨-, hj⟩⟩ := (q.ends (q.arc i s)).2 ⟨i, Or.inr (by rw [h1])⟩
    · omega
    · rw [hj]; norm_num
  · exact (q.arc_mem i s ⟨h0, h1⟩).1

theorem contDiff_lower_comp {f : ℝ → ℝ × ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun s => lower (f s) :=
  (contDiff_fst.comp h).prodMk ((contDiff_snd.comp h).div_const 2)

theorem contDiff_upper_comp {f : ℝ → ℝ × ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun s => upper (f s) :=
  (contDiff_fst.comp h).prodMk (((contDiff_snd.comp h).add contDiff_const).div_const 2)

theorem immersion_lower {f : ℝ → ℝ × ℝ} {s : ℝ}
    (h : deriv (fun s => (f s).1) s ≠ 0 ∨ deriv (fun s => (f s).2) s ≠ 0) :
    deriv (fun s => (lower (f s)).1) s ≠ 0 ∨ deriv (fun s => (lower (f s)).2) s ≠ 0 := by
  rcases h with h | h
  · exact Or.inl h
  · right
    show deriv (fun s => (f s).2 / 2) s ≠ 0
    rw [deriv_div_const]
    exact div_ne_zero h two_ne_zero

theorem immersion_upper {f : ℝ → ℝ × ℝ} {s : ℝ}
    (h : deriv (fun s => (f s).1) s ≠ 0 ∨ deriv (fun s => (f s).2) s ≠ 0) :
    deriv (fun s => (upper (f s)).1) s ≠ 0 ∨ deriv (fun s => (upper (f s)).2) s ≠ 0 := by
  rcases h with h | h
  · exact Or.inl h
  · right
    show deriv (fun s => ((f s).2 + 1) / 2) s ≠ 0
    rw [deriv_div_const, deriv_add_const]
    exact div_ne_zero h two_ne_zero

/-- Stacking two parametrised flat tangles that have no end on the middle line: the arcs and
circles of `a`, compressed onto the lower half of the strip, followed by those of `b`, compressed
onto the upper half. -/
noncomputable def stack {k n : ℕ} (q : FlatTangleEmbedding k 0) (p : FlatTangleEmbedding 0 n) :
    FlatTangleEmbedding k n where
  nA := p.nA + q.nA
  nL := p.nL + q.nL
  arc := Fin.append (fun i s => lower (p.arc i s)) fun i s => upper (q.arc i s)
  loop := Fin.append (fun j s => lower (p.loop j s)) fun j s => upper (q.loop j s)
  smooth_arc i := by
    induction i using Fin.addCases with
    | left i => simpa using contDiff_lower_comp (p.smooth_arc i)
    | right i => simpa using contDiff_upper_comp (q.smooth_arc i)
  smooth_loop j := by
    induction j using Fin.addCases with
    | left j => simpa using contDiff_lower_comp (p.smooth_loop j)
    | right j => simpa using contDiff_upper_comp (q.smooth_loop j)
  periodic j := by
    induction j using Fin.addCases with
    | left j =>
      intro s
      simp only [Fin.append_left]
      rw [p.periodic j s]
    | right j =>
      intro s
      simp only [Fin.append_right]
      rw [q.periodic j s]
  immersion_arc i s hs := by
    induction i using Fin.addCases with
    | left i => simpa using immersion_lower (p.immersion_arc i s hs)
    | right i => simpa using immersion_upper (q.immersion_arc i s hs)
  immersion_loop j s := by
    induction j using Fin.addCases with
    | left j => simpa using immersion_lower (p.immersion_loop j s)
    | right j => simpa using immersion_upper (q.immersion_loop j s)
  arc_inj i i' s hs s' hs' h := by
    induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left] at h
        obtain ⟨h1, h2⟩ := p.arc_inj i i' s hs s' hs' (lower_injective h)
        exact ⟨by rw [h1], h2⟩
      | right i' =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : (p.arc i s).2 / 2 = ((q.arc i' s').2 + 1) / 2 := congrArg Prod.snd h
        linarith [snd_arc_lt_one p i hs, snd_arc_pos q i' hs']
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : ((q.arc i s).2 + 1) / 2 = (p.arc i' s').2 / 2 := congrArg Prod.snd h
        linarith [snd_arc_lt_one p i' hs', snd_arc_pos q i hs]
      | right i' =>
        simp only [Fin.append_right] at h
        obtain ⟨h1, h2⟩ := q.arc_inj i i' s hs s' hs' (upper_injective h)
        exact ⟨by rw [h1], h2⟩
  loop_inj j j' s s' h := by
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left] at h
        obtain ⟨h1, h2⟩ := p.loop_inj j j' s s' (lower_injective h)
        exact ⟨by rw [h1], h2⟩
      | right j' =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : (p.loop j s).2 / 2 = ((q.loop j' s').2 + 1) / 2 := congrArg Prod.snd h
        linarith [(p.loop_mem j s).2, (q.loop_mem j' s').1]
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : ((q.loop j s).2 + 1) / 2 = (p.loop j' s').2 / 2 := congrArg Prod.snd h
        linarith [(p.loop_mem j' s').2, (q.loop_mem j s).1]
      | right j' =>
        simp only [Fin.append_right] at h
        obtain ⟨h1, h2⟩ := q.loop_inj j j' s s' (upper_injective h)
        exact ⟨by rw [h1], h2⟩
  arc_ne_loop i j s hs s' h := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h
        exact p.arc_ne_loop i j s hs s' (lower_injective h)
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : (p.arc i s).2 / 2 = ((q.loop j s').2 + 1) / 2 := congrArg Prod.snd h
        linarith [snd_arc_lt_one p i hs, (q.loop_mem j s').1]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h2 : ((q.arc i s).2 + 1) / 2 = (p.loop j s').2 / 2 := congrArg Prod.snd h
        linarith [(p.loop_mem j s').2, snd_arc_pos q i hs]
      | right j =>
        simp only [Fin.append_right] at h
        exact q.arc_ne_loop i j s hs s' (upper_injective h)
  arc_mem i s hs := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      have h := p.arc_mem i s hs
      exact ⟨by show 0 < (p.arc i s).2 / 2; linarith [h.1],
        by show (p.arc i s).2 / 2 < 1; linarith [h.2]⟩
    | right i =>
      simp only [Fin.append_right]
      have h := q.arc_mem i s hs
      exact ⟨by show 0 < ((q.arc i s).2 + 1) / 2; linarith [h.1],
        by show ((q.arc i s).2 + 1) / 2 < 1; linarith [h.2]⟩
  loop_mem j s := by
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      have h := p.loop_mem j s
      exact ⟨by show 0 < (p.loop j s).2 / 2; linarith [h.1],
        by show (p.loop j s).2 / 2 < 1; linarith [h.2]⟩
    | right j =>
      simp only [Fin.append_right]
      have h := q.loop_mem j s
      exact ⟨by show 0 < ((q.loop j s).2 + 1) / 2; linarith [h.1],
        by show ((q.loop j s).2 + 1) / 2 < 1; linarith [h.2]⟩
  ends x := by
    constructor
    · rintro ⟨j, ⟨hj, rfl⟩ | ⟨hj, rfl⟩⟩
      · obtain ⟨i, hi | hi⟩ := (p.ends ((j : ℝ) + 1, 0)).1 ⟨j, Or.inl ⟨hj, rfl⟩⟩
        · exact ⟨Fin.castAdd _ i, Or.inl (by simp [hi, lower])⟩
        · exact ⟨Fin.castAdd _ i, Or.inr (by simp [hi, lower])⟩
      · obtain ⟨i, hi | hi⟩ := (q.ends ((j : ℝ) + 1, 1)).1 ⟨j, Or.inr ⟨hj, rfl⟩⟩
        · exact ⟨Fin.natAdd _ i, Or.inl (by simp [hi, upper])⟩
        · exact ⟨Fin.natAdd _ i, Or.inr (by simp [hi, upper])⟩
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left] at hi
        have key : ∀ s : ℝ, (s = 0 ∨ s = 1) → lower (p.arc i s) ∈ markedPoints k n := by
          intro s hs
          obtain ⟨j, ⟨hj, hx⟩ | ⟨hj, -⟩⟩ := (p.ends (p.arc i s)).2
            ⟨i, by rcases hs with rfl | rfl <;> simp⟩
          · exact ⟨j, Or.inl ⟨hj, by rw [hx]; simp [lower]⟩⟩
          · omega
        rcases hi with rfl | rfl
        · exact key 0 (Or.inl rfl)
        · exact key 1 (Or.inr rfl)
      | right i =>
        simp only [Fin.append_right] at hi
        have key : ∀ s : ℝ, (s = 0 ∨ s = 1) → upper (q.arc i s) ∈ markedPoints k n := by
          intro s hs
          obtain ⟨j, ⟨hj, -⟩ | ⟨hj, hx⟩⟩ := (q.ends (q.arc i s)).2
            ⟨i, by rcases hs with rfl | rfl <;> simp⟩
          · omega
          · exact ⟨j, Or.inr ⟨hj, by rw [hx]; norm_num [upper]⟩⟩
        rcases hi with rfl | rfl
        · exact key 0 (Or.inl rfl)
        · exact key 1 (Or.inr rfl)
  vertical i := by
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨ε, hε, h⟩ := p.vertical i
      exact ⟨ε, hε, fun s hs => by simpa [lower] using h s hs⟩
    | right i =>
      obtain ⟨ε, hε, h⟩ := q.vertical i
      exact ⟨ε, hε, fun s hs => by simpa [upper] using h s hs⟩

/-- The picture of the stacked tangle is the composite of the two pictures. -/
theorem stack_image {k n : ℕ} (q : FlatTangleEmbedding k 0) (p : FlatTangleEmbedding 0 n) :
    (stack q p).image = comp q.image p.image := by
  have hA : (⋃ i, (stack q p).arc i '' Icc 0 1) =
      (⋃ i, (fun s => lower (p.arc i s)) '' Icc 0 1) ∪
        ⋃ i, (fun s => upper (q.arc i s)) '' Icc 0 1 := by
    rw [← iUnion_fin_append]
    refine iUnion_congr fun i => ?_
    induction i using Fin.addCases with
    | left i => simp [stack]
    | right i => simp [stack]
  have hL : (⋃ j, range ((stack q p).loop j)) =
      (⋃ j, range fun s => lower (p.loop j s)) ∪ ⋃ j, range fun s => upper (q.loop j s) := by
    rw [← iUnion_fin_append]
    refine iUnion_congr fun j => ?_
    induction j using Fin.addCases with
    | left j => simp [stack]
    | right j => simp [stack]
  rw [comp_eq_lower_union_upper, FlatTangleEmbedding.image, FlatTangleEmbedding.image,
    FlatTangleEmbedding.image, hA, hL, image_union, image_union, image_iUnion, image_iUnion,
    image_iUnion, image_iUnion]
  simp only [image_image, ← range_comp]
  ext x
  simp only [mem_union, Function.comp_def]
  tauto

/-- Closure under composition when nothing is glued: a flat `(k, 0)`-tangle stacked on a flat
`(0, n)`-tangle is a flat `(k, n)`-tangle. -/
theorem isFlatTangle_comp_of_zero {k n : ℕ} {a b : Set (ℝ × ℝ)} (ha : IsFlatTangle 0 n a)
    (hb : IsFlatTangle k 0 b) : IsFlatTangle k n (comp b a) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  exact ⟨stack q p, stack_image q p⟩

/-- The listed composite `b W(b)`: for a crossingless matching `b` of `2 n` points, that is a flat
`(n, 0)`-tangle, the picture `b W(b)` is a flat `(n, n)`-tangle. -/
theorem isFlatTangle_comp_flip {n : ℕ} {b : Set (ℝ × ℝ)} (hb : IsFlatTangle n 0 b) :
    IsFlatTangle n n (comp b (flip b)) :=
  isFlatTangle_comp_of_zero (FlatTangleFlipSanity.isFlatTangle_flip_iff.2 hb) hb

/-! ### The closure `W(a)a` of the cup is one circle -/

/-- A smooth turn: the identity on `[-1/4, 1/4]`, constant `1` from `1/2` on and constant `-1` up
to `-1/2`. -/
noncomputable def turn (c : ℝ) : ℝ :=
  c + smoothTransition (4 * c - 1) * (1 - c) + smoothTransition (-4 * c - 1) * (-1 - c)

theorem turn_of_ge {c : ℝ} (h : 1 / 2 ≤ c) : turn c = 1 := by
  rw [turn, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem turn_of_le {c : ℝ} (h : c ≤ -1 / 2) : turn c = -1 := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.one_of_one_le (by linarith)]
  ring

theorem turn_of_mem {c : ℝ} (h : c ∈ Icc (-1 / 4 : ℝ) (1 / 4)) : turn c = c := by
  rw [turn, smoothTransition.zero_of_nonpos (by linarith [h.2]),
    smoothTransition.zero_of_nonpos (by linarith [h.1])]
  ring

theorem turn_pos {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) : 0 < turn c := by
  rw [turn, smoothTransition.zero_of_nonpos (x := -4 * c - 1) (by linarith), zero_mul, add_zero]
  have := mul_nonneg (smoothTransition.nonneg (4 * c - 1)) (sub_nonneg.2 h1)
  linarith

theorem turn_neg {c : ℝ} (h0 : c < 0) (h1 : -1 ≤ c) : turn c < 0 := by
  rw [turn, smoothTransition.zero_of_nonpos (x := 4 * c - 1) (by linarith), zero_mul, add_zero]
  have := mul_nonneg (smoothTransition.nonneg (-4 * c - 1)) (show (0 : ℝ) ≤ c + 1 by linarith)
  nlinarith

theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  unfold turn
  exact (contDiff_id.add ((smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))).add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub contDiff_id))

theorem hasDerivAt_turn_zero : HasDerivAt turn 1 0 := by
  have h : turn =ᶠ[𝓝 0] id := by
    filter_upwards [Icc_mem_nhds (show (-1 / 4 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 4 by norm_num)] with c hc
    exact turn_of_mem hc
  exact (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq h

/-- The stadium: a smooth closed curve about `(3/2, 1/2)`, symmetric in the middle line, which
crosses the middle line vertically at `(1, 1/2)` and `(2, 1/2)`; run through once on each unit
interval, the lower half on `[1/2, 1]`. -/
noncomputable def stadium (s : ℝ) : ℝ × ℝ :=
  (3 / 2 + turn (cos (2 * π * s)) / 2, 1 / 2 + sin (2 * π * s) / 4)

theorem contDiff_stadium : ContDiff ℝ ∞ stadium := by
  have h1 : ContDiff ℝ ∞ fun s : ℝ => 2 * π * s := contDiff_const.mul contDiff_id
  exact (contDiff_const.add ((contDiff_turn.comp (contDiff_cos.comp h1)).div_const 2)).prodMk
    (contDiff_const.add ((contDiff_sin.comp h1).div_const 4))

theorem stadium_periodic : Function.Periodic stadium 1 := fun s => by
  simp only [stadium, mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]

/-- The stadium is symmetric in the middle line of the strip. -/
theorem stadium_neg (s : ℝ) : stadium (-s) = ((stadium s).1, 1 - (stadium s).2) := by
  simp only [stadium, mul_neg, cos_neg, sin_neg, Prod.mk.injEq, true_and]
  ring

theorem hasDerivAt_stadium_fst (s : ℝ) :
    HasDerivAt (fun s => (stadium s).1)
      (deriv turn (cos (2 * π * s)) * (-sin (2 * π * s) * (2 * π)) / 2) s := by
  have hd : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * π)
  have ht : HasDerivAt turn (deriv turn (cos (2 * π * s))) (cos (2 * π * s)) :=
    (contDiff_turn.differentiable (by simp)).differentiableAt.hasDerivAt
  exact ((ht.comp s hd.cos).div_const 2).const_add (3 / 2)

theorem hasDerivAt_stadium_snd (s : ℝ) :
    HasDerivAt (fun s => (stadium s).2) (cos (2 * π * s) * (2 * π) / 4) s := by
  have hd : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * π)
  exact (hd.sin.div_const 4).const_add (1 / 2)

/-- The stadium is regular: where it is horizontal it moves sideways at full speed. -/
theorem stadium_regular (s : ℝ) :
    deriv turn (cos (2 * π * s)) * (-sin (2 * π * s) * (2 * π)) / 2 ≠ 0 ∨
      cos (2 * π * s) * (2 * π) / 4 ≠ 0 := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  by_cases hc : cos (2 * π * s) = 0
  · left
    rw [hc, hasDerivAt_turn_zero.deriv]
    have hs : sin (2 * π * s) ≠ 0 := fun h0 => by
      have h := sin_sq_add_cos_sq (2 * π * s)
      rw [h0, hc] at h
      norm_num at h
    have : -sin (2 * π * s) * (2 * π) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hs) hp.ne'
    simpa using this
  · right
    exact div_ne_zero (mul_ne_zero hc hp.ne') (by norm_num)

/-- The stadium has no double point. -/
theorem stadium_inj {s s' : ℝ} (h : stadium s = stadium s') : ∃ k : ℤ, s' = s + k := by
  simp only [stadium, Prod.mk.injEq] at h
  have ht : turn (cos (2 * π * s)) = turn (cos (2 * π * s')) := by linarith [h.1]
  have hs : sin (2 * π * s) = sin (2 * π * s') := by linarith [h.2]
  have hsq : cos (2 * π * s) ^ 2 = cos (2 * π * s') ^ 2 := by
    have h1 := sin_sq_add_cos_sq (2 * π * s)
    have h2 := sin_sq_add_cos_sq (2 * π * s')
    rw [hs] at h1
    linarith
  have hc : cos (2 * π * s) = cos (2 * π * s') := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · exact h1
    · rcases lt_trichotomy (cos (2 * π * s')) 0 with h0 | h0 | h0
      · have h2 := turn_neg h0 (neg_one_le_cos _)
        have h3 := turn_pos (c := cos (2 * π * s)) (by linarith) (cos_le_one _)
        linarith
      · rw [h1, h0, neg_zero]
      · have h2 := turn_pos h0 (cos_le_one _)
        have h3 := turn_neg (c := cos (2 * π * s)) (by linarith) (neg_one_le_cos _)
        linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have h0 : (2 * π) * (s - s' - k) = 0 := by linear_combination hk
  have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
  refine ⟨-k, ?_⟩
  push_cast
  linarith

/-- The stadium as a parametrised flat `(0, 0)`-tangle: no arc, one circle. -/
noncomputable def stadiumEmbedding : FlatTangleEmbedding 0 0 where
  nA := 0
  nL := 1
  arc i := i.elim0
  loop _ := stadium
  smooth_arc i := i.elim0
  smooth_loop _ := contDiff_stadium
  periodic _ := stadium_periodic
  immersion_arc i := i.elim0
  immersion_loop _ s := by
    rw [(hasDerivAt_stadium_fst s).deriv, (hasDerivAt_stadium_snd s).deriv]
    exact stadium_regular s
  arc_inj i := i.elim0
  loop_inj j j' s s' h := ⟨Subsingleton.elim _ _, stadium_inj h⟩
  arc_ne_loop i := i.elim0
  arc_mem i := i.elim0
  loop_mem _ s := by
    simp only [stadium, mem_Ioo]
    constructor <;> linarith [neg_one_le_sin (2 * π * s), sin_le_one (2 * π * s)]
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, -⟩ | ⟨hk, -⟩⟩ <;> omega
    · rintro ⟨i, -⟩
      exact i.elim0
  vertical i := i.elim0

theorem stadiumEmbedding_image : stadiumEmbedding.image = range stadium := by
  refine Subset.antisymm ?_ fun x hx => mem_union_right _ (mem_iUnion.2 ⟨(0 : Fin 1), hx⟩)
  rintro x (hx | hx)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  · obtain ⟨_, hx⟩ := mem_iUnion.1 hx
    exact hx

/-- The cup: the lower half of the stadium, stretched to the height of the strip. It runs from
`(1, 1)` down to `(3/2, 1/2)` and up to `(2, 1)` and leaves both ends vertically. -/
noncomputable def cupArc (s : ℝ) : ℝ × ℝ :=
  ((stadium ((s + 1) / 2)).1, 2 * (stadium ((s + 1) / 2)).2)

theorem cupArc_fst (s : ℝ) : (cupArc s).1 = 3 / 2 + turn (-cos (π * s)) / 2 := by
  have e : 2 * π * ((s + 1) / 2) = π * s + π := by ring
  simp only [cupArc, stadium, e, cos_add_pi]

theorem cupArc_snd (s : ℝ) : (cupArc s).2 = 1 - sin (π * s) / 2 := by
  have e : 2 * π * ((s + 1) / 2) = π * s + π := by ring
  simp only [cupArc, stadium, e, sin_add_pi]
  ring

theorem cupArc_zero : cupArc 0 = ((1 : ℝ), (1 : ℝ)) := by
  refine Prod.ext ?_ ?_
  · rw [cupArc_fst, mul_zero, cos_zero, turn_of_le (by norm_num)]
    norm_num
  · rw [cupArc_snd, mul_zero, sin_zero]
    norm_num

theorem cupArc_one : cupArc 1 = ((2 : ℝ), (1 : ℝ)) := by
  refine Prod.ext ?_ ?_
  · rw [cupArc_fst, mul_one, cos_pi, neg_neg, turn_of_ge (by norm_num)]
    norm_num
  · rw [cupArc_snd, mul_one, sin_pi]
    norm_num

theorem half_le_cos_pi_mul {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3)) : 1 / 2 ≤ cos (π * s) := by
  rw [← cos_pi_div_three]
  refine cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1) ?_ ?_
  · linarith [pi_pos]
  · have := mul_le_mul_of_nonneg_left hs.2 pi_pos.le
    linarith

/-- The cup as a parametrised flat `(1, 0)`-tangle: one arc, no circle, both ends on the top
line. -/
noncomputable def cupEmbedding : FlatTangleEmbedding 1 0 where
  nA := 1
  nL := 0
  arc _ := cupArc
  loop j := j.elim0
  smooth_arc _ := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (s + 1) / 2 :=
      (contDiff_id.add contDiff_const).div_const 2
    have h2 : ContDiff ℝ ∞ fun s : ℝ => stadium ((s + 1) / 2) :=
      contDiff_stadium.comp h1
    exact (contDiff_fst.comp h2).prodMk (contDiff_const.mul (contDiff_snd.comp h2))
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := by
    have hd : HasDerivAt (fun s : ℝ => (s + 1) / 2) (1 / 2) s := by
      simpa using ((hasDerivAt_id' s).add_const (1 : ℝ)).div_const 2
    have h1 := (hasDerivAt_stadium_fst ((s + 1) / 2)).comp s hd
    have h2 := ((hasDerivAt_stadium_snd ((s + 1) / 2)).comp s hd).const_mul (2 : ℝ)
    have e1 : deriv (fun s => (cupArc s).1) s = _ := h1.deriv
    have e2 : deriv (fun s => (cupArc s).2) s = _ := h2.deriv
    rw [e1, e2]
    rcases stadium_regular ((s + 1) / 2) with h | h
    · exact Or.inl (mul_ne_zero h (by norm_num))
    · exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero h (by norm_num)))
  immersion_loop j := j.elim0
  arc_inj i i' s hs s' hs' h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have h1 : (cupArc s).1 = (cupArc s').1 := by rw [h]
    have h2 : (cupArc s).2 = (cupArc s').2 := by rw [h]
    have h3 : stadium ((s + 1) / 2) = stadium ((s' + 1) / 2) :=
      Prod.ext h1 (by
        have h4 : 2 * (stadium ((s + 1) / 2)).2 = 2 * (stadium ((s' + 1) / 2)).2 := h2
        linarith)
    obtain ⟨k, hk⟩ := stadium_inj h3
    have hk0 : k = 0 := by
      have h5 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [hk0] at hk
    push_cast at hk
    linarith
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  loop_mem j := j.elim0
  arc_mem _ s hs := by
    rw [cupArc_snd]
    have h1 : 0 < sin (π * s) :=
      sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hs.1) (by nlinarith [pi_pos, hs.2])
    constructor <;> linarith [sin_le_one (π * s)]
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, -⟩ | ⟨hk, rfl⟩⟩
      · omega
      · have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl
        · exact ⟨0, Or.inl (by rw [cupArc_zero]; norm_num)⟩
        · exact ⟨0, Or.inr (by rw [cupArc_one]; norm_num)⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨0, Or.inr ⟨by norm_num, by rw [cupArc_zero]; norm_num⟩⟩
      · exact ⟨1, Or.inr ⟨by norm_num, by rw [cupArc_one]; norm_num⟩⟩
  vertical _ := by
    refine ⟨1 / 3, by norm_num, fun s hs => ⟨?_, ?_⟩⟩
    · rw [cupArc_fst, cupArc_zero, turn_of_le (by linarith [half_le_cos_pi_mul hs])]
      norm_num
    · have e : cos (π * (1 - s)) = -cos (π * s) := by
        rw [mul_sub, mul_one, cos_pi_sub]
      rw [cupArc_fst, cupArc_one, e, neg_neg, turn_of_ge (half_le_cos_pi_mul hs)]
      norm_num

/-- The picture of the cup. -/
def cupPicture : Set (ℝ × ℝ) := cupArc '' Icc 0 1

theorem cupEmbedding_image : cupEmbedding.image = cupPicture := by
  have h : (⋃ j : Fin cupEmbedding.nL, range (cupEmbedding.loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  rw [FlatTangleEmbedding.image, h, union_empty]
  exact (iUnion_const _ : (⋃ _ : Fin 1, cupArc '' Icc 0 1) = cupArc '' Icc 0 1)

/-- Example: the cup, the crossingless matching of two points, is a flat `(1, 0)`-tangle. -/
theorem isFlatTangle_cupPicture : IsFlatTangle 1 0 cupPicture :=
  ⟨cupEmbedding, cupEmbedding_image⟩

/-- Value: the bottom of the cup is the point `(3/2, 1/2)`. -/
theorem bottom_mem_cupPicture : ((3 / 2 : ℝ), (1 / 2 : ℝ)) ∈ cupPicture := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Prod.ext ?_ ?_⟩
  · have e : π * (1 / 2) = π / 2 := by ring
    rw [cupArc_fst, e, cos_pi_div_two, neg_zero, turn_of_mem ⟨by norm_num, by norm_num⟩]
    norm_num
  · have e : π * (1 / 2) = π / 2 := by ring
    rw [cupArc_snd, e, sin_pi_div_two]
    norm_num


/-- The lower compression of the cup is the lower half of the stadium. -/
theorem lower_cupArc (s : ℝ) : lower (cupArc s) = stadium ((s + 1) / 2) :=
  Prod.ext rfl (by simp [lower, cupArc])

/-- The upper compression of the flipped cup is the upper half of the stadium. -/
theorem upper_flip_cupArc (s : ℝ) :
    upper ((cupArc s).1, 1 - (cupArc s).2) = stadium ((1 - s) / 2) := by
  have e : (1 - s) / 2 = -((s + 1) / 2) + 1 := by ring
  rw [e, stadium_periodic, stadium_neg]
  refine Prod.ext rfl ?_
  simp only [upper, cupArc]
  ring

theorem range_stadium : range stadium = stadium '' Icc 0 1 := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  refine ⟨s - ⌊s⌋, ⟨sub_nonneg.2 (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩, ?_⟩
  simpa using stadium_periodic.sub_int_mul_eq (x := s) ⌊s⌋

/-- The listed closure `W(a)a` of the cup `a`, the crossingless matching of two points: the cap
`W(a)` stacked on the cup is the stadium. -/
theorem comp_flip_cupPicture : comp (flip cupPicture) cupPicture = range stadium := by
  rw [comp_eq_lower_union_upper, range_stadium]
  ext x
  constructor
  · rintro (⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, (lower_cupArc s).symm⟩
    · exact ⟨(1 - s) / 2, ⟨by linarith [hs.2], by linarith [hs.1]⟩, (upper_flip_cupArc s).symm⟩
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t (1 / 2) with h | h
    · refine Or.inr ⟨_, ⟨cupArc (1 - 2 * t), ⟨1 - 2 * t, ⟨by linarith, by linarith [ht.1]⟩, rfl⟩,
        rfl⟩, ?_⟩
      rw [upper_flip_cupArc]
      congr 1
      ring
    · refine Or.inl ⟨cupArc (2 * t - 1), ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, ?_⟩
      rw [lower_cupArc]
      congr 1
      ring

/-- The closure `W(a)a` of the cup is a flat `(0, 0)`-tangle made of one circle and no arc: the
two ends of the cup are glued to the two ends of the cap. -/
theorem exists_one_circle_comp_flip_cupPicture :
    ∃ p : FlatTangleEmbedding 0 0,
      p.image = comp (flip cupPicture) cupPicture ∧ p.toMaps.1 = (0, 1) :=
  ⟨stadiumEmbedding, by rw [comp_flip_cupPicture, stadiumEmbedding_image], rfl⟩

/-- Example of a composition with gluing: the closure `W(a)a` of the cup is a flat
`(0, 0)`-tangle. -/
theorem isFlatTangle_comp_flip_cupPicture :
    IsFlatTangle 0 0 (comp (flip cupPicture) cupPicture) :=
  ⟨stadiumEmbedding, by rw [comp_flip_cupPicture, stadiumEmbedding_image]⟩

/-- The cup is circle-free, and so is its flip, the cap. -/
theorem isCircleFree_cupPicture : HasNoCircles cupPicture := by
  rw [← cupEmbedding_image, isCircleFree_image_iff_nL_eq_zero]
  rfl

/-- Gluing makes circles: the cup and the cap are circle-free, their composite `W(a)a` is not. -/
theorem not_isCircleFree_comp_flip_cupPicture :
    ¬ HasNoCircles (comp (flip cupPicture) cupPicture) := fun h => by
  rw [comp_flip_cupPicture, ← stadiumEmbedding_image, isCircleFree_image_iff_nL_eq_zero] at h
  exact one_ne_zero h

/-- Without gluing no circle appears: if a flat `(0, n)`-tangle `a` and a flat `(k, 0)`-tangle `b`
are circle-free, so is `ba`. -/
theorem isCircleFree_comp_of_zero {k n : ℕ} {a b : Set (ℝ × ℝ)} (ha : IsFlatTangle 0 n a)
    (hb : IsFlatTangle k 0 b) (ha' : HasNoCircles a) (hb' : HasNoCircles b) :
    HasNoCircles (comp b a) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  rw [isCircleFree_image_iff_nL_eq_zero] at ha' hb'
  rw [← stack_image, isCircleFree_image_iff_nL_eq_zero]
  show p.nL + q.nL = 0
  rw [ha', hb']

/-- The listed composite `a W(a)` of the cup: the cup stacked on the cap is a flat
`(1, 1)`-tangle. -/
theorem isFlatTangle_comp_cupPicture_flip :
    IsFlatTangle 1 1 (comp cupPicture (flip cupPicture)) :=
  isFlatTangle_comp_flip isFlatTangle_cupPicture

/-- The composite `a W(a)` of the cup has no circle. -/
theorem isCircleFree_comp_cupPicture_flip : HasNoCircles (comp cupPicture (flip cupPicture)) :=
  isCircleFree_comp_of_zero (FlatTangleFlipSanity.isFlatTangle_flip_iff.2 isFlatTangle_cupPicture)
    isFlatTangle_cupPicture
    ((FlatTangleEmbeddingSanity.isCircleFree_flip_iff isFlatTangle_cupPicture).2
      isCircleFree_cupPicture)
    isCircleFree_cupPicture

/-- Order matters: `W(a)a` is a circle, `a W(a)` is a pair of arcs with four ends. -/
theorem comp_flip_cupPicture_ne :
    comp (flip cupPicture) cupPicture ≠ comp cupPicture (flip cupPicture) := fun h => by
  have h1 := isFlatTangle_comp_flip_cupPicture
  rw [h] at h1
  have := FlatTangleEmbeddingSanity.eq_of_isFlatTangle h1 isFlatTangle_comp_cupPicture_flip
  omega

/-- Two round circles stacked: a composite of flat `(0, 0)`-tangles is a flat `(0, 0)`-tangle. -/
theorem isFlatTangle_comp_circles (c c' : ℝ) :
    IsFlatTangle 0 0 (comp (range (FlatTangleSpaceSanity.circleLoop c'))
      (range (FlatTangleSpaceSanity.circleLoop c))) :=
  isFlatTangle_comp_of_zero (FlatTangleEmbeddingSanity.isFlatTangle_range_circleLoop c)
    (FlatTangleEmbeddingSanity.isFlatTangle_range_circleLoop c')

/-! ### Closure with gluing, in general -/

/-- Closure under composition: a flat `(k, m)`-tangle `b` stacked on a flat `(m, n)`-tangle `a`
is a flat `(k, n)`-tangle.  The `2 m` ends of `a` and the `2 m` ends of `b` on the middle line
are glued, and the arcs through them become arcs and circles of `ba`. -/
theorem isFlatTangle_comp {k m n : ℕ} {a b : Set (ℝ × ℝ)} (hb : IsFlatTangle k m b)
    (ha : IsFlatTangle m n a) : IsFlatTangle k n (comp b a) :=
  FlatTangle.isFlatTangle_comp hb ha

/-- The composition of the spaces of flat tangles: stacking gives maps
`B̂ᵏₘ × B̂ᵐₙ → B̂ᵏₙ` for all `k`, `m`, `n`, whose underlying pictures are the stacked
pictures. -/
theorem exists_comp :
    ∃ c : ∀ k m n : ℕ, FlatTangle k m → FlatTangle m n → FlatTangle k n,
      ∀ k m n b a, (c k m n b a).carrier = comp b.carrier a.carrier :=
  ⟨fun _ _ _ b a => ⟨comp b.carrier a.carrier, isFlatTangle_comp b.isFlatTangle a.isFlatTangle⟩,
    fun _ _ _ _ _ => rfl⟩

/-- The listed composite `W(b)a`: for crossingless matchings `a` and `b` of `2 n` points, that
is flat `(n, 0)`-tangles, the picture `W(b)a` is a flat `(0, 0)`-tangle, a union of circles. -/
theorem isFlatTangle_comp_flip_of_isFlatTangle {n : ℕ} {a b : Set (ℝ × ℝ)}
    (ha : IsFlatTangle n 0 a) (hb : IsFlatTangle n 0 b) : IsFlatTangle 0 0 (comp (flip b) a) :=
  isFlatTangle_comp (FlatTangleFlipSanity.isFlatTangle_flip_iff.2 hb) ha

/-- The composite of three flat tangles, in either bracketing, is a flat tangle. -/
theorem isFlatTangle_comp_comp {j k m n : ℕ} {a b c : Set (ℝ × ℝ)} (hc : IsFlatTangle j k c)
    (hb : IsFlatTangle k m b) (ha : IsFlatTangle m n a) :
    IsFlatTangle j n (comp (comp c b) a) ∧ IsFlatTangle j n (comp c (comp b a)) :=
  ⟨isFlatTangle_comp (isFlatTangle_comp hc hb) ha, isFlatTangle_comp hc (isFlatTangle_comp hb ha)⟩

/-- The flip reverses the order of a composition: `W(ba) = W(a) W(b)`. -/
theorem flip_comp (b a : Set (ℝ × ℝ)) : flip (comp b a) = comp (flip a) (flip b) := by
  have h1 : ∀ T : Set (ℝ × ℝ), flip (lower '' T) = upper '' flip T := fun T => by
    show (fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' (lower '' T) =
      upper '' ((fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' T)
    rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    simp only [lower, upper]
    exact Prod.ext rfl (by ring)
  have h2 : ∀ T : Set (ℝ × ℝ), flip (upper '' T) = lower '' flip T := fun T => by
    show (fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' (upper '' T) =
      lower '' ((fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' T)
    rw [image_image, image_image]
    refine image_congr fun x _ => ?_
    simp only [lower, upper]
    exact Prod.ext rfl (by ring)
  rw [comp_eq_lower_union_upper, comp_eq_lower_union_upper]
  show (fun x : ℝ × ℝ => (x.1, 1 - x.2)) '' (lower '' a ∪ upper '' b) = _
  rw [image_union]
  change flip (lower '' a) ∪ flip (upper '' b) = _
  rw [h1, h2, union_comm]

end FlatTangleCompSanity

/-!
# Tests for the removal of circles

`FlatTangle.discardCircles` keeps the points of a picture whose connected component, taken in the
picture, meets one of the two boundary lines.

* For a parametrised flat tangle the arcs are kept and the circles are dropped
  (`removeCircles_image_eq_iUnion_arc`); the result is again a flat `(m, n)`-tangle, without
  circles and with the same ends (`isFlatTangle_removeCircles`, `removeCircles_inter_boundary`),
  and removing twice removes nothing more (`removeCircles_removeCircles`).
* Values: a round circle and the closure `W(a)a` of the cup are removed entirely; the cap, the
  cup (whose ends lie on the top line only) and the vertical tangles are left as they are.
* A picture with an arc and a circle: a round circle stacked on the cap is a flat
  `(0, 1)`-tangle; only the cap is kept (`removeCircles_comp_circle_capPicture`), so the picture
  does change (`removeCircles_comp_circle_capPicture_ne`).
* Without gluing, removing circles commutes with stacking (`removeCircles_comp_of_zero`).
-/

namespace FlatTangleRemoveCirclesSanity

open Set FlatTangle
open FlatTangleSpaceSanity FlatTangleEmbeddingSanity FlatTangleCompSanity

/-- Nothing is added: the picture without its circles is a part of the picture. -/
theorem removeCircles_subset (T : Set (ℝ × ℝ)) : discardCircles T ⊆ T := fun _ h => h.1

/-- For a parametrised flat tangle, removing the circles leaves exactly the union of its arcs. -/
theorem removeCircles_image_eq_iUnion_arc {m n : ℕ} (p : FlatTangleEmbedding m n) :
    discardCircles p.image = ⋃ i, p.arc i '' Icc 0 1 :=
  removeCircles_image p

/-- Value: a round circle is removed entirely; what is left is the empty flat `(0, 0)`-tangle. -/
theorem removeCircles_range_circleLoop (c : ℝ) : discardCircles (range (circleLoop c)) = ∅ := by
  rw [← circleEmbedding_image, removeCircles_image]
  exact iUnion_eq_empty.2 fun i => i.elim0

/-- Value: the cap, an arc with both ends on the bottom line, is left as it is. -/
theorem removeCircles_capPicture : discardCircles capPicture = capPicture :=
  isCircleFree_capPicture

/-- Value: the cup, an arc with both ends on the top line and no point on the bottom line, is
left as it is: a component that reaches either boundary line is kept. -/
theorem removeCircles_cupPicture : discardCircles cupPicture = cupPicture :=
  isCircleFree_cupPicture

/-- Value: the vertical tangles are left as they are. -/
theorem removeCircles_vert (n : ℕ) : discardCircles (vert n) = vert n :=
  FlatTangleSanity.isCircleFree_vert n

/-- Value: the closure `W(a)a` of the cup is one circle, so nothing of it is left. -/
theorem removeCircles_comp_flip_cupPicture :
    discardCircles (comp (flip cupPicture) cupPicture) = ∅ := by
  rw [comp_flip_cupPicture, ← stadiumEmbedding_image, removeCircles_image]
  exact iUnion_eq_empty.2 fun i => i.elim0

/-- Without gluing, removing circles commutes with stacking: for a flat `(0, n)`-tangle `a` and a
flat `(k, 0)`-tangle `b`, the picture `ba` without its circles is `b` without its circles stacked
on `a` without its circles. -/
theorem removeCircles_comp_of_zero {k n : ℕ} {a b : Set (ℝ × ℝ)} (ha : IsFlatTangle 0 n a)
    (hb : IsFlatTangle k 0 b) :
    discardCircles (comp b a) = comp (discardCircles b) (discardCircles a) := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have hA : (⋃ i, (stack q p).arc i '' Icc 0 1) =
      (⋃ i, (fun s => lower (p.arc i s)) '' Icc 0 1) ∪
        ⋃ i, (fun s => upper (q.arc i s)) '' Icc 0 1 := by
    rw [← iUnion_fin_append]
    refine iUnion_congr fun i => ?_
    induction i using Fin.addCases with
    | left i => simp [stack]
    | right i => simp [stack]
  rw [← stack_image, removeCircles_image, removeCircles_image, removeCircles_image, hA,
    comp_eq_lower_union_upper, image_iUnion, image_iUnion]
  simp only [image_image]

/-- Value, for a picture with an arc and a circle: a round circle stacked on the cap is a flat
`(0, 1)`-tangle, and without its circles it is the cap alone, in the lower half of the strip. -/
theorem removeCircles_comp_circle_capPicture (c : ℝ) :
    discardCircles (comp (range (circleLoop c)) capPicture) = comp ∅ capPicture := by
  rw [removeCircles_comp_of_zero isFlatTangle_capPicture (isFlatTangle_range_circleLoop c),
    removeCircles_range_circleLoop, removeCircles_capPicture]

/-- The picture of the last test is a flat `(0, 1)`-tangle, and removing its circle changes it:
the circle in the upper half of the strip is gone. -/
theorem removeCircles_comp_circle_capPicture_ne (c : ℝ) :
    IsFlatTangle 0 1 (comp (range (circleLoop c)) capPicture) ∧
      discardCircles (comp (range (circleLoop c)) capPicture) ≠
        comp (range (circleLoop c)) capPicture := by
  refine ⟨isFlatTangle_comp_of_zero isFlatTangle_capPicture (isFlatTangle_range_circleLoop c),
    fun h => ?_⟩
  rw [← capEmbedding_image, ← circleEmbedding_image, ← stack_image] at h
  exact one_ne_zero ((isCircleFree_image_iff_nL_eq_zero _).1 h)

/-- Removing the circles of a flat `(m, n)`-tangle gives a flat `(m, n)`-tangle without
circles. -/
theorem isFlatTangle_removeCircles {m n : ℕ} {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T) :
    IsFlatTangle m n (discardCircles T) ∧ HasNoCircles (discardCircles T) :=
  FlatTangle.isFlatTangle_removeCircles h

/-- Removing the circles a second time removes nothing more. -/
theorem removeCircles_removeCircles {m n : ℕ} {T : Set (ℝ × ℝ)} (h : IsFlatTangle m n T) :
    discardCircles (discardCircles T) = discardCircles T :=
  (FlatTangle.isFlatTangle_removeCircles h).2

/-- The ends are kept: a picture and the picture without its circles meet the two boundary lines
in the same points. -/
theorem removeCircles_inter_boundary (T : Set (ℝ × ℝ)) :
    discardCircles T ∩ {x | x.2 = 0 ∨ x.2 = 1} = T ∩ {x | x.2 = 0 ∨ x.2 = 1} :=
  Subset.antisymm (fun _ hx => ⟨hx.1.1, hx.2⟩)
    fun x hx => ⟨⟨hx.1, x, mem_connectedComponentIn hx.1, hx.2⟩, hx.2⟩

end FlatTangleRemoveCirclesSanity

/-!
# A flat `(2, 1)`-tangle

An example with different numbers of ends on the two lines, with the ends of the flat
`(2, 1)`-tangle drawn in Figure 4 of the source: two on the bottom line, over `1` and `2`, and four
on the top line, over `1`, `2`, `3` and `4`. It consists of the two straight strands of `Vert₂` and
the cup moved two units to the right.

* It is a flat `(2, 1)`-tangle, a point of the space of flat `(2, 1)`-tangles, and no flat
  `(1, 2)`-tangle; its flip is one (`isFlatTangle_throughCupPicture`,
  `not_isFlatTangle_one_two_throughCupPicture`, `isFlatTangle_flip_throughCupPicture`).
* Values: its ends on the bottom and on the top line (`throughCupPicture_inter_bottom`,
  `throughCupPicture_inter_top`); its three arc maps and their ends
  (`toMaps_throughCupEmbedding`).
-/

namespace FlatTangleThroughCupSanity

open Set FlatTangle Real
open FlatTangleSanity FlatTangleSpaceSanity FlatTangleEmbeddingSanity FlatTangleCompSanity
open scoped ContDiff

/-- The smooth turn never goes below `-1`. -/
theorem neg_one_le_turn {c : ℝ} (h0 : -1 ≤ c) (h1 : c ≤ 1) : -1 ≤ turn c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [turn, smoothTransition.zero_of_nonpos (x := 4 * c - 1) (by linarith), zero_mul, add_zero]
    have h2 := smoothTransition.le_one (-4 * c - 1)
    nlinarith
  · rw [turn_of_mem ⟨by norm_num, by norm_num⟩]
    norm_num
  · linarith [turn_pos h h1]

/-- The cup lies to the right of the line `x = 1`. -/
theorem one_le_cupArc_fst (s : ℝ) : 1 ≤ (cupArc s).1 := by
  rw [cupArc_fst]
  have := neg_one_le_turn (c := -cos (π * s)) (by linarith [cos_le_one (π * s)])
    (by linarith [neg_one_le_cos (π * s)])
  linarith

/-- Three arcs: the straight strands over `1` and `2`, and the cup moved two units to the right,
which joins the top points `(3, 1)` and `(4, 1)`. -/
noncomputable def throughCupArc : Fin 3 → ℝ → ℝ × ℝ
  | 0 => fun s => (1, s)
  | 1 => fun s => (2, s)
  | 2 => fun s => ((cupArc s).1 + 2, (cupArc s).2)

theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- A flat `(2, 1)`-tangle with the ends of Figure 4 of the source, two on the bottom line and
four on the top line: two straight strands and one arc with both ends on the top line; no
circle. -/
noncomputable def throughCupEmbedding : FlatTangleEmbedding 2 1 where
  nA := 3
  nL := 0
  arc := throughCupArc
  loop j := j.elim0
  smooth_arc i := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact contDiff_const.prodMk contDiff_id
    · exact contDiff_const.prodMk contDiff_id
    · have h : ContDiff ℝ ∞ cupArc := cupEmbedding.smooth_arc (0 : Fin 1)
      exact ((contDiff_fst.comp h).add contDiff_const).prodMk (contDiff_snd.comp h)
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc i s hs := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · right
      show deriv (fun s : ℝ => s) s ≠ 0
      simp
    · right
      show deriv (fun s : ℝ => s) s ≠ 0
      simp
    · have h : deriv (fun s => (cupArc s).1) s ≠ 0 ∨ deriv (fun s => (cupArc s).2) s ≠ 0 :=
        cupEmbedding.immersion_arc (0 : Fin 1) s hs
      show deriv (fun s => (cupArc s).1 + 2) s ≠ 0 ∨ deriv (fun s => (cupArc s).2) s ≠ 0
      rwa [deriv_add_const]
  immersion_loop j := j.elim0
  arc_inj i i' s hs s' hs' h := by
    rcases fin_three_cases i with rfl | rfl | rfl <;>
      rcases fin_three_cases i' with rfl | rfl | rfl
    · exact ⟨rfl, congrArg Prod.snd h⟩
    · exact absurd (congrArg Prod.fst h) (by norm_num [throughCupArc])
    · have h1 : (1 : ℝ) = (cupArc s').1 + 2 := congrArg Prod.fst h
      linarith [one_le_cupArc_fst s']
    · exact absurd (congrArg Prod.fst h) (by norm_num [throughCupArc])
    · exact ⟨rfl, congrArg Prod.snd h⟩
    · have h1 : (2 : ℝ) = (cupArc s').1 + 2 := congrArg Prod.fst h
      linarith [one_le_cupArc_fst s']
    · have h1 : (cupArc s).1 + 2 = (1 : ℝ) := congrArg Prod.fst h
      linarith [one_le_cupArc_fst s]
    · have h1 : (cupArc s).1 + 2 = (2 : ℝ) := congrArg Prod.fst h
      linarith [one_le_cupArc_fst s]
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change (cupArc s).1 + 2 = (cupArc s').1 + 2 at h1
      change (cupArc s).2 = (cupArc s').2 at h2
      exact ⟨rfl, (cupEmbedding.arc_inj (0 : Fin 1) (0 : Fin 1) s hs s' hs'
        (Prod.ext (add_right_cancel h1) h2)).2⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem i s hs := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact hs
    · exact hs
    · exact cupEmbedding.arc_mem (0 : Fin 1) s hs
  loop_mem j := j.elim0
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl
        · exact ⟨0, Or.inl (by simp [throughCupArc])⟩
        · exact ⟨1, Or.inl (by norm_num [throughCupArc])⟩
      · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk' with rfl | rfl | rfl | rfl
        · exact ⟨0, Or.inr (by simp [throughCupArc])⟩
        · exact ⟨1, Or.inr (by norm_num [throughCupArc])⟩
        · exact ⟨2, Or.inl (by norm_num [throughCupArc, cupArc_zero])⟩
        · exact ⟨2, Or.inr (by norm_num [throughCupArc, cupArc_one])⟩
    · rintro ⟨i, rfl | rfl⟩
      · rcases fin_three_cases i with rfl | rfl | rfl
        · exact ⟨0, Or.inl ⟨by norm_num, by simp [throughCupArc]⟩⟩
        · exact ⟨1, Or.inl ⟨by norm_num, by norm_num [throughCupArc]⟩⟩
        · exact ⟨2, Or.inr ⟨by norm_num, by norm_num [throughCupArc, cupArc_zero]⟩⟩
      · rcases fin_three_cases i with rfl | rfl | rfl
        · exact ⟨0, Or.inr ⟨by norm_num, by simp [throughCupArc]⟩⟩
        · exact ⟨1, Or.inr ⟨by norm_num, by norm_num [throughCupArc]⟩⟩
        · exact ⟨3, Or.inr ⟨by norm_num, by norm_num [throughCupArc, cupArc_one]⟩⟩
  vertical i := by
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact ⟨1, one_pos, fun s _ => ⟨rfl, rfl⟩⟩
    · exact ⟨1, one_pos, fun s _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨ε, hε, h⟩ := cupEmbedding.vertical (0 : Fin 1)
      exact ⟨ε, hε, fun s hs =>
        ⟨congrArg (· + 2) (h s hs).1, congrArg (· + 2) (h s hs).2⟩⟩

/-- Its picture: the two strands of `Vert₂` and the picture of the cup moved two units to the
right. -/
def throughCupPicture : Set (ℝ × ℝ) :=
  vert 1 ∪ (fun x : ℝ × ℝ => (x.1 + 2, x.2)) '' cupPicture

theorem throughCupEmbedding_image : throughCupEmbedding.image = throughCupPicture := by
  have hl : (⋃ j : Fin throughCupEmbedding.nL, range (throughCupEmbedding.loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  rw [FlatTangleEmbedding.image, hl, union_empty]
  ext x
  simp only [mem_iUnion, throughCupPicture, mem_union, mem_vert_iff]
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    rcases fin_three_cases i with rfl | rfl | rfl
    · exact Or.inl
        ⟨0, by norm_num, show (1 : ℝ) = ((0 : ℕ) : ℝ) + 1 by norm_num, hs.1, hs.2⟩
    · exact Or.inl
        ⟨1, by norm_num, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, hs.1, hs.2⟩
    · exact Or.inr ⟨cupArc s, ⟨s, hs, rfl⟩, rfl⟩
  · rintro (⟨k, hk, h1, h0, h2⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact ⟨(0 : Fin 3), x.2, ⟨h0, h2⟩,
          Prod.ext (show (1 : ℝ) = x.1 by rw [h1]; norm_num) rfl⟩
      · exact ⟨(1 : Fin 3), x.2, ⟨h0, h2⟩,
          Prod.ext (show (2 : ℝ) = x.1 by rw [h1]; norm_num) rfl⟩
    · exact ⟨(2 : Fin 3), s, hs, rfl⟩

/-- Example with different numbers of ends on the two lines: the two strands with the cup beside
them are a flat `(2, 1)`-tangle. -/
theorem isFlatTangle_throughCupPicture : IsFlatTangle 2 1 throughCupPicture :=
  ⟨throughCupEmbedding, throughCupEmbedding_image⟩

/-- It is a point of the space of flat `(2, 1)`-tangles. -/
theorem exists_carrier_eq_throughCupPicture :
    ∃ T : FlatTangle 2 1, T.carrier = throughCupPicture :=
  ⟨⟨_, isFlatTangle_throughCupPicture⟩, rfl⟩

/-- Value: it meets the bottom line in the two points over `1` and `2`. -/
theorem throughCupPicture_inter_bottom :
    throughCupPicture ∩ {x | x.2 = 0} = {((1 : ℝ), (0 : ℝ)), ((2 : ℝ), (0 : ℝ))} := by
  ext x
  constructor
  · rintro ⟨hx, h0⟩
    have hm : x ∈ markedPoints 2 1 := by
      rw [← image_inter_boundary throughCupEmbedding, throughCupEmbedding_image]
      exact ⟨hx, Or.inl h0⟩
    obtain ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := hm
    · have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    · exact absurd h0 one_ne_zero
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ((mem_vert_iff 1 _).2
        ⟨0, by norm_num, by norm_num, le_rfl, zero_le_one⟩), rfl⟩
    · exact ⟨Or.inl ((mem_vert_iff 1 _).2
        ⟨1, by norm_num, by norm_num, le_rfl, zero_le_one⟩), rfl⟩

/-- Value: it meets the top line in the four points over `1`, `2`, `3` and `4`. -/
theorem throughCupPicture_inter_top :
    throughCupPicture ∩ {x | x.2 = 1} =
      {((1 : ℝ), (1 : ℝ)), ((2 : ℝ), (1 : ℝ)), ((3 : ℝ), (1 : ℝ)),
        ((4 : ℝ), (1 : ℝ))} := by
  ext x
  constructor
  · rintro ⟨hx, h1⟩
    have hm : x ∈ markedPoints 2 1 := by
      rw [← image_inter_boundary throughCupEmbedding, throughCupEmbedding_image]
      exact ⟨hx, Or.inr h1⟩
    obtain ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := hm
    · exact absurd h1 zero_ne_one
    · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (Or.inl (by norm_num))
      · exact Or.inr (Or.inr (Or.inl (by norm_num)))
      · exact Or.inr (Or.inr (Or.inr (by norm_num)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl ((mem_vert_iff 1 _).2
        ⟨0, by norm_num, by norm_num, zero_le_one, le_rfl⟩), rfl⟩
    · exact ⟨Or.inl ((mem_vert_iff 1 _).2
        ⟨1, by norm_num, by norm_num, zero_le_one, le_rfl⟩), rfl⟩
    · exact ⟨Or.inr ⟨cupArc 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        by rw [cupArc_zero]; norm_num⟩, rfl⟩
    · exact ⟨Or.inr ⟨cupArc 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
        by rw [cupArc_one]; norm_num⟩, rfl⟩

/-- The two lines are not interchangeable: with two ends below and four above, the picture is no
flat `(1, 2)`-tangle. -/
theorem not_isFlatTangle_one_two_throughCupPicture : ¬ IsFlatTangle 1 2 throughCupPicture :=
  fun h => by
    have := eq_of_isFlatTangle isFlatTangle_throughCupPicture h
    omega

/-- Its flip, with four ends below and two above, is a flat `(1, 2)`-tangle. -/
theorem isFlatTangle_flip_throughCupPicture : IsFlatTangle 1 2 (flip throughCupPicture) :=
  FlatTangleFlipSanity.isFlatTangle_flip_iff.2 isFlatTangle_throughCupPicture

/-- Value on a flat `(2, 1)`-tangle: as maps of the unit interval it is three arc maps and no
circle map; the first two run from the bottom points `(1, 0)`, `(2, 0)` to the top points
`(1, 1)`, `(2, 1)`, the third joins the top points `(3, 1)` and `(4, 1)`; and the maps draw the
picture. -/
theorem toMaps_throughCupEmbedding :
    throughCupEmbedding.toMaps.1 = (3, 0) ∧
      (fun i : Fin 3 =>
          (throughCupEmbedding.toMaps.2.1 i 0, throughCupEmbedding.toMaps.2.1 i 1)) =
        ![(((1 : ℝ), (0 : ℝ)), ((1 : ℝ), (1 : ℝ))), ((2, 0), (2, 1)), ((3, 1), (4, 1))] ∧
      picture throughCupEmbedding.toMaps = throughCupPicture := by
  refine ⟨rfl, funext fun i => ?_, ?_⟩
  · rcases fin_three_cases i with rfl | rfl | rfl
    · rfl
    · rfl
    · show (((cupArc 0).1 + 2, (cupArc 0).2), ((cupArc 1).1 + 2, (cupArc 1).2)) =
        (((3 : ℝ), (1 : ℝ)), ((4 : ℝ), (1 : ℝ)))
      rw [cupArc_zero, cupArc_one]
      norm_num
  · rw [picture_toMaps, throughCupEmbedding_image]

end FlatTangleThroughCupSanity

/-! ### The circles of a parametrised flat tangle

The closed components of a parametrised flat tangle are simple closed curves, disjoint from each
other. -/

namespace FlatTangleEmbeddingSanity

open Set

variable {m n : ℕ}

/-- Different circles of a flat tangle are disjoint. -/
theorem disjoint_loop (p : FlatTangleEmbedding m n) {j j' : Fin p.nL} (h : j ≠ j') :
    Disjoint (range (p.loop j)) (range (p.loop j')) :=
  Set.disjoint_left.2 fun _ ⟨s, hs⟩ ⟨s', hs'⟩ => h (p.loop_inj j j' s s' (hs.trans hs'.symm)).1

/-- A circle of a flat tangle is simple: on one period it meets no point twice. -/
theorem injOn_loop (p : FlatTangleEmbedding m n) (j : Fin p.nL) :
    InjOn (p.loop j) (Ico 0 1) := fun s hs s' hs' h => by
  obtain ⟨-, k, hk⟩ := p.loop_inj j j s s' h
  have hk0 : k = 0 := by
    have h1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk0] at hk
  push_cast at hk
  linarith

end FlatTangleEmbeddingSanity
