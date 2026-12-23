/-
Tests of `TangleB.IsEvenTangle`: vertical strands, an arch on either face, the two crossings, an
arch beside a circle and the tangle of the source's Figure 12 as examples; a half circle, strands
that lean at their lower ends, and tangles with the wrong numbers of end points or in a box of the
wrong height as counterexamples; the number of arcs, the matching of the end points with the
standard points, the points of the tangle on the two boundary planes, the vertical collars, the
lengths of the words of signs, the independence of the parametrisation, isotopies through
`(m, n)`-tangles, and concatenation.
-/
import Canon.Tangle.EvenTangle
import Canon.Lemmas.Tangle.EvenExamples
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.CollaredFamily
import Canon.Lemmas.Tangle.EventChain

namespace TangleB

open Set

variable {a c m n : ℕ} {T : TangleB a c}

/-! ### Examples -/

/-- A tangle whose arcs are vertical segments over the positions `p i`, run at constant speed
downwards when `d i` is true and upwards otherwise, is an `(m, n)`-tangle exactly when its box
has height `1`, `m = n`, and the positions are the integers `1, …, 2 n`. -/
theorem isEvenTangle_iff_of_strands {k : ℕ} (T : TangleB k c) (p : Fin k → ℝ) (d : Fin k → Bool)
    (hT : ∀ i t, T.arc i t = (p i, 0, if d i then T.height * (1 - t) else T.height * t))
    (m n : ℕ) :
    T.IsEvenTangle m n ↔
      T.height = 1 ∧ m = n ∧ range p = (fun j : ℕ => (j : ℝ)) '' Icc 1 (2 * n) := by
  have hT' : ∀ i, T.arc i = Curve.strand (p i) T.height (d i) := fun i => funext (hT i)
  have hr := range_endPoint_of_strands hT'
  constructor
  · rintro ⟨hh, hrange, -⟩
    rw [hh] at hr
    obtain ⟨h0, h1⟩ := (range_endPoint_eq_iff hr _ _).1 hrange
    have := natCast_image_Icc_injective (h1.symm.trans h0)
    exact ⟨hh, by omega, h0⟩
  · rintro ⟨hh, rfl, hp⟩
    rw [hh] at hr
    refine ⟨hh, (range_endPoint_eq_iff hr _ _).2 ⟨hp, hp⟩, fun i => ⟨1, one_pos, fun t _ => ?_⟩⟩
    rw [deriv_arc_of_strands hT']
    exact ⟨rfl, rfl⟩

/-- For every `n` there is an `(n, n)`-tangle: the `2 n` vertical segments over the points
`1, …, 2 n`, each run downwards at unit speed. -/
theorem exists_isEvenTangle_strands (n : ℕ) :
    ∃ T : TangleB (2 * n) 0, T.IsEvenTangle n n ∧
      ∀ i t, T.arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t) := by
  refine ⟨integerStrands (2 * n), ?_, integerStrands_arc (2 * n)⟩
  refine (isEvenTangle_iff_of_strands _ (fun i => ((i : ℕ) : ℝ) + 1) (fun _ => true) ?_ n n).2
    ⟨rfl, rfl, range_integerStrands_pos (2 * n)⟩
  intro i t
  rw [integerStrands_arc]
  show _ = (_, _, (1 : ℝ) * (1 - t))
  rw [one_mul]

/-- There is a `(0, 1)`-tangle: a single arc from the point `(1, 0, 0)` to the point `(2, 0, 0)`
of the bottom plane. The second index counts the pairs of end points on the bottom plane. -/
theorem exists_isEvenTangle_cap :
    ∃ T : TangleB 1 0, T.IsEvenTangle 0 1 ∧ T.arc 0 0 = (1, 0, 0) ∧ T.arc 0 1 = (2, 0, 0) := by
  have hr : range (bendTangle 3 1 false one_pos (by norm_num)).endPoint =
      pointsOver {1, 2} 0 ∪ pointsOver ∅ 1 := by
    rw [range_endPoint_bendTangle_false, one_add_one_eq_two]
  refine ⟨bendTangle 3 1 false one_pos (by norm_num),
    ⟨rfl, ?_, fun i => ⟨1 / 4, by norm_num, bendTangle_vertical i⟩⟩,
    (bendTangle_arc_ends 0).1, ?_⟩
  · exact (range_endPoint_eq_iff hr _ _).2
      ⟨((natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
        ((natCast_image_Icc_eq_empty_iff _).2 rfl).symm⟩
  · rw [(bendTangle_arc_ends 0).2, one_add_one_eq_two]
    rfl

/-- There is a `(1, 0)`-tangle: a single arc from the point `(1, 0, 1)` to the point `(2, 0, 1)`
of the top plane. The first index counts the pairs of end points on the top plane. -/
theorem exists_isEvenTangle_cup :
    ∃ T : TangleB 1 0, T.IsEvenTangle 1 0 ∧ T.arc 0 0 = (1, 0, 1) ∧ T.arc 0 1 = (2, 0, 1) := by
  have hr : range (bendTangle 3 1 true one_pos (by norm_num)).endPoint =
      pointsOver ∅ 0 ∪ pointsOver {1, 2} 1 := by
    rw [range_endPoint_bendTangle_true, one_add_one_eq_two]
  refine ⟨bendTangle 3 1 true one_pos (by norm_num),
    ⟨rfl, ?_, fun i => ⟨1 / 4, by norm_num, bendTangle_vertical i⟩⟩,
    (bendTangle_arc_ends 0).1, ?_⟩
  · exact (range_endPoint_eq_iff hr _ _).2
      ⟨((natCast_image_Icc_eq_empty_iff _).2 rfl).symm,
        ((natCast_image_Icc_eq_pair_iff _).2 rfl).symm⟩
  · rw [(bendTangle_arc_ends 0).2, one_add_one_eq_two]
    rfl

/-- A tangle with one arc that runs from `(1, 0, 0)` to `(2, 0, 0)` is an `(m, n)`-tangle for no
pair other than `(0, 1)`. -/
theorem IsEvenTangle.eq_of_cap {T : TangleB 1 c} (hT : T.IsEvenTangle m n)
    (h0 : T.arc 0 0 = (1, 0, 0)) (h1 : T.arc 0 1 = (2, 0, 0)) : m = 0 ∧ n = 1 := by
  have hr : range T.endPoint = pointsOver {1, 2} 0 ∪ pointsOver ∅ 1 := by
    rw [range_endPoint_one, h0, h1, pointsOver_pair, pointsOver_empty, union_empty]
  obtain ⟨e0, e1⟩ := (range_endPoint_eq_iff hr _ _).1 hT.2.1
  have := (natCast_image_Icc_eq_pair_iff _).1 e0.symm
  have := (natCast_image_Icc_eq_empty_iff _).1 e1.symm
  omega

/-- Both crossings are `(1, 1)`-tangles: arc `0` runs from `(1, 0, 0)` to `(2, 0, 1)` and arc `1`
from `(2, 0, 0)` to `(1, 0, 1)`; half way they pass over the same point of the plane `y = 0`,
arc `0` on the side of negative `y` for `front = true` and on the other side for
`front = false`. -/
theorem exists_isEvenTangle_crossing (front : Bool) :
    ∃ T : TangleB 2 0, T.IsEvenTangle 1 1 ∧
      T.arc 0 0 = (1, 0, 0) ∧ T.arc 0 1 = (2, 0, 1) ∧
      T.arc 1 0 = (2, 0, 0) ∧ T.arc 1 1 = (1, 0, 1) ∧
      (T.arc 0 (1 / 2)).1 = (T.arc 1 (1 / 2)).1 ∧
      (T.arc 0 (1 / 2)).2.2 = (T.arc 1 (1 / 2)).2.2 ∧
      ((T.arc 0 (1 / 2)).2.1 < (T.arc 1 (1 / 2)).2.1 ↔ front = true) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := integerCrossing_arc front
  refine ⟨integerCrossing front, ⟨rfl, ?_, fun i => ⟨1 / 4, by norm_num,
    integerCrossing_vertical front i⟩⟩, h1, h2, h3, h4, ?_, ?_, ?_⟩
  · exact (range_endPoint_eq_iff (range_endPoint_integerCrossing front) _ _).2
      ⟨((natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
        ((natCast_image_Icc_eq_pair_iff _).2 rfl).symm⟩
  · rw [h5, h6]
  · rw [h5, h6]
  · rw [h5, h6]
    cases front <;> norm_num [crossSign]

/-- A tangle without arcs, that is a link in the box, is an `(m, n)`-tangle exactly when
`m = n = 0` and the box has height `1`. -/
theorem isEvenTangle_iff_of_no_arcs (T : TangleB 0 c) (m n : ℕ) :
    T.IsEvenTangle m n ↔ T.height = 1 ∧ m = 0 ∧ n = 0 := by
  constructor
  · rintro ⟨hh, hr, -⟩
    have := two_mul_arcs_eq_of_range_endPoint T hr
    exact ⟨hh, by omega, by omega⟩
  · rintro ⟨hh, rfl, rfl⟩
    refine ⟨hh, ?_, fun i => i.elim0⟩
    rw [range_endPoint_zero]
    simp

/-- An `(m, n)`-tangle may have closed components beside its arcs: an arc from `(1, 0, 0)` to
`(2, 0, 0)` together with the round circle of radius `1/4` about the point `(4, 0, 1/2)` is a
`(0, 1)`-tangle. -/
theorem exists_isEvenTangle_cap_circle :
    ∃ T : TangleB 1 1, T.IsEvenTangle 0 1 ∧ T.arc 0 0 = (1, 0, 0) ∧ T.arc 0 1 = (2, 0, 0) ∧
      ∀ t, T.circle 0 t =
        (4 + 1 / 4 * Real.cos (2 * Real.pi * t), 0,
          1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t)) := by
  refine ⟨bendWithCircle, ⟨rfl, ?_, bendWithCircle_vertical⟩, bendWithCircle_apply⟩
  exact (range_endPoint_eq_iff range_endPoint_bendWithCircle _ _).2
    ⟨((natCast_image_Icc_eq_pair_iff _).2 rfl).symm,
      ((natCast_image_Icc_eq_empty_iff _).2 rfl).symm⟩

/-- The oriented tangle of Figure 12 of the source, with two end points on the bottom line and
four on the top line, is a `(2, 1)`-tangle: a strand over `1` directed upwards, a strand over `2`
directed downwards, and an arc from `(3, 0, 1)` to `(4, 0, 1)`. Its words of signs, in which
`false` stands for an arc directed upwards, the mark `1` of the source, and `true` for an arc
directed downwards, the mark `-1`, are those of the figure. -/
theorem exists_isEvenTangle_strands_cup :
    ∃ T : TangleB 3 0, T.IsEvenTangle 2 1 ∧
      (∀ t, T.arc 0 t = (1, 0, t)) ∧ (∀ t, T.arc 1 t = (2, 0, 1 - t)) ∧
      T.arc 2 0 = (3, 0, 1) ∧ T.arc 2 1 = (4, 0, 1) ∧
      T.botWord = [false, true] ∧ T.topWord = [false, true, true, false] := by
  obtain ⟨h0, h1, h2, h3⟩ := strandsWithCup_arc
  refine ⟨strandsWithCup, ⟨rfl, ?_, strandsWithCup_vertical⟩, h0, h1, h2, h3,
    strandsWithCup_words.1, strandsWithCup_words.2⟩
  rw [range_endPoint_strandsWithCup, image_natCast_Icc_eq_pointsOver,
    image_natCast_Icc_eq_pointsOver]

/-! ### Counterexamples -/

/-- The half circle of radius `1/2` over the points `1` and `2`, in a box of height `1`, is a
tangle with the end points of a `(0, 1)`-tangle and with vertical velocity at both of them; as
its velocity is vertical at no other point, it is not an `(m, n)`-tangle. -/
theorem exists_not_isEvenTangle_halfCircle :
    ∃ T : TangleB 1 0, T.height = 1 ∧
      (∀ t, T.arc 0 t = (3 / 2 - Real.cos (Real.pi * t) / 2, 0, Real.sin (Real.pi * t) / 2)) ∧
      (∀ t ∈ ({0, 1} : Set ℝ), (deriv (T.arc 0) t).1 = 0 ∧ (deriv (T.arc 0) t).2.1 = 0) ∧
      ∀ m n, ¬ T.IsEvenTangle m n := by
  refine ⟨integerArch, rfl, integerArch_arc_apply 0, arch_vertical_at_ends integerArch_arc 0, ?_⟩
  rintro m n ⟨-, -, hv⟩
  obtain ⟨ε, hε, h⟩ := hv 0
  obtain ⟨t, ht, hne⟩ := arch_not_vertical integerArch_arc 0 hε
  exact hne (h t (Or.inl ht)).1

/-- Two strands that descend from the points `(1, 0, 1)` and `(2, 0, 1)` to the points
`(1, 0, 0)` and `(2, 0, 0)`, vertical near their upper ends, and moving in the direction `y`
where they arrive on the bottom plane, are a tangle in a box of height `1` with the end points of
a `(1, 1)`-tangle that is not an `(m, n)`-tangle: the arcs have to be vertical near both ends,
and in both horizontal directions. -/
theorem exists_not_isEvenTangle_leaning :
    ∃ T : TangleB 2 0, T.height = 1 ∧
      (∀ (i : Fin 2) (t : ℝ), T.arc i t =
        (((i : ℕ) : ℝ) + 1, Real.smoothTransition (3 * t - 1) * (1 - t), 1 - t)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 4),
        (deriv (T.arc i) t).1 = 0 ∧ (deriv (T.arc i) t).2.1 = 0) ∧
      (∀ i t, (deriv (T.arc i) t).1 = 0) ∧
      ∀ m n, ¬ T.IsEvenTangle m n := by
  refine ⟨leaningStrands, rfl, leaningStrands_arc_apply,
    leanArc_vertical_near_zero leaningStrands_arc, leanArc_deriv_fst leaningStrands_arc, ?_⟩
  rintro m n ⟨-, -, hv⟩
  obtain ⟨ε, hε, h⟩ := hv 0
  have h1 := (h 1 (Or.inr ⟨by linarith, le_rfl⟩)).2
  rw [leanArc_deriv_one leaningStrands_arc] at h1
  norm_num at h1

/-! ### The end points -/

/-- An `(m, n)`-tangle has `n + m` arcs. -/
theorem IsEvenTangle.arcs_eq (hT : T.IsEvenTangle m n) : a = n + m := by
  have := two_mul_arcs_eq_of_range_endPoint T hT.2.1
  omega

/-- A tangle is an `(m, n)`-tangle for at most one pair `(m, n)`. -/
theorem IsEvenTangle.unique {m' n' : ℕ} (hT : T.IsEvenTangle m n)
    (hT' : T.IsEvenTangle m' n') : m = m' ∧ n = n' := by
  obtain ⟨h0, h1⟩ := integerPoints_union_injective (hT.2.1.symm.trans hT'.2.1)
  omega

/-- Each of the points `(1, 0, 0), …, (2 n, 0, 0)` of the bottom plane is an end point of an
`(m, n)`-tangle, for exactly one end of one arc. -/
theorem IsEvenTangle.existsUnique_endPoint_bot (hT : T.IsEvenTangle m n) {k : ℕ}
    (hk : k ∈ Icc 1 (2 * n)) : ∃! e, T.endPoint e = ((k : ℝ), 0, 0) := by
  have hmem : ((k : ℝ), (0 : ℝ), (0 : ℝ)) ∈ range T.endPoint := by
    rw [hT.2.1]
    exact Or.inl ⟨k, hk, rfl⟩
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, he, fun e' he' => T.endPoint_injective (he'.trans he.symm)⟩

/-- Each of the points `(1, 0, 1), …, (2 m, 0, 1)` of the top plane is an end point of an
`(m, n)`-tangle, for exactly one end of one arc. -/
theorem IsEvenTangle.existsUnique_endPoint_top (hT : T.IsEvenTangle m n) {k : ℕ}
    (hk : k ∈ Icc 1 (2 * m)) : ∃! e, T.endPoint e = ((k : ℝ), 0, 1) := by
  have hmem : ((k : ℝ), (0 : ℝ), (1 : ℝ)) ∈ range T.endPoint := by
    rw [hT.2.1]
    exact Or.inr ⟨k, hk, rfl⟩
  obtain ⟨e, he⟩ := hmem
  exact ⟨e, he, fun e' he' => T.endPoint_injective (he'.trans he.symm)⟩

/-- An `(m, n)`-tangle, as a set of points, meets the plane `z = 0` exactly in the points
`(1, 0, 0), …, (2 n, 0, 0)` and the plane `z = 1` exactly in the points
`(1, 0, 1), …, (2 m, 0, 1)`. -/
theorem IsEvenTangle.carrier_inter (hT : T.IsEvenTangle m n) :
    T.carrier ∩ {p | p.2.2 = 0} = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 (2 * n) ∧
      T.carrier ∩ {p | p.2.2 = 1} = (fun k : ℕ => ((k : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 (2 * m) :=
  carrier_inter_of_range_endPoint T hT.1 hT.2.1

/-- An `(m, n)`-tangle lies between the planes `z = 0` and `z = 1`. -/
theorem IsEvenTangle.carrier_subset (hT : T.IsEvenTangle m n) :
    T.carrier ⊆ {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ 1} := by
  intro p hp
  rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
  · obtain ⟨-, -, -, -, h0, h1⟩ := hb
    rw [hT.1] at h1
    exact ⟨h0.le, h1.le⟩
  · rcases (T.endPoint_mem_endLines e).2.2.2 with h | h
    · exact ⟨h.ge, h.le.trans zero_le_one⟩
    · rw [hT.1] at h
      exact ⟨zero_le_one.trans h.ge, h.le⟩

/-- The words of signs of an `(m, n)`-tangle have even lengths: `2 n` letters on the bottom line
and `2 m` letters on the top line. -/
theorem IsEvenTangle.length_words (hT : T.IsEvenTangle m n) :
    T.botWord.length = 2 * n ∧ T.topWord.length = 2 * m :=
  length_words_of_range_endPoint T hT.1 hT.2.1

/-- The box of an `(m, n)`-tangle is wider than `2 n` and than `2 m`. -/
theorem IsEvenTangle.lt_width (hT : T.IsEvenTangle m n) :
    (2 * n : ℝ) < T.width ∧ (2 * m : ℝ) < T.width := by
  have key : ∀ (j : ℕ) (z : ℝ), ((j : ℝ), (0 : ℝ), z) ∈ range T.endPoint ∨ j = 0 →
      (j : ℝ) < T.width := by
    rintro j z (⟨e, he⟩ | rfl)
    · have := (T.endPoint_mem_endLines e).2.1
      rwa [he] at this
    · simpa using T.width_pos
  constructor
  · have := key (2 * n) 0 (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inr rfl
      · exact Or.inl (by rw [hT.2.1]; exact Or.inl ⟨2 * n, ⟨by omega, le_rfl⟩, rfl⟩))
    simpa using this
  · have := key (2 * m) 1 (by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inr rfl
      · exact Or.inl (by rw [hT.2.1]; exact Or.inr ⟨2 * m, ⟨by omega, le_rfl⟩, rfl⟩))
    simpa using this

/-! ### Vertical ends -/

/-- Near each of its two end points an arc of an `(m, n)`-tangle runs along the vertical line
through that end point, in the plane `y = 0`. -/
theorem IsEvenTangle.exists_collar (hT : T.IsEvenTangle m n) (i : Fin a) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Icc (0 : ℝ) ε, (T.arc i t).1 = (T.arc i 0).1 ∧ (T.arc i t).2.1 = 0) ∧
      ∀ t ∈ Icc (1 - ε) 1, (T.arc i t).1 = (T.arc i 1).1 ∧ (T.arc i t).2.1 = 0 := by
  obtain ⟨ε, hε, h⟩ := hT.2.2 i
  exact ⟨ε, hε, arc_eq_of_vertical T i hε h⟩

/-- At both end points of an arc of an `(m, n)`-tangle the velocity is a non-zero vertical
vector: the arc meets the boundary planes at a right angle. -/
theorem IsEvenTangle.deriv_arc_ends (hT : T.IsEvenTangle m n) (i : Fin a) :
    (∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc i) 0 = (0, 0, v)) ∧
      ∃ v : ℝ, v ≠ 0 ∧ deriv (T.arc i) 1 = (0, 0, v) := by
  obtain ⟨ε, hε, h⟩ := hT.2.2 i
  exact ⟨deriv_arc_eq_of_vertical T i ⟨le_rfl, zero_le_one⟩ (h 0 (Or.inl ⟨le_rfl, hε.le⟩)),
    deriv_arc_eq_of_vertical T i ⟨zero_le_one, le_rfl⟩ (h 1 (Or.inr ⟨by linarith, le_rfl⟩))⟩

/-! ### Independence of the parametrisation -/

/-- Being an `(m, n)`-tangle is a property of the unoriented tangle: a tangle in the same box with
the same image as an `(m, n)`-tangle is an `(m, n)`-tangle, however its components are numbered,
directed and parametrised. -/
theorem IsEvenTangle.of_carrier_eq {T' : TangleB a c} (hT : T.IsEvenTangle m n)
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    T'.IsEvenTangle m n :=
  ⟨hh ▸ hT.1, range_endPoint_congr hh hc ▸ hT.2.1,
    exists_vertical_collar_of_carrier_eq hw hh hc hT.2.2⟩

/-! ### Isotopy -/

/-- An isotopy between `(m, n)`-tangles can be taken through `(m, n)`-tangles: two fixed-end
isotopic `(m, n)`-tangles are joined, up to changes of parametrisation, by a smooth family of
tangles with fixed end points all of whose members are `(m, n)`-tangles, so that at every stage
the arcs end at the prescribed points and are perpendicular to the two planes near their ends. -/
theorem IsEvenTangle.exists_family_of_fixedEndIsotopic {T' : TangleB a c}
    (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n) (h : T.FixedEndIsotopic T') :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ (∀ u, (G u).IsEvenTangle m n) ∧
      T.IsReparam (G 0) ∧ (G 1).IsReparam T' := by
  obtain ⟨F, hF, hE, hr0, hr1⟩ := h
  have he0 : (F 0).IsEvenTangle m n := hr0.isEvenTangle hT
  have he1 : (F 1).IsEvenTangle m n := hr1.symm.isEvenTangle hT'
  obtain ⟨G, hG, hEG, hG0, hG1, η, ζ, hcol⟩ := exists_isCollared_family hF hE he0.2.2 he1.2.2
  have h0 : G 0 = F 0 := hG0 0 le_rfl
  have h1 : G 1 = F 1 := hG1 1 le_rfl
  exact ⟨G, hG, hEG, hcol.isEvenTangle hG hEG (h0 ▸ he0), h0 ▸ hr0, h1 ▸ hr1⟩

/-! ### Concatenation -/

/-- Tangles with standard ends can be concatenated: a product of an `(l, m)`-tangle, put on top,
and an `(m, n)`-tangle, with its height rescaled to `1`, is an `(l, n)`-tangle. -/
theorem IsEvenTangle.of_isProduct {a₁ c₁ a₂ c₂ l : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T' : TangleB a c} {g : ℝ → ℝ} (h₁ : T₁.IsEvenTangle l m) (h₂ : T₂.IsEvenTangle m n)
    (hP : IsProduct T₁ T₂ T) (hR : T.IsRescalingVia T' (fun x => x) g) (hh : T'.height = 1) :
    T'.IsEvenTangle l n := by
  have e₁ : range T₁.endPoint =
      pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 (2 * m)) 0 ∪
        pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 (2 * l)) T₁.height := by
    rw [h₁.1, ← image_natCast_Icc_eq_pointsOver, ← image_natCast_Icc_eq_pointsOver]
    exact h₁.2.1
  have e₂ : range T₂.endPoint =
      pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 (2 * n)) 0 ∪
        pointsOver ((fun k : ℕ => (k : ℝ)) '' Icc 1 (2 * m)) T₂.height := by
    rw [h₂.1, ← image_natCast_Icc_eq_pointsOver, ← image_natCast_Icc_eq_pointsOver]
    exact h₂.2.1
  have e := hR.range_endPoint_of_pointsOver (hP.range_endPoint_of_pointsOver e₁ e₂)
  rw [hh, ← image_natCast_Icc_eq_pointsOver, ← image_natCast_Icc_eq_pointsOver] at e
  exact ⟨hh, e, fun i =>
    hR.exists_vertical_collar i (hP.exists_vertical_collar h₁.2.2 h₂.2.2 i)⟩

/-- The hypotheses of the previous test can be met: the `2 n` vertical strands over the points
`1, …, 2 n`, an `(n, n)`-tangle, stacked on themselves are the strands of height `2`, and halving
the heights turns these back into the strands of height `1`. -/
theorem exists_isProduct_strands (n : ℕ) :
    ∃ T₀ T : TangleB (2 * n) 0, T₀.IsEvenTangle n n ∧
      (∀ i t, T₀.arc i t = (((i : ℕ) : ℝ) + 1, 0, 1 - t)) ∧
      (∀ i t, T.arc i t = (((i : ℕ) : ℝ) + 1, 0, 2 * (1 - t))) ∧
      IsProduct T₀ T₀ T ∧ T.IsRescalingVia T₀ (fun x => x) (fun z => z / 2) := by
  obtain ⟨T₀, hE, hT₀⟩ := exists_isEvenTangle_strands n
  have hmem : ∀ i : Fin (2 * n), ((i : ℕ) : ℝ) + 1 ∈ Ioo (0 : ℝ) T₀.width := fun i => by
    have h := T₀.arc_zero_mem i
    rw [hT₀] at h
    exact ⟨h.1, h.2.1⟩
  have hT : ∀ i t, (signedStrands T₀.width 2 T₀.width_pos two_pos
      (fun i : Fin (2 * n) => ((i : ℕ) : ℝ) + 1) (fun _ => true)
      (integerStrands_pos_injective (2 * n)) hmem).arc i t =
      (((i : ℕ) : ℝ) + 1, 0, 2 * (1 - t)) := fun i t => by
    show Curve.strand (((i : ℕ) : ℝ) + 1) 2 true t = _
    simp [Curve.strand]
  obtain ⟨hP, hR⟩ := isProduct_strands_self hT₀ hT hE.1 rfl rfl
  exact ⟨T₀, _, hE, hT₀, hT, hP, hR⟩

end TangleB
