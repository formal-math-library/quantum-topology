/-
Meridians and longitudes of a string link, in the fundamental group of its complement.
-/
import Canon.Tangle.Complement
import Canon.Tangle.StringLink
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Finset.Max

/-!
# Meridians and longitudes of a string link

The group of a string link `L` is the fundamental group of its complement in the box, based at
the midpoint of the front edge of the top face.  The top face, where the strings start, contains
a meridian loop around the initial point of each string; these loops give a homomorphism from the
free group on the strings to the group of `L`.  A parallel of a string, closed through the faces
of the box, gives a longitude, an element of the group that is determined by the string up to
powers of its meridian; the longitude with framing zero is the one in which the meridian of its
own string has exponent sum zero. In the complement of the other strings, where that meridian is
trivial, every longitude of a string becomes the homotopy class of the string itself.

By a theorem of Stallings the meridians induce isomorphisms of the quotients by the terms of the
lower central series, so a longitude is given, modulo each term, by a word in the meridians.
That theorem is not used here: `TangleB.IsStringLink.IsZeroFramedLongitudeWord` is the relation
between a word and the string. Milnor's invariants of `L` are read off from the words that
satisfy it; the invariants of length at most `k` vanish when the words can be taken in the `k`-th
term of the lower central series of the free group.

## Main definitions

* `TangleB.IsStringLink.meridianHom`: the meridians of a string link, as a homomorphism from the
  free group to the group of the string link.
* `TangleB.IsStringLink.IsZeroFramedLongitudeWord`: a word in the meridians represents the
  zero-framed longitude of a string, modulo a term of the lower central series.
-/

open Set unitInterval

noncomputable section

namespace TangleB

variable {n : ℕ}

/-- Half of the least distance from the point `p i` to the other points `p l` and to the ends
`0` and `1` of the unit interval. -/
def gap (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  (((insert 0 (insert 1 ((Finset.univ.erase i).image p))).image fun x => |x - p i|).min'
    ((Finset.insert_nonempty _ _).image _)) / 2

theorem gap_le (p : Fin n → ℝ) (i : Fin n) {x : ℝ}
    (hx : x = 0 ∨ x = 1 ∨ ∃ l, l ≠ i ∧ x = p l) : gap p i ≤ |x - p i| / 2 := by
  unfold gap
  refine div_le_div_of_nonneg_right (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ?_))
    (by norm_num)
  rcases hx with rfl | rfl | ⟨l, hl, rfl⟩
  · simp
  · simp
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact Or.inr (Or.inr ⟨l, hl, rfl⟩)

theorem gap_pos {p : Fin n → ℝ} (hp : Function.Injective p) (hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (i : Fin n) : 0 < gap p i := by
  unfold gap
  refine div_pos ?_ (by norm_num)
  rw [Finset.lt_min'_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  rw [abs_pos, sub_ne_zero]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hx
  rcases hx with rfl | rfl | ⟨l, hl, rfl⟩
  · exact (hp01 i).1.ne
  · exact (hp01 i).2.ne'
  · exact fun h => hl (hp h)

namespace IsStringLink

variable {p : Fin n → ℝ} {L : TangleB n 0}

/-- The end points of a string link are distinct. -/
theorem point_injective (hL : L.IsStringLink p) : Function.Injective p := by
  intro i j hij
  have h := L.arc_injective i j 0 ⟨le_refl _, zero_le_one⟩ 0 ⟨le_refl _, zero_le_one⟩
    (by rw [(hL.2 i).1, (hL.2 j).1, hij])
  exact h.1

/-- The end points of a string link lie over the open unit interval. -/
theorem point_mem (hL : L.IsStringLink p) (i : Fin n) : p i ∈ Ioo (0 : ℝ) 1 := by
  have h := L.arc_zero_mem i
  rw [(hL.2 i).1, hL.1] at h
  exact ⟨h.1, h.2.1⟩

/-- A point of the top face of the box of a string link other than the initial points of the
strings lies in the complement. -/
theorem mem_complement_top (hL : L.IsStringLink p) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hz : q.2.2 = L.height) (hne : q.2.1 ≠ 0 ∨ ∀ l, q.1 ≠ p l) : q ∈ L.complement := by
  rcases hne with hne | hne
  · exact L.mem_complement_of_face hq (Or.inr ⟨Or.inr hz, hne⟩)
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, (hL.2 i).1] at hne
      exact hne i rfl
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, (hL.2 i).2] at hz
      exact L.height_pos.ne hz
    · have := L.arc_mem_openBox i t ⟨h0, h1⟩
      linarith [this.2.2.2.2.2]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

theorem gap_lt_left (hL : L.IsStringLink p) (i : Fin n) : gap p i < p i := by
  have h := gap_le p i (x := 0) (Or.inl rfl)
  have hp := (hL.point_mem i).1
  rw [zero_sub, abs_neg, abs_of_pos hp] at h
  linarith

theorem gap_lt_right (hL : L.IsStringLink p) (i : Fin n) : p i + gap p i < 1 := by
  have h := gap_le p i (x := 1) (Or.inr (Or.inl rfl))
  have hp := (hL.point_mem i).2
  rw [abs_of_pos (by linarith)] at h
  linarith

theorem sub_gap_ne (hL : L.IsStringLink p) (i l : Fin n) : p i - gap p i ≠ p l := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  by_cases hl : l = i
  · subst hl; linarith
  · have h := gap_le p i (x := p l) (Or.inr (Or.inr ⟨l, hl, rfl⟩))
    intro heq
    rw [← heq] at h
    have : |p i - gap p i - p i| = gap p i := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hg]
    rw [this] at h
    linarith

theorem add_gap_ne (hL : L.IsStringLink p) (i l : Fin n) : p i + gap p i ≠ p l := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  by_cases hl : l = i
  · subst hl; linarith
  · have h := gap_le p i (x := p l) (Or.inr (Or.inr ⟨l, hl, rfl⟩))
    intro heq
    rw [← heq] at h
    have : |p i + gap p i - p i| = gap p i := by
      rw [add_sub_cancel_left, abs_of_pos hg]
    rw [this] at h
    linarith

/-- A segment in the top face of the box of a string link that is parallel to the `x`-axis off
the plane `y = 0`, or parallel to the `y`-axis over a point that is not an end point, lies in the
complement. -/
theorem segPoint_mem_complement_top (hL : L.IsStringLink p) {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hy : y ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hxz : x.2.2 = L.height) (hyz : y.2.2 = L.height)
    (hne : (x.2.1 = y.2.1 ∧ x.2.1 ≠ 0) ∨ (x.1 = y.1 ∧ ∀ l, x.1 ≠ p l)) (t : I) :
    segPoint x y t ∈ L.complement := by
  refine hL.mem_complement_top (segPoint_mem_box hx hy t.2) ?_ ?_
  · show (1 - (t : ℝ)) * x.2.2 + t * y.2.2 = L.height
    rw [hxz, hyz]; ring
  · rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      show (1 - (t : ℝ)) * x.2.1 + t * y.2.1 ≠ 0
      rw [← h1]; intro h; apply h2; linarith
    · right
      intro l
      show (1 - (t : ℝ)) * x.1 + t * y.1 ≠ p l
      rw [← h1]; intro h; apply h2 l; linarith

/-- The loop in the top face of the box of a string link that runs once around the initial point
of the `i`-th string: from the base point along the front edge to the left of `p i`, to the back
on the left of the point, to the right behind it, to the front on its right, and back along the
front edge. -/
def meridianLoop (hL : L.IsStringLink p) (i : Fin n) : Path L.basePoint L.basePoint :=
  have hg := gap_pos hL.point_injective hL.point_mem i
  have h1 := hL.gap_lt_left i
  have h2 := hL.gap_lt_right i
  have hw : L.width = 1 := hL.1
  have hh := L.height_pos
  have hO : ((L.width / 2, -1, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, hh.le, le_refl _⟩
  have hA : ((p i - gap p i, -1, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨le_refl _, by norm_num⟩, hh.le, le_refl _⟩
  have hB : ((p i - gap p i, 1 / 2, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨by norm_num, by norm_num⟩, hh.le, le_refl _⟩
  have hC : ((p i + gap p i, 1 / 2, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨by norm_num, by norm_num⟩, hh.le, le_refl _⟩
  have hD : ((p i + gap p i, -1, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by simp; linarith, by simp [hw]; linarith⟩, ⟨le_refl _, by norm_num⟩, hh.le, le_refl _⟩
  (segPath (L.width / 2, -1, L.height) (p i - gap p i, -1, L.height)
      (hL.segPoint_mem_complement_top hO hA rfl rfl (Or.inl ⟨rfl, by norm_num⟩))).trans <|
    (segPath (p i - gap p i, -1, L.height) (p i - gap p i, 1 / 2, L.height)
      (hL.segPoint_mem_complement_top hA hB rfl rfl (Or.inr ⟨rfl, hL.sub_gap_ne i⟩))).trans <|
    (segPath (p i - gap p i, 1 / 2, L.height) (p i + gap p i, 1 / 2, L.height)
      (hL.segPoint_mem_complement_top hB hC rfl rfl (Or.inl ⟨rfl, by norm_num⟩))).trans <|
    (segPath (p i + gap p i, 1 / 2, L.height) (p i + gap p i, -1, L.height)
      (hL.segPoint_mem_complement_top hC hD rfl rfl (Or.inr ⟨rfl, hL.add_gap_ne i⟩))).trans
    (segPath (p i + gap p i, -1, L.height) (L.width / 2, -1, L.height)
      (hL.segPoint_mem_complement_top hD hO rfl rfl (Or.inl ⟨rfl, by norm_num⟩)))

/-- The meridians of a string link `L` on `n` strings: the homomorphism from the free group on
`x_0, …, x_(n-1)` to the group of `L`, the fundamental group of the complement based at the
midpoint of the front edge of the top face, that sends `x_i` to the class of a loop in the top
face which runs once around the initial point of the `i`-th string and around no other: from the
base point along the front edge, to the back on the left of the point, to the right behind it,
to the front on its right, and back along the front edge. Seen from above, the loop turns
clockwise around the point.

See more: cdm-vassiliev-book p.379
Convention: the loops turn clockwise seen from above, so that they are positively linked with the strings, which run downwards; a product of loops runs along its first factor first, hence the values lie in the opposite of Mathlib's fundamental group, whose product composes paths in the other order. -/
def meridianHom (hL : L.IsStringLink p) :
    FreeGroup (Fin n) →* (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ :=
  FreeGroup.lift fun i =>
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.meridianLoop i)))

end IsStringLink

/-- The curve `c` is a parallel of the `j`-th string of `L`, at the distance `d` in front of it
at both ends: the string can be moved to `c` through curves that miss `L` at all positive times,
the ends sliding along the segments from the end points `(p j, 0, height)` and `(p j, 0, 0)` of
the string to the points `(p j, -d, height)` and `(p j, -d, 0)` in front of them. -/
def IsParallel (L : TangleB n 0) (p : Fin n → ℝ) (j : Fin n) (d : ℝ) (c : C(I, ℝ × ℝ × ℝ)) : Prop :=
  0 < d ∧ d ≤ 1 ∧ ∃ K : C(I × I, ℝ × ℝ × ℝ),
    (∀ t : I, K (0, t) = L.arc j t) ∧ (∀ t : I, K (1, t) = c t) ∧
    (∀ s : I, K (s, 0) = (p j, -(s * d), L.height) ∧ K (s, 1) = (p j, -(s * d), 0)) ∧
    ∀ s t : I, 0 < s → K (s, t) ∈ L.complement

namespace IsParallel

variable {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

theorem mem_complement (hc : L.IsParallel p j d c) (t : I) : c t ∈ L.complement := by
  obtain ⟨-, -, K, -, h1, -, h3⟩ := hc
  rw [← h1 t]
  exact h3 1 t zero_lt_one

theorem apply_zero (hc : L.IsParallel p j d c) : c 0 = (p j, -d, L.height) := by
  obtain ⟨-, -, K, -, h1, h2, -⟩ := hc
  rw [← h1 0, (h2 1).1]
  simp

theorem apply_one (hc : L.IsParallel p j d c) : c 1 = (p j, -d, 0) := by
  obtain ⟨-, -, K, -, h1, h2, -⟩ := hc
  rw [← h1 1, (h2 1).2]
  simp

end IsParallel

namespace IsStringLink

variable {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- The loop of a parallel `c` of the `j`-th string: from the base point through the top face to
the initial point of `c`, along `c`, through the bottom face to the point below the base point,
and up the front face back to the base point. -/
def longitudeLoop (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) :
    Path L.basePoint L.basePoint :=
  have hd := hc.1
  have hd1 := hc.2.1
  have hw : L.width = 1 := hL.1
  have hh := L.height_pos
  have hp := hL.point_mem j
  have hO : ((L.width / 2, -1, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, hh.le, le_refl _⟩
  have hO' : ((L.width / 2, -1, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, le_refl _, hh.le⟩
  have hP : ((p j, -d, L.height) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨hp.1.le, by simp [hw]; exact hp.2.le⟩, ⟨by simp; exact hd1, by simp; linarith⟩, hh.le,
      le_refl _⟩
  have hP' : ((p j, -d, 0) : ℝ × ℝ × ℝ) ∈
      Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) :=
    ⟨⟨hp.1.le, by simp [hw]; exact hp.2.le⟩, ⟨by simp; exact hd1, by simp; linarith⟩, le_refl _,
      hh.le⟩
  have hneg : ∀ t : I, (1 - (t : ℝ)) * (-1) + t * (-d) ≠ 0 := fun t => by
    have := t.2.1; have := t.2.2; nlinarith
  have hneg' : ∀ t : I, (1 - (t : ℝ)) * (-d) + t * (-1) ≠ 0 := fun t => by
    have := t.2.1; have := t.2.2; nlinarith
  (segPath (L.width / 2, -1, L.height) (p j, -d, L.height) fun t =>
      L.mem_complement_of_face (segPoint_mem_box hO hP t.2)
        (Or.inr ⟨Or.inr (by show (1 - (t : ℝ)) * L.height + t * L.height = L.height; ring),
          hneg t⟩)).trans <|
    (⟨⟨fun t => ⟨c t, hc.mem_complement t⟩, by fun_prop⟩, Subtype.ext hc.apply_zero,
      Subtype.ext hc.apply_one⟩ : Path (⟨(p j, -d, L.height), _⟩ : L.complement)
        ⟨(p j, -d, 0), _⟩).trans <|
    (segPath (p j, -d, 0) (L.width / 2, -1, 0) fun t =>
      L.mem_complement_of_face (segPoint_mem_box hP' hO' t.2)
        (Or.inr ⟨Or.inl (by show (1 - (t : ℝ)) * 0 + t * 0 = 0; ring), hneg' t⟩)).trans
    (segPath (L.width / 2, -1, 0) (L.width / 2, -1, L.height) fun t =>
      L.mem_complement_of_face (segPoint_mem_box hO' hO t.2)
        (Or.inl (by show (1 - (t : ℝ)) * (-1) + t * (-1) = -1; ring)))

/-- The word `w` in the meridians represents the zero-framed longitude of the `j`-th string of
the string link `L`, modulo the `(k + 1)`-st term `Γ_(k+1)` of the lower central series of the
group `π` of `L` (`Γ_1 = π`, `Γ_(i+1) = [Γ_i, π]`). A longitude of the string is the class of
a loop that runs from the base point through the top face to a point in front of the initial
point of the string, then down along a parallel of the string, and back through the bottom face
and up the front face; a parallel is a curve to which the string can be moved through curves
that miss `L`. The condition is: some longitude of the `j`-th string is congruent modulo
`Γ_(k+1)` to the image of `w` under the meridians, and the exponent sum of `x_j` in `w` is zero.
That exponent sum is the linking number of the parallel with its string, so the second condition
fixes the framing; for `k = 0`, where all elements of `π` are congruent, it is the only
condition. In the complement of the other strings, where the meridian `x_j` is trivial, the
longitude becomes the homotopy class of the string itself. This is a relation between string
links and words: it does not assert that a word exists, nor choose one.

See more: Meilhan, Suzuki, The universal sl2 invariant and Milnor invariants, arXiv:1405.3062, Section
2.1 (after Milnor, 1957); Habegger–Lin, The classification of links up to link-homotopy;
Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
Convention: the longitude is the class of a parallel of the string in the complement of all the strings, closed through the top, bottom and front faces; framing zero: the exponent sum of `x_j` in the word is zero; Mathlib's `lowerCentralSeries k` is `Γ_(k+1)`; loops and products as for `meridianHom`. -/
def IsZeroFramedLongitudeWord (hL : L.IsStringLink p) (k : ℕ) (j : Fin n)
    (w : FreeGroup (Fin n)) : Prop :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w = 1 ∧
    ∃ (d : ℝ) (c : C(I, ℝ × ℝ × ℝ)) (hc : L.IsParallel p j d c),
      (hL.meridianHom w)⁻¹ * MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) ∈
          (⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k

end IsStringLink

end TangleB
