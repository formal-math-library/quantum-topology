/-
Tests of crossingless links, essential components and generalized traces.
-/
import Canon.Skein.RogerYang
import Canon.Skein.RogerYang.Sanity
import Canon.Skein.RogerYang.Simple
import Canon.Skein.RogerYang.Witnesses.Monogon
import Canon.Lemmas.Skein.RogerYang.CrossinglessExamples
import Canon.Lemmas.Skein.RogerYang.MonogonLinks
import Canon.Lemmas.Skein.RogerYang.ClassicalExamples
import Canon.Lemmas.Skein.RogerYang.Independence.PunctureLoopValue
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Teichmuller.IdealArc.Sanity
import Canon.Teichmuller.TwistCoordinate.Sanity

/-!
# Tests of crossingless links and their values

* Two vertical segments that meet at a puncture, and a vertical ring, are crossingless; segments
  over one another, crossing diagonals, a tilted ring or arc, a doubled ring and a band foreign to
  the link are not.
* The projection of a crossingless link consists of simple loops and of simple arcs, disjoint away
  from the punctures; when no two ends share a puncture it has no crossing in the closed surface.
* The empty link, a segment between two punctures and a ring that has two punctures on one side and
  one on the other are reduced multicurves; segments that share a puncture, a ring around at most
  one puncture and a tilted arc are not, nor is an arc that returns to its puncture, whose link is a
  multiple of the empty one in the skein algebra.
* Reduced multicurves are the vertically framed links whose cores project to an embedding of circles
  and closed intervals in which every disc bounded by a circle has two punctures, which is the
  definition of Moon and Wong; they are also the crossingless links with distinct ends and no
  inessential loop.
* The values: `1` for no component, `-2` for a trivial loop, `2` around one puncture, `6` for the
  closed geodesic of trace `6` at the modular point, the product for components together, the
  lambda length `2 / √(h h₀)` of the axis between horocycles of lengths `h₀`, `h`, `0` for an arc
  shrunk into a puncture and for a monogon free of punctures, positive reals for reduced
  multicurves.  The values extend to a link invariant that is multiplicative under stacking and
  satisfies the skein relations at `q = 1`, so the trace and Ptolemy identities hold.
-/

noncomputable section

namespace Skein.RogerYangSimpleSanity

open scoped Manifold ContDiff
open Set RogerYang RogerYang.Plane RogerYang.ClassicalExample
open Teichmuller

/-- Vertical segments meeting at the middle puncture are crossingless at any two heights a band
apart, so whichever of the two ends is the higher one. -/
theorem exists_isCrossingless_two_arcs_heights (d : Fin 2 → ℝ) (hd : 1 / 2 < |d 0 - d 1|) :
    ∃ L : Link threePunctures, L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 => Plane.graphBand 0 (fun _ => d j) (![-5, 0] j) (![0, 5] j)) := by
  have h := isLinkParam_segments (V := threePunctures) ![-5, 0] ![0, 5] d
    (fun j => by fin_cases j <;> simp)
    (fun j k hjk => by
      fin_cases j <;> fin_cases k <;>
        first | exact absurd rfl hjk | exact hd | exact abs_sub_comm (d 0) (d 1) ▸ hd)
    (fun j t ht => by
      fin_cases j <;> simp [mem_threePunctures] <;> constructor <;>
        first
          | (rintro (h | h | h) <;>
              first | (left; linarith) | (right; linarith) | linarith [ht.1, ht.2])
          | (rintro (h | h) <;> simp [h]))
  refine ⟨⟨_, _, _, _, _, h, rfl⟩, h, rfl, fun i => i.elim0, fun j p _ => rfl, ?_⟩
  intro x hx y hy e hV
  simp only [iUnion_of_empty, empty_union, mem_iUnion, mem_image] at hx hy
  obtain ⟨j, t, ht, rfl⟩ := hx
  obtain ⟨k, u, hu, rfl⟩ := hy
  have e0 := (point_eq_iff.1 e).1
  by_cases hjk : j = k
  · subst hjk
    have : t = u := by
      fin_cases j <;> simp at e0 <;> linarith
    rw [this]
  · refine absurd ?_ hV
    show point _ _ ∈ threePunctures
    simp only [Pi.zero_apply, mem_threePunctures, true_and]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd rfl hjk
      | (simp at e0; left; simp; linarith [ht.1, ht.2, hu.1, hu.2])

/-- Vertical segments meeting at the middle puncture are crossingless. -/
theorem exists_isCrossingless_two_arcs :
    ∃ L : Link threePunctures, L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 => Plane.graphBand 0 (fun _ => ![1, -1] j) (![-5, 0] j) (![0, 5] j)) :=
  exists_isCrossingless_two_arcs_heights ![1, -1] (by norm_num)

/-- The same segments with the other end the higher one are crossingless too. -/
theorem exists_isCrossingless_two_arcs_swapped :
    ∃ L : Link threePunctures, L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 => Plane.graphBand 0 (fun _ => ![-1, 1] j) (![-5, 0] j) (![0, 5] j)) :=
  exists_isCrossingless_two_arcs_heights ![-1, 1] (by norm_num)

/-- A simple arc that returns to its puncture is crossingless, and its two ends lie over one point
of the closed surface: asking for injective cores there would exclude a single simple arc, whose
value is a lambda length. -/
theorem exists_isCrossingless_monogon :
    ∃ L : Link ({point 0 0} : Set E2),
      L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
        (fun _ : Fin 1 => Monogon.monogon) ∧
      ¬ InjOn Prod.fst ((⋃ i : Fin 0, range fun s : ℝ => (i.elim0 : ℝ × ℝ → E2 × ℝ) (s, 0)) ∪
        ⋃ _ : Fin 1, (fun t => Monogon.monogon (t, 0)) '' Icc 0 1) := by
  have h := Monogon.isLinkParam_monogon
  refine ⟨⟨_, _, _, _, _, h, rfl⟩, ⟨h, rfl, fun i => i.elim0,
    fun j p _ => by simp [Monogon.monogon, Monogon.band], ?_⟩, fun hinj => ?_⟩
  · intro x hx y hy e hV
    simp only [iUnion_of_empty, empty_union, mem_iUnion, mem_image] at hx hy
    obtain ⟨-, t, ht, rfl⟩ := hx
    obtain ⟨-, u, hu, rfl⟩ := hy
    obtain ⟨-, k, hk⟩ := Monogon.exists_int_of_pos_eq (c := 1) (r := 1) (r' := 1) one_pos one_pos
      (by simpa [Monogon.monogon, Monogon.band] using e)
    have hk' : u = t + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h1 : ((-2 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, hu.1]
    have h2 : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [ht.1, hu.2]
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    · refine absurd ?_ hV
      obtain rfl : t = 1 := by push_cast at hk'; linarith [ht.2, hu.1]
      simp [Monogon.monogon, Monogon.band, Monogon.pos]
    · simp [hk']
    · refine absurd ?_ hV
      obtain rfl : t = 0 := by push_cast at hk'; linarith [ht.1, hu.2]
      simp [Monogon.monogon, Monogon.band, Monogon.pos]
  · have e := congrArg Prod.snd (hinj
      (.inr (mem_iUnion.2 ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
      (.inr (mem_iUnion.2 ⟨(0 : Fin 1), 1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
      (by simp [Monogon.monogon, Monogon.band, Monogon.pos]))
    have h0 : Monogon.monogonHeight 0 = -1 := by
      simp [Monogon.monogonHeight,
        Real.smoothTransition.zero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
    have h3 : Monogon.monogonHeight (2 * Real.pi) = 1 := by
      rw [Monogon.monogonHeight,
        Real.smoothTransition.one_of_one_le (by linarith [Real.pi_gt_three])]
      norm_num
    simp [Monogon.monogon, Monogon.band, h0, h3] at e
    norm_num at e

/-- Segments over one another are not crossingless. -/
theorem not_isCrossingless_parallel (L : Link threePunctures) :
    ¬ L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 => Plane.graphBand 0 (fun _ => ![1, -1] j) (-5) 0) := by
  rintro ⟨-, -, -, -, h⟩
  have e := congrArg Prod.snd (h (Plane.graphBand 0 (fun _ => 1) (-5) 0 (1 / 2, 0))
    (.inr (mem_iUnion.2 ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩))
    (Plane.graphBand 0 (fun _ => -1) (-5) 0 (1 / 2, 0))
    (.inr (mem_iUnion.2 ⟨1, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)) rfl (by
      simp [Plane.graphBand, mem_threePunctures]
      norm_num))
  norm_num [Plane.graphBand] at e

/-- Two diagonals of a square, one over the other, have a crossing. -/
theorem not_isCrossingless_diagonals
    (L : Link ({point (-1) (-1), point 1 1, point (-1) 1, point 1 (-1)} : Set E2)) :
    ¬ L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 =>
        Plane.graphBand (fun x => ![1, -1] j * x) (fun _ => ![1, -1] j) (-1) 1) := by
  rintro ⟨-, -, -, -, h⟩
  have e := congrArg Prod.snd (h (Plane.graphBand (fun x => 1 * x) (fun _ => 1) (-1) 1 (1 / 2, 0))
    (.inr (mem_iUnion.2 ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩))
    (Plane.graphBand (fun x => -1 * x) (fun _ => -1) (-1) 1 (1 / 2, 0))
    (.inr (mem_iUnion.2 ⟨1, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩))
    (by norm_num [Plane.graphBand]) (by
      norm_num [Plane.graphBand, point_eq_iff]))
  norm_num [Plane.graphBand] at e

/-- A vertical ring is crossingless. -/
theorem exists_isCrossingless_ring :
    ∃ L : Link (∅ : Set E2), L.IsCrossingless (fun _ : Fin 1 => ringBand (fun _ => 2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  have h := isLinkParam_ringBand (r := fun _ => 2) contDiff_const fun _ => two_pos
  refine ⟨⟨_, _, _, _, _, h, rfl⟩, h, rfl, fun i s t _ => by simp [ringBand],
    fun j => j.elim0, ?_⟩
  intro x hx y hy e _
  simp only [iUnion_const, iUnion_of_empty, union_empty, mem_range] at hx hy
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨u, rfl⟩ := hy
  exact Prod.ext e rfl

/-- A ring whose framing tilts inside the band is not crossingless. -/
theorem not_isCrossingless_bulge (L : Link (∅ : Set E2)) :
    ¬ L.IsCrossingless (fun _ : Fin 1 => ringBand bulge)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  rintro ⟨-, -, h, -⟩
  have e := (point_eq_iff.1 (h 0 0 (1 / 2) (by norm_num))).1
  simp only [mul_zero, Real.cos_zero, mul_one, bulge] at e
  refine bulge_half ?_
  rw [bulge]
  simpa using e

/-- A band whose framing leaves the vertical direction is not crossingless. -/
theorem not_isCrossingless_tilted (L : Link ({point 0 0, point 5 0} : Set E2)) :
    ¬ L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => Plane.tiltedBand) := by
  rintro ⟨-, -, -, h, -⟩
  have e := (point_eq_iff.1 (h 0 (1 / 2, 1) ⟨⟨by norm_num, by norm_num⟩, by norm_num, le_rfl⟩)).2
  norm_num at e

/-- A doubled ring parametrises nothing. -/
theorem not_isCrossingless_double (L : Link (∅ : Set E2)) :
    ¬ L.IsCrossingless (fun _ : Fin 2 => ringBand (fun _ => 2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  rintro ⟨⟨⟨-, -, -, h, -⟩, -⟩, -⟩
  exact absurd (h 0 1 0 0 0 0 (by norm_num) (by norm_num) rfl).1 (by decide)

/-- The parametrisation must sweep out the link: a ring does not present the empty link. -/
theorem not_isCrossingless_empty :
    ¬ (Link.empty (∅ : Set E2)).IsCrossingless (fun _ : Fin 1 => ringBand (fun _ => 2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  rintro ⟨-, h, -⟩
  exact eq_empty_iff_forall_notMem.1 h.symm _ (.inl ⟨0, 0, 0, by norm_num, rfl⟩)

section Properties

variable {Sbar : Type} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {L : Link V} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- The loops of a crossingless link project to disjoint simple closed curves. -/
theorem isCrossingless_loops_disjoint (h : L.IsCrossingless c a) {i i' : Fin n} {s s' : ℝ}
    (e : (c i (s, 0)).1 = (c i' (s', 0)).1) : i = i' ∧ ∃ k : ℤ, s' = s + k := by
  have hV : (c i (s, 0)).1 ∉ V := h.1.2.1 _ ⟨i, s, 0, by norm_num, rfl⟩
  have hp := h.2.2.2.2 _ (.inl (mem_iUnion.2 ⟨i, s, rfl⟩)) _ (.inl (mem_iUnion.2 ⟨i', s', rfl⟩))
    e hV
  obtain ⟨hi, -, hk⟩ := h.1.1.2.2.2.1 i i' s 0 s' 0 (by norm_num) (by norm_num) hp
  exact ⟨hi, hk⟩

/-- The arcs of a crossingless link project to simple arcs, disjoint away from their ends. -/
theorem isCrossingless_arcs_disjoint (h : L.IsCrossingless c a) {j j' : Fin m} {t t' : ℝ}
    (ht : t ∈ Ioo 0 1) (ht' : t' ∈ Icc 0 1) (e : (a j (t, 0)).1 = (a j' (t', 0)).1) :
    j = j' ∧ t = t' := by
  have hb : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → ((u, 0) : ℝ × ℝ) ∈ bandRect :=
    fun hu => ⟨hu, by norm_num, by norm_num⟩
  have hV : (a j (t, 0)).1 ∉ V := fun hv => by
    rcases (h.1.2.2.2.2.2.1 j _ (hb (Ioo_subset_Icc_self ht))).1 hv with
      (h' : t = 0) | (h' : t = 1)
    · exact ht.1.ne' h'
    · exact ht.2.ne h'
  have hp := h.2.2.2.2 _ (.inr (mem_iUnion.2 ⟨j, t, Ioo_subset_Icc_self ht, rfl⟩)) _
    (.inr (mem_iUnion.2 ⟨j', t', ht', rfl⟩)) e hV
  obtain ⟨hj, htt⟩ := h.1.2.2.2.2.1 j j' _ (hb (Ioo_subset_Icc_self ht)) _ (hb ht') hp
  exact ⟨hj, congrArg Prod.fst htt⟩

/-- The arcs of a crossingless link project away from its loops. -/
theorem isCrossingless_loop_arc_disjoint (h : L.IsCrossingless c a) (i : Fin n) (j : Fin m)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) : (c i (s, 0)).1 ≠ (a j (t, 0)).1 := fun e => by
  have hV : (c i (s, 0)).1 ∉ V := h.1.2.1 _ ⟨i, s, 0, by norm_num, rfl⟩
  have hp := h.2.2.2.2 _ (.inl (mem_iUnion.2 ⟨i, s, rfl⟩))
    _ (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)) e hV
  exact disjoint_left.1 h.1.2.2.2.2.2.2.2.2 ⟨i, s, 0, by norm_num, rfl⟩
    ((show c i (s, 0) = a j (t, 0) from hp) ▸ mem_iUnion.2
      ⟨j, mem_image_of_mem _ ⟨ht, by norm_num, by norm_num⟩⟩)

/-- When no two ends share a puncture, a crossingless link has no crossing in the closed surface:
its cores project injectively. -/
theorem isCrossingless_injOn_cores (h : L.IsCrossingless c a)
    (hends : InjOn (fun q : Fin m × ℝ => (a q.1 (q.2, 0)).1) (univ ×ˢ {0, 1})) :
    InjOn Prod.fst ((⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) := by
  intro x hx y hy e
  by_cases hv : x.1 ∈ V
  · have he : ∀ z ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
        z.1 ∈ V → ∃ q ∈ (univ : Set (Fin m)) ×ˢ ({0, 1} : Set ℝ), a q.1 (q.2, 0) = z := by
      rintro z (hz | hz) hzV
      · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
        exact absurd hzV (h.1.2.1 _ ⟨i, s, 0, by norm_num, rfl⟩)
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
        exact ⟨(j, t), ⟨mem_univ _, (h.1.2.2.2.2.2.1 j (t, 0)
          ⟨ht, by norm_num, by norm_num⟩).1 hzV⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := he x hx hv
    obtain ⟨q', hq', rfl⟩ := he y hy (e ▸ hv)
    rw [hends hq hq' e]
  · exact h.2.2.2.2 x hx y hy e hv

/-- **The diagrams without crossing in the closed surface given back.**  A vertically framed link
whose cores project injectively to the closed surface is exactly a crossingless one in which no
two arc ends share a puncture. -/
theorem injOn_cores_iff_isCrossingless (hp : IsLinkParam V c a) (hL : L.1 = bandSystemSet c a)
    (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) :
    InjOn Prod.fst ((⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ↔
      L.IsCrossingless c a ∧
        InjOn (fun q : Fin m × ℝ => (a q.1 (q.2, 0)).1) (univ ×ˢ {0, 1}) := by
  refine ⟨fun h => ⟨⟨hp, hL, hc, ha, fun x hx y hy e _ => h hx hy e⟩, ?_⟩,
    fun h => isCrossingless_injOn_cores h.1 h.2⟩
  rintro ⟨j, t⟩ ⟨-, ht⟩ ⟨j', t'⟩ ⟨-, ht'⟩ e
  have hI : ∀ {u : ℝ}, u ∈ ({0, 1} : Set ℝ) → u ∈ Icc (0 : ℝ) 1 := fun hu => by
    rcases hu with rfl | rfl <;> norm_num
  have hpt := h (.inr (mem_iUnion.2 ⟨j, t, hI ht, rfl⟩))
    (.inr (mem_iUnion.2 ⟨j', t', hI ht', rfl⟩)) e
  obtain ⟨hj, htt⟩ := hp.2.2.2.2.1 j j' _ ⟨hI ht, by norm_num, by norm_num⟩ _
    ⟨hI ht', by norm_num, by norm_num⟩ hpt
  exact Prod.ext hj (congrArg Prod.fst htt)

/-- Two parameters give the same point of the circle exactly when they differ by an integer. -/
theorem circleExp_eq_iff (s s' : ℝ) :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s') ↔ ∃ k : ℤ, s' = s + k := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have := mul_left_cancel₀ Real.two_pi_pos.ne' (hk.trans (by ring : _ = 2 * Real.pi * (s' + k)))
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The cores of a generalized framed link project injectively exactly when they project to an
embedding of circles and closed intervals. -/
theorem injOn_cores_iff_isEmbedding (hp : IsLinkParam V c a) :
    InjOn Prod.fst ((⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ↔
      ∃ α : (Fin n × Circle) ⊕ (Fin m × Icc (0 : ℝ) 1) → Sbar, Topology.IsEmbedding α ∧
        (∀ i s, α (.inl (i, Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1) ∧
        ∀ j t, α (.inr (j, t)) = (a j (t, 0)).1 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hr : ∀ t : Icc (0 : ℝ) 1, ((t : ℝ), (0 : ℝ)) ∈ bandRect :=
    fun t => ⟨t.2, by norm_num, by norm_num⟩
  have hper : ∀ i s (k : ℤ), c i (s + k, 0) = c i (s, 0) := fun i s k => by
    have : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => hp.1.2.1 i s 0
    simpa using this.int_mul k s
  have hloop : ∀ i s, c i (s, 0) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
    fun i s => .inl (mem_iUnion.2 ⟨i, s, rfl⟩)
  have harc : ∀ j (t : Icc (0 : ℝ) 1), a j (t, 0) ∈
      (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1 :=
    fun j t => .inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩)
  have hdis : ∀ i s j (t : Icc (0 : ℝ) 1), c i (s, 0) ≠ a j (t, 0) := fun i s j t e =>
    disjoint_left.1 hp.2.2.2.2.2.2.2.2 ⟨i, s, 0, h0, rfl⟩
      (e ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ (hr t)⟩)
  constructor
  · intro h
    choose g hg using fun z : Circle => (⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩ :
        ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = z)
    have hgs : ∀ i s, c i (g (Circle.exp (2 * Real.pi * s)), 0) = c i (s, 0) := fun i s => by
      obtain ⟨k, hk⟩ := (circleExp_eq_iff _ _).1 (hg (Circle.exp (2 * Real.pi * s)))
      exact (hper i _ k).symm.trans (congrArg (fun s => c i (s, 0)) hk.symm)
    refine ⟨Sum.elim (fun p => (c p.1 (g p.2, 0)).1) fun p => (a p.1 (p.2, 0)).1,
      (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, fun i s => congrArg Prod.fst (hgs i s),
      fun j t => rfl⟩
    · refine Continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
        (continuous_prod_of_discrete_left.2 fun j => ?_)
      · rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
        refine (continuous_fst.comp ((hp.1.1 i).continuous.comp
          (Continuous.prodMk (continuous_id.div_const (2 * Real.pi)) continuous_const))).congr
            fun θ => congrArg Prod.fst ((hgs i (θ / (2 * Real.pi))).symm.trans ?_)
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      · exact continuous_fst.comp ((hp.2.2.1 j).continuousOn.comp_continuous
          (continuous_subtype_val.prodMk continuous_const) hr)
    · rintro (⟨i, z⟩ | ⟨j, t⟩) (⟨i', z'⟩ | ⟨j', t'⟩) e
      · obtain ⟨rfl, -, hk⟩ := hp.1.2.2.2.1 i i' _ _ _ _ h0 h0 (h (hloop i _) (hloop i' _) e)
        rw [← hg z, ← hg z', (circleExp_eq_iff _ _).2 hk]
      · exact absurd (h (hloop i _) (harc j' t') e) (hdis _ _ _ _)
      · exact absurd (h (hloop i' _) (harc j t) e.symm) (hdis _ _ _ _)
      · obtain ⟨rfl, ht⟩ := hp.2.2.2.2.1 j j' _ (hr t) _ (hr t') (h (harc j t) (harc j' t') e)
        rw [Subtype.ext (congrArg Prod.fst ht)]
  · rintro ⟨α, hα, hc, ha⟩ x hx y hy e
    have hmem : ∀ z ∈ (⋃ i, range fun s => c i (s, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
        (∃ i s, c i (s, 0) = z) ∨ ∃ j, ∃ t : Icc (0 : ℝ) 1, a j (t, 0) = z := by
      rintro z (hz | hz)
      · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hz
        exact .inl ⟨i, s, hs⟩
      · obtain ⟨j, t, ht, hs⟩ := mem_iUnion.1 hz
        exact .inr ⟨j, ⟨t, ht⟩, hs⟩
    obtain ⟨i, s, rfl⟩ | ⟨j, t, rfl⟩ := hmem x hx <;>
      obtain ⟨i', s', rfl⟩ | ⟨j', t', rfl⟩ := hmem y hy
    · rw [← hc, ← hc] at e
      obtain ⟨rfl, hz⟩ := Prod.ext_iff.1 (Sum.inl_injective (hα.injective e))
      obtain ⟨k, rfl⟩ := (circleExp_eq_iff _ _).1 hz
      exact (hper i s k).symm
    · rw [← hc, ← ha] at e
      exact absurd (hα.injective e) Sum.inl_ne_inr
    · rw [← hc, ← ha] at e
      exact absurd (hα.injective e) Sum.inr_ne_inl
    · rw [← ha, ← ha] at e
      obtain ⟨rfl, hz⟩ := Prod.ext_iff.1 (Sum.inr_injective (hα.injective e))
      simp only at hz
      rw [hz]

/-- **Moon and Wong's reduced multicurves given back.**  A vertically framed link is a reduced
multicurve exactly when its cores project to an embedding of circles and closed intervals in the
closed surface, and every disc there that is bounded by one of the circles has a puncture inside,
and more than one. -/
theorem isEssentialParam_iff_isEmbedding (hp : IsLinkParam V c a) (hL : L.1 = bandSystemSet c a)
    (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) :
    IsEssentialParam L c a ↔
      (∃ α : (Fin n × Circle) ⊕ (Fin m × Icc (0 : ℝ) 1) → Sbar, Topology.IsEmbedding α ∧
        (∀ i s, α (.inl (i, Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1) ∧
        ∀ j t, α (.inr (j, t)) = (a j (t, 0)).1) ∧
      ∀ i (d : C(Metric.closedBall (0 : ℂ) 1, Sbar)), Topology.IsEmbedding d →
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) →
          d '' {z | ‖(z : ℂ)‖ < 1} ∩ V ≠ ∅ ∧ ∀ v, d '' {z | ‖(z : ℂ)‖ < 1} ∩ V ≠ {v} := by
  rw [← injOn_cores_iff_isEmbedding hp]
  constructor
  · refine fun h => ⟨h.2.1, fun i d hd hb => ⟨fun e => ?_, fun v e => ?_⟩⟩ <;>
      exact h.2.2 i ⟨d, hd, hb, by simp [e]⟩
  · refine fun ⟨h, hd⟩ => ⟨((injOn_cores_iff_isCrossingless hp hL hc ha).1 h).1, h, ?_⟩
    rintro i ⟨d, he, hb, hs⟩
    obtain e | ⟨v, e⟩ := hs.eq_empty_or_singleton
    exacts [(hd i d he hb).1 e, (hd i d he hb).2 v e]

/-- The two ends of an arc of a reduced multicurve lie at different punctures: an interval is
embedded with its ends. -/
theorem isEssentialParam_ends_ne (h : IsEssentialParam L c a) (j : Fin m) :
    (a j (0, 0)).1 ≠ (a j (1, 0)).1 := fun e => by
  obtain ⟨α, hα, -, ha⟩ := (injOn_cores_iff_isEmbedding h.1.1).1 h.2.1
  have := hα.injective ((ha j 0).trans (e.trans (ha j 1).symm))
  simp at this

end Properties

/-- Reduced multicurves are the crossingless links with distinct ends and no loop that bounds a
disc with at most one puncture. -/
theorem isEssentialParam_iff {Sbar : Type} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {V : Set Sbar} (L : Link V) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) :
    IsEssentialParam L c a ↔ L.IsCrossingless c a ∧
      InjOn (fun q : Fin m × ℝ => (a q.1 (q.2, 0)).1) (univ ×ˢ {0, 1}) ∧
      ∀ i, ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), Topology.IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) ∧
        (d '' {z | ‖(z : ℂ)‖ < 1} ∩ V).Subsingleton := by
  exact ⟨fun h => ⟨h.1,
    ((injOn_cores_iff_isCrossingless h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2.1).1 h.2.1).2, h.2.2⟩,
    fun ⟨hL, he, hl⟩ => ⟨hL, isCrossingless_injOn_cores hL he, hl⟩⟩

/-- The empty link is a reduced multicurve. -/
theorem isEssentialParam_empty {Sbar : Type} [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {V : Set Sbar} (c a : Fin 0 → ℝ × ℝ → Sbar × ℝ) : IsEssentialParam (Link.empty V) c a := by
  obtain rfl := Subsingleton.elim c Fin.elim0
  obtain rfl := Subsingleton.elim a Fin.elim0
  exact ModuleSanity.empty_reduced.2

/-- A segment between two punctures is a reduced multicurve. -/
theorem exists_isEssentialParam_segment :
    ∃ L : Link ({point 0 0, point 5 0} : Set E2),
      IsEssentialParam L (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
        (fun _ : Fin 1 => Plane.graphBand 0 (fun _ => 0) 0 5) := by
  have h := isLinkParam_segments (V := ({point 0 0, point 5 0} : Set E2)) (fun _ : Fin 1 => 0)
    (fun _ => 5) (fun _ => 0) (fun _ => by norm_num)
    (fun j k hjk => absurd (Subsingleton.elim j k) hjk) (fun _ t _ => by
      simp only [mem_insert_iff, mem_singleton_iff, point_eq_iff, and_true]
      constructor
      · rintro (e | e)
        · left; linarith
        · right; linarith
      · rintro (rfl | rfl) <;> norm_num)
  have key : ∀ t u : ℝ, (Plane.graphBand 0 (fun _ => (0 : ℝ)) 0 5 (t, 0)).1 =
      (Plane.graphBand 0 (fun _ => (0 : ℝ)) 0 5 (u, 0)).1 → t = u := fun t u e => by
    simpa [Plane.graphBand, point_eq_iff] using e
  refine ⟨⟨_, _, _, _, _, h, rfl⟩, ⟨h, rfl, fun i => i.elim0, fun j p _ => rfl, ?_⟩, ?_,
    fun i => i.elim0⟩
  · intro x hx y hy e _
    simp only [iUnion_of_empty, empty_union, mem_iUnion, mem_image] at hx hy
    obtain ⟨j, t, -, rfl⟩ := hx
    obtain ⟨k, u, -, rfl⟩ := hy
    rw [key t u e]
  · intro x hx y hy e
    simp only [iUnion_of_empty, empty_union, mem_iUnion, mem_image] at hx hy
    obtain ⟨j, t, -, rfl⟩ := hx
    obtain ⟨k, u, -, rfl⟩ := hy
    rw [key t u e]

/-- Segments that share a puncture are no reduced multicurve. -/
theorem not_isEssentialParam_two_arcs (L : Link threePunctures) :
    ¬ IsEssentialParam L (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j : Fin 2 => Plane.graphBand 0 (fun _ => ![1, -1] j) (![-5, 0] j) (![0, 5] j)) := by
  rintro ⟨-, h, -⟩
  have e := congrArg Prod.snd (h
    (.inr (mem_iUnion.2 ⟨(0 : Fin 2), 1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
    (.inr (mem_iUnion.2 ⟨(1 : Fin 2), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))
    (by simp [Plane.graphBand]))
  norm_num [Plane.graphBand] at e

/-- A simple arc that returns to its puncture is no reduced multicurve: its two ends cross there. -/
theorem not_isEssentialParam_monogon (L : Link ({point 0 0} : Set E2)) :
    ¬ IsEssentialParam L (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => Monogon.monogon) := fun h =>
  isEssentialParam_ends_ne h 0 (by simp [Monogon.monogon, Monogon.band, Monogon.pos])

/-- The crossingless link over the arc that returns to its puncture is `v⁻¹ (q ^ (1/2) - q ^ (5/2))`
times the empty link in the skein algebra, so it depends linearly on a reduced multicurve. -/
theorem mk_eq_smul_empty_of_monogon {L : Link ({point 0 0} : Set E2)}
    (h : L.IsCrossingless (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => Monogon.monogon))
    (R : Type) [CommRing R] (s : Rˣ) (u : ↥({point 0 0} : Set E2) → Rˣ) :
    RogerYang.SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u L =
      (((u ⟨_, rfl⟩)⁻¹ : Rˣ) : R) • ((s : R) - (s : R) ^ 5) •
        RogerYang.SkeinModule.mk (Manifold.Orientation.euclidean 2) R s u (Link.empty _) := by
  have hL : L.1 = Monogon.monogon '' bandRect := by
    rw [h.2.1]
    simp only [bandSystemSet, arcBandSet, iUnion_const]
    simp [bandSet]
  obtain ⟨Ll, Lr, T, P, h₁, hl, hr, hT, hP⟩ := Monogon.exists_isPunctureTriple_monogon hL
  exact ModuleSanity.mk_returning_strand _ R s u ⟨_, rfl⟩ h₁ hl hr hT hP

/-- A band whose framing leaves the vertical direction is no reduced multicurve. -/
theorem not_isEssentialParam_tilted (L : Link ({point 0 0, point 5 0} : Set E2)) :
    ¬ IsEssentialParam L (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => Plane.tiltedBand) :=
  fun h => not_isCrossingless_tilted L h.1

/-- The closed disc of radius `2` in the plane. -/
def discTwo : C(Metric.closedBall (0 : ℂ) 1, E2) :=
  ⟨fun z => point (2 * (z : ℂ).re) (2 * (z : ℂ).im), (contDiff_point (X := ℂ)
    (f := fun z => 2 * z.re) (g := fun z => 2 * z.im)
    (contDiff_const.mul Complex.reCLM.contDiff)
    (contDiff_const.mul Complex.imCLM.contDiff)).continuous.comp continuous_subtype_val⟩

/-- The middle line of the ring of radius `2` bounds the disc of radius `2`. -/
theorem discTwo_spec :
    Topology.IsEmbedding discTwo ∧
      discTwo '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (ringBand (fun _ => 2) (s, 0)).1) := by
  refine ⟨(discTwo.continuous.isClosedEmbedding fun z w e => Subtype.ext ?_).isEmbedding, ?_⟩
  · obtain ⟨h1, h2⟩ := point_eq_iff.1 e
    exact Complex.ext (by linarith) (by linarith)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
    have hz' : ‖(z : ℂ)‖ = 1 := hz
    have hc := Complex.norm_mul_cos_arg (z : ℂ)
    have hs := Complex.norm_mul_sin_arg (z : ℂ)
    rw [hz', one_mul] at hc hs
    show point _ _ = point _ _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hc, hs]
  · rintro ⟨s, rfl⟩
    refine ⟨⟨Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I),
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩,
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    show point _ _ = point _ _
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A trivial loop is no reduced multicurve. -/
theorem not_isEssentialParam_trivial (L : Link (∅ : Set E2)) :
    ¬ IsEssentialParam L (fun _ : Fin 1 => ringBand (fun _ => 2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := fun h =>
  h.2.2 0 ⟨discTwo, discTwo_spec.1, discTwo_spec.2, by simp⟩

/-- A loop around one puncture is no reduced multicurve. -/
theorem not_isEssentialParam_puncture_ring (L : Link ({point 0 0} : Set E2)) :
    ¬ IsEssentialParam L (fun _ : Fin 1 => ringBand (fun _ => 2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := fun h =>
  h.2.2 0 ⟨discTwo, discTwo_spec.1, discTwo_spec.2, subsingleton_singleton.anti inter_subset_right⟩

/-- A ring with two punctures inside and one outside is a reduced multicurve. -/
theorem exists_isEssentialParam_ring :
    ∃ L : Link ({point 0 0, point 1 0, point 4 0} : Set E2),
      IsEssentialParam L (fun _ : Fin 1 => ringBand (fun _ => 2))
        (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) := by
  obtain ⟨h1, -, h3⟩ := isLinkParam_ringBand (r := fun _ => 2) contDiff_const fun _ => two_pos
  have hav : ∀ s : ℝ, ∀ y : ℝ, y = 0 ∨ y = 1 ∨ y = 4 →
      point (2 * Real.cos (2 * Real.pi * s)) (2 * Real.sin (2 * Real.pi * s)) ≠ point y 0 := by
    intro s y hy e
    obtain ⟨e1, e2⟩ := point_eq_iff.1 e
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rcases hy with rfl | rfl | rfl <;> nlinarith
  have h : IsLinkParam ({point 0 0, point 1 0, point 4 0} : Set E2)
      (fun _ : Fin 1 => ringBand (fun _ => 2)) (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) :=
    ⟨h1, by
      rintro _ ⟨i, s, t, -, rfl⟩ (e | e | e)
      exacts [hav s 0 (.inl rfl) e, hav s 1 (.inr (.inl rfl)) e, hav s 4 (.inr (.inr rfl)) e],
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, h3.2.2.2.2.2.2⟩
  have inj : InjOn Prod.fst ((⋃ _ : Fin 1, range fun s => ringBand (fun _ => 2) (s, 0)) ∪
      ⋃ j : Fin 0, (fun t => (j.elim0 : ℝ × ℝ → E2 × ℝ) (t, 0)) '' Icc 0 1) := by
    intro x hx y hy e
    simp only [iUnion_const, iUnion_of_empty, union_empty, mem_range] at hx hy
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨u, rfl⟩ := hy
    exact Prod.ext e rfl
  refine ⟨⟨_, _, _, _, _, h, rfl⟩, ⟨h, rfl, fun i s t _ => by simp [ringBand],
    fun j => j.elim0, fun x hx y hy e _ => inj hx hy e⟩, inj, ?_⟩
  intro i
  rintro ⟨d, hd, hb, hs⟩
  let g : E2 → OnePoint ℂ := fun p => (((p 0 : ℂ) + (p 1 : ℂ) * Complex.I : ℂ) : OnePoint ℂ)
  have hgc : Continuous g := OnePoint.continuous_coe.comp (by fun_prop)
  have hgp : ∀ x y, g (point x y) = (((x : ℂ) + (y : ℂ) * Complex.I : ℂ) : OnePoint ℂ) :=
    fun x y => by simp [g, point]
  have hgi : Function.Injective g := fun p q e => by
    have e' := OnePoint.coe_injective e
    ext k
    fin_cases k
    · simpa using congrArg Complex.re e'
    · simpa using congrArg Complex.im e'
  refine not_disc_circle_two ⟨⟨g ∘ d, hgc.comp d.continuous⟩,
    ((hgc.comp d.continuous).isClosedEmbedding (hgi.comp hd.injective)).isEmbedding, ?_, ?_⟩
  · show g ∘ d '' _ = _
    rw [image_comp, hb, ← range_comp]
    refine congrArg range (funext fun s => ?_)
    show g (point _ _) = _
    rw [hgp, circleLoop, zero_add, Complex.exp_ofReal_mul_I]
    push_cast
    exact congrArg _ (by ring)
  · rintro _ ⟨⟨z, hz, rfl⟩, hzr⟩ _ ⟨⟨w, hw, rfl⟩, hwr⟩
    have hmem : ∀ p, g p ∉ range (Subtype.val : fourPuncturedSphere → OnePoint ℂ) →
        p ∈ ({point 0 0, point 1 0, point 4 0} : Set E2) := by
      intro p hp
      rw [Subtype.range_coe, fourPuncturedSphere, notMem_compl_iff] at hp
      have hg0 : ∀ y : ℝ, g p = ((y : ℂ) : OnePoint ℂ) → p = point y 0 := fun y e =>
        hgi (e.trans (by rw [hgp]; simp))
      rcases hp with e | e | e | e
      · exact .inl (hg0 0 (by simpa using e))
      · exact .inr (.inl (hg0 1 (by simpa using e)))
      · exact .inr (.inr (hg0 4 (by simpa using e)))
      · exact absurd e (OnePoint.coe_ne_infty _)
    exact congrArg g (hs ⟨mem_image_of_mem d hz, hmem _ hzr⟩ ⟨mem_image_of_mem d hw, hmem _ hwr⟩)

/-- A loop at the puncture `0` around the puncture `1`. -/
def monogonAroundOne (t : ℝ) : OnePoint ℂ :=
  circleLoop 1 1 (t + 1 / 2)

/-- The open arc of a circle through `0` is the circle without `0`. -/
theorem preimage_circle (a : ℂ) {r s₀ : ℝ} (hr : 0 < r)
    (h0 : a + r * Complex.exp ((2 * Real.pi * s₀ : ℝ) * Complex.I) = 0) :
    Surface.TwicePuncturedPlane.toSphere ⁻¹' ((fun t => circleLoop a r (t + s₀)) '' Ioo 0 1) =
      {w | ‖(w.1 : ℂ) - a‖ = r} := by
  ext w
  constructor
  · rintro ⟨t, -, e⟩
    have e' : a + r * Complex.exp ((2 * Real.pi * (t + s₀) : ℝ) * Complex.I) = (w : ℂ) :=
      OnePoint.coe_injective e
    show ‖(w : ℂ) - a‖ = r
    rw [← e', add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, mul_one]
  · intro (hw : ‖(w : ℂ) - a‖ = r)
    set θ := Complex.arg (((w : ℂ) - a) / r) / (2 * Real.pi) - s₀
    have key : ∀ k : ℤ, a + r * Complex.exp ((2 * Real.pi * (θ + k + s₀) : ℝ) * Complex.I) = w := by
      intro k
      have hn : ‖((w : ℂ) - a) / r‖ = 1 := by
        rw [norm_div, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
      have h := Complex.norm_mul_exp_arg_mul_I (((w : ℂ) - a) / r)
      rw [hn, Complex.ofReal_one, one_mul] at h
      have e : ((2 * Real.pi * (θ + k + s₀) : ℝ) : ℂ) * Complex.I =
          (Complex.arg (((w : ℂ) - a) / r) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
        rw [show 2 * Real.pi * (θ + k + s₀) =
          Complex.arg (((w : ℂ) - a) / r) + k * (2 * Real.pi) by simp only [θ]; field_simp; ring]
        push_cast
        ring
      rw [e, Complex.exp_add, h, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
    refine ⟨Int.fract θ, ⟨(Int.fract_nonneg θ).lt_of_ne fun h => ?_, Int.fract_lt_one θ⟩, ?_⟩
    · refine (Surface.PointPush.mem_twicePuncturedPlane.1 w.2).1 ?_
      rw [← key (-⌊θ⌋), ← h0]
      rw [← Int.self_sub_floor] at h
      rw [show θ + ((-⌊θ⌋ : ℤ) : ℝ) + s₀ = s₀ by push_cast; linarith]
    · show ((_ : ℂ) : OnePoint ℂ) = ((w : ℂ) : OnePoint ℂ)
      rw [← key (-⌊θ⌋), ← Int.self_sub_floor]
      push_cast
      rfl

/-- The arc of the monogon around no puncture is its circle without `0`. -/
theorem preimage_circle_monogon :
    Surface.TwicePuncturedPlane.toSphere ⁻¹' (circleLoop (-(1 / 2)) (1 / 2) '' Ioo 0 1) =
      IdealArcSanity.smallLoop := by
  refine Eq.trans ?_ (preimage_circle (-(1 / 2)) (r := 1 / 2) (s₀ := 0) one_half_pos (by simp))
    |>.trans (Set.ext fun w => ?_)
  · simp only [add_zero]
  · show ‖(w.1 : ℂ) - -(1 / 2)‖ = 1 / 2 ↔ ‖(w.1 : ℂ) + 1 / 2‖ = 1 / 2
    rw [sub_neg_eq_add]

/-- Without components the value is `1`. -/
theorem classicalValue_empty {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (x : DecoratedSpace ι) (c a : Fin 0 → ℝ × ℝ → Sbar × ℝ) :
    classicalValue x c a = 1 := by
  simp [classicalValue]

/-- A trivial loop has the value `-2`. -/
theorem classicalValue_trivial (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    classicalValue x (fun _ : Fin 1 => fun p : ℝ × ℝ => (circleLoop 10 1 p.1, p.2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = -2 := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  exact if_pos exists_disc_far

/-- A closed curve that bounds no disc free of punctures has the value `2 cosh (ℓ / 2)`. -/
theorem classicalValue_loop
    (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere)
    (γ : C(Circle, Surface.PointPush.twicePuncturedPlane))
    (hd : ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), Topology.IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s : ℝ =>
        Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * s)))) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range Surface.TwicePuncturedPlane.toSphere)
    (a : ℝ) (ha : 2 * Real.cosh (FiniteAreaSpace.lengthFunction γ x.forget / 2) = a) :
    classicalValue x
      (fun _ : Fin 1 => fun p : ℝ × ℝ =>
        (Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * p.1))), p.2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = (a : ℂ) := by
  have hg : ∃ γ' : C(Circle, _), ∀ s : ℝ,
      Surface.TwicePuncturedPlane.toSphere (γ' (Circle.exp (2 * Real.pi * s))) =
        Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * s))) :=
    ⟨γ, fun _ => rfl⟩
  have hγ : hg.choose = γ := by
    refine ContinuousMap.ext fun w => ?_
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = w := ⟨_, Circle.exp_arg w⟩
    have := hg.choose_spec (θ / (2 * Real.pi))
    rw [mul_div_cancel₀ θ (by positivity : 2 * Real.pi ≠ 0)] at this
    exact Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere.2.1.injective this
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  unfold loopValue
  rw [if_neg hd, dif_pos hg, hγ]
  exact congrArg (fun r : ℝ => (r : ℂ)) ha

/-- Some loop has a value other than `2` and `-2`, and together with a trivial loop `-2` times
it. -/
theorem exists_classicalValue_gt_two (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    ∃ (k : ℝ → OnePoint ℂ) (a : ℝ), 2 < a ∧
      classicalValue x (fun _ : Fin 1 => fun p : ℝ × ℝ => (k p.1, p.2))
          (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = (a : ℂ) ∧
      classicalValue x (fun i : Fin 2 => fun p : ℝ × ℝ => (![k, circleLoop 10 1] i p.1, p.2))
          (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = -2 * (a : ℂ) := by
  obtain ⟨γ, ha, hd⟩ := exists_loop_cosh_gt_two x
  set k : ℝ → OnePoint ℂ := fun t =>
    Surface.TwicePuncturedPlane.toSphere (γ (Circle.exp (2 * Real.pi * t)))
  set a := 2 * Real.cosh (FiniteAreaSpace.lengthFunction γ x.forget / 2)
  have h : classicalValue x (fun _ : Fin 1 => fun p : ℝ × ℝ => (k p.1, p.2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = (a : ℂ) :=
    classicalValue_loop x γ hd a rfl
  refine ⟨k, a, ha, h, ?_⟩
  have h2 := classicalValue_trivial x
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h h2 ⊢
  rw [h, h2]
  ring

/-- A circle around a single puncture has the value `2`. -/
theorem classicalValue_circle_one (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    classicalValue x (fun _ : Fin 1 => fun p : ℝ × ℝ => (circleLoop 0 (1 / 2) p.1, p.2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = 2 := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  obtain ⟨d, hd, hb, hi⟩ := exists_disc_circleLoop 0 (one_half_pos (α := ℝ))
  have hmem : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 →
      (w : OnePoint ℂ) ∈ range Surface.TwicePuncturedPlane.toSphere := fun w h0 h1 =>
    ⟨⟨w, Surface.PointPush.mem_twicePuncturedPlane.2 ⟨h0, fun e => by simp [e] at h1⟩⟩, rfl⟩
  have hnot : ((0 : ℂ) : OnePoint ℂ) ∉ range Surface.TwicePuncturedPlane.toSphere := by
    rintro ⟨w, hw⟩
    exact (Surface.PointPush.mem_twicePuncturedPlane.1 w.2).1 (OnePoint.coe_injective hw)
  have hk : ∀ s, ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ (w : OnePoint ℂ) = circleLoop 0 (1 / 2) s :=
    fun s => by
      refine ⟨((1 / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I),
        mul_ne_zero (by norm_num) (Complex.exp_ne_zero _), ?_, by rw [circleLoop, zero_add]⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
      norm_num
  have hfree : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, OnePoint ℂ), Topology.IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (circleLoop 0 (1 / 2)) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range Surface.TwicePuncturedPlane.toSphere := by
    rintro ⟨f, hf, hfb, hfi⟩
    exact not_subset_circle_zero f hf hfb hfi
  refine loopValue_eq_two_of_chart Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
    (v := ((0 : ℂ) : OnePoint ℂ))
    (E := fun z => (((Homeomorph.unitBall (E := ℂ) z : ℂ)) : OnePoint ℂ))
    (OnePoint.continuous_coe.comp (by fun_prop))
    (fun s => ?_) (fun s => ?_) ?_ ?_ (fun z hz => ?_) hd hb ?_ hfree x
  · show ((_ : ℂ) : OnePoint ℂ) = ((_ : ℂ) : OnePoint ℂ)
    refine congrArg (fun z : ℂ => ((0 + ((1 / 2 : ℝ) : ℂ) * z : ℂ) : OnePoint ℂ)) ?_
    rw [show ((2 * Real.pi * (s + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · obtain ⟨w, h0, h1, e⟩ := hk s
    show circleLoop 0 (1 / 2) s ∈ _
    exact e ▸ hmem w h0 h1
  · exact OnePoint.isOpenEmbedding_coe.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding)
  · simp
  · refine hmem _ (fun h => hz ?_) (mem_ball_zero_iff.1 (Homeomorph.unitBall z).2)
    exact Homeomorph.unitBall.injective (Subtype.ext (h.trans (by simp)))
  · refine Subset.antisymm (fun p ⟨hp, hr⟩ => ?_) (singleton_subset_iff.2 ⟨?_, hnot⟩)
    · obtain ⟨w, hw, rfl⟩ := hi p hp
      by_contra h
      exact hr (hmem w (fun e => h (by rw [e]; rfl)) (by rw [sub_zero] at hw; linarith))
    · by_contra h0
      exact hfree ⟨d, hd, hb, fun p hp => by
        obtain ⟨w, hw, rfl⟩ := hi p hp
        exact hmem w (fun e => h0 (e ▸ hp)) (by rw [sub_zero] at hw; linarith)⟩

/-- A point of lambda length `3` gives the axis the value `3`; such points exist. -/
theorem classicalValue_axis (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere)
    (hx : Real.exp (DecoratedSpace.signedLength x negativeHalfAxis / 2) = 3) :
    classicalValue x (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (axisMap p.1, p.2)) = 3 := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul]
  unfold arcValue
  rw [preimage_axisMap, if_pos isIdealArc_negativeHalfAxis, hx]
  norm_num

/-- The arc along the negative axis has the lambda length `2 / √(h h₀)` as value when the
horocycles at its ends `0` and `∞` have the lengths `h₀` and `h`. -/
theorem classicalValue_axis_decorated (h h₀ : {r : ℝ // 0 < r}) :
    classicalValue (DecoratedSanity.decorated h h₀)
      (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (axisMap p.1, p.2)) =
      ((2 / Real.sqrt ((h : ℝ) * h₀) : ℝ) : ℂ) := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul]
  unfold arcValue
  have e : DecoratedSanity.incl ⁻¹' ((fun t => axisMap t) '' Ioo 0 1) =
      DecoratedSanity.negativeAxis := preimage_axisMap
  have he : IsIdealArc DecoratedSanity.incl DecoratedSanity.negativeAxis :=
    isIdealArc_negativeHalfAxis
  rw [e, if_pos he, DecoratedSanity.signedLength_axis]
  have hp : 0 < 4 / ((h : ℝ) * h₀) := div_pos four_pos (mul_pos h.2 h₀.2)
  rw [Real.exp_half, Real.exp_log hp, Real.sqrt_div four_pos.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]

/-- Between horocycles of length `1` the axis has the value `2`, between horocycles of length `4`
the value `1 / 2`. -/
theorem classicalValue_axis_one_four :
    classicalValue (DecoratedSanity.decorated ⟨1, one_pos⟩ ⟨1, one_pos⟩)
        (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
        (fun _ : Fin 1 => fun p : ℝ × ℝ => (axisMap p.1, p.2)) = 2 ∧
      classicalValue (DecoratedSanity.decorated ⟨4, four_pos⟩ ⟨4, four_pos⟩)
        (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
        (fun _ : Fin 1 => fun p : ℝ × ℝ => (axisMap p.1, p.2)) = 1 / 2 := by
  refine ⟨?_, ?_⟩ <;> rw [classicalValue_axis_decorated]
  · norm_num
  · rw [show ((4 : ℝ) * 4) = 4 ^ 2 by norm_num, Real.sqrt_sq four_pos.le]
    norm_num

/-- The closed geodesic of trace `6` of the modular point has the value `6`. -/
theorem classicalValue_figureEight (h h₀ : {r : ℝ // 0 < r}) :
    classicalValue (DecoratedSanity.decorated h h₀)
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (Surface.TwicePuncturedPlane.toSphere
        (FigureEight.figureEight (Circle.exp (2 * Real.pi * p.1))), p.2))
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ)) = 6 := by
  have hl : FiniteAreaSpace.lengthFunction FigureEight.figureEight
      (DecoratedSanity.decorated h h₀).forget = 2 * Real.log (3 + 2 * √2) :=
    TwistCoordinateSanity.lengthFunction_figureEight
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt two_pos.le
  have hu : 0 < 3 + 2 * √2 := by positivity
  refine (classicalValue_loop (DecoratedSanity.decorated h h₀)
    FigureEight.figureEight ?_ 6 ?_).trans (by norm_num)
  · rintro ⟨d, hd, hb, hi⟩
    obtain ⟨s₀, hs⟩ := homotopic_const_of_disc
      Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere.2.1.isEmbedding _ d hd hb hi
    have h0 : FiniteAreaSpace.lengthFunction FigureEight.figureEight
        (DecoratedSanity.decorated h h₀).forget ≤ 0 := by
      obtain ⟨⟨p, hp⟩, hx⟩ := Quot.exists_rep (DecoratedSanity.decorated h h₀).forget
      obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
      obtain ⟨z, rfl⟩ := hΔ.2.1.surjective s₀
      exact csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; exact dist_nonneg⟩
        ⟨p, hp, hx, _, ContinuousMap.const ℝ z, hs.symm, fun _ => rfl, (dist_self z).symm⟩
    rw [hl] at h0
    linarith [Real.log_pos (show 1 < 3 + 2 * √2 by linarith [Real.sqrt_nonneg 2])]
  · rw [hl, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_log hu]
    field_simp
    nlinarith [h2]

/-- An arc shrunk into a puncture has the value `0`. -/
theorem classicalValue_constant (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    classicalValue x (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (OnePoint.infty, p.2)) = 0 := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul]
  refine if_neg ?_
  rintro ⟨b, -, hb, -⟩
  obtain ⟨t, -, e⟩ : Surface.TwicePuncturedPlane.toSphere (b 0) ∈
      (fun _ : ℝ => OnePoint.infty) '' Ioo 0 1 := hb.subset (mem_range_self 0)
  exact OnePoint.coe_ne_infty _ e.symm

/-- A monogon free of punctures has the value `0`, as in the algebra of curves. -/
theorem classicalValue_monogon (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    classicalValue x (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (circleLoop (-(1 / 2)) (1 / 2) p.1, p.2)) = 0 := by
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul]
  exact if_neg fun h => IdealArcSanity.not_isIdealArc_smallLoop (preimage_circle_monogon ▸ h)

/-- The value of the components together is the product of the values. -/
theorem classicalValue_append {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (x : DecoratedSpace ι) {n n' m m' : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (c' : Fin n' → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
    (a' : Fin m' → ℝ × ℝ → Sbar × ℝ) :
    classicalValue x (Fin.append c c') (Fin.append a a') =
      classicalValue x c a * classicalValue x c' a' := by
  simp only [classicalValue, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- A reduced multicurve has a positive real value. -/
theorem classicalValue_pos {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    {ι : S → Sbar} (hι : Topology.IsEmbedding ι) (x : DecoratedSpace ι) {L : Link (range ι)ᶜ}
    {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsEssentialParam L c a)
    (hc : ∀ i, ∃ γ : C(Circle, S), ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = (c i (s, 0)).1) :
    ∃ r : ℝ, 0 < r ∧ classicalValue x c a = (r : ℂ) := by
  have h1 : ∀ i, ∃ r : ℝ, 0 < r ∧ (loopValue x fun s => (c i (s, 0)).1) = (r : ℂ) := fun i => by
    have hfree : ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), Topology.IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) ∧
        d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
      rintro ⟨d, hd, hb, hi⟩
      exact h.2.2 i ⟨d, hd, hb, by
        rw [← sdiff_eq, sdiff_eq_empty.2 hi]; exact subsingleton_empty⟩
    unfold loopValue
    rw [if_neg hfree, dif_pos (hc i)]
    exact ⟨_, mul_pos two_pos (Real.cosh_pos _), rfl⟩
  have h2 : ∀ j, ∃ r : ℝ, 0 < r ∧ (arcValue x fun t => (a j (t, 0)).1) = (r : ℂ) := fun j => by
    unfold arcValue
    rw [if_pos (h.isIdealArc hι j)]
    exact ⟨_, Real.exp_pos _, rfl⟩
  choose r hr hr' using h1
  choose w hw hw' using h2
  refine ⟨(∏ i, r i) * ∏ j, w j, mul_pos (Finset.prod_pos fun i _ => hr i)
    (Finset.prod_pos fun j _ => hw j), ?_⟩
  simp [classicalValue, hr', hw']

/-- The monogon around another puncture has a positive value. -/
theorem classicalValue_monogon_pos (x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere) :
    ∃ r : ℝ, 0 < r ∧ classicalValue x (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (monogonAroundOne p.1, p.2)) = (r : ℂ) := by
  have h := preimage_circle 1 (r := 1) (s₀ := 1 / 2) one_pos (by
    rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring,
      Complex.exp_pi_mul_I]
    simp)
  have h' : IsIdealArc _ (Surface.TwicePuncturedPlane.toSphere ⁻¹' (monogonAroundOne '' Ioo 0 1)) :=
    h.symm ▸ IdealArcSanity.isIdealArc_bigLoop
  simp only [classicalValue, Fin.prod_univ_one, Fin.prod_univ_zero, one_mul, arcValue]
  rw [if_pos h']
  exact ⟨_, Real.exp_pos _, rfl⟩

/-- A point of decorated space with such a lambda length exists. -/
theorem exists_classicalValue_axis : ∃ x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere,
    classicalValue x (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → OnePoint ℂ × ℝ))
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (axisMap p.1, p.2)) = 3 :=
  exists_point_lambda_three.imp classicalValue_axis

/-- At every point of decorated space the values of crossingless links are those of an isotopy
invariant of all links that is multiplicative under stacking and satisfies the relations of the
skein algebra at `q = 1`: the trace identity at a crossing and the Ptolemy identity at a
puncture, which multiplies by the length of the horocycle there. -/
theorem exists_classicalValue_linkInvariant {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {ι : S → Sbar} {g n : ℕ}
    (o : Manifold.Orientation (𝓡 2) Sbar) (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (x : DecoratedSpace ι) :
    ∃ W : Link (range ι)ᶜ → ℂ,
      (∀ L L', L.IsotopicB L' → W L = W L') ∧
      (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
      (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
        ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
      (∀ α β, W (α.stack β) = W α * W β) ∧
      ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a := by
  obtain ⟨W, h₁, h₂, h₃, -, -, h₆, -, h₈, -⟩ := Classical.exists_linkValue o hS hn x
  exact ⟨W, h₁, h₂, h₃, h₆, h₈⟩

/-- The Ptolemy identity: when a puncture triple has a stack of two crossingless links as the one
through the puncture, the length of the horocycle times the product of their values is the sum of
the values of the two resolutions. -/
theorem classicalValue_ptolemy {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {ι : S → Sbar} {g n : ℕ}
    (o : Manifold.Orientation (𝓡 2) Sbar) (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (x : DecoratedSpace ι) (v : ↥(range ι)ᶜ) {A B P Q : Link (range ι)ᶜ}
    (hv : IsPunctureTriple o v.1 (A.stack B) P Q) {n₁ n₂ n₃ n₄ m₁ m₂ m₃ m₄ : ℕ}
    {c₁ : Fin n₁ → ℝ × ℝ → Sbar × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → Sbar × ℝ}
    {c₂ : Fin n₂ → ℝ × ℝ → Sbar × ℝ} {a₂ : Fin m₂ → ℝ × ℝ → Sbar × ℝ}
    {c₃ : Fin n₃ → ℝ × ℝ → Sbar × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → Sbar × ℝ}
    {c₄ : Fin n₄ → ℝ × ℝ → Sbar × ℝ} {a₄ : Fin m₄ → ℝ × ℝ → Sbar × ℝ}
    (hA : A.IsCrossingless c₁ a₁) (hB : B.IsCrossingless c₂ a₂) (hP : P.IsCrossingless c₃ a₃)
    (hQ : Q.IsCrossingless c₄ a₄) :
    ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * (classicalValue x c₁ a₁ * classicalValue x c₂ a₂) =
      classicalValue x c₃ a₃ + classicalValue x c₄ a₄ := by
  obtain ⟨W, -, -, h₃, h₆, h₈⟩ := exists_classicalValue_linkInvariant o hS hn x
  rw [← h₈ _ _ _ _ _ hA, ← h₈ _ _ _ _ _ hB, ← h₈ _ _ _ _ _ hP, ← h₈ _ _ _ _ _ hQ, ← h₆]
  exact h₃ v _ _ _ hv

/-- The value depends only on the isotopy class of the link, in particular not on the crossingless
parametrisation. -/
theorem classicalValue_eq_of_isotopicB {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
    [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {ι : S → Sbar} {g n : ℕ}
    (o : Manifold.Orientation (𝓡 2) Sbar) (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (x : DecoratedSpace ι) {L L' : Link (range ι)ᶜ} (hL : L.IsotopicB L') {p q p' q' : ℕ}
    {c : Fin p → ℝ × ℝ → Sbar × ℝ} {a : Fin q → ℝ × ℝ → Sbar × ℝ}
    {c' : Fin p' → ℝ × ℝ → Sbar × ℝ} {a' : Fin q' → ℝ × ℝ → Sbar × ℝ}
    (h : L.IsCrossingless c a) (h' : L'.IsCrossingless c' a') :
    classicalValue x c a = classicalValue x c' a' := by
  obtain ⟨W, h₁, -, -, -, h₈⟩ := exists_classicalValue_linkInvariant o hS hn x
  rw [← h₈ _ _ _ _ _ h, ← h₈ _ _ _ _ _ h', h₁ _ _ hL]

end Skein.RogerYangSimpleSanity

end
