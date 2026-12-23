/-
The union of the first three strips of a chain as a marked piece.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsExtension
import Canon.Lemmas.Surface.CrossedBandsDisc
import Canon.Lemmas.Surface.CrossedBands
import Canon.Lemmas.Surface.ArcChainCircle

/-!
# The first three strips of a chain

The closed strips of half height `δ = 1 / (4 (m + 1))` about the first three curves of a chain
form a disc with three bands: the disc is a rectangle of the middle strip, two bands cross and
the third cuts off a circle.  So they are a torus with two boundary circles.

## Main definitions

* `Surface.ChainPlumbing.bandSet`: the union of the three closed strips.
* `Surface.ChainPlumbing.nearCircle`, `Surface.ChainPlumbing.farCircle`: its boundary circles,
  the near one crossing the fourth curve at `-δ`, the far one at `δ`.

## Main results

* `Surface.ChainPlumbing.isOfType_bandSet`, `Surface.ChainPlumbing.frontier_bandSet`,
  `Surface.ChainPlumbing.isSimpleClosedCurve_circles`.
-/

noncomputable section

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A horizontal segment followed by a map of the plane. -/
def hseg (G : C(ℂ, X)) (y a b : ℝ) : C(unitInterval, X) :=
  G.comp ⟨fun s => ⟨a + (b - a) * s, y⟩, by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩

/-- A vertical segment followed by a map of the plane. -/
def vseg (G : C(ℂ, X)) (x a b : ℝ) : C(unitInterval, X) :=
  G.comp ⟨fun s => ⟨x, a + (b - a) * s⟩, by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩

/-- A horizontal segment at a parameter. -/
theorem hseg_apply (G : C(ℂ, X)) (y a b : ℝ) (s : unitInterval) :
    hseg G y a b s = G ⟨a + (b - a) * s, y⟩ := rfl

/-- A vertical segment at a parameter. -/
theorem vseg_apply (G : C(ℂ, X)) (x a b : ℝ) (s : unitInterval) :
    vseg G x a b s = G ⟨x, a + (b - a) * s⟩ := rfl

/-- A horizontal segment backwards. -/
theorem reverseArc_hseg (G : C(ℂ, X)) (y a b : ℝ) :
    reverseArc (hseg G y a b) = hseg G y b a := by
  ext s
  simp only [reverseArc_apply, hseg_apply, unitInterval.coe_symm_eq]
  congr 1
  exact Complex.ext (by ring) rfl

/-- A vertical segment backwards. -/
theorem reverseArc_vseg (G : C(ℂ, X)) (x a b : ℝ) :
    reverseArc (vseg G x a b) = vseg G x b a := by
  ext s
  simp only [reverseArc_apply, vseg_apply, unitInterval.coe_symm_eq]
  congr 1
  exact Complex.ext rfl (by ring)

/-- The points of a horizontal segment. -/
theorem range_hseg (G : C(ℂ, X)) (y : ℝ) {a b : ℝ} (hab : a ≤ b) :
    range (hseg G y a b) = (fun x : ℝ => G ⟨x, y⟩) '' Icc a b := by
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, by simp [hseg_apply, le_antisymm hx.2 hx.1]⟩
    · refine ⟨⟨(x - a) / (b - a), div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
      rw [hseg_apply, mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]
      simp

/-- The points of a horizontal segment read backwards. -/
theorem range_hseg_symm (G : C(ℂ, X)) (y : ℝ) {a b : ℝ} (hab : a ≤ b) :
    range (hseg G y b a) = (fun x : ℝ => G ⟨x, y⟩) '' Icc a b := by
  rw [← reverseArc_hseg, range_reverseArc, range_hseg G y hab]

/-- Cutting a segment of `m + 4` steps into two steps, `m` steps and two steps. -/
theorem subdivideArc_hseg (G : C(ℂ, X)) (y a h : ℝ) {m : ℕ} (hm : 0 < m) :
    subdivideArc (m + 4) (hseg G y a (a + (m + 4) * h)) =
      [hseg G y a (a + h), hseg G y (a + h) (a + 2 * h)] ++
        subdivideArc m (hseg G y (a + 2 * h) (a + (m + 2) * h)) ++
        [hseg G y (a + (m + 2) * h) (a + (m + 3) * h),
          hseg G y (a + (m + 3) * h) (a + (m + 4) * h)] := by
  have hstep : ∀ (j : ℕ) (hj : j < m + 4), (subdivideArc (m + 4) (hseg G y a
      (a + (m + 4) * h)))[j]'(by rwa [length_subdivideArc]) =
      hseg G y (a + j * h) (a + (j + 1) * h) := fun j hj => by
    rw [getElem_subdivideArc hj]
    ext s
    simp only [ContinuousMap.comp_apply, hseg_apply, coe_subInterval]
    congr 1
    refine Complex.ext ?_ rfl
    push_cast
    field_simp
    ring
  refine List.ext_getElem (by simp [length_subdivideArc]) fun j h1 h2 => ?_
  rw [length_subdivideArc] at h1
  rw [hstep j h1]
  rcases lt_or_ge j 2 with hj | hj
  · interval_cases j <;> simp <;> norm_num
  rcases lt_or_ge j (m + 2) with hj' | hj'
  · rw [List.getElem_append_left (by simp [length_subdivideArc]; omega),
      List.getElem_append_right (by simpa using hj)]
    have hk : j - 2 < m := by omega
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
      getElem_subdivideArc hk]
    ext s
    simp only [ContinuousMap.comp_apply, hseg_apply, coe_subInterval]
    congr 1
    refine Complex.ext ?_ rfl
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub hj]
    push_cast
    field_simp
    ring
  · rw [List.getElem_append_right (by simp [length_subdivideArc]; omega)]
    obtain rfl | rfl : j = m + 2 ∨ j = m + 3 := by omega
    · simp [length_subdivideArc, add_assoc]
      ring_nf
    · simp [length_subdivideArc, add_assoc]
      ring_nf

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {c : ℕ → Set S} {n : ℕ}

namespace ChainPlumbing

variable (P : ChainPlumbing o c n) {δ : ℝ}

/-- A strip as a bundled continuous map. -/
def stripMap (i : ℕ) : C(ℂ, S) := ⟨P.strip i, P.continuous i⟩

/-- The segment of height `y` of a strip over an interval. -/
def edge (i : ℕ) (y a b : ℝ) : Set S := (fun x : ℝ => P.strip i ⟨x, y⟩) '' Icc a b

/-- The union of the closed strips of half height `δ` about the first three curves. -/
def bandSet (δ : ℝ) : Set S := ⋃ i ∈ Finset.Icc 1 3, P.strip i '' {z | |z.im| ≤ δ}

/-- The boundary circle of the first three strips crossing the fourth curve at `-δ`. -/
def nearCircle (δ : ℝ) : Set S :=
  P.edge 1 (-δ) (1 / 2 + δ) (3 / 2 - δ) ∪ P.edge 3 (-δ) δ (1 - δ) ∪
    (P.edge 2 (-δ) (1 / 2 + δ) (1 - δ) ∪ P.edge 2 δ (1 / 2 + δ) (1 - δ))

/-- The boundary circle of the first three strips crossing the fourth curve at `δ`. -/
def farCircle (δ : ℝ) : Set S :=
  P.edge 1 δ (1 / 2 + δ) (3 / 2 - δ) ∪ P.edge 3 δ δ (1 - δ) ∪
    (P.edge 2 (-δ) δ (1 / 2 - δ) ∪ P.edge 2 δ δ (1 / 2 - δ))

/-- An edge cut at a point of its interval. -/
theorem edge_union (i : ℕ) (y : ℝ) {a b e : ℝ} (hab : a ≤ b) (hbe : b ≤ e) :
    P.edge i y a b ∪ P.edge i y b e = P.edge i y a e := by
  rw [edge, edge, edge, ← image_union, Icc_union_Icc_eq_Icc hab hbe]

/-- An edge moved by the period. -/
theorem edge_add_one (i : ℕ) (y a b : ℝ) : P.edge i y (a + 1) (b + 1) = P.edge i y a b := by
  have h : ∀ x : ℝ, P.strip i ⟨x + 1, y⟩ = P.strip i ⟨x, y⟩ := fun x => by
    rw [← P.periodic i ⟨x, y⟩ 1]
    congr 1
    exact Complex.ext (by simp) (by simp)
  simp only [edge]
  rw [← image_add_const_Icc, image_image]
  exact image_congr fun x _ => h x

/-- A common point of two consecutive strips lies in their square. -/
theorem eq_of_strip_eq_succ (hδ : δ < P.width) {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {p q : ℂ}
    (hp : |p.im| ≤ δ) (hq : |q.im| ≤ δ) (h : P.strip i p = P.strip (i + 1) q) :
    ∃ a b : ℤ, q.re - b = p.im ∧ p.re - 1 / 2 - a = -q.im := by
  obtain ⟨-, z, a, b, -, -, rfl, rfl⟩ :=
    P.overlap i (i + 1) hi (Nat.lt_succ_self i) hin p q (hp.trans_lt hδ) (hq.trans_lt hδ) h
  exact ⟨a, b, by simp, by simp; ring⟩

/-- The strips of the first and third curves do not meet. -/
theorem strip_one_ne_three (hδ : δ < P.width) (hn : 3 ≤ n) {p q : ℂ} (hp : |p.im| ≤ δ)
    (hq : |q.im| ≤ δ) : P.strip 1 p ≠ P.strip 3 q := fun h =>
  absurd (P.overlap 1 3 le_rfl (by norm_num) hn p q (hp.trans_lt hδ) (hq.trans_lt hδ) h).1
    (by norm_num)

/-- Crossing coordinates: a point of the strip `i + 1` near a crossing, read in the strip `i`. -/
theorem cross_apply (hδ : δ < P.width) {i : ℕ} (hi : 1 ≤ i) (hin : i + 1 ≤ n) {x y : ℝ}
    (hx : |x| ≤ δ) (hy : |y| ≤ δ) : P.strip (i + 1) ⟨x, y⟩ = P.strip i ⟨1 / 2 - y, x⟩ := by
  rw [P.cross i hi hin ⟨x, y⟩ (hx.trans_lt hδ) (hy.trans_lt hδ)]
  congr 1
  exact Complex.ext (by simp [sub_eq_add_neg]) (by simp)

/-- A strip at a point moved by an integer. -/
theorem strip_add_int (i : ℕ) (x y : ℝ) (k : ℤ) :
    P.strip i ⟨x + k, y⟩ = P.strip i ⟨x, y⟩ := by
  rw [← P.periodic i ⟨x, y⟩ k]
  congr 1
  exact Complex.ext (by simp) (by simp)

/-- A rectangle of a strip as a map of the unit square. -/
def rect (i : ℕ) (a b δ : ℝ) : C(unitInterval × unitInterval, S) :=
  (P.stripMap i).comp ⟨fun p => ⟨a + (b - a) * p.1, -δ + 2 * δ * p.2⟩, by
    simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩

/-- A rectangle at a point of the unit square. -/
theorem rect_apply (i : ℕ) (a b δ : ℝ) (p : unitInterval × unitInterval) :
    P.rect i a b δ p = P.strip i ⟨a + (b - a) * p.1, -δ + 2 * δ * p.2⟩ := rfl

/-- A rectangle shorter than the period is embedded. -/
theorem injective_rect (i : ℕ) {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : Injective (P.rect i a b δ) := by
  intro p q h
  have him : ∀ r : unitInterval, |-δ + 2 * δ * (r : ℝ)| ≤ 1 := fun r =>
    abs_le.2 ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  rw [P.rect_apply, P.rect_apply] at h
  obtain ⟨k, hk⟩ := P.injective_mod i _ _ (him p.2) (him q.2) h
  obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hk
  simp only [Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    add_zero] at h1 h2
  have hlt : |(k : ℝ)| < 1 := abs_lt.2
    ⟨by nlinarith [p.1.2.2, q.1.2.1], by nlinarith [p.1.2.1, q.1.2.2]⟩
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simp only [Int.cast_zero, add_zero] at h1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (mul_left_cancel₀ (sub_ne_zero.2 hab.ne') (by linarith)).symm
  · exact (mul_left_cancel₀ (by positivity : 2 * δ ≠ 0) (by linarith)).symm

/-- The points of a rectangle. -/
theorem mem_range_rect (i : ℕ) {a b : ℝ} (hab : a < b) (hδ : 0 < δ) {x : S} :
    x ∈ range (P.rect i a b δ) ↔
      ∃ z : ℂ, z.re ∈ Icc a b ∧ |z.im| ≤ δ ∧ P.strip i z = x := by
  constructor
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, (P.rect_apply i a b δ (s, t)).symm⟩ <;> simp only <;>
      nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
  · rintro ⟨z, ⟨h1, h2⟩, hy, rfl⟩
    obtain ⟨h3, h4⟩ := abs_le.1 hy
    refine ⟨(⟨(z.re - a) / (b - a), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩,
      ⟨(z.im + δ) / (2 * δ), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩), ?_⟩
    show P.strip i _ = P.strip i z
    congr 1
    refine Complex.ext ?_ ?_
    · show a + (b - a) * ((z.re - a) / (b - a)) = z.re
      rw [mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]; ring
    · show -δ + 2 * δ * ((z.im + δ) / (2 * δ)) = z.im
      rw [mul_div_cancel₀ _ (by linarith : 2 * δ ≠ 0)]; ring

/-- The sides of a rectangle. -/
theorem rect_sides (i : ℕ) (a b δ : ℝ) :
    (P.rect i a b δ).comp squareBottom = hseg (P.stripMap i) (-δ) a b ∧
    (P.rect i a b δ).comp squareRight = vseg (P.stripMap i) b (-δ) δ ∧
    (P.rect i a b δ).comp squareTop = hseg (P.stripMap i) δ b a ∧
    (P.rect i a b δ).comp squareLeft = vseg (P.stripMap i) a δ (-δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext s <;>
    simp only [ContinuousMap.comp_apply, rect, hseg_apply, vseg_apply, squareBottom, squareRight,
      squareTop, squareLeft, ContinuousMap.coe_mk, unitInterval.coe_symm_eq, Set.Icc.coe_zero,
      Set.Icc.coe_one] <;>
    congr 1 <;> refine Complex.ext ?_ ?_ <;> simp only [mul_zero, mul_one] <;> ring

/-- The rectangle of the middle strip meets the band about the first curve in two sides. -/
theorem rect_inter_band_one
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 16) (hδ : δ < P.width) :
    range (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ) ∩ range (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ) =
      range (hseg (P.stripMap 2) (-δ) (-δ) δ) ∪ range (hseg (P.stripMap 2) δ δ (-δ)) := by
  have hc12 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 2 ⟨x, y⟩ = P.strip 1 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ le_rfl (by omega) hx hy
  rw [range_hseg _ _ (by linarith), range_hseg_symm _ _ (by linarith)]
  apply Subset.antisymm
  · rintro _ ⟨h2, h1⟩
    obtain ⟨q, hqr, hqi, rfl⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h2
    obtain ⟨p, hpr, hpi, he⟩ := (P.mem_range_rect 1 (by linarith) hδ0).1 h1
    obtain ⟨a, b, hb, ha⟩ := P.eq_of_strip_eq_succ hδ le_rfl (by omega) hpi hqi he
    obtain ⟨hp1, hp2⟩ := abs_le.1 hpi
    obtain ⟨hq1, hq2⟩ := abs_le.1 hqi
    obtain rfl : b = 0 := by
      have h1 : (-1 : ℝ) < b := by linarith [hqr.1]
      have h2 : (b : ℝ) < 1 := by linarith [hqr.2]
      norm_cast at h1 h2
      omega
    simp only [Int.cast_zero, sub_zero] at hb
    have ha01 : a = 0 ∨ a = 1 := by
      have h1 : (-1 : ℝ) < a := by linarith [hpr.1]
      have h2 : (a : ℝ) < 2 := by linarith [hpr.2]
      norm_cast at h1 h2
      omega
    rcases ha01 with rfl | rfl
    · refine .inl ⟨q.re, ⟨by linarith, by linarith⟩, ?_⟩
      show P.strip 2 _ = P.strip 2 q
      congr 1
      exact Complex.ext rfl (by simp at ha; linarith [hpr.1])
    · refine .inr ⟨q.re, ⟨by linarith, by linarith⟩, ?_⟩
      show P.strip 2 _ = P.strip 2 q
      congr 1
      exact Complex.ext rfl (by push_cast at ha; linarith [hpr.2])
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> refine ⟨(P.mem_range_rect 2 (by linarith) hδ0).2
      ⟨⟨x, _⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp [abs_of_pos hδ0], rfl⟩,
      (P.mem_range_rect 1 (by linarith) hδ0).2 ?_⟩
    · refine ⟨⟨1 / 2 + δ, x⟩, ⟨le_rfl, by linarith⟩, abs_le.2 hx, ?_⟩
      show P.strip 1 _ = P.strip 2 _
      rw [hc12 x (-δ) (abs_le.2 hx) (by simp [abs_of_pos hδ0]), sub_neg_eq_add]
    · refine ⟨⟨3 / 2 - δ, x⟩, ⟨by linarith, le_rfl⟩, abs_le.2 hx, ?_⟩
      show P.strip 1 _ = P.strip 2 _
      rw [hc12 x δ (abs_le.2 hx) (by simp [abs_of_pos hδ0]),
        ← P.strip_add_int 1 (1 / 2 - δ) x 1]
      congr 1
      exact Complex.ext (by simp; ring) rfl

/-- The rectangle of the middle strip meets the rest of that strip in its two ends. -/
theorem rect_inter_band_two
    (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 16) :
    range (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ) ∩ range (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ) =
      range (vseg (P.stripMap 2) (1 / 2 + 3 * δ) (-δ) δ) ∪ range (vseg (P.stripMap 2) (-(3 * δ)) δ (-δ)) := by
  have hunit : ∀ s : unitInterval, |-δ + 2 * δ * (s : ℝ)| ≤ δ := fun s =>
    abs_le.2 ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hunit' : ∀ s : unitInterval, |δ - 2 * δ * (s : ℝ)| ≤ δ := fun s =>
    abs_le.2 ⟨by nlinarith [s.2.2], by nlinarith [s.2.1]⟩
  apply Subset.antisymm
  · rintro _ ⟨h2, h1⟩
    obtain ⟨q, hqr, hqi, rfl⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h2
    obtain ⟨p, hpr, hpi, he⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h1
    obtain ⟨k, hk⟩ := P.injective_mod 2 q p (by linarith) (by linarith) he.symm
    obtain ⟨hk1, hk2⟩ := Complex.ext_iff.1 hk
    simp at hk1 hk2
    have hk01 : k = 0 ∨ k = 1 := by
      have h1 : (-1 : ℝ) < k := by linarith [hpr.1, hqr.2]
      have h2 : (k : ℝ) < 2 := by linarith [hpr.2, hqr.1]
      norm_cast at h1 h2
      omega
    obtain ⟨hq1, hq2⟩ := abs_le.1 hqi
    rcases hk01 with rfl | rfl
    · refine .inl ⟨⟨(q.im + δ) / (2 * δ), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      simp only [vseg_apply, stripMap, ContinuousMap.coe_mk]
      congr 1
      refine Complex.ext (by simp at hk1 ⊢; linarith [hpr.1, hqr.2]) ?_
      simp only
      field_simp
      ring
    · refine .inr ⟨⟨(δ - q.im) / (2 * δ), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      simp only [vseg_apply, stripMap, ContinuousMap.coe_mk]
      congr 1
      refine Complex.ext (by simp at hk1 ⊢; linarith [hpr.2, hqr.1]) ?_
      simp only
      field_simp
      ring
  · refine union_subset ?_ ?_ <;> rintro _ ⟨s, rfl⟩ <;> rw [vseg_apply]
    · have hs : |-δ + (δ - -δ) * (s : ℝ)| ≤ δ := by
        rw [show δ - -δ = 2 * δ by ring]; exact hunit s
      exact ⟨(P.mem_range_rect 2 (by linarith) hδ0).2 ⟨_, ⟨by linarith, le_rfl⟩, hs, rfl⟩,
        (P.mem_range_rect 2 (by linarith) hδ0).2 ⟨_, ⟨le_rfl, by linarith⟩, hs, rfl⟩⟩
    · have hs : |δ + (-δ - δ) * (s : ℝ)| ≤ δ := by
        rw [show δ + (-δ - δ) * (s : ℝ) = δ - 2 * δ * s by ring]; exact hunit' s
      refine ⟨(P.mem_range_rect 2 (by linarith) hδ0).2 ⟨_, ⟨le_rfl, by linarith⟩, hs, rfl⟩,
        (P.mem_range_rect 2 (by linarith) hδ0).2
          ⟨⟨1 - 3 * δ, _⟩, ⟨by linarith, le_rfl⟩, hs, ?_⟩⟩
      show _ = P.strip 2 _
      rw [← P.strip_add_int 2 (-(3 * δ)) _ 1]
      congr 1
      exact Complex.ext (by simp; ring) rfl

/-- The rectangle of the middle strip meets the band about the third curve in two sides. -/
theorem rect_inter_band_three
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 16) (hδ : δ < P.width) :
    range (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ) ∩ range (P.rect 3 δ (1 - δ) δ) =
      range (hseg (P.stripMap 2) (-δ) (1 / 2 - δ) (1 / 2 + δ)) ∪
        range (hseg (P.stripMap 2) δ (1 / 2 + δ) (1 / 2 - δ)) := by
  have hc23 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 3 ⟨x, y⟩ = P.strip 2 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ (i := 2) (by norm_num) (by omega) hx hy
  rw [range_hseg _ _ (by linarith), range_hseg_symm _ _ (by linarith)]
  apply Subset.antisymm
  · rintro _ ⟨h2, h3⟩
    obtain ⟨p, hpr, hpi, rfl⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h2
    obtain ⟨q, hqr, hqi, he⟩ := (P.mem_range_rect 3 (by linarith) hδ0).1 h3
    obtain ⟨a, b, hb, ha⟩ := P.eq_of_strip_eq_succ hδ (i := 2) (by norm_num) (by omega) hpi hqi
      he.symm
    obtain ⟨hp1, hp2⟩ := abs_le.1 hpi
    obtain ⟨hq1, hq2⟩ := abs_le.1 hqi
    obtain rfl : a = 0 := by
      have h1 : (-1 : ℝ) < a := by linarith [hpr.1]
      have h2 : (a : ℝ) < 1 := by linarith [hpr.2]
      norm_cast at h1 h2
      omega
    simp only [Int.cast_zero, sub_zero] at ha
    have hb01 : b = 0 ∨ b = 1 := by
      have h1 : (-1 : ℝ) < b := by linarith [hqr.1]
      have h2 : (b : ℝ) < 2 := by linarith [hqr.2]
      norm_cast at h1 h2
      omega
    rcases hb01 with rfl | rfl
    · refine .inr ⟨p.re, ⟨by linarith, by linarith⟩, ?_⟩
      show P.strip 2 _ = P.strip 2 p
      congr 1
      exact Complex.ext rfl (by simp at hb; linarith [hqr.1])
    · refine .inl ⟨p.re, ⟨by linarith, by linarith⟩, ?_⟩
      show P.strip 2 _ = P.strip 2 p
      congr 1
      exact Complex.ext rfl (by push_cast at hb; linarith [hqr.2])
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> refine ⟨(P.mem_range_rect 2 (by linarith) hδ0).2
      ⟨⟨x, _⟩, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp [abs_of_pos hδ0], rfl⟩,
      (P.mem_range_rect 3 (by linarith) hδ0).2 ?_⟩
    · refine ⟨⟨1 - δ, 1 / 2 - x⟩, ⟨by linarith, le_rfl⟩,
        abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      show P.strip 3 _ = P.strip 2 _
      rw [show (1 : ℝ) - δ = -δ + ((1 : ℤ) : ℝ) by push_cast; ring, P.strip_add_int 3,
        hc23 (-δ) _ (by simp [abs_of_pos hδ0])
          (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      simp
    · refine ⟨⟨δ, 1 / 2 - x⟩, ⟨le_rfl, by linarith⟩,
        abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
      show P.strip 3 _ = P.strip 2 _
      rw [hc23 δ _ (by simp [abs_of_pos hδ0])
          (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      simp

/-- The three bands have no common points. -/
theorem disjoint_bands
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 16) (hδ : δ < P.width) :
    Disjoint (range (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ)) (range (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ)) ∧
      Disjoint (range (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ)) (range (P.rect 3 δ (1 - δ) δ)) ∧
      Disjoint (range (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ)) (range (P.rect 3 δ (1 - δ) δ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨p, hpr, hpi, rfl⟩ := (P.mem_range_rect 1 (by linarith) hδ0).1 h1
    obtain ⟨q, hqr, hqi, he⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h2
    obtain ⟨a, b, hb, -⟩ := P.eq_of_strip_eq_succ hδ le_rfl (by omega) hpi hqi he.symm
    obtain ⟨hp1, hp2⟩ := abs_le.1 hpi
    have h1 : (0 : ℝ) < b := by linarith [hqr.1]
    have h2 : (b : ℝ) < 1 := by linarith [hqr.2]
    norm_cast at h1 h2
    omega
  · refine disjoint_left.2 fun x h1 h3 => ?_
    obtain ⟨p, -, hpi, rfl⟩ := (P.mem_range_rect 1 (by linarith) hδ0).1 h1
    obtain ⟨q, -, hqi, he⟩ := (P.mem_range_rect 3 (by linarith) hδ0).1 h3
    exact P.strip_one_ne_three hδ hn hpi hqi he.symm
  · refine disjoint_left.2 fun x h2 h3 => ?_
    obtain ⟨p, hpr, hpi, rfl⟩ := (P.mem_range_rect 2 (by linarith) hδ0).1 h2
    obtain ⟨q, hqr, hqi, he⟩ := (P.mem_range_rect 3 (by linarith) hδ0).1 h3
    obtain ⟨a, b, -, ha⟩ := P.eq_of_strip_eq_succ hδ (i := 2) (by norm_num) (by omega) hpi hqi
      he.symm
    obtain ⟨hq1, hq2⟩ := abs_le.1 hqi
    have h1 : (0 : ℝ) < a := by linarith [hpr.1]
    have h2 : (a : ℝ) < 1 := by linarith [hpr.2]
    norm_cast at h1 h2
    omega

/-- The disc and the three bands make up the three closed strips. -/
theorem union_rects_eq_bandSet
    (hn : 3 ≤ n) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 16) (hδ : δ < P.width) :
    range (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ) ∪ range (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ) ∪
      range (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ) ∪ range (P.rect 3 δ (1 - δ) δ) =
        P.bandSet δ := by
  have hc12 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 2 ⟨x, y⟩ = P.strip 1 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ le_rfl (by omega) hx hy
  have hc23 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 3 ⟨x, y⟩ = P.strip 2 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ (i := 2) (by norm_num) (by omega) hx hy
  apply Subset.antisymm
  · have key : ∀ i, i ∈ Finset.Icc 1 3 → ∀ {a b : ℝ}, a < b →
        range (P.rect i a b δ) ⊆ P.bandSet δ := fun i hi a b hab x hx => by
      obtain ⟨z, -, hz, rfl⟩ := (P.mem_range_rect i hab hδ0).1 hx
      exact mem_biUnion hi ⟨z, hz, rfl⟩
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact key 2 (by simp) (by linarith)
    · exact key 1 (by simp) (by linarith)
    · exact key 2 (by simp) (by linarith)
    · exact key 3 (by simp) (by linarith)
  · simp only [bandSet, iUnion_subset_iff]
    intro i hi x hx
    obtain ⟨⟨x₀, y⟩, hy, rfl⟩ := hx
    replace hy : |y| ≤ δ := hy
    have hfl : ∀ a : ℝ, ∃ k : ℤ, a ≤ x₀ + k ∧ x₀ + k < a + 1 := fun a =>
      ⟨-⌊x₀ - a⌋, by push_cast; constructor <;>
        linarith [Int.floor_le (x₀ - a), Int.lt_floor_add_one (x₀ - a)]⟩
    obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
    interval_cases i
    · obtain ⟨k, hk1, hk2⟩ := hfl (1 / 2 - δ)
      rw [← P.strip_add_int 1 x₀ y k]
      rcases le_or_gt (1 / 2 + δ) (x₀ + k) with h | h
      · exact .inl (.inl (.inr ((P.mem_range_rect 1 (by linarith) hδ0).2
          ⟨_, ⟨h, by simp only; linarith⟩, hy, rfl⟩)))
      · refine .inl (.inl (.inl ((P.mem_range_rect 2 (by linarith) hδ0).2
          ⟨⟨y, 1 / 2 - (x₀ + k)⟩, ?_, abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩,
            ?_⟩)))
        · exact ⟨by simp only; linarith [(abs_le.1 hy).1],
            by simp only; linarith [(abs_le.1 hy).2]⟩
        · rw [hc12 y _ hy (abs_le.2 ⟨by linarith, by linarith⟩), sub_sub_cancel]
    · obtain ⟨k, hk1, hk2⟩ := hfl (-(3 * δ))
      rw [← P.strip_add_int 2 x₀ y k]
      rcases le_or_gt (x₀ + k) (1 / 2 + 3 * δ) with h | h
      · exact .inl (.inl (.inl ((P.mem_range_rect 2 (by linarith) hδ0).2
          ⟨_, ⟨hk1, h⟩, hy, rfl⟩)))
      · exact .inl (.inr ((P.mem_range_rect 2 (by linarith) hδ0).2
          ⟨_, ⟨h.le, by simp only; linarith⟩, hy, rfl⟩))
    · obtain ⟨k, hk1, hk2⟩ := hfl (-δ)
      rw [← P.strip_add_int 3 x₀ y k]
      rcases le_or_gt δ (x₀ + k) with h | h
      · exact .inr ((P.mem_range_rect 3 (by linarith) hδ0).2
          ⟨_, ⟨h, by simp only; linarith⟩, hy, rfl⟩)
      · refine .inl (.inl (.inl ((P.mem_range_rect 2 (by linarith) hδ0).2
          ⟨⟨1 / 2 - y, x₀ + k⟩, ?_, abs_le.2 ⟨hk1, h.le⟩, ?_⟩)))
        · exact ⟨by simp only; linarith [(abs_le.1 hy).2],
            by simp only; linarith [(abs_le.1 hy).1]⟩
        · rw [hc23 _ y (abs_le.2 ⟨hk1, h.le⟩) hy]

variable {P}

/-- **The three strips as a marked piece.**  Their union is a torus with two boundary circles,
marked at each of two disjoint closed chains running along the near and the far circle. -/
theorem exists_isMarked_bandSet [T2Space S] (hn : 3 ≤ n) {m : ℕ} (hm : 3 ≤ m)
    (hδm : δ = 1 / (4 * ((m : ℝ) + 1))) (hδ : δ < P.width) :
    ∃ L L' : List C(unitInterval, S), IsMarked (P.bandSet δ) L 1 1 ∧
      IsMarked (P.bandSet δ) L' 1 1 ∧ (⋃ e ∈ L, range e) = P.nearCircle δ ∧
      (⋃ e ∈ L', range e) = P.farCircle δ ∧ Disjoint (P.nearCircle δ) (P.farCircle δ) := by
  have hm0 : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
  have hδ0 : 0 < δ := hδm ▸ by positivity
  have hδeq : δ * (4 * ((m : ℝ) + 1)) = 1 := by rw [hδm]; field_simp
  have hm2 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hδ12 : δ ≤ 1 / 16 := by nlinarith
  have hgap : (m : ℝ) * (2 * δ) = 1 / 2 - 2 * δ := by linarith
  set G₁ := P.stripMap 1
  set G₂ := P.stripMap 2
  set G₃ := P.stripMap 3
  -- the disc
  set A := range (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ)
  set B0 := hseg G₂ (-δ) (-(3 * δ)) (-δ)
  set B1 := hseg G₂ (-δ) (-δ) δ
  set Bg := hseg G₂ (-δ) δ (1 / 2 - δ)
  set B2 := hseg G₂ (-δ) (1 / 2 - δ) (1 / 2 + δ)
  set B3 := hseg G₂ (-δ) (1 / 2 + δ) (1 / 2 + 3 * δ)
  set R := vseg G₂ (1 / 2 + 3 * δ) (-δ) δ
  set T0 := hseg G₂ δ (1 / 2 + 3 * δ) (1 / 2 + δ)
  set T1 := hseg G₂ δ (1 / 2 + δ) (1 / 2 - δ)
  set Tg := hseg G₂ δ (1 / 2 - δ) δ
  set T2 := hseg G₂ δ δ (-δ)
  set T3 := hseg G₂ δ (-δ) (-(3 * δ))
  set L0 := vseg G₂ (-(3 * δ)) δ (-δ)
  have hA : IsMarked A [B0, B1, Bg, B2, B3, R, T0, T1, Tg, T2, T3, L0] 0 0 := by
    have h0 := isMarked_range_square (P.rect 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ)
      (P.injective_rect 2 (by linarith) (by linarith) hδ0 (by linarith))
    obtain ⟨e1, e2, e3, e4⟩ := P.rect_sides 2 (-(3 * δ)) (1 / 2 + 3 * δ) δ
    rw [e1, e2, e3, e4] at h0
    -- the bottom
    have h1 : IsMarked A (([] : List C(unitInterval, S)) ++
        subdivideArc (m + 4) (hseg G₂ (-δ) (-(3 * δ)) (-(3 * δ) + (m + 4) * (2 * δ))) ++
        [R, hseg G₂ δ (1 / 2 + 3 * δ) (-(3 * δ)), L0]) 0 0 :=
      (isMarked_subdivideArc_iff (by omega) (by simp)).2 (by
        rw [show -(3 * δ) + (m + 4) * (2 * δ) = 1 / 2 + 3 * δ by linarith]; exact h0)
    rw [subdivideArc_hseg _ _ _ _ (by omega)] at h1
    have h2 : IsMarked A ([B0, B1] ++ subdivideArc m Bg ++
        [B2, B3, R, hseg G₂ δ (1 / 2 + 3 * δ) (-(3 * δ)), L0]) 0 0 := by
      convert h1 using 1
      simp only [List.nil_append, List.append_assoc, List.cons_append, B0, B1, Bg, B2, B3]
      rw [show -(3 * δ) + 2 * δ = -δ by ring, show -(3 * δ) + 2 * (2 * δ) = δ by ring,
        show -(3 * δ) + (m + 2) * (2 * δ) = 1 / 2 - δ by linarith,
        show -(3 * δ) + (m + 3) * (2 * δ) = 1 / 2 + δ by linarith,
        show -(3 * δ) + (m + 4) * (2 * δ) = 1 / 2 + 3 * δ by linarith]
    have h3 : IsMarked A ([B0, B1, Bg, B2, B3, R] ++
        hseg G₂ δ (1 / 2 + 3 * δ) (-(3 * δ)) :: [L0]) 0 0 := by
      have := (isMarked_subdivideArc_iff (c := Bg) (by omega : 0 < m) (by simp)).1 h2
      simpa using this
    -- the top
    have h4 : IsMarked A ([B0, B1, Bg, B2, B3, R] ++
        subdivideArc (m + 4) (hseg G₂ δ (1 / 2 + 3 * δ)
          (1 / 2 + 3 * δ + (m + 4) * (-(2 * δ)))) ++ [L0]) 0 0 :=
      (isMarked_subdivideArc_iff (by omega) (by simp)).2 (by
        rw [show 1 / 2 + 3 * δ + (m + 4) * (-(2 * δ)) = -(3 * δ) by linarith]; exact h3)
    rw [subdivideArc_hseg _ _ _ _ (by omega)] at h4
    have h5 : IsMarked A ([B0, B1, Bg, B2, B3, R, T0, T1] ++ subdivideArc m Tg ++
        [T2, T3, L0]) 0 0 := by
      convert h4 using 1
      simp only [List.append_assoc, List.cons_append, List.nil_append, T0, T1, Tg, T2, T3]
      rw [show 1 / 2 + 3 * δ + -(2 * δ) = 1 / 2 + δ by ring,
        show 1 / 2 + 3 * δ + 2 * -(2 * δ) = 1 / 2 - δ by ring,
        show 1 / 2 + 3 * δ + (m + 2) * -(2 * δ) = δ by linarith,
        show 1 / 2 + 3 * δ + (m + 3) * -(2 * δ) = -δ by linarith,
        show 1 / 2 + 3 * δ + (m + 4) * -(2 * δ) = -(3 * δ) by linarith]
    have := (isMarked_subdivideArc_iff (c := Tg) (by omega : 0 < m) (by simp)).1 h5
    simpa using this
  -- the crossing coordinates
  have hc12 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 2 ⟨x, y⟩ = P.strip 1 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ le_rfl (by omega) hx hy
  have hc23 : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
      P.strip 3 ⟨x, y⟩ = P.strip 2 ⟨1 / 2 - y, x⟩ :=
    fun x y hx hy => P.cross_apply hδ (i := 2) (by norm_num) (by omega) hx hy
  have hunit : ∀ s : unitInterval, |-δ + 2 * δ * (s : ℝ)| ≤ δ := fun s =>
    abs_le.2 ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hunit' : ∀ s : unitInterval, |δ - 2 * δ * (s : ℝ)| ≤ δ := fun s =>
    abs_le.2 ⟨by nlinarith [s.2.2], by nlinarith [s.2.1]⟩
  -- the band about the first curve
  have eB1 : vseg G₁ (1 / 2 + δ) δ (-δ) = reverseArc B1 := by
    ext s
    simp only [B1, reverseArc_hseg, hseg_apply, vseg_apply, G₁, G₂, stripMap,
      ContinuousMap.coe_mk]
    rw [show δ + (-δ - δ) * (s : ℝ) = δ - 2 * δ * s by ring,
      hc12 _ _ (hunit' s) (by simp [abs_of_pos hδ0])]
    congr 1
    exact Complex.ext (by simp) rfl
  have eT2 : vseg G₁ (3 / 2 - δ) (-δ) δ = reverseArc T2 := by
    ext s
    simp only [T2, reverseArc_hseg, hseg_apply, vseg_apply, G₁, G₂, stripMap,
      ContinuousMap.coe_mk]
    rw [show -δ + (δ - -δ) * (s : ℝ) = -δ + 2 * δ * s by ring,
      hc12 _ _ (hunit s) (by simp [abs_of_pos hδ0]),
      ← P.strip_add_int 1 (1 / 2 - δ) _ 1]
    congr 1
    exact Complex.ext (by simp; ring) rfl
  set Bd₁ := range (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ)
  set k₁ := hseg G₁ (-δ) (1 / 2 + δ) (3 / 2 - δ)
  set k₂ := hseg G₁ δ (3 / 2 - δ) (1 / 2 + δ)
  have hB₁ : IsMarked Bd₁ [reverseArc B1, k₁, reverseArc T2, k₂] 0 0 := by
    have h0 := (isMarked_range_square (P.rect 1 (1 / 2 + δ) (3 / 2 - δ) δ)
      (P.injective_rect 1 (by linarith) (by linarith) hδ0 (by linarith))).rotate 3
    obtain ⟨e1, e2, e3, e4⟩ := P.rect_sides 1 (1 / 2 + δ) (3 / 2 - δ) δ
    rw [e1, e2, e3, e4, eB1, eT2] at h0
    exact h0
  -- the band about the second curve
  set Bd₂ := range (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ)
  set m₁ := hseg G₂ (-δ) (1 / 2 + 3 * δ) (1 - 3 * δ)
  set m₂ := hseg G₂ δ (1 - 3 * δ) (1 / 2 + 3 * δ)
  have hB₂ : IsMarked Bd₂ [reverseArc R, m₁, reverseArc L0, m₂] 0 0 := by
    have h0 := (isMarked_range_square (P.rect 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ)
      (P.injective_rect 2 (by linarith) (by linarith) hδ0 (by linarith))).rotate 3
    obtain ⟨e1, e2, e3, e4⟩ := P.rect_sides 2 (1 / 2 + 3 * δ) (1 - 3 * δ) δ
    have eL : vseg G₂ (1 - 3 * δ) (-δ) δ = reverseArc L0 := by
      ext s
      simp only [L0, reverseArc_vseg, vseg_apply, G₂, stripMap, ContinuousMap.coe_mk]
      rw [← P.strip_add_int 2 (-(3 * δ)) _ 1]
      congr 1
      exact Complex.ext (by simp; ring) rfl
    rw [e1, e2, e3, e4, ← reverseArc_vseg G₂ (1 / 2 + 3 * δ), eL] at h0
    exact h0
  -- the band about the third curve
  set Bd₃ := range (P.rect 3 δ (1 - δ) δ)
  set j₁ := hseg G₃ δ (1 - δ) δ
  set j₂ := hseg G₃ (-δ) δ (1 - δ)
  have hB₃ : IsMarked Bd₃ [reverseArc B2, j₁, reverseArc T1, j₂] 0 0 := by
    have h0 := (isMarked_range_square (P.rect 3 δ (1 - δ) δ)
      (P.injective_rect 3 (by linarith) (by linarith) hδ0 (by linarith))).rotate 1
    obtain ⟨e1, e2, e3, e4⟩ := P.rect_sides 3 δ (1 - δ) δ
    have eT : vseg G₃ δ δ (-δ) = reverseArc T1 := by
      ext s
      simp only [T1, reverseArc_hseg, hseg_apply, vseg_apply, G₂, G₃, stripMap,
        ContinuousMap.coe_mk]
      rw [show δ + (-δ - δ) * (s : ℝ) = δ - 2 * δ * s by ring,
        hc23 δ _ (by simp [abs_of_pos hδ0]) (hunit' s)]
      congr 1
      exact Complex.ext (by simp; ring) rfl
    have eB : vseg G₃ (1 - δ) (-δ) δ = reverseArc B2 := by
      ext s
      simp only [B2, reverseArc_hseg, hseg_apply, vseg_apply, G₂, G₃, stripMap,
        ContinuousMap.coe_mk]
      rw [show -δ + (δ - -δ) * (s : ℝ) = -δ + 2 * δ * s by ring,
        show (1 : ℝ) - δ = -δ + ((1 : ℤ) : ℝ) by push_cast; ring, P.strip_add_int 3,
        hc23 (-δ) _ (by simp [abs_of_pos hδ0]) (hunit s)]
      congr 1
      exact Complex.ext (by simp; ring) rfl
    rw [e1, e2, e3, e4, eT, eB] at h0
    exact h0
  -- common points
  have h1A : A ∩ Bd₁ = range B1 ∪ range T2 := P.rect_inter_band_one hn hδ0 hδ12 hδ
  have h2A : A ∩ Bd₂ = range R ∪ range L0 := P.rect_inter_band_two hδ0 hδ12
  obtain ⟨h12, h13, h23⟩ : Disjoint Bd₁ Bd₂ ∧ Disjoint Bd₁ Bd₃ ∧ Disjoint Bd₂ Bd₃ :=
    P.disjoint_bands hn hδ0 hδ12 hδ
  have h3A : A ∩ Bd₃ = range B2 ∪ range T1 := P.rect_inter_band_three hn hδ0 hδ12 hδ
  -- the handle and the third band
  have hrot : IsMarked A
      (B1 :: [Bg, B2, B3] ++ R :: [T0, T1, Tg] ++ T2 :: [T3] ++ L0 :: [B0]) 0 0 := by
    simpa using hA.rotate 1
  have hT := hrot.union_crossed_bands_disc hB₁ hB₂ h1A h2A h12
  have hT' : IsMarked (A ∪ Bd₁ ∪ Bd₂)
      (B2 :: [B3, m₁, B0, k₁, T3, m₂, T0] ++ T1 :: [Tg, k₂, Bg]) 1 0 := by
    simpa using hT.rotate 1
  have hT3 : (A ∪ Bd₁ ∪ Bd₂) ∩ Bd₃ = range B2 ∪ range T1 := by
    rw [union_inter_distrib_right, union_inter_distrib_right, h13.inter_eq, h23.inter_eq,
      union_empty, union_empty, h3A]
  obtain ⟨hM, hM', hdisj⟩ := hT'.union_band hB₃ hT3
  have hset : A ∪ Bd₁ ∪ Bd₂ ∪ Bd₃ = P.bandSet δ := P.union_rects_eq_bandSet hn hδ0 hδ12 hδ
  rw [hset] at hM hM'
  -- the two circles
  have hU : ∀ l : List C(unitInterval, S), ∀ e : C(unitInterval, S),
      (⋃ d ∈ e :: l, range d) = range e ∪ ⋃ d ∈ l, range d := fun l e => by simp
  have hnear : (⋃ e ∈ [B3, m₁, B0, k₁, T3, m₂, T0] ++ [j₂], range e) = P.nearCircle δ := by
    simp only [List.cons_append, List.nil_append, hU, List.not_mem_nil, iUnion_of_empty,
      iUnion_empty, union_empty]
    rw [range_hseg _ _ (by linarith), range_hseg _ _ (by linarith), range_hseg _ _ (by linarith),
      range_hseg _ _ (by linarith), range_hseg_symm _ _ (by linarith),
      range_hseg_symm _ _ (by linarith), range_hseg_symm _ _ (by linarith),
      range_hseg _ _ (by linarith)]
    show P.edge 2 (-δ) _ _ ∪ (P.edge 2 (-δ) _ _ ∪ (P.edge 2 (-δ) _ _ ∪ (P.edge 1 (-δ) _ _ ∪
      (P.edge 2 δ _ _ ∪ (P.edge 2 δ _ _ ∪ (P.edge 2 δ _ _ ∪ P.edge 3 (-δ) _ _)))))) = _
    have e : ∀ y : ℝ, P.edge 2 y (1 / 2 + δ) (1 - δ) = P.edge 2 y (1 / 2 + δ) (1 / 2 + 3 * δ) ∪
        (P.edge 2 y (1 / 2 + 3 * δ) (1 - 3 * δ) ∪ P.edge 2 y (-(3 * δ)) (-δ)) := fun y => by
      rw [← P.edge_add_one 2 y (-(3 * δ)) (-δ), show -(3 * δ) + 1 = 1 - 3 * δ by ring,
        show -δ + 1 = 1 - δ by ring, P.edge_union 2 y (by linarith) (by linarith),
        P.edge_union 2 y (by linarith) (by linarith)]
    rw [nearCircle, e (-δ), e δ]
    ac_rfl
  have hfar : (⋃ e ∈ [Tg, k₂, Bg] ++ [j₁], range e) = P.farCircle δ := by
    simp only [List.cons_append, List.nil_append, hU, List.not_mem_nil, iUnion_of_empty,
      iUnion_empty, union_empty]
    rw [range_hseg_symm _ _ (by linarith), range_hseg_symm _ _ (by linarith),
      range_hseg _ _ (by linarith), range_hseg_symm _ _ (by linarith)]
    show P.edge 2 δ _ _ ∪ (P.edge 1 δ _ _ ∪ (P.edge 2 (-δ) _ _ ∪ P.edge 3 δ _ _)) = _
    rw [farCircle]
    ac_rfl
  exact ⟨_, _, hM, hM', hnear, hfar, hnear ▸ hfar ▸ hdisj⟩

/-- The open part of each of the first three strips lies in the interior of their union. -/
theorem strip_mem_interior_bandSet (hδ1 : δ ≤ 1) {i : ℕ} (hi : i ∈ Finset.Icc 1 3) {z : ℂ}
    (hz : |z.im| < δ) : P.strip i z ∈ interior (P.bandSet δ) := by
  have hX : Canon.HasPlaneCharts S := fun x => by
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
    simp [mem_chart_source]
  refine interior_maximal (?_ : P.strip i '' {w | |w.im| < δ} ⊆ _)
    (P.isOpen_image hX i (isOpen_lt (by fun_prop) continuous_const)
      fun w hw => lt_of_lt_of_le hw hδ1) ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : |w.im| < δ := hw
  exact mem_biUnion hi ⟨w, hw'.le, rfl⟩

/-- The union of the first three strips is a torus with two boundary circles. -/
theorem isOfType_bandSet [T2Space S] (hn : 3 ≤ n) {m : ℕ} (hm : 3 ≤ m)
    (hδm : δ = 1 / (4 * ((m : ℝ) + 1))) (hδ : δ < P.width) :
    IsOfType (P.bandSet δ) 1 2 0 := by
  obtain ⟨L, -, hL, -⟩ := exists_isMarked_bandSet hn hm hδm hδ
  exact hL.isOfType

/-- The two boundary circles are simple closed curves without common point. -/
theorem isSimpleClosedCurve_circles [T2Space S] (hn : 3 ≤ n) {m : ℕ} (hm : 3 ≤ m)
    (hδm : δ = 1 / (4 * ((m : ℝ) + 1))) (hδ : δ < P.width) :
    IsSimpleClosedCurve (P.nearCircle δ) ∧ IsSimpleClosedCurve (P.farCircle δ) ∧
      Disjoint (P.nearCircle δ) (P.farCircle δ) := by
  obtain ⟨L, L', hL, hL', hn', hf, hd⟩ := exists_isMarked_bandSet hn hm hδm hδ
  have key : ∀ {l : List C(unitInterval, S)}, IsClosedChain l →
      IsSimpleClosedCurve (⋃ e ∈ l, range e) := fun h => by
    obtain ⟨γ, hγ, hγi, hr, -⟩ := h.exists_circle
    exact ⟨γ, (hγ.isClosedEmbedding hγi).isEmbedding, hr⟩
  exact ⟨hn' ▸ key hL.isClosedChain, hf ▸ key hL'.isClosedChain, hd⟩

/-- The frontier of the union of the first three strips consists of the two circles, and this
union is the closure of its interior. -/
theorem frontier_bandSet [T2Space S] (hn : 3 ≤ n) {m : ℕ} (hm : 3 ≤ m)
    (hδm : δ = 1 / (4 * ((m : ℝ) + 1))) (hδ : δ < P.width) :
    IsCompact (P.bandSet δ) ∧ frontier (P.bandSet δ) = P.nearCircle δ ∪ P.farCircle δ ∧
      closure (interior (P.bandSet δ)) = P.bandSet δ := by
  obtain ⟨L, L', hL, hL', hnear, hfar, -⟩ := exists_isMarked_bandSet hn hm hδm hδ
  have hδ0 : 0 < δ := hδm ▸ by positivity
  have hδ1 : δ ≤ 1 := by linarith [P.width_le]
  have hcomp : IsCompact (P.bandSet δ) := hL.isCompact
  have hout : ∀ {l : List C(unitInterval, S)}, IsMarked (P.bandSet δ) l 1 1 →
      ∀ x ∈ ⋃ e ∈ l, range e, x ∈ frontier (P.bandSet δ) := fun {l} hl x hx => by
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    refine hcomp.isClosed.frontier_eq.symm ▸ ⟨hl.subset e he hxe, fun hi => ?_⟩
    exact hl.not_isPlanarAt ⟨x, interior_subset hi⟩ hx
      (IsPlanarAt.of_mem_interior hi ⟨chartAt _ x, mem_chart_source _ x⟩)
  have hcirc : ∀ x ∈ P.bandSet δ, x ∈ interior (P.bandSet δ) ∨
      x ∈ P.nearCircle δ ∪ P.farCircle δ := by
    intro x hx
    simp only [bandSet, mem_iUnion] at hx
    obtain ⟨i, hi, ⟨x₀, y⟩, hy, rfl⟩ := hx
    replace hy : |y| ≤ δ := hy
    rcases hy.lt_or_eq with hlt | heq
    · exact .inl (strip_mem_interior_bandSet hδ1 hi hlt)
    have hδ14 : 4 * δ < 1 / 2 + δ := by linarith [P.width_le]
    have hfl : ∀ a : ℝ, ∃ k : ℤ, a < x₀ + k ∧ x₀ + k ≤ a + 1 := fun a =>
      ⟨-⌈x₀ - a⌉ + 1, by push_cast; constructor <;>
        linarith [Int.ceil_lt_add_one (x₀ - a), Int.le_ceil (x₀ - a)]⟩
    have hint : ∀ j, j ∈ Finset.Icc 1 3 → ∀ p : ℂ, |p.im| < δ →
        P.strip j p = P.strip i ⟨x₀, y⟩ → P.strip i ⟨x₀, y⟩ ∈ interior (P.bandSet δ) :=
      fun j hj p hp he => he ▸ strip_mem_interior_bandSet hδ1 hj hp
    have hy2 : y = δ ∨ y = -δ := (abs_eq hδ0.le).1 heq
    obtain ⟨hi1, hi3⟩ := Finset.mem_Icc.1 hi
    interval_cases i
    · obtain ⟨k, hk1, hk2⟩ := hfl (1 / 2 - δ)
      rcases lt_or_ge (x₀ + k) (1 / 2 + δ) with h | h
      · refine .inl (hint 2 (by simp) ⟨y, 1 / 2 - (x₀ + k)⟩
          (abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩) ?_)
        rw [P.cross_apply hδ le_rfl (by omega) hy (abs_le.2 ⟨by linarith, by linarith⟩),
          sub_sub_cancel, P.strip_add_int]
      · rw [← P.strip_add_int 1 x₀ y k]
        rcases hy2 with rfl | rfl
        · exact .inr (.inr (.inl (.inl ⟨_, ⟨h, by linarith⟩, rfl⟩)))
        · exact .inr (.inl (.inl (.inl ⟨_, ⟨h, by linarith⟩, rfl⟩)))
    · obtain ⟨k, hk1, hk2⟩ := hfl (-δ)
      rcases lt_or_ge (x₀ + k) δ with h | h
      · refine .inl (hint 1 (by simp) ⟨1 / 2 - y, x₀ + k⟩ (abs_lt.2 ⟨hk1, h⟩) ?_)
        rw [← P.cross_apply hδ le_rfl (by omega) (abs_le.2 ⟨hk1.le, h.le⟩) hy, P.strip_add_int]
      rcases le_or_gt (x₀ + k) (1 / 2 - δ) with h' | h'
      · rw [← P.strip_add_int 2 x₀ y k]
        rcases hy2 with rfl | rfl
        · exact .inr (.inr (.inr (.inr ⟨_, ⟨h, h'⟩, rfl⟩)))
        · exact .inr (.inr (.inr (.inl ⟨_, ⟨h, h'⟩, rfl⟩)))
      rcases lt_or_ge (x₀ + k) (1 / 2 + δ) with h'' | h''
      · refine .inl (hint 3 (by simp) ⟨y, 1 / 2 - (x₀ + k)⟩
          (abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩) ?_)
        rw [P.cross_apply hδ (i := 2) (by norm_num) (by omega) hy
          (abs_le.2 ⟨by linarith, by linarith⟩), sub_sub_cancel, P.strip_add_int]
      · rw [← P.strip_add_int 2 x₀ y k]
        rcases hy2 with rfl | rfl
        · exact .inr (.inl (.inr (.inr ⟨_, ⟨h'', by linarith⟩, rfl⟩)))
        · exact .inr (.inl (.inr (.inl ⟨_, ⟨h'', by linarith⟩, rfl⟩)))
    · obtain ⟨k, hk1, hk2⟩ := hfl (-δ)
      rcases lt_or_ge (x₀ + k) δ with h | h
      · refine .inl (hint 2 (by simp) ⟨1 / 2 - y, x₀ + k⟩ (abs_lt.2 ⟨hk1, h⟩) ?_)
        rw [← P.cross_apply hδ (i := 2) (by norm_num) (by omega)
          (abs_le.2 ⟨hk1.le, h.le⟩) hy, P.strip_add_int]
      · rw [← P.strip_add_int 3 x₀ y k]
        rcases hy2 with rfl | rfl
        · exact .inr (.inr (.inl (.inr ⟨_, ⟨h, by linarith⟩, rfl⟩)))
        · exact .inr (.inl (.inl (.inr ⟨_, ⟨h, by linarith⟩, rfl⟩)))
  refine ⟨hcomp, Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => hout hL x (hnear ▸ hx))
    fun x hx => hout hL' x (hfar ▸ hx)), ?_⟩
  · rw [hcomp.isClosed.frontier_eq] at hx
    exact (hcirc x hx.1).resolve_left hx.2
  · refine Subset.antisymm (closure_minimal interior_subset hcomp.isClosed) fun x hx => ?_
    simp only [bandSet, mem_iUnion] at hx
    obtain ⟨i, hi, z, hz, rfl⟩ := hx
    have hcl : z ∈ closure {w : ℂ | |w.im| < δ} := by
      refine mem_closure_of_tendsto (f := fun t : ℝ => (⟨z.re, (1 - t) * z.im⟩ : ℂ))
        (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have : Continuous fun t : ℝ => (⟨z.re, (1 - t) * z.im⟩ : ℂ) := by
          simp only [Complex.mk_eq_add_mul_I]; fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
        show |(1 - t) * z.im| < δ
        rw [abs_mul, abs_of_pos (by linarith [ht.2] : (0 : ℝ) < 1 - t)]
        have hz' : |z.im| ≤ δ := hz
        nlinarith [abs_nonneg z.im, ht.1, ht.2]
    have hsub : P.strip i '' {w : ℂ | |w.im| < δ} ⊆ interior (P.bandSet δ) := by
      rintro _ ⟨w, hw, rfl⟩
      exact strip_mem_interior_bandSet hδ1 hi hw
    exact closure_mono hsub
      (image_closure_subset_closure_image (P.continuous i) ⟨z, hcl, rfl⟩)

end ChainPlumbing

end Surface
