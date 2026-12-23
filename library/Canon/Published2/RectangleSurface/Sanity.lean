/-
Tests for surfaces glued from rectangles.
-/
import Canon.Lemmas.Links2.Graph.Growth
import Canon.Lemmas.Links2.RectangleSurface.CatMap
import Canon.Published2.RectangleSurface

/-!
# Tests for surfaces glued from rectangles

* A link and its reversal have the same rectangle, turned by half a turn, and apart from this no two
  points in the open rectangles are glued.
* The corners of the rectangles at a vertex are joined in their cyclic order, and the faces run
  along the left sides of the links.
* The rectangle of a single edge, with its long sides glued to each other and its short sides
  folded, is a sphere, the pillow with four corners.
* The rectangles of the map `a ↦ a a b`, `b ↦ a b` of two loops are glued to a torus, and the
  homeomorphism that stretches them is the cat map.
* The factor is the growth rate of the map.  So the identity has no rectangles.
-/

namespace Published2.RectangleSurface.Sanity

open Set Real

section Gluing

variable {V L : Type} {Γ : FatGraph V L} {length width : L → ℝ}
  (faces : CircleFolding Γ.facePerm length) (vertices : CircleFolding Γ.next width)

/-- Property. A link and its reversal have the same rectangle, turned by half a turn. -/
theorem mk_reverse (i : L) (z : rectangle length width i) (w : rectangle length width (Γ.reverse i))
    (h : (z + w : ℂ) = ⟨length i, width i⟩) :
    Quot.mk (Glued faces vertices) ⟨i, z⟩ = Quot.mk _ ⟨Γ.reverse i, w⟩ :=
  Quot.sound (.turn i z w h)

/-- Property. If the contour function at the end of a link is the distance from the corner, this
side is folded at its middle. -/
theorem mk_eq_of_height_eq_norm (i : L)
    (h : ∀ t : ℝ, vertices.height i t = ‖(t : UnitAddCircle)‖) (z w : rectangle length width i)
    (hz : z.1.re = length i) (hw : w.1.re = length i) (him : z.1.im + w.1.im = 1) :
    Quot.mk (Glued faces vertices) ⟨i, z⟩ = Quot.mk _ ⟨i, w⟩ := by
  refine Quot.sound (.vertex i i z w hz hw ⟨0, rfl, ?_⟩)
  have hz0 : 0 ≤ z.1.im := z.2.2.1
  have hw0 : 0 ≤ w.1.im := w.2.2.1
  rw [Finset.sum_range_zero, zero_add, eq_sub_of_add_eq' him, funext h]
  exact UnitAddCircle.treeSetoid_norm ⟨hz0, by linarith⟩

/-- Property. The end of the left side of a link is the start of the left side of the next link on
the boundary of the face. -/
theorem mk_facePerm (i : L) (z : rectangle length width i)
    (w : rectangle length width (Γ.facePerm i)) (hz : (z : ℂ) = ⟨length i, width i⟩)
    (hw : (w : ℂ) = ⟨0, width (Γ.facePerm i)⟩) :
    Quot.mk (Glued faces vertices) ⟨i, z⟩ = Quot.mk _ ⟨Γ.facePerm i, w⟩ := by
  refine Quot.sound (.face _ _ _ _ (by rw [hz]) (by rw [hw]) ⟨1, rfl, ?_⟩)
  rw [hz, hw, Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply, add_zero]

/-- Property. The left corner at the end of a link is the right corner at the end of the next link
at its vertex. -/
theorem mk_next (i : L) (z : rectangle length width i) (w : rectangle length width (Γ.next i))
    (hz : (z : ℂ) = ⟨length i, width i⟩) (hw : (w : ℂ) = ⟨length (Γ.next i), 0⟩) :
    Quot.mk (Glued faces vertices) ⟨i, z⟩ = Quot.mk _ ⟨Γ.next i, w⟩ := by
  refine Quot.sound (.vertex _ _ _ _ (by rw [hz]) (by rw [hw]) ⟨1, rfl, ?_⟩)
  rw [hz, hw, Finset.sum_range_one, pow_zero, Equiv.Perm.one_apply, add_zero]

/-- Property. The contour function seen from an arc further along the circle. -/
theorem height_pow {D : Type} {σ : Equiv.Perm D} {a : D → ℝ} (h : CircleFolding σ a) (d : D) (n : ℕ)
    (t : ℝ) :
    h.height ((σ ^ n) d) t = h.height d (∑ k ∈ Finset.range n, a ((σ ^ k) d) + t) :=
  h.height_pow d n t

end Gluing

section Folding

variable {V L : Type} {Γ : FatGraph V L} {f : GraphMap Γ.toLinkGraph Γ.toLinkGraph} (F : Folding f)

/-- Property. The points of the open rectangles are glued only to themselves, seen from the two ends
of the edge. -/
theorem eq_or_eq_of_mk_eq (i j : L) (z : rectangle F.length F.width i)
    (w : rectangle F.length F.width j) (hre : z.1.re ∈ Ioo 0 (F.length i))
    (him : z.1.im ∈ Ioo 0 (F.width i)) (h : (Quot.mk _ ⟨i, z⟩ : F.Surface) = Quot.mk _ ⟨j, w⟩) :
    j = i ∧ (w : ℂ) = z ∨ j = Γ.reverse i ∧ (z + w : ℂ) = ⟨F.length i, F.width i⟩ := by
  let P : (Σ i, rectangle F.length F.width i) → Prop := fun q =>
    q.1 = i ∧ (q.2 : ℂ) = z ∨ q.1 = Γ.reverse i ∧ (z + q.2 : ℂ) = ⟨F.length i, F.width i⟩
  have hin : ∀ q, P q → q.2.1.re ∈ Ioo 0 (F.length q.1) ∧ q.2.1.im ∈ Ioo 0 (F.width q.1) := by
    rintro ⟨k, u⟩ (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · change u.1.re ∈ Ioo 0 (F.length k) ∧ u.1.im ∈ Ioo 0 (F.width k)
      rw [show (u : ℂ) = z from h]
      exact ⟨hre, him⟩
    · have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp only [Complex.add_re, Complex.add_im] at h1 h2
      simp only [F.length_reverse, F.width_reverse, mem_Ioo] at hre him ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hre.1, hre.2, him.1, him.2]
  have key : ∀ p q, Glued F.faces F.vertices p q → (P p ↔ P q) := by
    rintro _ _ (⟨k, u, v, e⟩ | ⟨k, l, u, v, hu, hv, -⟩ | ⟨k, l, u, v, hu, hv, -⟩)
    · change k = i ∧ (u : ℂ) = z ∨ k = Γ.reverse i ∧ (z + u : ℂ) = ⟨F.length i, F.width i⟩ ↔
        Γ.reverse k = i ∧ (v : ℂ) = z ∨
          Γ.reverse k = Γ.reverse i ∧ (z + v : ℂ) = ⟨F.length i, F.width i⟩
      constructor
      · rintro (⟨rfl, h'⟩ | ⟨rfl, h'⟩)
        · exact Or.inr ⟨rfl, h' ▸ e⟩
        · rw [F.length_reverse, F.width_reverse, ← h', add_comm (z : ℂ)] at e
          exact Or.inl ⟨Γ.reverse_reverse i, add_left_cancel e⟩
      · rintro (⟨rfl, h'⟩ | ⟨h', h''⟩)
        · refine Or.inr ⟨(Γ.reverse_reverse k).symm, ?_⟩
          rw [F.length_reverse, F.width_reverse, ← e, ← h', add_comm]
        · obtain rfl : k = i := by rw [← Γ.reverse_reverse k, h', Γ.reverse_reverse]
          exact Or.inl ⟨rfl, add_right_cancel (e.trans h''.symm)⟩
    · exact iff_of_false (fun hp => (hin _ hp).2.2.ne hu) fun hp => (hin _ hp).2.2.ne hv
    · exact iff_of_false (fun hp => (hin _ hp).1.2.ne hu) fun hp => (hin _ hp).1.2.ne hv
  have hP : Quot.lift P (fun p q h => propext (key p q h)) (Quot.mk _ ⟨i, z⟩) := Or.inl ⟨rfl, rfl⟩
  rw [show Quot.mk (Glued F.faces F.vertices) ⟨i, z⟩ = Quot.mk _ ⟨j, w⟩ from h] at hP
  exact hP

/-- Property. The surface is compact. -/
theorem compactSpace_surface : CompactSpace F.Surface := by
  have := Γ.finite_links
  have : ∀ i, CompactSpace (rectangle F.length F.width i) := fun i =>
    isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)
  exact inferInstanceAs (CompactSpace (Quot (Glued F.faces F.vertices)))

/-- Property. The factor is the growth rate of the map. -/
theorem growth_eq_factor [Nonempty L] [Fintype (Graph.Edge Γ.toLinkGraph)]
    [DecidableEq (Graph.Edge Γ.toLinkGraph)] : f.growth = F.factor :=
  f.growth_eq_of_isMetric (fun i => ⟨F.length_pos i, F.length_reverse i⟩) F.sum_length

/-- Non-example. The identity of a fat graph with an edge has no rectangles. -/
theorem isEmpty_folding_id [Nonempty L] : IsEmpty (Folding (GraphMap.id Γ.toLinkGraph)) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty L›
  have h : F.length i = F.factor * F.length i := by simpa [GraphMap.id] using F.sum_length i
  nlinarith [F.length_pos i, F.one_lt_factor]

/-- Example. For the map `a ↦ a a b`, `b ↦ a b` of the two loops on the torus the rectangles are
glued to a torus. The homeomorphism that stretches them is the cat map, and the factor is the square
of the golden ratio. -/
theorem exists_folding_catMap : ∃ F : Folding GraphMap.catMap, F.factor = goldenRatio ^ 2 ∧
    ∃ e : F.Surface ≃ₜ UnitAddCircle × UnitAddCircle,
      ∀ p : F.Surface, e (F.stretch p) = (2 • (e p).1 + (e p).2, (e p).1 + (e p).2) := by
  refine ⟨CatMap.folding, ?_, CatMap.homeomorph, fun p => ?_⟩
  · rw [goldenRatio_sq]
    change 2 + (goldenRatio - 1) = _
    ring
  · exact CatMap.homeomorph.apply_symm_apply _

end Folding

section Pillow

/-- The contour functions of the circle around the face of the segment. -/
theorem circleLength_face (i : Bool) :
    circleLength FatGraph.segment.facePerm (fun _ => 1 / 2) i = 1 := by
  have h : {e | FatGraph.segment.facePerm.SameCycle i e} = univ :=
    eq_univ_of_forall fun e => by
      rcases eq_or_ne i e with rfl | h
      · exact .refl _ _
      · exact ⟨1, (Bool.eq_not.2 h.symm).symm⟩
  rw [circleLength, h, finsum_mem_univ, finsum_eq_sum_of_fintype]
  norm_num

theorem circleLength_vertex (i : Bool) :
    circleLength FatGraph.segment.next (fun _ => 1) i = 1 := by
  have h : {e | FatGraph.segment.next.SameCycle i e} = {i} :=
    ext fun e => ⟨fun ⟨n, hn⟩ => (show i = e by simpa [FatGraph.segment] using hn).symm,
      fun h => h ▸ .refl _ _⟩
  rw [circleLength, h, finsum_mem_singleton]

/-- The folding of the circle around the face of the segment, at the start of the first link. -/
noncomputable def face : CircleFolding FatGraph.segment.facePerm fun _ => 1 / 2 where
  height i t := ‖(t : UnitAddCircle) + ((if i then 0 else 1 / 2 : ℝ) : UnitAddCircle)‖
  height_perm i t := by
    cases i
    · change ‖(t : UnitAddCircle) + ((0 : ℝ) : UnitAddCircle)‖ =
        ‖((1 / 2 + t : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)‖
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add_period 1 (t + 0)]
      ring_nf
    · change ‖(t : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle)‖ =
        ‖((1 / 2 + t : ℝ) : UnitAddCircle) + ((0 : ℝ) : UnitAddCircle)‖
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]
      ring_nf
  isContour i := by
    rw [circleLength_face]
    exact ⟨_, UnitAddCircle.isContour_norm_add _, fun t => rfl⟩

/-- The foldings of the circles around the vertices of the segment, at a corner. -/
noncomputable def vertex : CircleFolding FatGraph.segment.next fun _ => 1 where
  height _ t := ‖(t : UnitAddCircle)‖
  height_perm _ t := by
    rw [add_comm, AddCircle.coe_add_period]
  isContour i := by
    rw [circleLength_vertex]
    exact ⟨_, UnitAddCircle.isContour_norm_add 0, fun t => by rw [add_zero]⟩

/-- The rectangle of the edge, seen in the direction of a link. -/
abbrev Rect (i : Bool) : Set ℂ := rectangle (fun _ => 1 / 2) (fun _ => 1) i

/-- The class of a point of the rectangle. -/
abbrev mk (i : Bool) (z : Rect i) : Quot (Glued face vertex) := Quot.mk _ ⟨i, z⟩

/-- The sign of a link of the segment. -/
noncomputable def sign (i : Bool) : ℝ := if i then 1 else -1

/-- The cosine at a point of the circle around the face, seen from the start of a link. -/
theorem cos_face (i : Bool) (t : ℝ) :
    cos (2 * π * (t + if i then 0 else 1 / 2)) = sign i * cos (2 * π * t) := by
  cases i
  · rw [show 2 * π * (t + if false = true then 0 else 1 / 2) = 2 * π * t + π by simp; ring,
      cos_add_pi]
    simp [sign]
  · simp [sign]

/-- The point of the pillow at a point of the rectangle. -/
noncomputable def toPillow (q : Σ i, Rect i) : ℝ × ℝ × ℝ :=
  (sign q.1 * cos (2 * π * q.2.1.re),
    sign q.1 * (sin (2 * π * q.2.1.re) * sin (2 * π * q.2.1.im)), cos (2 * π * q.2.1.im))

theorem toPillow_eq_of_glued {p q : Σ i, Rect i} (h : Glued face vertex p q) :
    toPillow p = toPillow q := by
  rcases h with ⟨i, z, w, h⟩ | ⟨i, j, z, w, hz, hw, n, rfl, h, -⟩ |
    ⟨i, j, z, w, hz, hw, n, rfl, h, -⟩
  · have h1 : w.1.re = 1 / 2 - z.1.re := eq_sub_of_add_eq' (congrArg Complex.re h)
    have h2 : w.1.im = 1 - z.1.im := eq_sub_of_add_eq' (congrArg Complex.im h)
    have h3 : sign (FatGraph.segment.reverse i) = -sign i := by
      cases i <;> simp [sign, FatGraph.segment]
    simp only [toPillow, h1, h2, h3, mul_sub]
    rw [show 2 * π * (1 / 2) = π by ring, mul_one, cos_pi_sub, sin_pi_sub, cos_two_pi_sub,
      sin_two_pi_sub]
    ext <;> ring
  · have h1 : face.height i z.1.re =
        face.height ((FatGraph.segment.facePerm ^ n) i) w.1.re :=
      h.trans (face.height_pow i n w.1.re).symm
    have h2 := UnitAddCircle.cos_eq_cos_of_norm_eq (s := z.1.re + if i then 0 else 1 / 2)
      (t := w.1.re + if (FatGraph.segment.facePerm ^ n) i then 0 else 1 / 2)
      (by rw [AddCircle.coe_add, AddCircle.coe_add]; exact h1)
    rw [cos_face, cos_face] at h2
    have hz' : z.1.im = 1 := hz
    have hw' : w.1.im = 1 := hw
    simp only [toPillow, h2, hz', hw', mul_one, sin_two_pi, mul_zero]
  · have h1 : vertex.height i z.1.im =
        vertex.height ((FatGraph.segment.next ^ n) i) w.1.im :=
      h.trans (vertex.height_pow i n w.1.im).symm
    have h2 := UnitAddCircle.cos_eq_cos_of_norm_eq h1
    have h3 : (FatGraph.segment.next ^ n) i = i := by simp [FatGraph.segment]
    have hz' : 2 * π * z.1.re = π := by rw [show z.1.re = 1 / 2 from hz]; ring
    have hw' : 2 * π * w.1.re = π := by rw [show w.1.re = 1 / 2 from hw]; ring
    simp only [toPillow, h2, h3, hz', hw', sin_pi, zero_mul]

/-- The turned point of a rectangle. -/
noncomputable def turn (i : Bool) (z : Rect i) : Rect (!i) :=
  ⟨⟨1 / 2 - z.1.re, 1 - z.1.im⟩,
    ⟨(⟨sub_nonneg.2 z.2.1.2, sub_le_self _ z.2.1.1⟩ : 1 / 2 - z.1.re ∈ Icc (0 : ℝ) (1 / 2)),
      (⟨sub_nonneg.2 z.2.2.2, sub_le_self _ z.2.2.1⟩ : 1 - z.1.im ∈ Icc (0 : ℝ) 1)⟩⟩

theorem mk_turn (i : Bool) (z : Rect i) : mk i z = mk (!i) (turn i z) :=
  mk_reverse face vertex i z (turn i z) (Complex.ext (add_sub_cancel _ _) (add_sub_cancel _ _))

/-- The long sides are glued to each other. -/
theorem mk_long (z w : Rect true) (hre : z.1.re = w.1.re) (hz : z.1.im = 1)
    (hw : w.1.im = 0) : mk true z = mk true w := by
  have h2 : face.height true = fun t : ℝ => ‖(t : UnitAddCircle)‖ :=
    funext fun t => congrArg norm (add_zero (t : UnitAddCircle))
  refine (Quot.sound (.face true false z (turn true w) hz ?_ ⟨1, rfl, ?_⟩)).trans
    (mk_turn true w).symm
  · change 1 - w.1.im = 1
    rw [hw, sub_zero]
  · rw [h2, Finset.sum_range_one]
    convert UnitAddCircle.treeSetoid_norm (s := z.1.re) ⟨z.2.1.1, z.2.1.2.trans (by
      change (1 / 2 : ℝ) ≤ 1
      norm_num)⟩ using 1
    change 1 / 2 + (1 / 2 - w.1.re) = 1 - z.1.re
    rw [hre]
    ring

/-- The short sides are folded. -/
theorem mk_short (i : Bool) (z w : Rect i) (hz : z.1.re = 1 / 2) (hw : w.1.re = 1 / 2)
    (him : w.1.im = 1 - z.1.im) : mk i z = mk i w :=
  mk_eq_of_height_eq_norm face vertex i (fun _ => rfl) z w hz hw (by rw [him, add_sub_cancel])

/-- Points of the rectangle with the same point of the pillow are glued. -/
theorem mk_eq_of_toPillow_eq (z w : Rect true)
    (h : toPillow ⟨true, z⟩ = toPillow ⟨true, w⟩) : mk true z = mk true w := by
  simp only [toPillow, sign, if_true, one_mul, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hz1 : 0 ≤ z.1.re ∧ z.1.re ≤ 1 / 2 := z.2.1
  have hw1 : 0 ≤ w.1.re ∧ w.1.re ≤ 1 / 2 := w.2.1
  have hz2 : 0 ≤ z.1.im ∧ z.1.im ≤ 1 := z.2.2
  have hw2 : 0 ≤ w.1.im ∧ w.1.im ≤ 1 := w.2.2
  have hπ := pi_pos
  have hre : z.1.re = w.1.re := by
    have := injOn_cos (x₁ := 2 * π * z.1.re) (x₂ := 2 * π * w.1.re)
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ h1
    exact mul_left_cancel₀ two_pi_pos.ne' this
  have him : w.1.im = z.1.im ∨ w.1.im = 1 - z.1.im := by
    have key : ∀ y : ℝ, cos (2 * π * |y - 1 / 2|) = -cos (2 * π * y) := fun y => by
      rw [show 2 * π * |y - 1 / 2| = |2 * π * y - π| by
        rw [show 2 * π * y - π = 2 * π * (y - 1 / 2) by ring, abs_mul, abs_of_pos two_pi_pos],
        cos_abs, cos_sub_pi]
    have hb : ∀ y : ℝ, 0 ≤ y ∧ y ≤ 1 → 2 * π * |y - 1 / 2| ∈ Icc 0 π := fun y hy => by
      have : |y - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      exact ⟨by positivity, by nlinarith⟩
    have := injOn_cos (hb _ hz2) (hb _ hw2) (by rw [key, key, h3])
    rcases abs_eq_abs.1 (mul_left_cancel₀ two_pi_pos.ne' this) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases him with him | him
  · exact congrArg (mk true) (Subtype.ext (Complex.ext hre him.symm))
  · rw [← hre, him, mul_sub, mul_one, sin_two_pi_sub, mul_neg, self_eq_neg, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · rcases hz1.2.eq_or_lt with h4 | h4
      · exact mk_short true z w h4 (hre ▸ h4) him
      · have h5 : z.1.re = 0 := by
          have := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h2
          simpa [hπ.ne'] using this
        rw [mk_turn true z, mk_turn true w]
        refine mk_short false _ _ ?_ ?_ ?_
        · change 1 / 2 - z.1.re = 1 / 2
          rw [h5, sub_zero]
        · change 1 / 2 - w.1.re = 1 / 2
          rw [← hre, h5, sub_zero]
        · change 1 - w.1.im = 1 - (1 - z.1.im)
          rw [him]
    · obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h2
      have h4 : (n : ℝ) = 2 * z.1.im := mul_right_cancel₀ hπ.ne' (by rw [hn]; ring)
      have h5 : (0 : ℤ) ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) ≤ n)
      have h6 : n ≤ 2 := by exact_mod_cast (by linarith : (n : ℝ) ≤ 2)
      interval_cases n
      · have h7 : z.1.im = 0 := by push_cast at h4; linarith
        exact (mk_long w z hre.symm (by rw [him, h7, sub_zero]) h7).symm
      · refine congrArg (mk true) (Subtype.ext (Complex.ext hre ?_))
        push_cast at h4
        linarith
      · have h7 : z.1.im = 1 := by push_cast at h4; linarith
        exact mk_long z w hre h7 (by rw [him, h7, sub_self])

/-- Every point of the surface lies in the rectangle, seen from the start of the first link. -/
theorem exists_mk_eq (q : Quot (Glued face vertex)) : ∃ z, mk true z = q := by
  obtain ⟨⟨i, z⟩, rfl⟩ := Quot.exists_rep q
  cases i
  · exact ⟨turn false z, (mk_turn false z).symm⟩
  · exact ⟨z, rfl⟩

theorem toPillow_mem (q : Σ i, Rect i) : toPillow q ∈
    {p : ℝ × ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2.2| ≤ 1 ∧ p.2.1 ^ 2 = (1 - p.1 ^ 2) * (1 - p.2.2 ^ 2)} := by
  have h1 : sign q.1 ^ 2 = 1 := by cases q.1 <;> simp [sign]
  have h2 : |sign q.1| = 1 := by cases q.1 <;> simp [sign]
  refine ⟨?_, abs_cos_le_one _, ?_⟩
  · simp only [toPillow, abs_mul, h2, one_mul, abs_cos_le_one]
  · simp only [toPillow, mul_pow, h1, one_mul, sin_sq]

/-- Every point of the pillow is reached. -/
theorem exists_toPillow_eq {a b c : ℝ} (ha : |a| ≤ 1) (hc : |c| ≤ 1)
    (hb : b ^ 2 = (1 - a ^ 2) * (1 - c ^ 2)) : ∃ q, toPillow q = (a, b, c) := by
  have hπ := two_pi_pos
  have ha' := cos_arccos (abs_le.1 ha).1 (abs_le.1 ha).2
  have hc' := cos_arccos (abs_le.1 hc).1 (abs_le.1 hc).2
  have key : ∀ y ∈ Icc (0 : ℝ) 1, cos (2 * π * y) = c → sin (arccos a) * sin (2 * π * y) = b →
      ∃ q, toPillow q = (a, b, c) := fun y hy h1 h2 => by
    have hx : 2 * π * (arccos a / (2 * π)) = arccos a := by field_simp
    refine ⟨⟨true, ⟨arccos a / (2 * π), y⟩, ⟨(⟨by positivity [arccos_nonneg a], ?_⟩ :
      arccos a / (2 * π) ∈ Icc (0 : ℝ) (1 / 2)), hy⟩⟩, ?_⟩
    · rw [div_le_iff₀ hπ]
      linarith [arccos_le_pi a]
    · simp only [toPillow, sign, if_true, one_mul, hx, ha', h1, h2]
  have hy : 2 * π * (arccos c / (2 * π)) = arccos c := by field_simp
  have hy' : arccos c / (2 * π) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (arccos_nonneg c) hπ.le, by
      rw [div_le_iff₀ hπ]
      linarith [arccos_le_pi c, pi_pos]⟩
  have hb' : (sin (arccos a) * sin (arccos c)) ^ 2 = b ^ 2 := by
    rw [mul_pow, sin_sq, sin_sq, ha', hc', hb]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb' with h | h
  · exact key _ hy' (by rw [hy, hc']) (by rw [hy, h])
  · refine key (1 - arccos c / (2 * π)) ⟨sub_nonneg.2 hy'.2, sub_le_self _ hy'.1⟩ ?_ ?_
    · rw [mul_sub, mul_one, hy, cos_two_pi_sub, hc']
    · rw [mul_sub, mul_one, hy, sin_two_pi_sub, mul_neg, h, neg_neg]

/-- Example. If the long sides of a rectangle are glued to each other and its short sides are
folded, the surface is a pillow: a sphere with four corners. -/
theorem nonempty_homeomorph_pillow : Nonempty (Quot (Glued face vertex) ≃ₜ
    {p : ℝ × ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2.2| ≤ 1 ∧ p.2.1 ^ 2 = (1 - p.1 ^ 2) * (1 - p.2.2 ^ 2)}) := by
  have : ∀ i, CompactSpace (Rect i) := fun i =>
    isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)
  let f : Quot (Glued face vertex) → {p : ℝ × ℝ × ℝ | |p.1| ≤ 1 ∧ |p.2.2| ≤ 1 ∧
      p.2.1 ^ 2 = (1 - p.1 ^ 2) * (1 - p.2.2 ^ 2)} :=
    Quot.lift (fun q => ⟨toPillow q, toPillow_mem q⟩) fun p q h =>
      Subtype.ext (toPillow_eq_of_glued h)
  have hf : Continuous f := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (continuous_sigma fun i => ?_) _)
    simp only [toPillow]
    fun_prop
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fun p q h => ?_, ?_⟩)⟩
  · obtain ⟨z, rfl⟩ := exists_mk_eq p
    obtain ⟨w, rfl⟩ := exists_mk_eq q
    exact mk_eq_of_toPillow_eq z w (congrArg Subtype.val h)
  · rintro ⟨⟨a, b, c⟩, ha, hc, hb⟩
    obtain ⟨q, hq⟩ := exists_toPillow_eq ha hc hb
    exact ⟨Quot.mk _ q, Subtype.ext hq⟩

end Pillow

end Published2.RectangleSurface.Sanity
