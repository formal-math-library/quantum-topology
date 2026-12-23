import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolygonWord

/-!
# The levels of the segments of a polygonal ribbon graph

A segment reaches every height between those of its ends once, in a point that depends affinely on
the height, and its framing there has a nonzero horizontal part. Two segments have different
points at a height that is not that of a vertex or coupon.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {S : Shape κ Coupon}

/-- A point is known from its horizontal coordinates and its height. -/
theorem eq_of_planeCoords_eq {p q : Point} (h : planeCoords p = planeCoords q) (h' : p 1 = q 1) :
    p = q := by
  obtain ⟨h0, h2⟩ := Prod.mk.inj h
  ext i
  fin_cases i
  exacts [h0, h', h2]

@[simp]
theorem planeCoords_add (p q : Point) : planeCoords (p + q) = planeCoords p + planeCoords q := rfl

@[simp]
theorem planeCoords_sub (p q : Point) : planeCoords (p - q) = planeCoords p - planeCoords q := rfl

@[simp]
theorem planeCoords_smul (a : ℝ) (p : Point) : planeCoords (a • p) = a • planeCoords p := rfl

@[fun_prop]
theorem continuous_planeCoords : Continuous planeCoords := by
  unfold planeCoords
  fun_prop

/-- The horizontal part of a vector independent of `d` does not vanish. -/
theorem horizontalPart_ne_zero {d f : Point} (h : LinearIndependent ℝ ![d, f]) (hd : d 1 ≠ 0) :
    horizontalPart d f ≠ 0 := by
  intro h₀
  have e : f = (f 1 / d 1) • d :=
    eq_of_planeCoords_eq (by simpa [horizontalPart, sub_eq_zero] using h₀)
      (by simp [div_mul_cancel₀ _ hd])
  exact ((LinearIndependent.pair_iff' (linearIndependent_fin2_ne_zero h)).1 h (f 1 / d 1)) e.symm
where
  linearIndependent_fin2_ne_zero {d f : Point} (h : LinearIndependent ℝ ![d, f]) : d ≠ 0 := by
    simpa using h.ne_zero 0

/-- The horizontal part of a horizontal vector is the vector. -/
theorem horizontalPart_of_eq_zero {d f : Point} (hf : f 1 = 0) :
    horizontalPart d f = planeCoords f := by
  simp [horizontalPart, hf]

namespace Shape

/-- The node of a stop at the end of a segment. -/
theorem node_segmentAtStop (a : Stop S.label S.numBottom S.numTop) :
    S.node (S.segmentAtStop a) (stopArrives S.bottom S.top a) = S.stopNode a := by
  unfold segmentAtStop
  by_cases h : stopArrives S.bottom S.top a = true
  · rw [dif_pos h, h]
    simp [node]
  · rw [dif_neg h, Bool.eq_false_of_not_eq_true h]
    simp [node]

/-- The node of a vertex at the end of a segment. -/
theorem node_segmentAt (v : Fin S.numVertices) (b : Bool) :
    S.node (S.segmentAt v b) b = .inl v := by
  cases b <;> simp [node, segmentAt]

/-- A node that is neither at the bottom nor at the top is a vertex or a coupon. -/
theorem exists_eventNode_or_end (n : S.Node) :
    (∃ a, eventNode a = n) ∨ ∃ i, n = .inr (.inr i) := by
  match n with
  | .inl v => exact .inl ⟨.inl v, rfl⟩
  | .inr (.inl c) => exact .inl ⟨.inr c, rfl⟩
  | .inr (.inr i) => exact .inr ⟨i, rfl⟩

/-- A stop is known from its segment and the end of it. -/
theorem segmentAtStop_injective {a a' : Stop S.label S.numBottom S.numTop}
    (hb : stopArrives S.bottom S.top a = stopArrives S.bottom S.top a')
    (h : S.segmentAtStop a = S.segmentAtStop a') : a = a' := by
  unfold segmentAtStop at h
  by_cases ha : stopArrives S.bottom S.top a = true
  · rw [dif_pos ha, dif_pos (hb ▸ ha)] at h
    simpa using h
  · rw [dif_neg ha, dif_neg (hb ▸ ha)] at h
    simpa using h

/-- The segments at a vertex are the arriving and the departing one. -/
theorem node_eq_inl_iff {k : Fin S.numSegments} {b : Bool} {v : Fin S.numVertices} :
    S.node k b = .inl v ↔ S.segmentAt v b = k := by
  cases b <;> simp only [node, segmentAt, Equiv.symm_apply_eq]
  · rcases h : S.tail k with w | ⟨(⟨c, p⟩ | a), ha⟩ <;> simp [stopNode, eq_comm]
  · rcases h : S.head k with w | ⟨(⟨c, p⟩ | a), ha⟩ <;> simp [stopNode, eq_comm]

/-- An end of a segment at a coupon or at an end of the graph is a stop of it. -/
theorem exists_stop_of_node {k : Fin S.numSegments} {b : Bool} (h : ∀ v, S.node k b ≠ .inl v) :
    ∃ a, S.stopNode a = S.node k b ∧ S.segmentAtStop a = k ∧
      stopArrives S.bottom S.top a = b := by
  cases b
  · rcases e : S.tail k with v | ⟨a, ha⟩
    · exact absurd (by simp [node, e]) (h v)
    · exact ⟨a, by simp [node, e],
        by rw [segmentAtStop, dif_neg (by simp [ha]), ← e, Equiv.symm_apply_apply], ha⟩
  · rcases e : S.head k with v | ⟨a, ha⟩
    · exact absurd (by simp [node, e]) (h v)
    · exact ⟨a, by simp [node, e],
        by rw [segmentAtStop, dif_pos ha, ← e, Equiv.symm_apply_apply], ha⟩

/-- Only one end of one segment is at a given end of the graph. -/
theorem node_eq_end {k k' : Fin S.numSegments} {b b' : Bool} {i} (h : S.node k b = .inr (.inr i))
    (h' : S.node k' b' = .inr (.inr i)) : k = k' ∧ b = b' := by
  have key : ∀ {k : Fin S.numSegments} {b : Bool}, S.node k b = .inr (.inr i) →
      S.segmentAtStop (.inr i) = k ∧ stopArrives S.bottom S.top (.inr i : Stop S.label _ _) = b :=
          by
    intro k b hk
    obtain ⟨(p | j), ha, hs, hb⟩ := S.exists_stop_of_node (k := k) (b := b) (by simp [hk])
    · simp [stopNode, hk] at ha
    · obtain rfl : j = i := by simpa [stopNode, hk] using ha
      exact ⟨hs, hb⟩
  obtain ⟨h₁, h₂⟩ := key h
  obtain ⟨h₃, h₄⟩ := key h'
  exact ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩

end Shape

namespace Layout

variable (L : Layout S)

/-- A height is between those of the ends of a segment, these included. -/
def Reaches (k : Fin S.numSegments) (h : ℝ) : Prop :=
  (L.pos (S.node k false) 1 - h) * (L.pos (S.node k true) 1 - h) ≤ 0 ∧ L.dir k 1 ≠ 0

theorem height_eq (a : S.EventNode) : L.height a = L.pos (Shape.eventNode a) 1 := by
  cases a <;> rfl

theorem dir_apply_one (k : Fin S.numSegments) :
    L.dir k 1 = L.pos (S.node k true) 1 - L.pos (S.node k false) 1 := by
  simp [dir]

/-- A segment through a height reaches it. -/
theorem reaches_of_crossing {h : ℝ} (k : L.Crossing h) : L.Reaches k.1 h := by
  refine ⟨k.2.le, fun h₀ => ?_⟩
  rw [dir_apply_one, sub_eq_zero] at h₀
  exact absurd k.2 (by rw [h₀]; exact not_lt.2 (mul_self_nonneg _))

theorem paramAt_mul (k : Fin S.numSegments) (h : ℝ) (hd : L.dir k 1 ≠ 0) :
    L.paramAt k h * L.dir k 1 = h - L.pos (S.node k false) 1 :=
  div_mul_cancel₀ _ hd

/-- The parameter at a height that a segment reaches lies in the unit interval. -/
theorem paramAt_mem {k : Fin S.numSegments} {h : ℝ} (hk : L.Reaches k h) :
    L.paramAt k h ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hk, hd⟩ := hk
  have e := L.paramAt_mul k h hd
  have d := L.dir_apply_one k
  have : (L.paramAt k h * (L.paramAt k h - 1)) * L.dir k 1 ^ 2 ≤ 0 := by
    rw [show h = L.pos (S.node k false) 1 + L.paramAt k h * L.dir k 1 by linarith,
      show L.pos (S.node k true) 1 = L.pos (S.node k false) 1 + L.dir k 1 by linarith] at hk
    generalize L.paramAt k h = t at hk e ⊢
    linarith
  have : L.paramAt k h * (L.paramAt k h - 1) ≤ 0 :=
    nonpos_of_mul_nonpos_left this (by positivity)
  constructor <;> nlinarith

/-- The point at the parameter of a height has that height. -/
theorem point_paramAt_one {k : Fin S.numSegments} (hd : L.dir k 1 ≠ 0) (h : ℝ) :
    L.point k (L.paramAt k h) 1 = h := by
  simp [point, L.paramAt_mul k h hd]

@[simp]
theorem point_zero (k : Fin S.numSegments) : L.point k 0 = L.pos (S.node k false) := by
  simp [point]

@[simp]
theorem point_one (k : Fin S.numSegments) : L.point k 1 = L.pos (S.node k true) := by
  simp [point, dir]

/-- The place at a height is affine in the height. -/
theorem levelPoint_fst (k : Fin S.numSegments) (h h' : ℝ) :
    (L.levelPoint k h h').1 = planeCoords (L.pos (S.node k false)) +
      (h - L.pos (S.node k false) 1) • (L.dir k 1)⁻¹ • planeCoords (L.dir k) := by
  simp [levelPoint, point, paramAt, smul_smul, div_eq_mul_inv]

@[fun_prop]
theorem continuous_levelPoint (k : Fin S.numSegments) :
    Continuous fun p : ℝ × ℝ => L.levelPoint k p.1 p.2 := by
  unfold levelPoint horizontalPart planeCoords point frameAt paramAt
  fun_prop

variable {L} (hL : L.IsAdmissible)
include hL

theorem IsAdmissible.dir_ne_zero (k : Fin S.numSegments) : L.dir k ≠ 0 := by
  simpa using (hL.independent k 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0

/-- The framing at a height that a segment reaches is nonzero. -/
theorem IsAdmissible.levelPoint_snd_ne_zero {k : Fin S.numSegments} {h : ℝ}
    (hk : L.Reaches k h) (h' : ℝ) : (L.levelPoint k h' h).2 ≠ 0 :=
  horizontalPart_ne_zero (hL.independent k _ (L.paramAt_mem hk)) hk.2

/-- Two segments that reach a height in the same place are equal, or share a node there. -/
theorem IsAdmissible.eq_or_node_eq {k k' : Fin S.numSegments} {h g g' : ℝ}
    (hk : L.Reaches k h) (hk' : L.Reaches k' h)
    (e : (L.levelPoint k h g).1 = (L.levelPoint k' h g').1) :
    k = k' ∨ ∃ b b' : Bool, S.node k b = S.node k' b' ∧ L.pos (S.node k b) 1 = h := by
  have e' : L.point k (L.paramAt k h) = L.point k' (L.paramAt k' h) :=
    eq_of_planeCoords_eq e (by rw [L.point_paramAt_one hk.2, L.point_paramAt_one hk'.2])
  obtain ⟨rfl, -⟩ | ⟨b, b', hb, -, hn⟩ :=
    hL.embedded k k' _ (L.paramAt_mem hk) _ (L.paramAt_mem hk') e'
  · exact .inl rfl
  refine .inr ⟨b, b', hn, ?_⟩
  have := L.point_paramAt_one hk.2 h
  cases b <;> simpa [hb] using this

/-- Away from the heights of vertices and coupons segments have different places. -/
theorem IsAdmissible.levelPoint_injective {k k' : Fin S.numSegments} {h g g' : ℝ}
    (hk : L.Reaches k h) (hk' : L.Reaches k' h) (hh : ∀ a, L.height a ≠ h)
    (e : (L.levelPoint k h g).1 = (L.levelPoint k' h g').1) : k = k' := by
  obtain rfl | ⟨b, b', hn, hb⟩ := hL.eq_or_node_eq hk hk' e
  · rfl
  obtain ⟨a, ha⟩ | ⟨i, hi⟩ := S.exists_eventNode_or_end (S.node k b)
  · exact absurd hb (by rw [← ha, ← L.height_eq]; exact hh a)
  · exact (S.node_eq_end hi (hn ▸ hi)).1

end Layout

end Canon.Skein.RibbonLevel

end
