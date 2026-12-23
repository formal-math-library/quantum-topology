/-
Tests for `Canon.Tangle.Diagram`: generic projections, crossings and their signs, and isotopy of
plane diagrams of tangles.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.DiagramExamples
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MarkedExamples
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.ChainIsotopy
import Canon.Lemmas.Tangle.IsolatedCrossings
import Canon.Lemmas.Tangle.DiagramIsotopyCrossings
import Canon.Lemmas.Tangle.CrossingCount
import Canon.Lemmas.Tangle.CrossingOrder
import Canon.Lemmas.Tangle.DepthDiagram
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.TiltedHopf
import Canon.Lemmas.Tangle.WidenBox
import Canon.Lemmas.Tangle.FingerExample
import Canon.Lemmas.Tangle.MoveExamples
import Canon.Lemmas.FurtherNotions.DiagramIsotopicWidth
import Canon.Tangle.Elementary
import Canon.Tangle.SingularStringLink

namespace TangleB

open Set Filter Topology

/-! ### The tangles used as examples

The elementary crossing `TangleB.crossing` and the vertical strands `TangleB.strands` are those of
`Canon.Tangle.Elementary`; the other tangles of the tests below are given by these formulas. -/

/-- The strand with a cusp, in the box of width and height `1`: its height is stationary at the
parameter `1/2`, where the strand runs in the direction of the projection. -/
theorem cuspTangle_arc_apply (t : ℝ) : cuspTangle.width = 1 ∧ cuspTangle.height = 1 ∧
    cuspTangle.arc 0 t = (1 / 2, t * (1 - t) * (1 - 2 * t), 4 * (t - 1 / 2) ^ 3 + 1 / 2) :=
  ⟨rfl, rfl, rfl⟩

/-- The two strands with a tangency, in the box of width `3` and height `1`: a vertical line and
a parabola that touches it at height `1/2`, at a different depth. -/
theorem tangentTangle_arc_apply (t : ℝ) : tangentTangle.width = 3 ∧ tangentTangle.height = 1 ∧
    tangentTangle.arc 0 t = (1, 0, t) ∧
    tangentTangle.arc 1 t = (1 + (2 * t - 1) ^ 2, t * (1 - t), t) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The three strands through one point of the plane, in the box of width `4` and height `1`:
two diagonals and a vertical line, at three different depths. -/
theorem tripleTangle_arc_apply (t : ℝ) : tripleTangle.width = 4 ∧ tripleTangle.height = 1 ∧
    tripleTangle.arc 0 t = (1 + 2 * t, -(t * (1 - t)), t) ∧
    tripleTangle.arc 1 t = (3 - 2 * t, t * (1 - t), t) ∧ tripleTangle.arc 2 t = (2, 0, t) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The bent strands, in the box of width `2` and height `1`: the strand from `(1, 0, 0)` to
`(1, 0, 1)` in the plane `y = 0`, straight at `s ≤ 0` and bent to the right at `s > 0`. -/
theorem bentStrand_arc_apply (s t : ℝ) : (bentStrand s).width = 2 ∧ (bentStrand s).height = 1 ∧
    (bentStrand s).arc 0 t = (1 + Real.smoothTransition s * (t * (1 - t)), 0, t) :=
  ⟨rfl, rfl, rfl⟩

/-- The sliding strands, in the box of width and height `1`: a vertical strand over the point
`x = 1/3` of the bottom line at `s ≤ 0`, moving to `x = 2/3` at `s ≥ 1`. -/
theorem slidingStrand_arc_apply (s t : ℝ) :
    (slidingStrand s).width = 1 ∧ (slidingStrand s).height = 1 ∧
    (slidingStrand s).arc 0 t = (1 / 3 + Real.smoothTransition s / 3, 0, t) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Generic projections -/

/-- The elementary crossings `X₊` and `X₋`, with any directions of their strands, are in generic
position. -/
theorem hasGenericProjection_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).HasGenericProjection :=
  hasGenericProjection_crossing_directed pos up₀ up₁

/-- A single strand, straight or bent, is in generic position. -/
theorem hasGenericProjection_bentStrand (s : ℝ) : (bentStrand s).HasGenericProjection :=
  (isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _).hasGenericProjection
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j _ _ _ _ _ => Or.inl (Subsingleton.elim i j))

/-- A tangle whose projection has a cusp is not in generic position. -/
theorem not_hasGenericProjection_cuspTangle : ¬ cuspTangle.HasGenericProjection := by
  intro h
  refine h.1 (cuspTangle.arc 0 (1 / 2), deriv (cuspTangle.arc 0) (1 / 2))
    (Or.inl ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩) ?_
  show proj (deriv cuspArc (1 / 2)) = 0
  rw [deriv_cuspArc_half]
  rfl

/-- A tangle whose projection has a tangency is not in generic position. -/
theorem not_hasGenericProjection_tangentTangle : ¬ tangentTangle.HasGenericProjection := by
  intro h
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 := tangentTangle_isGraphOf.mem_jets.2 ⟨0, 1 / 2, hm, rfl⟩
  have h1 := tangentTangle_isGraphOf.mem_jets.2 ⟨1, 1 / 2, hm, rfl⟩
  refine h.2.1 _ h0 _ h1 ?_ ?_ ?_
  · intro e
    have e' : tangentY 0 (1 / 2) = tangentY 1 (1 / 2) := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    norm_num [tangentY] at e'
  · show ((tangentX 0 (1 / 2), (1 / 2 : ℝ)) : ℝ × ℝ) = (tangentX 1 (1 / 2), 1 / 2)
    rw [tangentX_half, tangentX_half]
  · simp only [proj, det2, deriv_tangentX_half]
    norm_num

/-- The three strands of `tripleTangle` pass over one point of the plane at three different
depths. -/
theorem tripleTangle_triple : ∃ p ∈ tripleTangle.carrier, ∃ q ∈ tripleTangle.carrier,
    ∃ r ∈ tripleTangle.carrier, proj p = proj q ∧ proj q = proj r ∧ p ≠ q ∧ q ≠ r ∧ p ≠ r := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : ∀ i, (tripleX i (1 / 2), tripleY i (1 / 2), (1 / 2 : ℝ)) ∈ tripleTangle.carrier :=
    fun i => tripleTangle_isGraphOf.point_mem_carrier i hm
  have hproj : ∀ i j, proj (tripleX i (1 / 2), tripleY i (1 / 2), (1 / 2 : ℝ)) =
      proj (tripleX j (1 / 2), tripleY j (1 / 2), (1 / 2 : ℝ)) := by
    intro i j
    show ((tripleX i (1 / 2), (1 / 2 : ℝ)) : ℝ × ℝ) = (tripleX j (1 / 2), 1 / 2)
    rw [tripleX_half, tripleX_half]
  have hne : ∀ i j : Fin 3, i ≠ j → (tripleX i (1 / 2), tripleY i (1 / 2), (1 / 2 : ℝ)) ≠
      (tripleX j (1 / 2), tripleY j (1 / 2), (1 / 2 : ℝ)) := by
    intro i j hij e
    have e' : tripleY i (1 / 2) = tripleY j (1 / 2) := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    fin_cases i <;> fin_cases j <;> simp [tripleY] at hij e' <;> norm_num at e'
  exact ⟨_, hp 0, _, hp 1, _, hp 2, hproj 0 1, hproj 1 2, hne 0 1 (by decide),
    hne 1 2 (by decide), hne 0 2 (by decide)⟩

/-- A tangle whose projection has a triple point is not in generic position. -/
theorem not_hasGenericProjection_tripleTangle : ¬ tripleTangle.HasGenericProjection := by
  intro h
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, n1, n2, n3⟩ := tripleTangle_triple
  rcases h.2.2 p hp q hq r hr h1 h2 with e | e | e
  · exact n1 e
  · exact n2 e
  · exact n3 e

/-- The points of the cap and of the cup lie in the plane `y = 0`, and so do their velocities,
which do not vanish. -/
theorem cap_cup_planar (top rightward : Bool) :
    (∀ p ∈ (if top then cup rightward else cap rightward).carrier, p.2.1 = 0) ∧
      ∀ j ∈ (if top then cup rightward else cap rightward).jets, j.2.2.1 = 0 ∧ j.2 ≠ 0 := by
  set T : TangleB 1 0 := if top then cup rightward else cap rightward with hT
  have harc : ∀ i t, (T.arc i t).2.1 = 0 := by
    intro i t
    cases top <;> rfl
  have hvel : ∀ i t, (deriv (T.arc i) t).2.1 = 0 := by
    intro i t
    have hd : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
    have h1 : HasDerivAt (fun u => (T.arc i u).2.1) (deriv (T.arc i) t).2.1 t := hd.snd.fst
    have h2 : HasDerivAt (fun u => (T.arc i u).2.1) 0 t := by
      have e : (fun u => (T.arc i u).2.1) = fun _ => (0 : ℝ) := funext fun u => harc i u
      rw [e]
      exact hasDerivAt_const t 0
    exact h1.unique h2
  constructor
  · rintro p (hp | hp)
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      exact harc i t
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨hvel i t, T.arc_deriv_ne_zero i t ht⟩
    · exact k.elim0

/-- The cap, the elementary tangle `max`, is in generic position and its diagram has no
crossings, whatever its direction. -/
theorem hasGenericProjection_cap (rightward : Bool) :
    (cap rightward).HasGenericProjection ∧ (cap rightward).crossings = ∅ :=
  ⟨hasGenericProjection_of_planar (cap_cup_planar false rightward).1
      (cap_cup_planar false rightward).2,
    crossings_eq_empty_of_planar (cap_cup_planar false rightward).1⟩

/-- The cup, the elementary tangle `min`, is in generic position and its diagram has no
crossings, whatever its direction. -/
theorem hasGenericProjection_cup (rightward : Bool) :
    (cup rightward).HasGenericProjection ∧ (cup rightward).crossings = ∅ :=
  ⟨hasGenericProjection_of_planar (cap_cup_planar true rightward).1
      (cap_cup_planar true rightward).2,
    crossings_eq_empty_of_planar (cap_cup_planar true rightward).1⟩

/-! ### Crossings -/

/-- The crossings of a diagram only depend on the image of the tangle. -/
theorem crossings_congr {a c a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.carrier = T'.carrier) : T.crossings = T'.crossings := by
  unfold crossings
  rw [h]

/-- The diagram of an elementary crossing, with any directions of its strands, has exactly one
crossing, the point `(1, 1/2)`. -/
theorem crossings_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).crossings = {(1, 1 / 2)} := by
  rw [crossings_congr (crossing_carrier pos up₀ up₁)]
  ext c
  rw [(crossing_isGraphOf pos).mem_crossings, mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    have ht : c.2 = 1 / 2 := (crossingX_eq_iff hij).1 (hi.trans hj.symm)
    refine Prod.ext ?_ ht
    rw [← hi, ht, crossingX_half]
  · rintro rfl
    exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, crossingX_half 0, crossingX_half 1⟩

/-- The diagrams of vertical strands, any number of them with any directions (Khovanov's diagrams
`Vert` among them), are generic. -/
theorem hasGenericProjection_vertical (w : List Bool) : (strands w).HasGenericProjection :=
  hasGenericProjection_strands w

/-- The strand with a curl of either twist is in generic position and has one crossing, at
`(5/4, 1/2)`; it is positive exactly for the positive twist.  Without the curl the same strand has
no crossing. -/
theorem curlTangle_crossing_values (pos : Bool) :
    (curlTangle true pos).HasGenericProjection ∧
      (curlTangle true pos).crossings = {(5 / 4, 1 / 2)} ∧
      ((curlTangle true pos).IsPositiveCrossing (5 / 4, 1 / 2) ↔ pos = true) ∧
      (curlTangle false pos).crossings = ∅ :=
  ⟨hasGenericProjection_curlTangle _ _, crossings_curlTangle_true pos,
    isPositiveCrossing_curlTangle pos, crossings_curlTangle_false pos⟩

/-- The diagram of parallel vertical strands has no crossings. -/
theorem crossings_strands (w : List Bool) : (strands w).crossings = ∅ := by
  refine crossings_eq_empty_of_planar ?_
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    rfl
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- The projection of a tangle with a triple point has a single multiple point, `(2, 1/2)`. -/
theorem crossings_tripleTangle : tripleTangle.crossings = {(2, 1 / 2)} := by
  ext c
  rw [tripleTangle_isGraphOf.mem_crossings, mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    have ht : c.2 = 1 / 2 := by
      have e := hi.trans hj.symm
      fin_cases i <;> fin_cases j <;> simp [tripleX] at hij e <;> linarith
    refine Prod.ext ?_ ht
    rw [← hi, ht, tripleX_half]
  · rintro rfl
    exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, tripleX_half 0, tripleX_half 1⟩

/-- The projection of the two strands with a tangency has a single multiple point, the point of
tangency `(1, 1/2)`: a point of tangency is counted among the crossings of a tangle that is not
in generic position. -/
theorem crossings_tangentTangle : tangentTangle.crossings = {(1, 1 / 2)} := by
  ext c
  rw [tangentTangle_isGraphOf.mem_crossings, mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, -, hi, hj⟩
    have ht : c.2 = 1 / 2 := by
      have e := hi.trans hj.symm
      fin_cases i <;> fin_cases j <;> simp [tangentX] at hij e <;> linarith
    refine Prod.ext ?_ ht
    rw [← hi, ht, tangentX_half]
  · rintro rfl
    exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, tangentX_half 0, tangentX_half 1⟩

/-- The crossings of a diagram lie in the open strip onto which the open box projects: the end
points of a tangle are never crossings. -/
theorem crossings_subset_strip {a c : ℕ} (T : TangleB a c) :
    T.crossings ⊆ Ioo 0 T.width ×ˢ Ioo 0 T.height := by
  rintro c ⟨p, hp, q, hq, hne, rfl, hqc⟩
  have key : ∀ {r : ℝ × ℝ × ℝ}, r ∈ openBox T.width T.height →
      proj r ∈ Ioo 0 T.width ×ˢ Ioo 0 T.height := by
    rintro r ⟨h1, h2, -, -, h3, h4⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
  · exact key hb
  rcases T.mem_openBox_or_eq_endPoint hq with hb | ⟨e', rfl⟩
  · rw [← hqc]
    exact key hb
  · exfalso
    apply hne
    have h1 := T.endPoint_mem_endLines e
    have h2 := T.endPoint_mem_endLines e'
    have hx : (T.endPoint e').1 = (T.endPoint e).1 :=
      (congrArg Prod.fst hqc : (proj (T.endPoint e')).1 = (proj (T.endPoint e)).1)
    have hz : (T.endPoint e').2.2 = (T.endPoint e).2.2 :=
      (congrArg Prod.snd hqc : (proj (T.endPoint e')).2 = (proj (T.endPoint e)).2)
    exact Prod.ext hx.symm (Prod.ext (h1.2.2.1.trans h2.2.2.1.symm) hz.symm)

/-- A tangle in generic position has finitely many crossings: a generic projection has finitely
many double points. -/
theorem HasGenericProjection.finite_crossings {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) : T.crossings.Finite :=
  finite_crossings_of_hasGenericProjection hT

/-- A crossing of a tangle in generic position is a transversal double point of the projection:
exactly two points of the tangle lie over it, one in front of the other, and the projected
velocities at the two points are linearly independent. -/
theorem HasGenericProjection.exists_pair_of_mem_crossings {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) {x : ℝ × ℝ} (hx : x ∈ T.crossings) :
    ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = x ∧ InFront j.1 j'.1 ∧
      det2 (proj j.2) (proj j'.2) ≠ 0 ∧ ∀ p ∈ T.carrier, proj p = x → p = j.1 ∨ p = j'.1 := by
  obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
  have hy : p.2.1 ≠ q.2.1 := by
    intro h
    apply hpq
    have h1 : (proj p).1 = (proj q).1 := by rw [hpx, hqx]
    have h2 : (proj p).2 = (proj q).2 := by rw [hpx, hqx]
    exact Prod.ext h1 (Prod.ext h h2)
  have main : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, proj p = x → proj q = x → p.2.1 < q.2.1 →
      ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = x ∧ InFront j.1 j'.1 ∧
        det2 (proj j.2) (proj j'.2) ≠ 0 ∧ ∀ r ∈ T.carrier, proj r = x → r = j.1 ∨ r = j'.1 := by
    intro p hp q hq hpx hqx hlt
    rw [carrier_eq_image_jets] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨j', hj', rfl⟩ := hq
    have hne : j.1 ≠ j'.1 := fun h => hlt.ne (by rw [h])
    refine ⟨j, hj, j', hj', hpx, ⟨hpx.trans hqx.symm, hlt⟩,
      hT.2.1 j hj j' hj' hne (hpx.trans hqx.symm), fun r hr hrx => ?_⟩
    have hj1 : j.1 ∈ T.carrier := by rw [carrier_eq_image_jets]; exact ⟨j, hj, rfl⟩
    have hj1' : j'.1 ∈ T.carrier := by rw [carrier_eq_image_jets]; exact ⟨j', hj', rfl⟩
    rcases hT.2.2 r hr j.1 hj1 j'.1 hj1' (hrx.trans hpx.symm) (hpx.trans hqx.symm) with h | h | h
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr h
  rcases lt_or_gt_of_ne hy with h | h
  · exact main p hp q hq hpx hqx h
  · exact main q hq p hp hqx hpx h

/-- For a tangle in generic position the crossings are exactly the transversal double points of
the projection, the crossings of a plane diagram: the points of the plane over which lie exactly
two points of the tangle, the projected velocities at the two points being linearly
independent. -/
theorem HasGenericProjection.mem_crossings_iff {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) {x : ℝ × ℝ} :
    x ∈ T.crossings ↔ ∃ j ∈ T.jets, ∃ j' ∈ T.jets, j.1 ≠ j'.1 ∧ proj j.1 = x ∧ proj j'.1 = x ∧
      det2 (proj j.2) (proj j'.2) ≠ 0 ∧ ∀ p ∈ T.carrier, proj p = x → p = j.1 ∨ p = j'.1 := by
  constructor
  · intro hx
    obtain ⟨j, hj, j', hj', hjx, hfront, hdet, hall⟩ := hT.exists_pair_of_mem_crossings hx
    refine ⟨j, hj, j', hj', fun e => ?_, hjx, hfront.1 ▸ hjx, hdet, hall⟩
    exact lt_irrefl _ (e ▸ hfront.2)
  · rintro ⟨j, hj, j', hj', hne, hjx, hjx', -, -⟩
    have hcar : ∀ i ∈ T.jets, i.1 ∈ T.carrier := fun i hi => by
      rw [carrier_eq_image_jets]
      exact ⟨i, hi, rfl⟩
    exact ⟨j.1, hcar j hj, j'.1, hcar j' hj', hne, hjx, hjx'⟩

/-! ### Signs of crossings -/

/-- The determinant of two vectors of the plane, by which the signs of crossings and the
transversality of double points are read, is the determinant of the matrix whose rows are the two
vectors. -/
theorem det2_eq_det (u v : ℝ × ℝ) : det2 u v = Matrix.det !![u.1, u.2; v.1, v.2] := by
  rw [Matrix.det_fin_two_of, det2]

/-- The crossing of the elementary tangle `X₊` is positive and that of `X₋` is not when both
strands are directed the same way; reversing one of the two strands exchanges the two signs. -/
theorem isPositiveCrossing_crossing (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsPositiveCrossing (1, 1 / 2) ↔ (pos = true ↔ up₀ = up₁) := by
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rintro ⟨j, hj, j', hj', hc, ⟨hp, hy⟩, hd⟩
    rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, -⟩
    swap
    · exact k.elim0
    rcases hj' with ⟨i', t', ht', rfl⟩ | ⟨k, -⟩
    swap
    · exact k.elim0
    have e1 : t = 1 / 2 := crossing_arc_height_eq_half pos up₀ up₁ i (congrArg Prod.snd hc)
    have e2 : t' = 1 / 2 :=
      crossing_arc_height_eq_half pos up₀ up₁ i' (congrArg Prod.snd (hp.symm.trans hc))
    subst e1 e2
    fin_cases i <;> fin_cases i'
    · exact absurd hy (lt_irrefl _)
    · simp only [Fin.zero_eta, Fin.mk_one, crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half] at hy hd
      cases pos <;> cases up₀ <;> cases up₁ <;>
        first
        | (norm_num [crossSign] at hy; done)
        | (norm_num [proj, det2] at hd; done)
        | simp
    · simp only [Fin.zero_eta, Fin.mk_one, crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half] at hy hd
      cases pos <;> cases up₀ <;> cases up₁ <;>
        first
        | (norm_num [crossSign] at hy; done)
        | (norm_num [proj, det2] at hd; done)
        | simp
    · exact absurd hy (lt_irrefl _)
  · intro h
    have key : (pos = true ∧ up₀ = up₁) ∨ (pos = false ∧ up₀ ≠ up₁) := by
      cases pos <;> cases up₀ <;> cases up₁ <;> simp at h ⊢
    rcases key with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
    · refine ⟨_, Or.inl ⟨0, 1 / 2, hm, rfl⟩, _, Or.inl ⟨1, 1 / 2, hm, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      all_goals simp only [crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half]
      · rfl
      · rfl
      · norm_num [crossSign]
      · cases up₀ <;> norm_num [proj, det2]
    · refine ⟨_, Or.inl ⟨1, 1 / 2, hm, rfl⟩, _, Or.inl ⟨0, 1 / 2, hm, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      all_goals simp only [crossing_arc_zero_half, crossing_arc_one_half,
        deriv_crossing_arc_zero_half, deriv_crossing_arc_one_half]
      · rfl
      · rfl
      · norm_num [crossSign]
      · cases up₀ <;> cases up₁ <;> first | exact absurd rfl hne | norm_num [proj, det2]

/-- The points with their velocities lie on the tangle. -/
theorem fst_mem_carrier_of_mem_jets {a c : ℕ} {T : TangleB a c}
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) : j.1 ∈ T.carrier := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)

/-- A positive crossing is a crossing. -/
theorem IsPositiveCrossing.mem_crossings {a c : ℕ} {T : TangleB a c} {x : ℝ × ℝ}
    (h : T.IsPositiveCrossing x) : x ∈ T.crossings := by
  obtain ⟨j, hj, j', hj', hx, ⟨hproj, hlt⟩, -⟩ := h
  refine ⟨j.1, fst_mem_carrier_of_mem_jets hj, j'.1, fst_mem_carrier_of_mem_jets hj', ?_, hx,
    hproj ▸ hx⟩
  intro e
  rw [e] at hlt
  exact lt_irrefl _ hlt

/-- The diagram of parallel vertical strands has no positive crossing. -/
theorem not_isPositiveCrossing_strands (w : List Bool) (x : ℝ × ℝ) :
    ¬ (strands w).IsPositiveCrossing x := by
  intro h
  have := h.mem_crossings
  rw [crossings_strands] at this
  exact this

/-- The sign of a crossing by a triple product: a point of the plane is a positive crossing
exactly when two branches of the tangle lie over it such that the velocity of the first, the
velocity of the second and the vector from the second to the first form a positively oriented
basis of `ℝ³`.  This does not refer to the branch in front, and is the sign rule of
`TangleB.SingularStringLink.IsResolution`. -/
theorem isPositiveCrossing_iff_tripleProduct {a c : ℕ} (T : TangleB a c) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔ ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = x ∧ proj j'.1 = x ∧
      0 < tripleProduct j.2 j'.2 (j.1 - j'.1) := by
  have key : ∀ j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), proj j.1 = proj j'.1 →
      tripleProduct j.2 j'.2 (j.1 - j'.1) =
        (j'.1.2.1 - j.1.2.1) * det2 (proj j.2) (proj j'.2) := by
    intro j j' h
    have h1 : (proj j.1).1 = (proj j'.1).1 := congrArg Prod.fst h
    have h2 : (proj j.1).2 = (proj j'.1).2 := congrArg Prod.snd h
    have h1' : j.1.1 = j'.1.1 := h1
    have h2' : j.1.2.2 = j'.1.2.2 := h2
    rw [tripleProduct, Matrix.det_fin_three]
    simp only [det2, proj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Prod.fst_sub, Prod.snd_sub, h1', h2']
    simp
    ring
  constructor
  · rintro ⟨j, hj, j', hj', hx, hf, hd⟩
    refine ⟨j, hj, j', hj', hx, hf.1 ▸ hx, ?_⟩
    rw [key j j' hf.1]
    exact mul_pos (sub_pos.2 hf.2) hd
  · rintro ⟨j, hj, j', hj', hx, hx', ht⟩
    rw [key j j' (hx.trans hx'.symm)] at ht
    rcases lt_trichotomy j.1.2.1 j'.1.2.1 with h | h | h
    · exact ⟨j, hj, j', hj', hx, ⟨hx.trans hx'.symm, h⟩,
        (mul_pos_iff_of_pos_left (sub_pos.2 h)).1 ht⟩
    · rw [h, sub_self, zero_mul] at ht
      exact absurd ht (lt_irrefl _)
    · refine ⟨j', hj', j, hj, hx', ⟨hx'.trans hx.symm, h⟩, ?_⟩
      have hanti : det2 (proj j'.2) (proj j.2) = -det2 (proj j.2) (proj j'.2) := by
        simp only [det2]
        ring
      rw [hanti]
      have h3 : j'.1.2.1 - j.1.2.1 < 0 := sub_neg.2 h
      nlinarith

/-- The sign of a crossing of a tangle in generic position does not depend on the choice of the
points over it: at a positive crossing the velocity of the branch behind points to the left of
the velocity of the branch in front for every point in front of another over the crossing. -/
theorem HasGenericProjection.isPositiveCrossing_iff {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) {x : ℝ × ℝ} (hx : x ∈ T.crossings) :
    T.IsPositiveCrossing x ↔ ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = x → InFront j.1 j'.1 →
      0 < det2 (proj j.2) (proj j'.2) := by
  obtain ⟨i, hi, i', hi', hix, hfront, -, huniq⟩ := hT.exists_pair_of_mem_crossings hx
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]; exact ⟨j, hj, rfl⟩
  -- any point in front of another over the crossing is the point `i.1` in front of `i'.1`
  have hpair : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = x → InFront j.1 j'.1 → j = i ∧ j' = i' := by
    intro j hj j' hj' hjx hf
    have h1 : j.1 = i.1 := by
      rcases huniq j.1 (hcar j hj) hjx with h | h
      · exact h
      · rcases huniq j'.1 (hcar j' hj') (hf.1.symm.trans hjx) with h' | h'
        · exact absurd hf.2 (by rw [h, h']; exact not_lt.2 hfront.2.le)
        · exact absurd hf.2 (by rw [h, h']; exact lt_irrefl _)
    have h2 : j'.1 = i'.1 := by
      rcases huniq j'.1 (hcar j' hj') (hf.1.symm.trans hjx) with h | h
      · exact absurd hf.2 (by rw [h1, h]; exact lt_irrefl _)
      · exact h
    exact ⟨Prod.ext h1 (snd_eq_of_mem_jets hj hi h1), Prod.ext h2 (snd_eq_of_mem_jets hj' hi' h2)⟩
  constructor
  · rintro ⟨j, hj, j', hj', hjx, hf, hd⟩ k hk k' hk' hkx hkf
    obtain ⟨rfl, rfl⟩ := hpair j hj j' hj' hjx hf
    obtain ⟨rfl, rfl⟩ := hpair k hk k' hk' hkx hkf
    exact hd
  · intro h
    exact ⟨i, hi, i', hi', hix, hfront, h i hi i' hi' hix hfront⟩

/-- A crossing of a tangle in generic position that is not positive is negative: the velocity of
the branch behind points to the right of the velocity of the branch in front. -/
theorem HasGenericProjection.not_isPositiveCrossing_iff {a c : ℕ} {T : TangleB a c}
    (hT : T.HasGenericProjection) {x : ℝ × ℝ} (hx : x ∈ T.crossings) :
    ¬ T.IsPositiveCrossing x ↔ ∃ j ∈ T.jets, ∃ j' ∈ T.jets, proj j.1 = x ∧ InFront j.1 j'.1 ∧
      det2 (proj j.2) (proj j'.2) < 0 := by
  obtain ⟨i, hi, i', hi', hix, hfront, hdet, -⟩ := hT.exists_pair_of_mem_crossings hx
  constructor
  · intro h
    refine ⟨i, hi, i', hi', hix, hfront, lt_of_le_of_ne (not_lt.1 fun hpos => h ?_) hdet⟩
    exact ⟨i, hi, i', hi', hix, hfront, hpos⟩
  · rintro ⟨j, hj, j', hj', hjx, hf, hd⟩ hpos
    exact (lt_asymm hd) ((hT.isPositiveCrossing_iff hx).1 hpos j hj j' hj' hjx hf)

/-! ### Isotopy of plane diagrams -/

section Isotopy

variable {a c : ℕ} {T T' : TangleB a c}

/-- The diagram of a tangle in generic position is isotopic to the diagram of every tangle with
the same image in the same box: isotopy of diagrams disregards parametrisations. -/
theorem diagramIsotopic_of_carrier_eq (hT : T.HasGenericProjection) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) : T.DiagramIsotopic T' :=
  ⟨hw, hh, fun _ => T, isSmoothFamily_const T, hasFixedEnds_const T, fun _ => hT, rfl, rfl, rfl,
    hc⟩

/-- Isotopy of diagrams is reflexive on tangles in generic position. -/
theorem diagramIsotopic_refl (hT : T.HasGenericProjection) : T.DiagramIsotopic T :=
  diagramIsotopic_of_carrier_eq hT rfl rfl rfl

/-- Isotopy of diagrams is symmetric. -/
theorem DiagramIsotopic.symm (h : T.DiagramIsotopic T') : T'.DiagramIsotopic T := by
  obtain ⟨hw, hh, F, hF, hE, hG, hw0, hh0, hc0, hc1⟩ := h
  refine ⟨hw.symm, hh.symm, fun s => F (1 - s),
    hF.comp (ρ := fun s => 1 - s) (contDiff_const.sub contDiff_id), hE.comp _, fun s => hG _,
    ?_, ?_, ?_, ?_⟩
  · exact (hF.width_eq _ 0).trans (hw0.trans hw)
  · exact (hF.height_eq _ 0).trans (hh0.trans hh)
  · show (F (1 - 0)).carrier = T'.carrier
    rw [sub_zero]
    exact hc1
  · show (F (1 - 1)).carrier = T.carrier
    rw [sub_self]
    exact hc0

/-- Tangles with isotopic diagrams have the same end points. -/
theorem DiagramIsotopic.range_endPoint (h : T.DiagramIsotopic T') :
    range T.endPoint = range T'.endPoint := by
  obtain ⟨hw, hh, F, hF, hE, hG, hw0, hh0, hc0, hc1⟩ := h
  have e0 : range (F 0).endPoint = range T.endPoint := range_endPoint_congr hh0 hc0
  have e1 : range (F 1).endPoint = range T'.endPoint :=
    range_endPoint_congr ((hF.height_eq 1 0).trans (hh0.trans hh)) hc1
  have e : (F 1).endPoint = (F 0).endPoint := by
    funext ⟨i, b⟩
    cases b
    · exact (hE 1 i).1
    · exact (hE 1 i).2
  rw [← e0, ← e1, e]

/-- A tangle with a diagram isotopic to another one has no three points over one point of the
plane. -/
theorem DiagramIsotopic.no_triple (h : T.DiagramIsotopic T') :
    ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, ∀ r ∈ T.carrier,
      proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r := by
  obtain ⟨-, -, F, -, -, hG, -, -, hc0, -⟩ := h
  rw [← hc0]
  exact (hG 0).2.2

/-- **The width of the box is immaterial.**  Two tangles in one box have isotopic plane diagrams
if and only if they have them when both are read in a box of the same height and of any larger
width `w`: the relation is that of diagrams in one strip of the plane, of any width that contains
them. -/
theorem diagramIsotopic_iff_in_wider_box (hT : T.width = T'.width) {w : ℝ} (hw : T.width ≤ w) :
    (T.widen w hw).DiagramIsotopic (T'.widen w (hT.symm.trans_le hw)) ↔ T.DiagramIsotopic T' :=
  diagramIsotopic_widen_iff hT hw

/-- **Diagrams in boxes of different widths.**  The strip of the plane in which diagrams are drawn
has no side walls.  So let `T` and `T'` be tangles in boxes of any widths.  They have isotopic plane
diagrams, when both are read in one box of the width `w` that contains them, if and only if the
boxes have the same height and a one-parameter family of generic projections joins the images of the
two tangles, whatever the width of the boxes of the family is. -/
theorem diagramIsotopic_iff_exists_family {w : ℝ} (hw : T.width ≤ w) (hw' : T'.width ≤ w) :
    (T.widen w hw).DiagramIsotopic (T'.widen w hw') ↔ T.height = T'.height ∧
      ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
        (∀ s, (F s).HasGenericProjection) ∧ (F 0).height = T.height ∧
        (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier :=
  FurtherNotions.diagramIsotopic_widen_iff_exists hw hw'

/-- One picture kept in two boxes: a tangle in generic position and a tangle with the same image, in
boxes of any two widths, have isotopic plane diagrams in every common box. -/
theorem diagramIsotopic_widen_of_carrier_eq (hT : T.HasGenericProjection)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) {w : ℝ} (hw : T.width ≤ w)
    (hw' : T'.width ≤ w) : (T.widen w hw).DiagramIsotopic (T'.widen w hw') :=
  (diagramIsotopic_iff_exists_family hw hw').2 ⟨hh, fun _ => T, isSmoothFamily_const T,
    hasFixedEnds_const T, fun _ => hT, rfl, rfl, hc⟩

/-- Rescaling one box by `(x, y, z) ↦ (f x, y, g z)` carries isotopic plane diagrams to isotopic
plane diagrams: the relation does not depend on the coordinates of the strip. -/
theorem DiagramIsotopic.rescale_both (h : T.DiagramIsotopic T') {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).DiagramIsotopic (T'.rescale f g hf hg hf0 hg0) :=
  h.rescale hf hg hf0 hg0

end Isotopy

/-- The elementary crossings with all directions of the strands have isotopic diagrams: a diagram
does not record the directions. -/
theorem diagramIsotopic_crossing_reverse (pos up₀ up₁ : Bool) :
    (crossing pos true true).DiagramIsotopic (crossing pos up₀ up₁) :=
  diagramIsotopic_of_carrier_eq (hasGenericProjection_crossing pos true true) rfl rfl
    (crossing_carrier pos up₀ up₁).symm

/-- The straight strand and the bent strand have isotopic diagrams: the family of bent strands is
an isotopy of diagrams. -/
theorem diagramIsotopic_bentStrand : (bentStrand 0).DiagramIsotopic (bentStrand 1) :=
  ⟨rfl, rfl, bentStrand, isSmoothFamily_bentStrand, hasFixedEnds_bentStrand,
    hasGenericProjection_bentStrand, rfl, rfl, rfl, rfl⟩

/-- The straight strand and the bent strand are different subsets of the box. -/
theorem carrier_bentStrand_ne : (bentStrand 0).carrier ≠ (bentStrand 1).carrier := by
  intro h
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : ((1 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ (bentStrand 0).carrier := by
    refine (isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _).mem_carrier.2 ⟨0, 1 / 2, hm, ?_⟩
    simp [Real.smoothTransition.zero]
  rw [h] at h0
  obtain ⟨i, t, -, e⟩ := (isGraphOf_ofGraphs _ _ _ _ _ _ _ _ _).mem_carrier.1 h0
  have e3 : (1 / 2 : ℝ) = t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have e1 : (1 : ℝ) = 1 + Real.smoothTransition 1 * (t * (1 - t)) :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) e
  rw [Real.smoothTransition.one, ← e3] at e1
  norm_num at e1

/-- A tangle whose projection has a triple point has no plane diagram: its diagram is not even
isotopic to itself. -/
theorem not_diagramIsotopic_tripleTangle : ¬ tripleTangle.DiagramIsotopic tripleTangle := by
  intro h
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, n1, n2, n3⟩ := tripleTangle_triple
  rcases h.no_triple p hp q hq r hr h1 h2 with e | e | e
  · exact n1 e
  · exact n2 e
  · exact n3 e

/-- Two vertical strands over different points of the bottom line do not have isotopic diagrams,
although a family of tangles in generic position joins them: an isotopy of diagrams keeps the end
points fixed. -/
theorem not_diagramIsotopic_slidingStrand :
    ¬ (slidingStrand 0).DiagramIsotopic (slidingStrand 1) := by
  intro h
  have hmem : (slidingStrand 0).endPoint (0, false) ∈ range (slidingStrand 1).endPoint := by
    rw [← h.range_endPoint]
    exact mem_range_self _
  obtain ⟨e, he⟩ := hmem
  have hx : (1 / 3 : ℝ) + Real.smoothTransition 1 / 3 = 1 / 3 + Real.smoothTransition 0 / 3 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) he
  rw [Real.smoothTransition.one, Real.smoothTransition.zero] at hx
  norm_num at hx

/-- An isotopy of plane diagrams neither creates nor removes crossings: of two tangles with
isotopic plane diagrams, one has a crossing if and only if the other one has. -/
theorem diagramIsotopic_crossings_nonempty_iff {a c : ℕ} {T T' : TangleB a c}
    (h : T.DiagramIsotopic T') : T.crossings.Nonempty ↔ T'.crossings.Nonempty :=
  h.crossings_nonempty_iff

/-- Isotopic plane diagrams have the same number of crossings: along a family of generic
projections every crossing persists, moving continuously, and no new crossing appears. -/
theorem diagramIsotopic_encard_crossings_eq {a c : ℕ} {T T' : TangleB a c}
    (h : T.DiagramIsotopic T') : T.crossings.encard = T'.crossings.encard :=
  h.encard_crossings_eq

/-- One diagram gives one isotopy class of diagrams: a tangle in generic position and a tangle in
the same box with the same projection to the `(x, z)`-plane, parameter by parameter, and the same
branch in front at every double point have isotopic plane diagrams. -/
theorem diagramIsotopic_of_same_projection {a c : ℕ} {T T' : TangleB a c}
    (hT : T.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t))
    (hpc : ∀ j t, proj (T'.circle j t) = proj (T.circle j t))
    (haa : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) = proj (T.arc i' t') →
        ((T.arc i t).2.1 < (T.arc i' t').2.1 ↔ (T'.arc i t).2.1 < (T'.arc i' t').2.1))
    (hcc : ∀ j j' t t', proj (T.circle j t) = proj (T.circle j' t') →
      ((T.circle j t).2.1 < (T.circle j' t').2.1 ↔
        (T'.circle j t).2.1 < (T'.circle j' t').2.1))
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', proj (T.arc i t) = proj (T.circle j t') →
      ((T.arc i t).2.1 < (T.circle j t').2.1 ↔ (T'.arc i t).2.1 < (T'.circle j t').2.1)) :
    T.DiagramIsotopic T' :=
  diagramIsotopic_of_proj_eq hT hw hh hpa hpc haa hcc hac

/-- The diagram of a strand with a curl is not isotopic to the diagram of the straight strand with
the same end points: an isotopy of plane diagrams cannot remove the crossing of the curl. -/
theorem not_diagramIsotopic_curlTangle (pos : Bool) :
    ¬ (curlTangle false pos).DiagramIsotopic (curlTangle true pos) := by
  intro h
  have h1 := h.crossings_nonempty_iff
  rw [crossings_curlTangle_false, crossings_curlTangle_true] at h1
  exact Set.not_nonempty_empty (h1.2 (Set.singleton_nonempty _))

/-- **Isotopy of plane diagrams is finer than isotopy of tangles in generic position.**  The
straight strand and the strand with a curl are both in generic position and have the same end
points, and the first is isotopic with fixed end points to a tangle with the image of the second;
but their plane diagrams are not isotopic. -/
theorem curlTangle_fixedEndIsotopic_not_diagramIsotopic (pos : Bool) :
    (curlTangle false pos).HasGenericProjection ∧ (curlTangle true pos).HasGenericProjection ∧
      (∃ T : TangleB 1 0, T.carrier = (curlTangle true pos).carrier ∧
        (curlTangle false pos).FixedEndIsotopic T) ∧
      ¬ (curlTangle false pos).DiagramIsotopic (curlTangle true pos) := by
  have hmove : IsCurlMove pos (curlTangle false pos) (curlTangle true pos) := by
    refine Or.inl ⟨(1 / 2, 127 / 864), (5 / 2, 737 / 864),
      ⟨rfl, rfl, hasGenericProjection_curlTangle _ _, hasGenericProjection_curlTangle _ _,
        curl_rect_subset_strip, ⟨_, curl_cross_mem⟩, curl_carrier_diff _ _ _⟩,
      curlStrand false pos, curlStrand true pos, curlStrand_isStrandIn _ _,
      curlStrand_isStrandIn _ _, curlStrand_zero _ _ _, curlStrand_one _ _ _,
      curl_carrier_band _ _, curl_carrier_band _ _, ?_, (5 / 4, 1 / 2), ?_,
      isPositiveCrossing_curlTangle pos⟩
    · rw [crossings_curlTangle_false]
      exact empty_disjoint _
    · rw [crossings_curlTangle_true]
      exact inter_eq_left.2 (singleton_subset_iff.2 curl_cross_mem_rect)
  have hiso : ∃ T : TangleB 1 0, T.carrier = (curlTangle true pos).carrier ∧
      (curlTangle false pos).FixedEndIsotopic T := by
    cases pos
    · exact (exists_fixedEndIsotopic_of_step (Or.inr (Or.inl hmove))).2.2
    · exact (exists_fixedEndIsotopic_of_step (Or.inr (Or.inr (Or.inl hmove)))).2.2
  exact ⟨hasGenericProjection_curlTangle _ _, hasGenericProjection_curlTangle _ _, hiso,
    not_diagramIsotopic_curlTangle pos⟩

/-- **A finger move is an isotopy of tangles but not of plane diagrams.**  In the box of width `3` and height `1` take the vertical strand over the point `x = 2` in the
plane `y = 0` and, in front of it, a strand from `(1, 0, 0)` to `(1, 0, 1)`: straight in the first
tangle, and pushed to the right across the vertical strand in the second.  Both tangles are in
generic position, they have the same end points and are isotopic with fixed end points, but their
plane diagrams are not isotopic: the first diagram has no crossings, and the second has the two
crossings `(2, 1/4)` and `(2, 3/4)`. -/
theorem not_diagramIsotopic_fingerStrands :
    (∀ t, (fingerStrands 0).arc 0 t = (1, -(t * (1 - t)), t) ∧
      (fingerStrands 1).arc 0 t = (1 + 16 / 3 * (t * (1 - t)), -(t * (1 - t)), t)) ∧
    (∀ s t, (fingerStrands s).arc 1 t = (2, 0, t)) ∧
    (fingerStrands 0).HasGenericProjection ∧ (fingerStrands 1).HasGenericProjection ∧
    (fingerStrands 0).FixedEndIsotopic (fingerStrands 1) ∧
    (fingerStrands 0).crossings = ∅ ∧ (fingerStrands 1).crossings = {(2, 1 / 4), (2, 3 / 4)} ∧
    ¬ (fingerStrands 0).DiagramIsotopic (fingerStrands 1) := by
  have hx0 : ∀ t, fingerX (Real.smoothTransition 0) 0 t = 1 := by
    intro t
    simp [fingerX, Real.smoothTransition.zero]
  have hx1 : ∀ t, fingerX (Real.smoothTransition 1) 0 t = 1 + 16 / 3 * (t * (1 - t)) := by
    intro t
    simp [fingerX, Real.smoothTransition.one]
  have hx2 : ∀ u t, fingerX u 1 t = 2 := by
    intro u t
    simp [fingerX]
  have hcr0 : (fingerStrands 0).crossings = ∅ := by
    ext x
    rw [(fingerStrands_isGraphOf 0).mem_crossings]
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hij, -, hi, hj⟩
    have key : ∀ i j : Fin 2, i = 0 → j ≠ 0 →
        fingerX (Real.smoothTransition 0) i x.2 = x.1 →
        fingerX (Real.smoothTransition 0) j x.2 = x.1 → False := by
      intro i j hi0 hj0 hi hj
      obtain rfl : j = 1 := by omega
      rw [hi0, hx0] at hi
      rw [hx2] at hj
      linarith
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hij (hi0.trans hj0.symm)
    · exact key i j hi0 hj0 hi hj
    · exact key j i hj0 hi0 hj hi
    · exact hij (by omega)
  have hcr1 : (fingerStrands 1).crossings = {(2, 1 / 4), (2, 3 / 4)} := by
    ext x
    rw [(fingerStrands_isGraphOf 1).mem_crossings, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, -, hi, hj⟩
      have key : ∀ i j : Fin 2, i = 0 → j ≠ 0 →
          fingerX (Real.smoothTransition 1) i x.2 = x.1 →
          fingerX (Real.smoothTransition 1) j x.2 = x.1 → x = (2, 1 / 4) ∨ x = (2, 3 / 4) := by
        intro i j hi0 hj0 hi hj
        obtain rfl : j = 1 := by omega
        rw [hi0, hx1] at hi
        rw [hx2] at hj
        have h : (x.2 - 1 / 4) * (x.2 - 3 / 4) = 0 := by nlinarith
        rcases mul_eq_zero.1 h with h | h
        · exact Or.inl (Prod.ext hj.symm (by simpa using sub_eq_zero.1 h))
        · exact Or.inr (Prod.ext hj.symm (by simpa using sub_eq_zero.1 h))
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · exact absurd (hi0.trans hj0.symm) hij
      · exact key i j hi0 hj0 hi hj
      · exact key j i hj0 hi0 hj hi
      · exact absurd (by omega) hij
    · rintro (rfl | rfl)
      · exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, by rw [hx1]; norm_num, hx2 _ _⟩
      · exact ⟨0, 1, by decide, ⟨by norm_num, by norm_num⟩, by rw [hx1]; norm_num, hx2 _ _⟩
  have hd : ∀ u t, deriv (fingerX u 0) t = 16 / 3 * u * (1 - 2 * t) := by
    intro u t
    have e : fingerX u 0 = fun t => 1 + 16 / 3 * u * (t * (1 - t)) := by
      funext t
      simp [fingerX]
    rw [e]
    have h : HasDerivAt (fun t : ℝ => 1 + 16 / 3 * u * (t * (1 - t)))
        (16 / 3 * u * (1 * (1 - t) + t * (0 - 1))) t :=
      (((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).const_mul
        (16 / 3 * u)).const_add 1
    rw [h.deriv]
    ring
  have hd1 : ∀ u t, deriv (fingerX u 1) t = 0 := by
    intro u t
    have e : fingerX u 1 = fun _ => 2 := by
      funext t
      simp [fingerX]
    rw [e, deriv_const]
  have htri : ∀ i j k : Fin 2, i = j ∨ j = k ∨ i = k := by decide
  have hgen : ∀ s, (∀ t, fingerX (Real.smoothTransition s) 0 t = 2 →
      16 / 3 * Real.smoothTransition s * (1 - 2 * t) ≠ 0) →
      (fingerStrands s).HasGenericProjection := by
    intro s hs
    refine (fingerStrands_isGraphOf s).hasGenericProjection ?_ fun i j k _ _ _ _ => htri i j k
    have key : ∀ i j : Fin 2, i = 0 → j ≠ 0 → ∀ t,
        fingerX (Real.smoothTransition s) i t = fingerX (Real.smoothTransition s) j t →
        deriv (fingerX (Real.smoothTransition s) i) t ≠
          deriv (fingerX (Real.smoothTransition s) j) t := by
      intro i j hi0 hj0 t h
      obtain rfl : j = 1 := by omega
      subst hi0
      rw [hx2] at h
      rw [hd, hd1]
      exact hs t h
    intro i j hij t _ h
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact absurd (hi0.trans hj0.symm) hij
    · exact key i j hi0 hj0 t h
    · exact (key j i hj0 hi0 t h.symm).symm
    · exact absurd (by omega) hij
  have hg0 : (fingerStrands 0).HasGenericProjection := by
    refine hgen 0 fun t h => ?_
    rw [hx0] at h
    norm_num at h
  have hg1 : (fingerStrands 1).HasGenericProjection := by
    refine hgen 1 fun t h => ?_
    rw [hx1] at h
    rw [Real.smoothTransition.one]
    intro h0
    have h2 : t = 1 / 2 := by linarith
    rw [h2] at h
    norm_num at h
  refine ⟨fun t => ⟨?_, ?_⟩, fun s t => fingerStrands_arc_one s t, hg0, hg1,
    ⟨fingerStrands, isSmoothFamily_fingerStrands, hasFixedEnds_fingerStrands, IsReparam.refl _,
      IsReparam.refl _⟩, hcr0, hcr1, fun h => ?_⟩
  · rw [fingerStrands_arc_zero, Real.smoothTransition.zero]
    simp
  · rw [fingerStrands_arc_zero, Real.smoothTransition.one]
    simp
  · exact not_diagramIsotopic_of_crossings hcr0 (by rw [hcr1]; exact insert_nonempty _ _) h

/-- The three strands of the triangle tangles, in the box of width `4` and height `1`: in front
the diagonal from `(1, 0)` to `(3, 1)`, in the plane `y = 0` the diagonal from `(3, 0)` to
`(1, 1)`, and behind them a strand from `(3/2, 0)` to `(3/2, 1)`, which is vertical in the first
tangle, to the left of the crossing `(2, 1/2)` of the diagonals, and in the second tangle is
pushed to the right across that crossing, to `x = 5/2` between the heights `1/6` and `5/6`. -/
theorem triangleTangle_arc :
    (∀ p t, (triangleTangle p false).arc 0 t = (1 + 2 * t, -(t * (1 - t)), t)) ∧
    (∀ p t, (triangleTangle p false).arc 1 t = (3 - 2 * t, 0, t)) ∧
    (∀ t, (triangleTangle false false).arc 2 t = (3 / 2, t * (1 - t), t)) ∧
    (∀ t, (t ≤ 1 / 12 ∨ 11 / 12 ≤ t →
        (triangleTangle true false).arc 2 t = (3 / 2, t * (1 - t), t)) ∧
      (1 / 6 ≤ t ∧ t ≤ 5 / 6 →
        (triangleTangle true false).arc 2 t = (5 / 2, t * (1 - t), t))) := by
  refine ⟨fun p t => ?_, fun p t => ?_, fun t => ?_, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [triangleTangle_isGraphOf p false 0 t, triangleX_zero, triangleY_zero]
    simp
  · rw [triangleTangle_isGraphOf p false 1 t, triangleX_one, triangleY_one]
    simp
  · rw [triangleTangle_isGraphOf false false 2 t, triangleX_two, triangleY_two]
    simp
  · have h0 : Curve.plateau t = 0 := by
      rcases h with h | h
      · exact Curve.plateau_of_le h
      · exact Curve.plateau_of_ge h
    rw [triangleTangle_isGraphOf true false 2 t, triangleX_two, triangleY_two, h0]
    simp
  · rw [triangleTangle_isGraphOf true false 2 t, triangleX_two, triangleY_two,
      Curve.plateau_of_mem h.1 h.2]
    norm_num

/-- **A triple point move is not an isotopy of plane diagrams.**  The two triangle tangles, three
strands every two of which cross once (`triangleTangle_arc`), differ by pushing the third strand
across the crossing `(2, 1/2)` of the two diagonals.  Both are in generic position, they are
related by a triple point move, and each diagram has three crossings; but the two diagrams are
not isotopic.  Along an isotopy of diagrams every arc meets its crossings with two other arcs in
the same order, whereas the first diagonal, run upwards, meets the third strand before the second
diagonal in the first diagram and after it in the second. -/
theorem triangleTangle_isTriplePointMove_not_diagramIsotopic :
    (triangleTangle false false).HasGenericProjection ∧
    (triangleTangle true false).HasGenericProjection ∧
    (triangleTangle false false).IsTriplePointMove (triangleTangle true false) ∧
    (triangleTangle false false).crossings = {(2, 1 / 2), (3 / 2, 1 / 4), (3 / 2, 3 / 4)} ∧
    (triangleTangle true false).crossings = {(2, 1 / 2), (5 / 2, 3 / 4), (5 / 2, 1 / 4)} ∧
    ¬ (triangleTangle false false).DiagramIsotopic (triangleTangle true false) := by
  refine ⟨hasGenericProjection_triangleTangle _ _, hasGenericProjection_triangleTangle _ _,
    isTriplePointMove_triangleTangle false, ?_, ?_, not_diagramIsotopic_triangleTangle⟩
  · ext x
    rw [mem_crossings_triangleTangle]
    simp only [Bool.false_eq_true, if_false, mem_insert_iff, mem_singleton_iff]
    norm_num
  · ext x
    rw [mem_crossings_triangleTangle]
    simp only [if_true, mem_insert_iff, mem_singleton_iff]
    norm_num

/-! ### Closed components

A Hopf link in generic position, and two circles that are not in generic position: closed
components count for the generic projection, for the crossings and for their signs. -/

/-- The Hopf link of the tests, in the box of width `3` and height `2`: a round circle tilted out
of the plane `y = 0`, and a round circle in that plane through the centre of the first. -/
theorem tiltedHopf_circle_apply (t : ℝ) : tiltedHopf.width = 3 ∧ tiltedHopf.height = 2 ∧
    tiltedHopf.circle 0 t = (1 + 1 / 2 * Real.cos (2 * Real.pi * t),
      -(1 / 4 * Real.sin (2 * Real.pi * t)), 1 + 1 / 2 * Real.sin (2 * Real.pi * t)) ∧
    tiltedHopf.circle 1 t = (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * t), 0,
      1 + 1 / 2 * Real.sin (2 * Real.pi * t)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The Hopf link is in generic position, and its diagram has two crossings. -/
theorem tiltedHopf_generic : tiltedHopf.HasGenericProjection ∧
    tiltedHopf.crossings = {(5 / 4, 1 + √3 / 4), (5 / 4, 1 - √3 / 4)} :=
  ⟨hasGenericProjection_tiltedHopf, crossings_tiltedHopf⟩

/-- Both crossings of the Hopf link are positive: its two circles, directed by their
parametrisations, have linking number `1`. -/
theorem isPositiveCrossing_tiltedHopf :
    ∀ x ∈ tiltedHopf.crossings, tiltedHopf.IsPositiveCrossing x := by
  have h6 := cos_sin_int_add_sixth 0
  have h6' := cos_sin_int_sub_sixth 0
  have h3 := cos_sin_int_add_third 0
  have h3' := cos_sin_int_sub_third 0
  rw [Int.cast_zero, zero_add] at h6 h3
  rw [Int.cast_zero, zero_sub] at h6' h3'
  have hπ : 0 < Real.pi * Real.pi := mul_pos Real.pi_pos Real.pi_pos
  have hr : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  intro x hx
  rw [crossings_tiltedHopf] at hx
  rcases hx with rfl | rfl
  · -- the upper crossing: the tilted circle passes in front of the flat circle
    refine ⟨(tiltedCircle (1 / 6), deriv tiltedCircle (1 / 6)),
      mem_jets_tiltedHopf.2 (Or.inl ⟨_, rfl⟩),
      (Curve.circle (3 / 2) 1 (1 / 2) (1 / 3), deriv (Curve.circle (3 / 2) 1 (1 / 2)) (1 / 3)),
      mem_jets_tiltedHopf.2 (Or.inr ⟨_, rfl⟩), ?_, ⟨?_, ?_⟩, ?_⟩
    · show (1 + 1 / 2 * Real.cos (2 * Real.pi * (1 / 6)),
        1 + 1 / 2 * Real.sin (2 * Real.pi * (1 / 6))) = _
      rw [h6.1, h6.2]
      exact Prod.ext (by norm_num) (by ring)
    · show (1 + 1 / 2 * Real.cos (2 * Real.pi * (1 / 6)),
        1 + 1 / 2 * Real.sin (2 * Real.pi * (1 / 6))) =
        (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (1 / 3)),
          1 + 1 / 2 * Real.sin (2 * Real.pi * (1 / 3)))
      rw [h6.1, h6.2, h3.1, h3.2]
      exact Prod.ext (by norm_num) rfl
    · show -(1 / 4 * Real.sin (2 * Real.pi * (1 / 6))) < 0
      rw [h6.2]
      linarith
    · rw [proj_deriv_tiltedCircle, proj_deriv_circle, h6.1, h6.2, h3.1, h3.2]
      show 0 < -(Real.pi * (√3 / 2)) * (Real.pi * -(1 / 2)) -
        Real.pi * (1 / 2) * -(Real.pi * (√3 / 2))
      nlinarith [mul_pos hπ hr]
  · -- the lower crossing: the flat circle passes in front of the tilted circle
    refine ⟨(Curve.circle (3 / 2) 1 (1 / 2) (-(1 / 3)),
        deriv (Curve.circle (3 / 2) 1 (1 / 2)) (-(1 / 3))),
      mem_jets_tiltedHopf.2 (Or.inr ⟨_, rfl⟩),
      (tiltedCircle (-(1 / 6)), deriv tiltedCircle (-(1 / 6))),
      mem_jets_tiltedHopf.2 (Or.inl ⟨_, rfl⟩), ?_, ⟨?_, ?_⟩, ?_⟩
    · show (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (-(1 / 3))),
        1 + 1 / 2 * Real.sin (2 * Real.pi * (-(1 / 3)))) = _
      rw [h3'.1, h3'.2]
      exact Prod.ext (by norm_num) (by ring)
    · show (3 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (-(1 / 3))),
        1 + 1 / 2 * Real.sin (2 * Real.pi * (-(1 / 3)))) =
        (1 + 1 / 2 * Real.cos (2 * Real.pi * (-(1 / 6))),
          1 + 1 / 2 * Real.sin (2 * Real.pi * (-(1 / 6))))
      rw [h6'.1, h6'.2, h3'.1, h3'.2]
      exact Prod.ext (by norm_num) rfl
    · show (0 : ℝ) < -(1 / 4 * Real.sin (2 * Real.pi * (-(1 / 6))))
      rw [h6'.2]
      linarith
    · rw [proj_deriv_tiltedCircle, proj_deriv_circle, h6'.1, h6'.2, h3'.1, h3'.2]
      show 0 < -(Real.pi * -(√3 / 2)) * (Real.pi * (1 / 2)) -
        Real.pi * -(1 / 2) * -(Real.pi * -(√3 / 2))
      nlinarith [mul_pos hπ hr]

/-- Two horizontal circles of radius `1/4` side by side, in the box of width `3` and height
`2`. -/
theorem splitCircles_circle_apply (t : ℝ) : splitCircles.width = 3 ∧ splitCircles.height = 2 ∧
    splitCircles.circle 0 t = (1 + 1 / 4 * Real.cos (2 * Real.pi * t),
      1 / 4 * Real.sin (2 * Real.pi * t), 1) ∧
    splitCircles.circle 1 t = (2 + 1 / 4 * Real.cos (2 * Real.pi * t),
      1 / 4 * Real.sin (2 * Real.pi * t), 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A horizontal circle is not in generic position: its projection is a segment run through
twice, and the projected velocity vanishes at the ends of the segment.  No three points of the
two horizontal circles lie over one point of the plane, so this tangle fails only the conditions
on the velocities of its closed components. -/
theorem not_hasGenericProjection_splitCircles : ¬ splitCircles.HasGenericProjection ∧
    ∀ p ∈ splitCircles.carrier, ∀ q ∈ splitCircles.carrier, ∀ r ∈ splitCircles.carrier,
      proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r := by
  constructor
  · intro h
    refine h.1 (splitCircles.circle 0 0, deriv (splitCircles.circle 0) 0) (Or.inr ⟨0, 0, rfl⟩) ?_
    show proj (deriv (ringCurve 1 (1 / 4) 1) 0) = 0
    rw [deriv_ringCurve]
    show ((-(1 / 4 * (2 * Real.pi) * Real.sin (2 * Real.pi * 0)), (0 : ℝ)) : ℝ × ℝ) = 0
    rw [mul_zero, Real.sin_zero, mul_zero, neg_zero]
    rfl
  · -- a point of the two circles is determined by its projection and the sign of its depth
    have key : ∀ p ∈ splitCircles.carrier, ∀ q ∈ splitCircles.carrier, proj p = proj q →
        p.2.1 = q.2.1 ∨ p.2.1 = -q.2.1 := by
      have hmem : ∀ p ∈ splitCircles.carrier, p.2.2 = 1 ∧
          ((p.1 - 1) ^ 2 + p.2.1 ^ 2 = 1 / 16 ∧ p.1 < 3 / 2 ∨
            (p.1 - 2) ^ 2 + p.2.1 ^ 2 = 1 / 16 ∧ 3 / 2 < p.1) := by
        rintro p (hp | hp)
        · obtain ⟨i, -⟩ := mem_iUnion.1 hp
          exact i.elim0
        · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
          have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
          have hc1 := Real.cos_le_one (2 * Real.pi * t)
          have hc2 := Real.neg_one_le_cos (2 * Real.pi * t)
          fin_cases j
          · refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
            · show (1 + 1 / 4 * Real.cos (2 * Real.pi * t) - 1) ^ 2 +
                (1 / 4 * Real.sin (2 * Real.pi * t)) ^ 2 = 1 / 16
              nlinarith
            · show 1 + 1 / 4 * Real.cos (2 * Real.pi * t) < 3 / 2
              linarith
          · refine ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
            · show (2 + 1 / 4 * Real.cos (2 * Real.pi * t) - 2) ^ 2 +
                (1 / 4 * Real.sin (2 * Real.pi * t)) ^ 2 = 1 / 16
              nlinarith
            · show 3 / 2 < 2 + 1 / 4 * Real.cos (2 * Real.pi * t)
              linarith
      intro p hp q hq hpq
      have hx : p.1 = q.1 := fst_eq_of_proj_eq hpq
      have hsq : p.2.1 ^ 2 = q.2.1 ^ 2 := by
        rcases (hmem p hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases (hmem q hq).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [hx] at h1
          linarith
        · linarith
        · linarith
        · rw [hx] at h1
          linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
    intro p hp q hq r hr hpq hqr
    rcases key p hp q hq hpq with h1 | h1
    · exact Or.inl (eq_of_proj_eq_of_depth_eq hpq h1)
    · rcases key q hq r hr hqr with h2 | h2
      · exact Or.inr (Or.inl (eq_of_proj_eq_of_depth_eq hqr h2))
      · exact Or.inr (Or.inr (eq_of_proj_eq_of_depth_eq (hpq.trans hqr)
          (by rw [h1, h2, neg_neg])))

/-! ### Independence of the parametrisation -/

section Parametrisation

variable {a c a' c' : ℕ}

/-- The values of the arcs outside `[0, 1]` play no role: two tangles with the same closed curves
whose arcs agree on `[0, 1]` have the same points and velocities. -/
theorem jets_eq_of_eqOn {T T' : TangleB a c} (harc : ∀ i, EqOn (T.arc i) (T'.arc i) (Icc 0 1))
    (hcirc : ∀ k, T.circle k = T'.circle k) : T.jets = T'.jets := by
  have key : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (T.arc i t, deriv (T.arc i) t) = (T'.arc i t, deriv (T'.arc i) t) := by
    intro i t ht
    rw [harc i ht, deriv_eq_of_eqOn_Icc ht
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
      ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt (harc i)]
  ext j
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact Or.inl ⟨i, t, ht, key i t ht⟩
    · exact Or.inr ⟨k, t, by rw [hcirc k]⟩
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩)
    · exact Or.inl ⟨i, t, ht, (key i t ht).symm⟩
    · exact Or.inr ⟨k, t, by rw [hcirc k]⟩

/-- Generic position, the crossings and their signs are read off the points of a tangle and the
velocities there. -/
theorem diagram_eq_of_jets_eq {T : TangleB a c} {T' : TangleB a' c'} (h : T.jets = T'.jets) :
    (T.HasGenericProjection ↔ T'.HasGenericProjection) ∧ T.crossings = T'.crossings ∧
      ∀ x, T.IsPositiveCrossing x ↔ T'.IsPositiveCrossing x := by
  have hc : T.carrier = T'.carrier := by
    rw [carrier_eq_image_jets, carrier_eq_image_jets, h]
  refine ⟨?_, crossings_congr hc, fun x => ?_⟩
  · unfold HasGenericProjection
    rw [h, hc]
  · unfold IsPositiveCrossing
    rw [h]

/-- The oriented image of a tangle consists of its points with the positive multiples of the
velocities there. -/
theorem mem_orientedCarrier_iff_jets {T : TangleB a c} {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ T.orientedCarrier ↔ ∃ j ∈ T.jets, ∃ k : ℝ, 0 < k ∧ q = (j.1, k • j.2) := by
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, k, hk, rfl⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, k, hk, rfl⟩
  · rintro ⟨j, ⟨i, t, ht, rfl⟩ | ⟨m, t, rfl⟩, k, hk, rfl⟩
    · exact Or.inl ⟨i, t, ht, k, hk, rfl⟩
    · exact Or.inr ⟨m, t, k, hk, rfl⟩

/-- The points and velocities of a tangle with the same oriented image as another are points of
the other with positive multiples of its velocities. -/
theorem exists_jet_of_orientedCarrier_eq {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj' : j' ∈ T'.jets) : ∃ j ∈ T.jets, ∃ k : ℝ, 0 < k ∧ j' = (j.1, k • j.2) := by
  have h1 : (j'.1, (1 : ℝ) • j'.2) ∈ T'.orientedCarrier :=
    mem_orientedCarrier_iff_jets.2 ⟨j', hj', 1, one_pos, rfl⟩
  rw [← h, one_smul] at h1
  exact mem_orientedCarrier_iff_jets.1 h1

/-- Generic position is a property of the oriented image of a tangle. -/
theorem hasGenericProjection_iff_of_orientedCarrier_eq {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) :
    T.HasGenericProjection ↔ T'.HasGenericProjection := by
  constructor
  · intro hT
    refine hT.of_jets fun j' hj' => ?_
    obtain ⟨j, hj, k, hk, e⟩ := exists_jet_of_orientedCarrier_eq h hj'
    exact ⟨j, hj, k, hk.ne', e⟩
  · intro hT
    refine hT.of_jets fun j' hj' => ?_
    obtain ⟨j, hj, k, hk, e⟩ := exists_jet_of_orientedCarrier_eq h.symm hj'
    exact ⟨j, hj, k, hk.ne', e⟩

/-- The sign of a crossing is a property of the oriented image of a tangle. -/
theorem isPositiveCrossing_iff_of_orientedCarrier_eq {T : TangleB a c} {T' : TangleB a' c'}
    (h : T.orientedCarrier = T'.orientedCarrier) (x : ℝ × ℝ) :
    T.IsPositiveCrossing x ↔ T'.IsPositiveCrossing x := by
  have key : ∀ {b d b' d' : ℕ} {S : TangleB b d} {S' : TangleB b' d'},
      S.orientedCarrier = S'.orientedCarrier → S'.IsPositiveCrossing x → S.IsPositiveCrossing x := by
    rintro b d b' d' S S' hS ⟨j₁, hj₁, j₂, hj₂, hx, hf, hd⟩
    obtain ⟨i₁, hi₁, k₁, hk₁, rfl⟩ := exists_jet_of_orientedCarrier_eq hS hj₁
    obtain ⟨i₂, hi₂, k₂, hk₂, rfl⟩ := exists_jet_of_orientedCarrier_eq hS hj₂
    refine ⟨i₁, hi₁, i₂, hi₂, hx, hf, ?_⟩
    have e : det2 (proj (k₁ • i₁.2)) (proj (k₂ • i₂.2)) =
        k₁ * k₂ * det2 (proj i₁.2) (proj i₂.2) := by
      simp only [det2, proj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hd' : 0 < k₁ * k₂ * det2 (proj i₁.2) (proj i₂.2) := e ▸ hd
    exact (mul_pos_iff_of_pos_left (mul_pos hk₁ hk₂)).1 hd'
  exact ⟨key h.symm, key h⟩

/-- Generic position, the crossings and their signs do not change under an orientation-preserving
change of parametrisation: they are notions about oriented tangles. -/
theorem IsReparam.diagram_eq {T T' : TangleB a c} (h : T.IsReparam T') :
    (T.HasGenericProjection ↔ T'.HasGenericProjection) ∧ T.crossings = T'.crossings ∧
      ∀ x, T.IsPositiveCrossing x ↔ T'.IsPositiveCrossing x := by
  have ho := h.orientedCarrier_eq.symm
  refine ⟨hasGenericProjection_iff_of_orientedCarrier_eq ho, crossings_congr ?_,
    isPositiveCrossing_iff_of_orientedCarrier_eq ho⟩
  rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, ho]

/-- The points and velocities of a tangle with some components reversed are points of the
tangle with the velocities there or their opposites. -/
theorem exists_jet_of_mem_jets_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj' : j' ∈ (T.reverse s r).jets) :
    ∃ j ∈ T.jets, ∃ k : ℝ, k ≠ 0 ∧ j' = (j.1, k • j.2) := by
  rcases hj' with ⟨i, t, ht, rfl⟩ | ⟨m, t, rfl⟩
  · refine ⟨_, Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩,
      if s i then -1 else 1, by split_ifs <;> norm_num, ?_⟩
    have e : (T.reverse s r).arc i = fun t => T.arc i (revParam (s i) t) := rfl
    rw [e, deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t]
  · refine ⟨_, Or.inr ⟨m, negParam (r m) t, rfl⟩, if r m then -1 else 1,
      by split_ifs <;> norm_num, ?_⟩
    have e : (T.reverse s r).circle m = fun t => T.circle m (negParam (r m) t) := rfl
    rw [e]
    cases r m
    · simp [negParam]
    · simp only [negParam, if_true]
      rw [deriv_comp_neg (T.circle m) t]
      simp

/-- Reversing components of a tangle does not affect generic position. -/
theorem hasGenericProjection_reverse_iff (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool) :
    (T.reverse s r).HasGenericProjection ↔ T.HasGenericProjection := by
  constructor
  · intro h
    have h2 := h.of_jets (T' := (T.reverse s r).reverse s r)
      fun j' hj' => exists_jet_of_mem_jets_reverse (T.reverse s r) s r hj'
    rwa [reverse_reverse] at h2
  · intro h
    exact h.of_jets fun j' hj' => exists_jet_of_mem_jets_reverse T s r hj'

/-- The image of a tangle in its box determines the numbers of its arcs and of its closed
components. -/
theorem components_eq_of_carrier_eq {T : TangleB a c} {T' : TangleB a' c'} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) : a = a' ∧ c = c' :=
  eq_and_eq_of_carrier_eq hw hh hc

/-- Generic position is a property of the image of a tangle in its box: it does not depend on
the parametrisation, on the directions or on the numbering of the components. -/
theorem hasGenericProjection_iff_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    T.HasGenericProjection ↔ T'.HasGenericProjection := by
  obtain ⟨s, r, h⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
  exact (hasGenericProjection_reverse_iff T s r).symm.trans h.diagram_eq.1

/-- Reversing all components of a tangle does not change the signs of its crossings. -/
theorem isPositiveCrossing_reverse_all (T : TangleB a c) (x : ℝ × ℝ) :
    (T.reverse (fun _ => true) (fun _ => true)).IsPositiveCrossing x ↔ T.IsPositiveCrossing x := by
  have hjet : ∀ (S : TangleB a c) (j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      j' ∈ (S.reverse (fun _ => true) (fun _ => true)).jets → ∃ j ∈ S.jets, j' = (j.1, -j.2) := by
    rintro S j' (⟨i, t, ht, rfl⟩ | ⟨m, t, rfl⟩)
    · refine ⟨_, Or.inl ⟨i, revParam true t, revParam_mem_Icc true ht, rfl⟩, ?_⟩
      have e : (S.reverse (fun _ => true) (fun _ => true)).arc i =
          fun t => S.arc i (revParam true t) := rfl
      rw [e, deriv_comp_revParam true ((S.arc_contDiff i).differentiable (by simp)) t]
      simp
    · refine ⟨_, Or.inr ⟨m, negParam true t, rfl⟩, ?_⟩
      have e : (S.reverse (fun _ => true) (fun _ => true)).circle m =
          fun t => S.circle m (-t) := rfl
      rw [e, deriv_comp_neg (S.circle m) t]
      rfl
  have key : ∀ S : TangleB a c,
      (S.reverse (fun _ => true) (fun _ => true)).IsPositiveCrossing x → S.IsPositiveCrossing x := by
    rintro S ⟨j₁, hj₁, j₂, hj₂, hx, hf, hd⟩
    obtain ⟨i₁, hi₁, rfl⟩ := hjet S j₁ hj₁
    obtain ⟨i₂, hi₂, rfl⟩ := hjet S j₂ hj₂
    refine ⟨i₁, hi₁, i₂, hi₂, hx, hf, ?_⟩
    have e : det2 (proj (-i₁.2)) (proj (-i₂.2)) = det2 (proj i₁.2) (proj i₂.2) := by
      simp only [det2, proj, Prod.fst_neg, Prod.snd_neg]
      ring
    exact e ▸ hd
  refine ⟨key T, fun h => ?_⟩
  refine key (T.reverse (fun _ => true) (fun _ => true)) ?_
  rwa [reverse_reverse]

/-- The sign of a crossing does not change when components of the tangle are reversed, provided
that the two branches through the crossing belong to one component. -/
theorem isPositiveCrossing_reverse_iff (S : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    {x : ℝ × ℝ} {m : Fin a ⊕ Fin c} (hm : ∀ p ∈ S.carrier, proj p = x → p ∈ S.component m) :
    (S.reverse s r).IsPositiveCrossing x ↔ S.IsPositiveCrossing x := by
  have hjet : ∀ (R : TangleB a c) (j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      j' ∈ (R.reverse s r).jets → j'.1 ∈ R.component m →
        ∃ j ∈ R.jets, j' = (j.1, (if Sum.elim s r m then (-1 : ℝ) else 1) • j.2) := by
    rintro R j' (⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩) hj'
    · have hi : m = Sum.inl i := R.eq_of_component_inter_nonempty
        ⟨_, hj', ⟨revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩⟩
      subst hi
      refine ⟨_, Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩, ?_⟩
      have e : (R.reverse s r).arc i = fun t => R.arc i (revParam (s i) t) := rfl
      rw [e, deriv_comp_revParam (s i) ((R.arc_contDiff i).differentiable (by simp)) t]
      rfl
    · have hk : m = Sum.inr k := R.eq_of_component_inter_nonempty
        ⟨_, hj', ⟨negParam (r k) t, rfl⟩⟩
      subst hk
      refine ⟨_, Or.inr ⟨k, negParam (r k) t, rfl⟩, ?_⟩
      have e : (R.reverse s r).circle k = fun t => R.circle k (negParam (r k) t) := rfl
      rw [e]
      show _ = (_, (if r k then (-1 : ℝ) else 1) • _)
      cases r k
      · simp [negParam]
      · simp only [negParam, if_true]
        rw [deriv_comp_neg (R.circle k) t]
        simp
  have key : ∀ R : TangleB a c, (∀ p ∈ R.carrier, proj p = x → p ∈ R.component m) →
      (R.reverse s r).IsPositiveCrossing x → R.IsPositiveCrossing x := by
    rintro R hR ⟨j₁, hj₁, j₂, hj₂, hx, hf, hd⟩
    have h1 : j₁.1 ∈ R.component m :=
      hR _ (R.carrier_reverse s r ▸ fst_mem_carrier_of_mem_jets hj₁) hx
    have h2 : j₂.1 ∈ R.component m :=
      hR _ (R.carrier_reverse s r ▸ fst_mem_carrier_of_mem_jets hj₂) (hf.1.symm.trans hx)
    obtain ⟨i₁, hi₁, rfl⟩ := hjet R j₁ hj₁ h1
    obtain ⟨i₂, hi₂, rfl⟩ := hjet R j₂ hj₂ h2
    refine ⟨i₁, hi₁, i₂, hi₂, hx, hf, ?_⟩
    have e : ∀ k : ℝ, k * k = 1 →
        det2 (proj (k • i₁.2)) (proj (k • i₂.2)) = det2 (proj i₁.2) (proj i₂.2) := by
      intro k hk
      have e1 : det2 (proj (k • i₁.2)) (proj (k • i₂.2)) =
          k * k * det2 (proj i₁.2) (proj i₂.2) := by
        simp only [det2, proj, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e1, hk, one_mul]
    rw [e _ (by split_ifs <;> norm_num)] at hd
    exact hd
  refine ⟨key S hm, fun h => ?_⟩
  have hcomp : ∀ m', (S.reverse s r).component m' = S.component m' := by
    rintro (i | k)
    · exact S.reverse_arc_image s r i
    · exact S.reverse_circle_range s r k
  refine key (S.reverse s r) (fun p hp hpx => ?_) ?_
  · rw [hcomp]
    exact hm p (S.carrier_reverse s r ▸ hp) hpx
  · rwa [reverse_reverse]

/-- The sign of a crossing of a strand with itself is a property of the image of the tangle: if
the points of the tangle over a point `x` of the plane lie in a connected piece of the tangle,
then `x` is a positive crossing of the diagram of every tangle with the same image. -/
theorem isPositiveCrossing_iff_of_carrier_eq {S S' : TangleB a c} (hw : S.width = S'.width)
    (hh : S.height = S'.height) (hc : S.carrier = S'.carrier) {A : Set (ℝ × ℝ × ℝ)}
    (hA : IsPreconnected A) (hAS : A ⊆ S.carrier) {x : ℝ × ℝ}
    (hx : ∀ p ∈ S.carrier, proj p = x → p ∈ A) :
    S.IsPositiveCrossing x ↔ S'.IsPositiveCrossing x := by
  by_cases hex : ∃ p ∈ S.carrier, proj p = x
  · obtain ⟨p, hp, hpx⟩ := hex
    have hp' := hp
    rw [carrier_eq_iUnion_component] at hp'
    obtain ⟨m, hpm⟩ := mem_iUnion.1 hp'
    have hsub : A ⊆ S.component m :=
      subset_of_isPreconnected_of_subset_iUnion S.isClosed_component
        (fun m m' h => S.eq_of_component_inter_nonempty h) hA
        (hAS.trans (carrier_eq_iUnion_component S).subset) ⟨p, hx p hp hpx, hpm⟩
    obtain ⟨s, r, hrep⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
    exact (isPositiveCrossing_reverse_iff S s r fun q hq hqx => hsub (hx q hq hqx)).symm.trans
      (hrep.diagram_eq.2.2 x)
  · constructor
    · intro h
      obtain ⟨j, hj, -, -, hjx, -⟩ := h
      exact absurd ⟨j.1, fst_mem_carrier_of_mem_jets hj, hjx⟩ hex
    · intro h
      obtain ⟨j, hj, -, -, hjx, -⟩ := h
      exact absurd ⟨j.1, hc ▸ fst_mem_carrier_of_mem_jets hj, hjx⟩ hex

/-- Tangles with isotopic plane diagrams are in generic position. -/
theorem DiagramIsotopic.hasGenericProjection {T T' : TangleB a c} (h : T.DiagramIsotopic T') :
    T.HasGenericProjection ∧ T'.HasGenericProjection := by
  obtain ⟨hw, hh, F, hF, -, hgen, hw0, hh0, hc0, hc1⟩ := h
  refine ⟨(hasGenericProjection_iff_of_carrier_eq hw0 hh0 hc0).1 (hgen 0),
    (hasGenericProjection_iff_of_carrier_eq ?_ ?_ hc1).1 (hgen 1)⟩
  · exact ((hF.1 1).trans hw0).trans hw
  · exact ((hF.2.1 1).trans hh0).trans hh

/-- Isotopy of plane diagrams is transitive: the two families are run one after the other, after
the components of the first have been directed and parametrised as in the second.  With
`diagramIsotopic_refl` and `DiagramIsotopic.symm` it is an equivalence relation on the tangles in
generic position. -/
theorem DiagramIsotopic.trans {T T' T'' : TangleB a c} (h : T.DiagramIsotopic T')
    (h' : T'.DiagramIsotopic T'') : T.DiagramIsotopic T'' := by
  obtain ⟨hw, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩ := h
  obtain ⟨hw', hh', G, hG, hE', hgen', hw0', hh0', hc0', hc1'⟩ := h'
  obtain ⟨s, r, hre⟩ := exists_isReparam_reverse_of_carrier_eq
    ((hF.width_eq 1 0).trans (hw0.trans (hw.trans hw0'.symm)))
    ((hF.height_eq 1 0).trans (hh0.trans (hh.trans hh0'.symm))) (hc1.trans hc0'.symm)
  obtain ⟨H, hH, hH0, hH1, hHE, hmem⟩ := (hF.reverse s r).exists_concat_members hG hre
  refine ⟨hw.trans hw', hh.trans hh', H, hH, hHE (hE.reverse s r) hE', fun u => ?_, ?_, ?_, ?_,
    hH1.carrier_eq.trans hc1'⟩
  · rcases hmem u with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hv.diagram_eq.1.1 ((hasGenericProjection_reverse_iff (F v) s r).2 (hgen v))
    · exact hv.diagram_eq.1.1 (hgen' v)
  · rw [hH0]
    exact hw0
  · rw [hH0]
    exact hh0
  · rw [hH0]
    exact (carrier_reverse _ _ _).trans hc0

/-- Tangles with isotopic plane diagrams are isotopic: the first is isotopic with fixed end
points to a tangle with the image of the second. -/
theorem DiagramIsotopic.fixedEndIsotopic_carrier {T T' : TangleB a c} (h : T.DiagramIsotopic T') :
    ∃ T'' : TangleB a c, T''.carrier = T'.carrier ∧ T.FixedEndIsotopic T'' :=
  h.exists_fixedEndIsotopic

end Parametrisation

/-- **An isotopy of diagrams keeps the over-strand over.**  The elementary crossings `X₊` and
`X₋`, with any directions of their strands, have the same projection to the `(x, z)`-plane; over
its double point `(1, 1/2)` the strand from the lower left end point is in front in `X₊` and
behind in `X₋`.  Their plane diagrams are not isotopic: the order of the `y`-coordinates at the
double points is part of a diagram, and an isotopy of diagrams does not change it. -/
theorem crossing_proj_eq_not_diagramIsotopic (up₀ up₁ up₀' up₁' : Bool) :
    proj '' (crossing true up₀ up₁).carrier = proj '' (crossing false up₀' up₁').carrier ∧
    InFront ((crossing true up₀ up₁).arc 0 (1 / 2)) ((crossing true up₀ up₁).arc 1 (1 / 2)) ∧
    InFront ((crossing false up₀' up₁').arc 1 (1 / 2))
      ((crossing false up₀' up₁').arc 0 (1 / 2)) ∧
    ¬ (crossing true up₀ up₁).DiagramIsotopic (crossing false up₀' up₁') := by
  have hproj : ∀ pos u₀ u₁, proj '' (crossing pos u₀ u₁).carrier =
      {x : ℝ × ℝ | x.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ i, crossingX i x.2 = x.1} := by
    intro pos u₀ u₁
    rw [crossing_carrier pos u₀ u₁]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, t, ht, rfl⟩ := (crossing_isGraphOf pos).mem_carrier.1 hq
      exact ⟨ht, i, rfl⟩
    · rintro ⟨ht, i, hi⟩
      exact ⟨_, (crossing_isGraphOf pos).point_mem_carrier i ht, Prod.ext hi rfl⟩
  refine ⟨by rw [hproj, hproj], ?_, ?_, fun h => ?_⟩
  · rw [crossing_arc_zero_half, crossing_arc_one_half]
    exact ⟨rfl, by norm_num [crossSign]⟩
  · rw [crossing_arc_zero_half, crossing_arc_one_half]
    exact ⟨rfl, by norm_num [crossSign]⟩
  · exact not_diagramIsotopic_crossing
      (((diagramIsotopic_crossing_reverse true up₀ up₁).trans h).trans
        (diagramIsotopic_crossing_reverse false up₀' up₁').symm)

end TangleB
