/-
Tests for the vertical ribbon graphs.
-/
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.Links2.GraphEnds.VerticalDirection
import Canon.Published2.GraphEnds.Vertical

/-!
# Tests for the vertical ribbon graphs

* The vertical ribbon graph of the cylinder is the graph of an identity cylinder.  Its ribbon over
  a marked point rises exactly when the point is positive, and its framing lies over the opposite of
  the tangent vector of the point.  Without marked points it is empty.
* Every ribbon graph in a bordism between decorated surfaces is vertical near the outgoing end, and
  the vertical graph of the cylinder is vertical near both ends.
* The empty graph is not vertical near a surface with a marked point, a graph with a coupon at the
  boundary is not vertical there, and the vertical graph is not vertical near the incoming end for
  the direction of an outgoing one.
-/

namespace Published2.GraphEnds.VerticalSanity

open scoped Manifold Topology ContDiff
open BordismB CGP Set Filter Manifold

variable {r : ℕ} (S : DecoratedSurface r)

/-- Real example of the source: every decorated surface `S` has an identity cylinder, with the
cylinder over `S` as its manifold, and its ribbon graph is the vertical ribbon graph. -/
theorem exists_identityCylinder [NeZero r] :
    ∃ n, ∃ D : MarkDiscs S n,
      D.identityCylinder.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
        D.identityCylinder.graph.figure = verticalGraph S := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  exact ⟨n, D, D.isMappingCylinder_identityCylinder,
    D.figure_cylinderGraph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (MarkDiscs.preserves_refl S) (MarkDiscs.map_refl_image_marks S)⟩

/-- The direction of the vertical ribbons: a point of the vertical ribbon graph lies over a marked
point `p`, at a height strictly between `0` and `1`, and has the colour of `p`; the height increases
along the ribbon exactly when `p` is positive. -/
theorem direction_of_mem_verticalGraph
    {z : Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × QuantumGroup.UnrolledSl2.WeightModuleB r}
    (hz : z ∈ (verticalGraph S).1) :
    ∃ p ∈ S.marks, CGP.cylinderProj S.surface z.1 = p.pt ∧
      cylinderHeight S.surface z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.2.2 = p.colour ∧
      ((0 : ℝ) < mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface) z.1 z.2.1 ↔
        p.positive = true) :=
  exists_direction_of_mem_verticalFigure S hz

/-- The framing of the vertical ribbons: at a point of the vertical ribbon graph over the marked
point `p` the framing vector lies over a negative multiple of the tangent vector of `p`. -/
theorem framing_of_mem_verticalGraph
    {z : Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × QuantumGroup.UnrolledSl2.WeightModuleB r}
    (hz : z ∈ (verticalGraph S).1) :
    ∃ p ∈ S.marks, CGP.cylinderProj S.surface z.1 = p.pt ∧
      ∃ b > (0 : ℝ), (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (CGP.cylinderProj S.surface) z.1 z.2.2.1 :
        EuclideanSpace ℝ (Fin 2)) = -b • (p.vec : EuclideanSpace ℝ (Fin 2)) :=
  exists_framing_of_mem_verticalFigure S hz

/-- Without marked points the vertical ribbon graph is empty. -/
theorem verticalGraph_eq_empty (h : S.marks = ∅) : verticalGraph S = (∅, ∅) := by
  refine Prod.ext (eq_empty_iff_forall_notMem.2 ?_) rfl
  rintro z ⟨p, hp, -⟩
  exact (h ▸ hp : p ∈ (∅ : Set _))

/-- Real example of the source: every ribbon graph in a bordism between two decorated surfaces is
vertical near the outgoing end. -/
theorem isVerticalNear_outCollar [NeZero r] {S S' : DecoratedSurface r}
    {W : BordismB S.surface S'.surface} (T : CobordismGraph W) :
    IsVerticalNear S' W.outCollar true T.figure := by
  obtain ⟨ε, ⟨-, h1, h2⟩, hε⟩ := (T.exists_outCollar_part.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, Prod.ext h1 (eq_empty_iff_forall_notMem.2 ?_)⟩
  rintro w ⟨hw, x, hx, hx'⟩
  exact (h2 w hw).notMem_of_mem_left hx hx'

/-- The vertical ribbon graph of the cylinder is vertical near the outgoing end. -/
theorem isVerticalNear_verticalGraph_out [NeZero r] :
    IsVerticalNear S (BordismB.cylinder S.surface).outCollar true (verticalGraph S) := by
  obtain ⟨n, D, -, hD⟩ := exists_identityCylinder S
  rw [← hD]
  exact isVerticalNear_outCollar D.identityCylinder.graph

/-- The vertical ribbon graph of the cylinder is vertical near the incoming end. -/
theorem isVerticalNear_verticalGraph_in :
    IsVerticalNear S (BordismB.cylinder S.surface).inCollar false (verticalGraph S) := by
  refine ⟨1, one_pos, ?_⟩
  have h : (verticalFigure S fun t x =>
      (BordismB.cylinder S.surface).inCollar (halfLineMk (1 * if false then 1 - t else t), x)) =
      verticalFigure S fun t x => cylinderPoint S.surface (collarProfile t) x :=
    verticalFigure_congr S fun t ht x => by
      simpa using cylinder_inCollar_eq S.surface ht.1.le x
  rw [h]
  have hθ : ∀ t ∈ Ioo (0 : ℝ) 1, collarProfile t ∈ Ioo (0 : ℝ) 1 ∧
      ∃ d > 0, HasDerivAt collarProfile d t := fun t ht => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_collarProfile ht.1.le
    exact ⟨⟨(collarProfile_nonneg ht.1.le).lt_of_ne'
      (mt (collarProfile_eq_zero_iff ht.1.le).1 ht.1.ne'),
      (collarProfile_lt_half ht.1.le).trans (by norm_num)⟩, d, hd, hd'⟩
  refine Prod.ext ((Set.ext fun z => ?_).trans (verticalFigure_cylinderPoint_comp S hθ).symm)
    (eq_empty_iff_forall_notMem.2 fun w hw => hw.1)
  refine and_congr_right fun hz => ⟨?_, ?_⟩
  · rintro ⟨⟨u, x⟩, hu, hx⟩
    have hx' : cylinderPoint S.surface (collarProfile (halfLineCoord u)) x = z.1 := by
      rw [← cylinder_inCollar_eq S.surface (halfLineCoord_nonneg u), halfLineMk_coord]
      exact hx
    refine ⟨halfLineCoord u, ⟨(halfLineCoord_nonneg u).lt_of_ne' fun h0 => ?_, hu⟩, x, hx'.symm⟩
    obtain ⟨p, -, -, hheight, -⟩ := direction_of_mem_verticalGraph S hz
    rw [← hx', h0, collarProfile_zero,
      cylinderHeight_cylinderPoint S.surface ⟨le_rfl, zero_le_one⟩] at hheight
    exact hheight.1.false
  · rintro ⟨t, ht, x, hx⟩
    exact ⟨(halfLineMk t, x), (halfLineCoord_mk_of_nonneg ht.1.le).trans_lt ht.2,
      (cylinder_inCollar_eq S.surface ht.1.le x).trans hx.symm⟩

/-- Failing example: the empty graph is not vertical near a surface with a marked point. -/
theorem not_isVerticalNear_empty {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {p : MarkedPoint r S.surface} (hp : p ∈ S.marks)
    (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (out : Bool) :
    ¬ IsVerticalNear S c out (∅, ∅) := by
  rintro ⟨ε, -, h⟩
  have h1 := congrArg Prod.fst h
  have h2 : (⟨_, _⟩ : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      QuantumGroup.UnrolledSl2.WeightModuleB r) ∈ (verticalFigure S fun t x =>
        c (halfLineMk (ε * if out then 1 - t else t), x)).1 :=
    ⟨p, hp, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [← h1] at h2
  exact h2.1

/-- Failing example: a graph with a coupon which meets the boundary is not vertical there. -/
theorem not_isVerticalNear_of_coupon {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (out : Bool) (T : ManifoldFigure r X)
    {w : _ × _} (hw : w ∈ T.2) {x : S.surface.carrier} (hx : c (halfLineMk 0, x) ∈ range w.1) :
    ¬ IsVerticalNear S c out T := by
  rintro ⟨ε, hε, h⟩
  have h1 : w ∈ (T.part (c '' {q | halfLineCoord q.1 < ε})).2 :=
    ⟨hw, _, hx, (halfLineMk 0, x), by simpa using hε, rfl⟩
  rw [h] at h1
  exact h1

/-- Failing example: near the incoming end of the cylinder over a surface with a marked point, the
vertical ribbon graph is not vertical for the direction of an outgoing surface. -/
theorem not_isVerticalNear_inCollar_true {p : MarkedPoint r S.surface} (hp : p ∈ S.marks) :
    ¬ IsVerticalNear S (BordismB.cylinder S.surface).inCollar true (verticalGraph S) := by
  rintro ⟨ε, hε, h⟩
  have hfig : (verticalFigure S fun t x =>
      (BordismB.cylinder S.surface).inCollar (halfLineMk (ε * if true then 1 - t else t), x)) =
      verticalFigure S fun t x => cylinderPoint S.surface (collarProfile (ε * (1 - t))) x :=
    verticalFigure_congr S fun t ht x => by
      simpa using cylinder_inCollar_eq S.surface (mul_nonneg hε.le (sub_nonneg.2 ht.2.le)) x
  have hhalf : (0 : ℝ) < ε * (1 - 1 / 2) := by linarith
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_collarProfile hhalf.le
  have hinner : HasDerivAt (fun t : ℝ => ε * (1 - t)) (ε * -1) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).const_mul ε
  have hcomp := hd'.comp (1 / 2) hinner
  refine not_verticalFigure_subset_of_deriv_neg S hp (t := 1 / 2)
    (θ := fun t => collarProfile (ε * (1 - t))) ⟨by norm_num, by norm_num⟩ ?_
    (mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg hε neg_one_lt_zero))
    hcomp ?_
  · filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have h0 : 0 < ε * (1 - t) := mul_pos hε (sub_pos.2 ht)
    exact ⟨(collarProfile_nonneg h0.le).lt_of_ne' (mt (collarProfile_eq_zero_iff h0.le).1 h0.ne'),
      (collarProfile_lt_half h0.le).trans (by norm_num)⟩
  · rw [← hfig, ← h]
    exact fun z hz => hz.1

end Published2.GraphEnds.VerticalSanity
