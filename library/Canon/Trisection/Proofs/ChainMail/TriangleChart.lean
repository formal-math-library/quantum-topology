/-
Linear coordinates at the barycentres of the triangles.
-/
import Canon.Trisection.Proofs.ChainMail.CentreField

/-!
# Linear coordinates at the barycentres of the triangles

At the barycentre of a triangle a linear map of two planes on the chart sends the second plane on
the directions of the triangle, by the inverse of its vector in the plane.  Scaled it gives a box.
The cap at the triangle, where the mean is critical and the height at most `l`, is then described
by the points of the boundary of the box whose orbits cross it: over each angle of the first
plane a disc, with the meridional angle of the triangle on the circle.

## Main definitions

* `HandleCalculus.ChainMail.IsTriangleChart`: the linear coordinates;
* `HandleCalculus.ChainMail.triangleBox`: the box;
* `HandleCalculus.ChainMail.capPoint`, `IsCapMap`: the cap in the box.
-/

open Set Metric Function Topology AbstractSimplicialComplex
open Canon.CraneYetter (height triangleVector meridian)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- At the barycentre `q` of the triangle listed by `p` the map `ψ` sends the second plane on the
directions of the triangle, with their vector in the plane as coordinate. -/
structure IsTriangleChart (T : TriangulationB M)
    (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ))
    (p : Fin 3 → Fin T.numVertices) (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) : Prop where
  /-- The three vertices are distinct. -/
  injective : Injective p
  /-- They have the coordinate a third at the point. -/
  coord_apply : ∀ i, coord T q (p i) = 1 / 3
  /-- The others vanish there. -/
  coord_eq_zero : ∀ v, v ∉ range p → coord T q v = 0
  /-- The second plane runs along the triangle. -/
  velocity : ∀ w j, IsTop T j → coord T q ∈ closedFace j →
    (∀ v, v ∉ range p → W j q (ψ (0, w)) v = 0) ∧ triangleVector p (W j q (ψ (0, w))) = w

/-- The projection of the chart on the second plane of the coordinates. -/
def boxProjection (ψ : (ℂ × ℂ) ≃L[ℝ] E4) : E4 →L[ℝ] E4 :=
  (ψ : ℂ × ℂ →L[ℝ] E4).comp (((0 : ℂ × ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp
    (ψ.symm : E4 →L[ℝ] ℂ × ℂ))

/-- The box at `q` of the scales `a` and `b`. -/
def triangleBox (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (a b : ℝ) (z : ℂ × ℂ) : M :=
  (extChartAt (𝓡 4) q).symm (extChartAt (𝓡 4) q q + ψ (a • z.1, b • z.2))

/-- The point of the orbit of `(θ, F (θ, w))` at the distance `R (θ, w)` from the second plane. -/
def capPoint (box : ℂ × ℂ → M) (F : Circle × ℂ → ℂ) (R : Circle × ℂ → ℝ) (z : Circle × ℂ) : M :=
  box (R z • (z.1 : ℂ), (R z)⁻¹ • F z)

/-- The maps `F` and `R` describe in the box of the scales `a` and `b` the cap at the triangle for
the bounds `l` and `c`: over each angle `F` fills a disc of orbits, linearly with the factor `κ`
near the middle, and their points on the cap have the meridional angle on the circle.  The middle
passes below, and in each simplex on the triangle an interval of angles runs between its two faces
there in the sense of the plane. -/
structure IsCapMap (T : TriangulationB M)
    (W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ))
    (p : Fin 3 → Fin T.numVertices) (q : M) (ψ : (ℂ × ℂ) ≃L[ℝ] E4) (a b l c κ : ℝ)
    (F : Circle × ℂ → ℂ) (R : Circle × ℂ → ℝ) : Prop where
  /-- The discs vary continuously. -/
  continuousOn : ContinuousOn F {z | ‖z.2‖ ≤ 1}
  /-- Over each angle the disc is embedded. -/
  injOn : ∀ θ, InjOn (fun w => F (θ, w)) (closedBall 0 1)
  /-- Near the middle it is linear. -/
  linear : ∃ r > (0 : ℝ), ∀ θ w, ‖w‖ < r → F (θ, w) = κ • w
  /-- The orbits meet the cap inside the box. -/
  inside : ∀ z, ‖z.2‖ ≤ 1 → ‖F z‖ < 1 ∧ R z ∈ Ioo 0 2 ∧ ‖F z‖ < 2 * R z
  /-- The points lie on the cap. -/
  mem_cap : ∀ z, ‖z.2‖ ≤ 1 →
    topMean (coord T (capPoint (triangleBox q ψ a b) F R z)) = c ∧
      height (coord T (capPoint (triangleBox q ψ a b) F R z)) ≤ l ∧
      ∀ i, ∀ v, v ∉ range p → coord T (capPoint (triangleBox q ψ a b) F R z) v <
        coord T (capPoint (triangleBox q ψ a b) F R z) (p i)
  /-- Inside the discs the height is below the bound. -/
  height_lt : ∀ z, ‖z.2‖ < 1 → height (coord T (capPoint (triangleBox q ψ a b) F R z)) < l
  /-- On the circles it is the bound, and the angle is the meridional one. -/
  boundary : ∀ z, ‖z.2‖ = 1 →
    height (coord T (capPoint (triangleBox q ψ a b) F R z)) = l ∧
      z.2 = (meridian p (coord T (capPoint (triangleBox q ψ a b) F R z)) : ℂ)
  /-- Every point of the cap is reached. -/
  exists_eq : ∀ y, topMean (coord T y) = c → height (coord T y) ≤ l →
    (∀ i, ∀ v, v ∉ range p → coord T y v < coord T y (p i)) →
      ∃ z, ‖z.2‖ ≤ 1 ∧ capPoint (triangleBox q ψ a b) F R z = y
  /-- The middle passes below the zero set. -/
  low : ∀ θ : Circle, ∃ r ∈ Ioo (0 : ℝ) 2,
    defect l c (coord T (triangleBox q ψ a b (r • (θ : ℂ), 0))) < 0
  /-- A simplex on the triangle with the further vertices `va` and `vb`, positively ordered in the
  first plane, holds a whole meridian, and an interval of angles about it runs from the face
  without `vb` to the face without `va`. -/
  sector : ∀ j va vb, IsTop T j → coord T q ∈ closedFace j → va ∈ j → vb ∈ j →
    va ∉ range p → vb ∉ range p →
    0 < W j q (ψ (1, 0)) va * W j q (ψ (Complex.I, 0)) vb -
      W j q (ψ (Complex.I, 0)) va * W j q (ψ (1, 0)) vb →
    ∃ t t₀ t₁ : ℝ, t₀ < t ∧ t < t₁ ∧ t₁ < t₀ + 2 * Real.pi ∧
      (∀ w, ‖w‖ = 1 →
        coord T (capPoint (triangleBox q ψ a b) F R (Circle.exp t, w)) ∈ closedFace j) ∧
      (∀ s ∈ Icc t₀ t₁,
        coord T (capPoint (triangleBox q ψ a b) F R (Circle.exp s, 1)) ∈ closedFace j) ∧
      coord T (capPoint (triangleBox q ψ a b) F R (Circle.exp t₀, 1)) vb = 0 ∧
      coord T (capPoint (triangleBox q ψ a b) F R (Circle.exp t₁, 1)) va = 0

variable {T : TriangulationB M}
  {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}
  {p : Fin 3 → Fin T.numVertices} {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A vector supported in three places with sum zero vanishes with its vector in the plane. -/
theorem eq_zero_of_triangleVector (hp : Injective p) {d : Fin T.numVertices → ℝ}
    (hd : ∀ v, v ∉ range p → d v = 0) (hsum : ∑ v, d v = 0) (hv : triangleVector p d = 0) :
    d = 0 := by
  classical
  obtain ⟨h0, h1⟩ := Canon.CraneYetter.triangleVector_eq_zero_iff.1 hv
  have hs : ∑ v, d v = d (p 0) + d (p 1) + d (p 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)) fun v _ hvp =>
      hd v (by rintro ⟨i, rfl⟩; exact hvp (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      Finset.sum_image fun i _ k _ h => hp h, Fin.sum_univ_three]
  rw [hsum] at hs
  funext v
  by_cases hvp : v ∈ range p
  · obtain ⟨i, rfl⟩ := hvp
    fin_cases i <;> simp <;> linarith
  · exact hd v hvp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The carrier of the point of a triangle chart is the triangle, and the point is its
barycentre. -/
theorem IsTriangleChart.carrier_eq (h : IsTriangleChart T W p q ψ) :
    (carrier (coord T q)).card = 3 ∧ coord T q = carrierCentre (coord T q) := by
  classical
  have hmem : ∀ v, 0 < coord T q v ↔ v ∈ range p := fun v => by
    refine ⟨fun hv => by_contra fun hvp => hv.ne' (h.coord_eq_zero v hvp), ?_⟩
    rintro ⟨i, rfl⟩
    rw [h.coord_apply]
    norm_num
  have hc : Finset.univ.filter (fun v => 0 < coord T q v) = Finset.univ.image p := by
    ext v; simp [hmem, eq_comm]
  have hcard : (Finset.univ.image p).card = 3 := by
    rw [Finset.card_image_of_injective _ h.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨by rw [carrier, hc, hcard], funext fun v => ?_⟩
  rw [carrierCentre, hc, hcard]
  split_ifs with hv
  · obtain ⟨i, rfl⟩ := (hmem v).1 hv
    simp [h.coord_apply]
  · exact h.coord_eq_zero v fun hvp => hv ((hmem v).2 hvp)

/-- The projection on the second plane is one on the directions of the triangle. -/
theorem IsTriangleChart.isCarrierProjection (hW : IsVelocity T W)
    (h : IsTriangleChart T W p q ψ) : IsCarrierProjection W q (boxProjection ψ) := by
  have hzero : ∀ v, coord T q v = 0 ↔ v ∉ range p := fun v => by
    refine ⟨?_, h.coord_eq_zero v⟩
    rintro h0 ⟨i, rfl⟩
    rw [h.coord_apply] at h0
    norm_num at h0
  refine ⟨fun x => by simp [boxProjection], fun x j hj hy v hv =>
    (h.velocity _ j hj hy).1 v ((hzero v).1 hv), fun d hd hsum => ?_⟩
  refine ⟨ψ (0, triangleVector p d), by simp [boxProjection], fun j hj hy => ?_⟩
  obtain ⟨h1, h2⟩ := h.velocity (triangleVector p d) j hj hy
  refine sub_eq_zero.1 (eq_zero_of_triangleVector h.injective (fun v hv => ?_) ?_ ?_)
  · simp [h1 v hv, hd v ((hzero v).2 hv)]
  · simp [Finset.sum_sub_distrib, ((hW.bijective q j hj hy).2.1 _).2, hsum]
  · have e : triangleVector p (W j q (ψ (0, triangleVector p d)) - d) =
        triangleVector p (W j q (ψ (0, triangleVector p d))) - triangleVector p d := by
      simp only [triangleVector, Pi.sub_apply, Complex.ext_iff, Complex.sub_re, Complex.sub_im]
      constructor <;> ring
    rw [e, h2, sub_self]

end HandleCalculus.ChainMail

end
