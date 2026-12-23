import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel

/-!
# The middle surface of a thickened graph

In a graph model the discs of radius `5/2` at height zero of the balls and the open middle
rectangles of the slabs fit together to a smooth oriented surface inside the manifold: on an
overlap the two systems of plane coordinates differ by an affine map of positive determinant, and
the height of the slab is the height of the ball divided by the width of the ports.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane area det_eq_area)

/-- The point of space over a point of the plane at a given height. -/
def liftPlane (p : Plane) (h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, h]

/-- The plane part of the gluing map of a port: where a point of the middle rectangle of a slab
lies in the middle disc of the ball. -/
def planePort (w θ : ℝ) (s : Bool) (p : Plane) : Plane :=
  !₂[(4 - endSign s * p 0) * Real.cos θ + endSign s * w * p 1 * Real.sin θ,
    (4 - endSign s * p 0) * Real.sin θ - endSign s * w * p 1 * Real.cos θ]

/-- The inverse of `planePort`. -/
def planePortInv (w θ : ℝ) (s : Bool) (q : Plane) : Plane :=
  !₂[endSign s * (4 - (q 0 * Real.cos θ + q 1 * Real.sin θ)),
    endSign s * ((q 0 * Real.sin θ - q 1 * Real.cos θ) / w)]

/-- The linear part of `planePort`. -/
def portLinear (w θ : ℝ) (s : Bool) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[-(endSign s * p 0) * Real.cos θ + endSign s * w * p 1 * Real.sin θ,
        -(endSign s * p 0) * Real.sin θ - endSign s * w * p 1 * Real.cos θ]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

/-- The linear part of `planePortInv`. -/
def portLinearInv (w θ : ℝ) (s : Bool) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[-(endSign s * (q 0 * Real.cos θ + q 1 * Real.sin θ)),
        endSign s * ((q 0 * Real.sin θ - q 1 * Real.cos θ) / w)]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p => by ext i; fin_cases i <;> simp <;> ring }

/-- A sign squares to one. -/
lemma endSign_mul_self (s : Bool) : endSign s * endSign s = 1 := by
  cases s <;> simp [endSign]

/-- The coordinates of a lifted point. -/
@[simp] lemma liftPlane_apply (p : Plane) (h : ℝ) :
    liftPlane p h 0 = p 0 ∧ liftPlane p h 1 = p 1 ∧ liftPlane p h 2 = h := by
  simp [liftPlane]

/-- The gluing map of a port keeps the plane and scales the height by the width. -/
lemma portMap_liftPlane (w θ : ℝ) (s : Bool) (p : Plane) (h : ℝ) :
    portMap w θ s (liftPlane p h) = liftPlane (planePort w θ s p) (w * h) := by
  ext i
  fin_cases i <;>
    simp [portMap, liftPlane, planePort, radialVector, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two] <;> ring

/-- `planePortInv` is a left inverse of `planePort`. -/
lemma planePortInv_planePort {w : ℝ} (hw : w ≠ 0) (θ : ℝ) (s : Bool) (p : Plane) :
    planePortInv w θ s (planePort w θ s p) = p := by
  have h1 : (4 - endSign s * p 0) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) =
      4 - endSign s * p 0 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h2 : endSign s * w * p 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) = endSign s * w * p 1 := by
    rw [Real.cos_sq_add_sin_sq, mul_one]
  have hs := endSign_mul_self s
  ext i
  fin_cases i
  · simp only [planePortInv, planePort]
    simp
    linear_combination (-(endSign s)) * h1 + (p 0) * hs
  · simp only [planePortInv, planePort]
    simp
    field_simp
    linear_combination (endSign s) * h2 + (w * p 1) * hs

/-- `planePortInv` is a right inverse of `planePort`. -/
lemma planePort_planePortInv {w : ℝ} (hw : w ≠ 0) (θ : ℝ) (s : Bool) (q : Plane) :
    planePort w θ s (planePortInv w θ s q) = q := by
  have hw' : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hs := endSign_mul_self s
  have ht := Real.cos_sq_add_sin_sq θ
  set u := q 0 * Real.cos θ + q 1 * Real.sin θ with hu
  set v := q 0 * Real.sin θ - q 1 * Real.cos θ with hv
  have e0 : 4 - endSign s * (endSign s * (4 - u)) = u := by linear_combination -(4 - u) * hs
  have e1 : endSign s * w * (endSign s * (v / w)) = v := by
    linear_combination v * (w * w⁻¹) * hs + v * hw'
  ext k
  fin_cases k <;> simp [planePort, planePortInv, ← hu, ← hv, e0, e1]
  · rw [hu, hv]; linear_combination (q 0) * ht
  · rw [hu, hv]; linear_combination (q 1) * ht

/-- `planePort` is affine with the given linear part. -/
lemma hasFDerivAt_planePort (w θ : ℝ) (s : Bool) (p : Plane) :
    HasFDerivAt (planePort w θ s) (portLinear w θ s) p := by
  have h : planePort w θ s =
      fun q => !₂[4 * Real.cos θ, 4 * Real.sin θ] + portLinear w θ s q := by
    funext q
    ext i
    fin_cases i <;> simp [planePort, portLinear] <;> ring
  rw [h]
  exact ((portLinear w θ s).hasFDerivAt).const_add _

/-- `planePortInv` is affine with the given linear part. -/
lemma hasFDerivAt_planePortInv (w θ : ℝ) (s : Bool) (p : Plane) :
    HasFDerivAt (planePortInv w θ s) (portLinearInv w θ s) p := by
  have h : planePortInv w θ s = fun q => !₂[4 * endSign s, 0] + portLinearInv w θ s q := by
    funext q
    ext i
    fin_cases i <;> simp [planePortInv, portLinearInv] <;> ring
  rw [h]
  exact ((portLinearInv w θ s).hasFDerivAt).const_add _

/-- `planePort` is smooth. -/
lemma contDiff_planePort (w θ : ℝ) (s : Bool) : ContDiff ℝ ∞ (planePort w θ s) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [planePort] <;> fun_prop

/-- `planePortInv` is smooth. -/
lemma contDiff_planePortInv (w θ : ℝ) (s : Bool) : ContDiff ℝ ∞ (planePortInv w θ s) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [planePortInv] <;> fun_prop

/-- The gluing map of a port multiplies areas by the width. -/
lemma det_portLinear (w θ : ℝ) (s : Bool) : LinearMap.det (portLinear w θ s).toLinearMap = w := by
  rw [det_eq_area]
  simp [area, portLinear]
  linear_combination w * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * endSign_mul_self s +
    w * Real.cos_sq_add_sin_sq θ

/-- The inverse of the gluing map of a port divides areas by the width. -/
lemma det_portLinearInv {w : ℝ} (θ : ℝ) (s : Bool) :
    LinearMap.det (portLinearInv w θ s).toLinearMap = w⁻¹ := by
  rw [det_eq_area]
  simp [area, portLinearInv]
  rcases s with _ | _ <;> simp [endSign] <;>
    linear_combination w⁻¹ * Real.cos_sq_add_sin_sq θ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- The plane domain of a piece of the middle surface: a disc for a vertex, a rectangle for an
edge. -/
def middleDomain : Γ.Vertex ⊕ Γ.Edge → TopologicalSpace.Opens Plane
  | .inl _ => ⟨Metric.ball 0 (5 / 2), Metric.isOpen_ball⟩
  | .inr _ => ⟨{p : Plane | |p 0| < 2} ∩ {p | |p 1| < 1},
      (isOpen_lt (show Continuous fun p : Plane => |p 0| by fun_prop) continuous_const).inter
        (isOpen_lt (show Continuous fun p : Plane => |p 1| by fun_prop) continuous_const)⟩

/-- The point of the manifold over a point of a piece at a given height, the height of the ball
being scaled by the width of the ports. -/
def pieceMap : Γ.Vertex ⊕ Γ.Edge → Plane → ℝ → M
  | .inl v, p, h => Γ.ball v (liftPlane p (Γ.width * h))
  | .inr e, p, h => Γ.tube e (liftPlane p h)

/-- The middle surface: the middle discs and the middle rectangles. -/
def middleSurface : Set M :=
  ⋃ i, (fun p => Γ.pieceMap i p 0) '' (Γ.middleDomain i)

/-- A point over a middle disc lies in the closed ball of radius three. -/
lemma liftPlane_mem_closedBall {p : Plane} (hp : p ∈ Metric.ball (0 : Plane) (5 / 2)) {h : ℝ}
    (hh : |h| ≤ 1) : liftPlane p (Γ.width * h) ∈ Metric.closedBall 0 3 := by
  have hp' : ‖p‖ ^ 2 ≤ (5 / 2) ^ 2 := by
    have := (mem_ball_zero_iff.1 hp).le
    gcongr
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hp'
  simp only [Real.norm_eq_abs, sq_abs] at hp'
  have hwh : (Γ.width * h) ^ 2 ≤ 1 := by
    rw [← sq_abs, abs_mul, abs_of_pos Γ.width_pos]
    exact pow_le_one₀ (mul_nonneg Γ.width_pos.le (abs_nonneg h))
      (mul_le_one₀ (Γ.width_le.trans (by norm_num))
      (abs_nonneg h) hh)
  have hsq : ‖liftPlane p (Γ.width * h)‖ ^ 2 ≤ 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, liftPlane_apply]
    nlinarith
  simpa using (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- A point over a middle rectangle lies in the closed slab. -/
lemma liftPlane_mem_closedSlab {p : Plane} {e : Γ.Edge} (hp : p ∈ Γ.middleDomain (.inr e)) {h : ℝ}
    (hh : |h| ≤ 1) : liftPlane p h ∈ closedSlab := by
  obtain ⟨h0, h1⟩ : |p 0| < 2 ∧ |p 1| < 1 := hp
  simp [closedSlab, h0.le, h1.le, hh]

/-- A port sends into the middle disc only points beyond `3/2`. -/
lemma lt_of_planePort_mem {p : Plane} {e : Γ.Edge} (hp : p ∈ Γ.middleDomain (.inr e)) {s : Bool}
    {θ : ℝ} (hq : planePort Γ.width θ s p ∈ Metric.ball (0 : Plane) (5 / 2)) :
    3 / 2 < endSign s * p 0 := by
  have hn : ‖planePort Γ.width θ s p‖ ^ 2 < (5 / 2) ^ 2 := by
    have := mem_ball_zero_iff.1 hq
    gcongr
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
  simp only [Real.norm_eq_abs, sq_abs, planePort] at hn
  simp at hn
  obtain ⟨h0, -⟩ : |p 0| < 2 ∧ |p 1| < 1 := hp
  obtain ⟨h0l, h0r⟩ := abs_lt.1 h0
  have hb : endSign s * p 0 < 2 := by cases s <;> simp [endSign] <;> linarith
  have hid : ((4 - endSign s * p 0) * Real.cos θ + endSign s * Γ.width * p 1 * Real.sin θ) ^ 2 +
      ((4 - endSign s * p 0) * Real.sin θ - endSign s * Γ.width * p 1 * Real.cos θ) ^ 2 =
      (4 - endSign s * p 0) ^ 2 + (endSign s * Γ.width * p 1) ^ 2 := by
    linear_combination ((4 - endSign s * p 0) ^ 2 + (endSign s * Γ.width * p 1) ^ 2) *
      Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg (endSign s * Γ.width * p 1)]

/-- How two pieces of the middle surface can share a point: they are one piece, or an edge and the
vertex at one of its ends, joined by the port. -/
def Glued : Γ.Vertex ⊕ Γ.Edge → Γ.Vertex ⊕ Γ.Edge → Plane → Plane → Prop :=
  fun i j p q => (i = j ∧ p = q) ∨
    (∃ e s, i = .inr e ∧ j = .inl (Γ.endPoint (e, s)) ∧ 3 / 2 < endSign s * p 0 ∧
      q = planePort Γ.width (Γ.angle (e, s)) s p) ∨
    ∃ e s, j = .inr e ∧ i = .inl (Γ.endPoint (e, s)) ∧ 3 / 2 < endSign s * q 0 ∧
      p = planePort Γ.width (Γ.angle (e, s)) s q

/-- A point over an edge beyond a port is the point over the ball given by the port. -/
lemma pieceMap_eq_of_port {e : Γ.Edge} {s : Bool} {p : Plane} (hp : p ∈ Γ.middleDomain (.inr e))
    (hs : 1 / 2 ≤ endSign s * p 0) {h : ℝ} (hh : |h| ≤ 1) :
    Γ.pieceMap (.inr e) p h =
      Γ.pieceMap (.inl (Γ.endPoint (e, s))) (planePort Γ.width (Γ.angle (e, s)) s p) h := by
  simp only [pieceMap]
  rw [← portMap_liftPlane]
  exact Γ.tube_eq_ball e s _ (Γ.liftPlane_mem_closedSlab hp hh) (by simpa using hs)

/-- Points over two pieces agree only at equal heights and glued coordinates. -/
lemma glued_of_pieceMap_eq {i j : Γ.Vertex ⊕ Γ.Edge} {p q : Plane} (hp : p ∈ Γ.middleDomain i)
    (hq : q ∈ Γ.middleDomain j) {h h' : ℝ} (hh : |h| ≤ 1) (hh' : |h'| ≤ 1)
    (heq : Γ.pieceMap i p h = Γ.pieceMap j q h') : h = h' ∧ Γ.Glued i j p q := by
  have ext3 : ∀ {a b : Plane} {c d : ℝ}, liftPlane a c = liftPlane b d → a = b ∧ c = d := by
    intro a b c d hab
    have h0 := congrArg (fun v => v 0) hab
    have h1 := congrArg (fun v => v 1) hab
    have h2 := congrArg (fun v => v 2) hab
    simp only [liftPlane_apply] at h0 h1 h2
    refine ⟨?_, h2⟩
    ext k
    fin_cases k <;> assumption
  have mixed : ∀ (v : Γ.Vertex) (e : Γ.Edge) (a b : Plane) (c d : ℝ),
      a ∈ Γ.middleDomain (.inl v) → b ∈ Γ.middleDomain (.inr e) → |c| ≤ 1 → |d| ≤ 1 →
      Γ.pieceMap (.inl v) a c = Γ.pieceMap (.inr e) b d →
      c = d ∧ ∃ s, v = Γ.endPoint (e, s) ∧ 3 / 2 < endSign s * b 0 ∧
        a = planePort Γ.width (Γ.angle (e, s)) s b := by
    intro v e a b c d ha hb hc hd hab
    obtain ⟨s, -, hv, hport⟩ := Γ.eq_portMap_of_ball_eq_tube v e _
      (Γ.liftPlane_mem_closedBall ha hc) _ (Γ.liftPlane_mem_closedSlab hb hd) hab
    rw [portMap_liftPlane] at hport
    obtain ⟨rfl, hcd⟩ := ext3 hport
    exact ⟨mul_left_cancel₀ Γ.width_pos.ne' hcd, s, hv.symm, Γ.lt_of_planePort_mem hb ha, rfl⟩
  rcases i with v | e <;> rcases j with v' | e'
  · obtain rfl : v = v' := by
      by_contra hne
      exact Set.disjoint_left.1 (Γ.disjoint_ball v v' hne)
        ⟨_, Γ.liftPlane_mem_closedBall hp hh, rfl⟩
        ⟨_, Γ.liftPlane_mem_closedBall hq hh', heq.symm⟩
    obtain ⟨rfl, hcd⟩ := ext3 ((Γ.isPositiveEmbedding_ball v).1.injective heq)
    exact ⟨mul_left_cancel₀ Γ.width_pos.ne' hcd, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, s, rfl, hs, hpq⟩ := mixed v e' p q h h' hp hq hh hh' heq
    exact ⟨rfl, .inr (.inr ⟨e', s, rfl, rfl, hs, hpq⟩)⟩
  · obtain ⟨rfl, s, rfl, hs, hpq⟩ := mixed v' e q p h' h hq hp hh' hh heq.symm
    exact ⟨rfl, .inr (.inl ⟨e, s, rfl, rfl, hs, hpq⟩)⟩
  · obtain rfl : e = e' := by
      by_contra hne
      exact Set.disjoint_left.1 (Γ.disjoint_tube e e' hne)
        ⟨_, Γ.liftPlane_mem_closedSlab hp hh, rfl⟩
        ⟨_, Γ.liftPlane_mem_closedSlab hq hh', heq.symm⟩
    obtain ⟨rfl, hcd⟩ := ext3 ((Γ.isPositiveEmbedding_tube e).1.injective heq)
    exact ⟨hcd, .inl ⟨rfl, rfl⟩⟩

/-- Glued points have the same images at every height. -/
lemma pieceMap_eq_of_glued {i j : Γ.Vertex ⊕ Γ.Edge} {p q : Plane} (hp : p ∈ Γ.middleDomain i)
    (hq : q ∈ Γ.middleDomain j) (hg : Γ.Glued i j p q) {h : ℝ} (hh : |h| ≤ 1) :
    Γ.pieceMap i p h = Γ.pieceMap j q h := by
  rcases hg with ⟨rfl, rfl⟩ | ⟨e, s, rfl, rfl, hs, rfl⟩ | ⟨e, s, rfl, rfl, hs, rfl⟩
  · rfl
  · exact Γ.pieceMap_eq_of_port hp (by linarith) hh
  · exact (Γ.pieceMap_eq_of_port hq (by linarith) hh).symm

/-- Near a glued pair of points the coordinates are related by one smooth map of positive
Jacobian. -/
lemma exists_change_of_glued {i j : Γ.Vertex ⊕ Γ.Edge} {p q : Plane} (hp : p ∈ Γ.middleDomain i)
    (hq : q ∈ Γ.middleDomain j) (hg : Γ.Glued i j p q) :
    ∃ g : Plane → Plane, ∃ L : Plane →L[ℝ] Plane, g p = q ∧ ContDiff ℝ ∞ g ∧ HasFDerivAt g L p ∧
      0 < LinearMap.det L.toLinearMap ∧
      ∀ᶠ p' in 𝓝 p, g p' ∈ Γ.middleDomain j ∧ Γ.Glued i j p' (g p') := by
  have hi := (Γ.middleDomain i).isOpen.mem_nhds hp
  rcases hg with ⟨rfl, rfl⟩ | ⟨e, s, rfl, rfl, hs, rfl⟩ | ⟨e, s, rfl, rfl, hs, rfl⟩
  · exact ⟨id, ContinuousLinearMap.id ℝ Plane, rfl, contDiff_id, hasFDerivAt_id p, by simp,
      eventually_of_mem hi fun p' hp' => ⟨hp', .inl ⟨rfl, rfl⟩⟩⟩
  · refine ⟨_, _, rfl, contDiff_planePort _ _ _, hasFDerivAt_planePort _ _ _ p,
      by rw [det_portLinear]; exact Γ.width_pos, ?_⟩
    filter_upwards [(contDiff_planePort _ _ _).continuous.continuousAt.preimage_mem_nhds
        ((Γ.middleDomain _).isOpen.mem_nhds hq),
      (show Continuous fun x : Plane => endSign s * x 0 by fun_prop).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hs)] with p' h1 h2
    exact ⟨h1, .inr (.inl ⟨e, s, rfl, rfl, h2, rfl⟩)⟩
  · have hinv := planePortInv_planePort Γ.width_pos.ne' (Γ.angle (e, s)) s q
    refine ⟨planePortInv Γ.width (Γ.angle (e, s)) s, _, hinv, contDiff_planePortInv _ _ _,
      hasFDerivAt_planePortInv _ _ _ _, by rw [det_portLinearInv]; exact inv_pos.2 Γ.width_pos,
      ?_⟩
    have hc := (contDiff_planePortInv Γ.width (Γ.angle (e, s)) s).continuous
    set r := planePort Γ.width (Γ.angle (e, s)) s q
    have ht := hc.tendsto r
    rw [hinv] at ht
    filter_upwards [ht ((Γ.middleDomain (.inr e)).isOpen.mem_nhds hq),
      ht ((isOpen_lt continuous_const
        (show Continuous fun x : Plane => endSign s * x 0 by fun_prop)).mem_nhds hs)] with p' h1 h2
    refine ⟨h1, .inr (.inr ⟨e, s, rfl, rfl, h2, ?_⟩)⟩
    exact (planePort_planePortInv Γ.width_pos.ne' _ _ _).symm

end GraphModel

end Canon.Skein
