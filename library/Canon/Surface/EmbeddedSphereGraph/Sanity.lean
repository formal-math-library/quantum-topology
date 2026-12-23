/-
Graphs in the sphere: a great circle as a loop, and general values.
-/
import Canon.Surface.EmbeddedSphereGraph
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Sides
import Canon.Lemmas.Surface.GreatLoops
import Canon.Lemmas.Surface.SphereShear
import Canon.Lemmas.Surface.SphereTheta
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Examples of graphs in the sphere

The great circle of the points with middle coordinate zero, with one vertex at the north pole, is a
graph with one loop. Its two faces are the open hemispheres, each traced by one dart, so that
Euler's formula reads `2 - 2 + 4 = 4`. A single point is a graph without darts. Three arcs between
the poles give a graph with three darts at each vertex, where the order of rotation matters. Two
great circles through one vertex, which meet again, are no graph, and a disc that is not smooth is
no coordinate disc of a vertex.
-/

noncomputable section

open Set Metric Real

namespace Surface.EmbeddedSphereGraphExamples

open Surface

/-- A great circle with one vertex at the north pole. -/
def loop : EmbeddedSphereGraph Unit Bool where
  chart _ := northChart
  contDiffOn_chart _ w hw :=
    ((contDiffAt_vec_height hw).congr_of_eventuallyEq (eventuallyEq_northChart hw)).contDiffWithinAt
  injOn_chart _ := injOn_northChart
  tripleProduct_pos _ _ hw := det_northChart_pos hw
  disjoint_chart _ _ h := (h rfl).elim
  base _ := ()
  direction := loopDirection
  direction_injective _ h := loopDirection_injective h
  flip := Equiv.boolNot
  flip_flip := by simp
  flip_ne := by simp
  rotation := Equiv.boolNot
  base_rotation _ := rfl
  rotation_next := exists_turn_loopDirection
  arc := loopArc
  continuousOn_arc := continuousOn_loopArc
  contDiffOn_arc := contDiffOn_loopArc
  deriv_arc_ne_zero s t _ := deriv_loopArc_ne_zero s t
  arc_zero := loopArc_zero
  arc_flip s t _ := loopArc_not s t
  eq_of_arc_eq := eq_of_loopArc_eq
  exists_radius := exists_radius_loopArc
  mem_radius _ _ hw d _ ht h := exists_radius_of_northChart_eq hw d ht h

/-- A vertex at the north pole alone is a graph without darts. -/
theorem exists_point_graph :
    ∃ G : EmbeddedSphereGraph Unit Empty, ∀ w, G.chart () w = northChart w :=
  ⟨{ chart := fun _ => northChart
     contDiffOn_chart := fun _ w hw =>
      ((contDiffAt_vec_height hw).congr_of_eventuallyEq
        (eventuallyEq_northChart hw)).contDiffWithinAt
     injOn_chart := fun _ => injOn_northChart
     tripleProduct_pos := fun _ _ hw => det_northChart_pos hw
     disjoint_chart := fun _ _ h => (h rfl).elim
     base := fun d => d.elim
     direction := fun d => d.elim
     direction_injective := fun {d} => d.elim
     flip := Equiv.refl _
     flip_flip := fun d => d.elim
     flip_ne := fun d => d.elim
     rotation := Equiv.refl _
     base_rotation := fun d => d.elim
     rotation_next := fun d => d.elim
     arc := fun d => d.elim
     continuousOn_arc := fun d => d.elim
     contDiffOn_arc := fun d => d.elim
     deriv_arc_ne_zero := fun d => d.elim
     arc_zero := fun d => d.elim
     arc_flip := fun d => d.elim
     eq_of_arc_eq := fun {d} => d.elim
     exists_radius := fun d => d.elim
     mem_radius := fun _ _ _ d => d.elim }, fun _ => rfl⟩

/-- The same disc with an axis that is bent at the centre, and so not twice differentiable there, is
no coordinate disc of a vertex. -/
theorem not_exists_point_graph_bent :
    ¬ ∃ G : EmbeddedSphereGraph Unit Empty,
      ∀ w, G.chart () w = northChart ⟨w.re / 2, w.im / 2 + w.re * |w.re| / 8⟩ := by
  rintro ⟨G, h⟩
  refine not_contDiffAt_northChart_shear ?_
  rw [show (fun w => (northChart (shear w) : EuclideanSpace ℝ (Fin 3))) = fun w =>
    (G.chart () w : EuclideanSpace ℝ (Fin 3)) from funext fun w => congrArg Subtype.val (h w).symm]
  exact ((G.contDiffOn_chart ()).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).of_le
    (WithTop.coe_le_coe.2 le_top)

/-- Two great circles through the north pole meet again at the south pole, so they are no graph with
one vertex. -/
theorem not_exists_crossing_graph :
    ¬ ∃ G : EmbeddedSphereGraph Unit (Fin 4),
      ∀ k t, G.arc k t = greatLoop (Circle.exp (π / 2) ^ (k : ℕ)) t := by
  rintro ⟨G, h⟩
  have hs (k) : G.arc k (1 / 2) = point 0 0 (-1) (by norm_num) := by
    rw [h]
    apply Subtype.ext
    rw [greatLoop_val, show 2 * π * (1 / 2) = π by ring]
    simp [point]
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rcases G.eq_of_arc_eq hm hm ((hs 0).trans (hs 1).symm) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · have h2 := G.arc_flip 0 (1 / 4) (by norm_num)
    rw [← h1, h, h] at h2
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) (congrArg Subtype.val h2)
    simp only [greatLoop_val] at h3
    rw [show 2 * π * (1 / 4) = π / 2 by ring] at h3
    simp [vec, Circle.coe_exp, Complex.exp_pi_div_two_mul_I] at h3

theorem carrier_loop : loop.carrier = greatCircle := greatCircle_eq

theorem connectedComponentIn_carrier_loop {s : Bool}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∈ hemisphere s) :
    connectedComponentIn loop.carrierᶜ x = hemisphere s := by
  rw [carrier_loop]
  exact connectedComponentIn_hemisphere hx

/-- The faces of the loop are the two open hemispheres. -/
theorem faces_loop : loop.faces = {hemisphere true, hemisphere false} := by
  have hcase : ∀ y ∈ loop.carrierᶜ, ∃ s, y ∈ hemisphere s := fun y hy => by
    rw [carrier_loop, greatCircle_eq'] at hy
    rcases lt_or_gt_of_ne hy with h | h
    · exact ⟨false, by rw [mem_hemisphere]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith⟩
    · exact ⟨true, by rw [mem_hemisphere]; simp only [↓reduceIte]; linarith⟩
  ext R
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨s, hs⟩ := hcase y hy
    rw [connectedComponentIn_carrier_loop hs]
    cases s <;> simp
  · intro hR
    obtain ⟨s, rfl⟩ : ∃ s, R = hemisphere s := by
      rcases hR with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    let x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      point 0 (if s then 1 else -1) 0 (by cases s <;> norm_num)
    have hx : x ∈ hemisphere s := by
      rw [mem_hemisphere]
      cases s <;> simp [x, point, vec]
    refine ⟨x, fun h => ?_, connectedComponentIn_carrier_loop hx⟩
    rw [carrier_loop, greatCircle_eq'] at h
    cases s <;> simp [x, point, vec] at h

theorem gap_loop (d : Bool) : loop.gap d = π := by
  have h : ((loop.direction (loop.rotation d) : ℂ) / loop.direction d) = -1 := by
    show (loopDirection (!d) : ℂ) / (loopDirection d : ℂ) = -1
    cases d <;> simp [coe_loopDirection]
  rw [EmbeddedSphereGraph.gap, h, Complex.arg_neg_one, toIocMod_eq_self]
  exact ⟨pi_pos, by linarith [pi_pos]⟩

/-- Seen along a dart of the loop the face beside it is the hemisphere on the left. -/
theorem face_loop (d : Bool) : loop.face d = hemisphere d := by
  refine connectedComponentIn_carrier_loop ?_
  show 0 < (if d then 1 else -1 : ℝ) * (northChart _ : EuclideanSpace ℝ (Fin 3)) 1
  rw [gap_loop]
  have hw : (((1 / 2 : ℝ) : ℂ) * ((Circle.exp (π / 2) * loopDirection d :) : ℂ)) ∈
      ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  show 0 < (if d then 1 else -1 : ℝ) *
    (northChart (((1 / 2 : ℝ) : ℂ) * ((Circle.exp (π / 2) * loopDirection d :) : ℂ)) :
      EuclideanSpace ℝ (Fin 3)) 1
  rw [northChart_val hw]
  cases d <;> simp [vec, coe_loopDirection, Circle.coe_exp] <;> norm_num

/-- Each face of the loop is traced by a single dart. -/
theorem faceStep_loop (d : Bool) : loop.faceStep d = d := by
  show (Equiv.boolNot.symm (Equiv.boolNot d)) = d
  exact Equiv.symm_apply_apply _ _

/-- Any graph drawn as this loop has the hemisphere on the left of a dart as its face. -/
theorem face_of_loop (G : EmbeddedSphereGraph Unit Bool) (hc : G.chart = fun _ => northChart)
    (hd : G.direction = loopDirection) (ha : G.arc = loopArc) (d : Bool) :
    G.face d = hemisphere d := by
  have hr : G.rotation d = !d := by
    obtain ⟨θ, hθ, h, hn⟩ := G.rotation_next d
    obtain ⟨θ', hθ', h', -⟩ := exists_turn_loopDirection d
    by_contra hne
    have he : G.rotation d = d := by cases d <;> simpa using hne
    have hθ2 : θ = 2 * π := by
      rw [he] at h
      have h1 : Circle.exp θ = 1 := by simpa using h.symm
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
      have : (0 : ℝ) < k ∧ (k : ℝ) ≤ 1 :=
        ⟨by nlinarith [hθ.1, pi_pos], by nlinarith [hθ.2, pi_pos]⟩
      have hk1 : k = 1 := by
        have h1 : 0 < k := by exact_mod_cast this.1
        have h2 : k ≤ 1 := by exact_mod_cast this.2
        omega
      rw [hk, hk1, Int.cast_one, one_mul]
    refine hn (!d) (Subsingleton.elim _ _) π ⟨pi_pos, by rw [hθ2]; linarith [pi_pos]⟩ (Circle.ext ?_)
    simp only [hd, Circle.coe_mul, coe_loopDirection, Circle.coe_exp, Complex.exp_pi_mul_I]
    cases d <;> simp
  have hcar : G.carrier = loop.carrier := by
    simp only [EmbeddedSphereGraph.carrier, hc, ha]
    rfl
  have hgap : G.gap d = loop.gap d := by
    simp only [EmbeddedSphereGraph.gap, hd, hr]
    rfl
  rw [← face_loop d, EmbeddedSphereGraph.face, EmbeddedSphereGraph.face, hcar, hgap, hc, hd]
  rfl

/-- Any graph with the rotation and flip of the loop traces each face by one dart. -/
theorem faceStep_of_loop (G : EmbeddedSphereGraph Unit Bool) (hr : G.rotation = Equiv.boolNot)
    (hf : G.flip = Equiv.boolNot) (d : Bool) : G.faceStep d = d := by
  show G.rotation.symm (G.flip d) = d
  rw [hr, hf, Equiv.symm_apply_apply]

/-- The loop obeys Euler's formula with the value one on each of its two faces. -/
theorem euler_loop :
    2 * (Nat.card Unit : ℤ) - Nat.card Bool + 2 * (loop.faces.ncard : ℤ) = 4 := by
  have hne : hemisphere true ≠ hemisphere false := fun h => by
    have hx : point 0 1 0 (by norm_num) ∈ hemisphere true := by
      rw [mem_hemisphere]
      simp [point, vec]
    rw [h, mem_hemisphere] at hx
    simp [point, vec] at hx
    linarith
  rw [faces_loop, ncard_pair hne]
  simp [Nat.card_eq_fintype_card]

variable {V D : Type} (G : EmbeddedSphereGraph V D)

/-- No graph has a single dart. -/
theorem not_unit_darts (G : EmbeddedSphereGraph V Unit) : False :=
  G.flip_ne () rfl

/-- Distinct vertices are distinct points. -/
theorem chart_zero_injective : Function.Injective fun v => G.chart v 0 := fun v w h => by
  by_contra hne
  exact Set.disjoint_left.1 (G.disjoint_chart hne)
    (mem_image_of_mem _ (mem_ball_self one_pos)) (⟨0, mem_ball_self one_pos, h.symm⟩)

/-- An open edge misses the vertices. -/
theorem arc_ne_chart_zero (d : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : V) :
    G.chart v 0 ≠ G.arc d t := fun h => by
  obtain ⟨e, -, r, hr, hw⟩ := G.mem_radius v 0 (mem_ball_self one_pos) d t ht h
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero _) hw.symm

/-- An edge ends at the vertex of its other dart. -/
theorem arc_one (d : D) : G.arc d 1 = G.chart (G.base (G.flip d)) 0 := by
  rw [← G.arc_zero, G.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]

/-- A step along a face ends at the vertex at the other end of the edge. -/
theorem base_faceStep (d : D) : G.base (G.faceStep d) = G.base (G.flip d) := by
  conv_rhs => rw [← G.rotation.apply_symm_apply (G.flip d)]
  rw [G.base_rotation]
  rfl

/-- The rotation turns a dart by the gap, to the first direction of another dart. -/
theorem direction_rotation (d : D) :
    G.gap d ∈ Ioc 0 (2 * π) ∧
      G.direction (G.rotation d) = Circle.exp (G.gap d) * G.direction d := by
  refine ⟨by simpa [EmbeddedSphereGraph.gap] using toIocMod_mem_Ioc two_pi_pos 0 _,
    Circle.ext ?_⟩
  obtain ⟨θ, hθ, h, -⟩ := G.rotation_next d
  have e : ((G.direction (G.rotation d) : ℂ) / G.direction d) = Complex.exp (θ * Complex.I) := by
    rw [h, Circle.coe_mul, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _), Circle.coe_exp]
  have hg : G.gap d = θ := by
    rw [EmbeddedSphereGraph.gap, e, Complex.arg_exp_mul_I, toIocMod_toIocMod]
    exact (toIocMod_eq_self two_pi_pos).2 (by simpa using hθ)
  rw [hg, h]

/-- The sector after a dart is off the graph, at every radius. -/
theorem sector_notMem_carrier (d : D) {r φ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hφ : φ ∈ Ioo 0 (G.gap d)) :
    G.chart (G.base d) ((r : ℂ) * ((Circle.exp φ * G.direction d :) : ℂ)) ∉ G.carrier := by
  have hb : (r : ℂ) * ((Circle.exp φ * G.direction d :) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  rintro (⟨v, hv⟩ | h)
  · obtain rfl : v = G.base d := by
      by_contra hne
      exact Set.disjoint_left.1 (G.disjoint_chart hne)
        (mem_image_of_mem _ (mem_ball_self one_pos)) ⟨_, hb, hv.symm⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero _)
      (G.injOn_chart _ (mem_ball_self one_pos) hb hv).symm
  · obtain ⟨e, t, ht, het⟩ := mem_iUnion.1 h
    obtain ⟨e', he', s, hs, hw⟩ := G.mem_radius _ _ hb e t ht het.symm
    obtain rfl : r = s := by
      have := congrArg (‖·‖) hw
      simpa [abs_of_pos hr.1, abs_of_pos hs.1, Circle.norm_coe] using this
    obtain ⟨θ, hθ, hd, hnext⟩ := G.rotation_next d
    have hg : G.gap d = θ := by
      rw [EmbeddedSphereGraph.gap, hd, Circle.coe_mul,
        mul_div_cancel_right₀ _ (Circle.coe_ne_zero _), Circle.coe_exp, Complex.arg_exp_mul_I,
        toIocMod_toIocMod]
      exact (toIocMod_eq_self two_pi_pos).2 (by simpa using hθ)
    refine hnext e' he' φ (hg ▸ hφ) (Circle.ext ?_)
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') hw).symm

/-- The face beside a dart is one of the faces. -/
theorem face_mem_faces (d : D) : G.face d ∈ G.faces := by
  have hg := (direction_rotation G d).1
  exact mem_image_of_mem _
    (sector_notMem_carrier G d ⟨by norm_num, by norm_num⟩ ⟨by linarith [hg.1], by linarith [hg.1]⟩)

/-- No face meets an edge. -/
theorem arc_notMem_faces {R} (h : R ∈ G.faces) (d : D) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.arc d t ∉ R := by
  obtain ⟨x, -, rfl⟩ := h
  intro hm
  exact connectedComponentIn_subset _ _ hm (Or.inr (mem_iUnion.2 ⟨d, t, ht, rfl⟩))

/-- The faces are nonempty and lie off the graph. -/
theorem subset_compl_carrier_of_mem_faces {R} (h : R ∈ G.faces) :
    R.Nonempty ∧ R ⊆ G.carrierᶜ := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, connectedComponentIn_subset _ _⟩

/-- Three halves of great circles between the poles, with three darts at each of the two
vertices. -/
def theta : EmbeddedSphereGraph Bool (Bool × Fin 3) where
  chart := SphereTheta.chart
  contDiffOn_chart := SphereTheta.contDiffOn_chart
  injOn_chart := SphereTheta.injOn_chart
  tripleProduct_pos v _ hw := SphereTheta.det_chart_pos v hw
  disjoint_chart := SphereTheta.disjoint_chart
  base := Prod.fst
  direction := SphereTheta.direction
  direction_injective h := SphereTheta.direction_injective h
  flip := SphereTheta.flip
  flip_flip := by decide
  flip_ne := by decide
  rotation := SphereTheta.rotation
  base_rotation _ := rfl
  rotation_next := SphereTheta.exists_turn
  arc := SphereTheta.arc
  continuousOn_arc := SphereTheta.continuousOn_arc
  contDiffOn_arc := SphereTheta.contDiffOn_arc
  deriv_arc_ne_zero d _ ht := SphereTheta.deriv_arc_ne_zero d ht
  arc_zero := SphereTheta.arc_zero
  arc_flip d t _ := SphereTheta.arc_flip d t
  eq_of_arc_eq := SphereTheta.eq_of_arc_eq
  exists_radius := SphereTheta.exists_radius
  mem_radius _ _ hw d _ ht h := SphereTheta.exists_radius_of_chart_eq hw d ht h

/-- In a graph with these directions the arcs through `(1, 0, 0)`, `(0, 1, 0)` and `(-1, 0, 0)`
follow each other in this order at the north pole: anticlockwise, seen from outside the sphere. -/
theorem rotation_of_theta (G : EmbeddedSphereGraph Bool (Bool × Fin 3)) (hb : G.base = Prod.fst)
    (hd : G.direction = SphereTheta.direction) (k : Fin 3) :
    G.rotation (true, k) = (true, k + 1) := by
  obtain ⟨θ, hθ, h, hn⟩ := G.rotation_next (true, k)
  obtain ⟨θ', hθ', h', hn'⟩ := SphereTheta.exists_turn (true, k)
  have hv := G.base_rotation (true, k)
  rw [hb] at hv
  rw [hd] at h
  refine SphereTheta.direction_injective (e := SphereTheta.rotation (true, k)) hv ?_
  rcases lt_trichotomy θ θ' with hlt | rfl | hlt
  · exact absurd h (hn' _ hv θ ⟨hθ.1, hlt⟩)
  · exact h.trans h'.symm
  · refine absurd h' (hd ▸ hn _ ?_ θ' ⟨hθ'.1, hlt⟩)
    rw [hb]
    rfl

/-- The middle of the sector after a dart of the theta graph, in the disc about its pole. -/
theorem theta_face (d : Bool × Fin 3) {θ : ℝ} (h : θ ∈ Ioc 0 (2 * π))
    (hd : SphereTheta.direction (SphereTheta.rotation d) =
      Circle.exp θ * SphereTheta.direction d) :
    theta.face d = connectedComponentIn theta.carrierᶜ (SphereTheta.chart d.1
      (((1 / 2 : ℝ) : ℂ) * ((Circle.exp (θ / 2) * SphereTheta.direction d :) : ℂ))) ∧
      SphereTheta.chart d.1
          (((1 / 2 : ℝ) : ℂ) * ((Circle.exp (θ / 2) * SphereTheta.direction d :) : ℂ)) ∈
        theta.carrierᶜ := by
  have hg : theta.gap d = θ := by
    show toIocMod two_pi_pos 0 (Complex.arg ((SphereTheta.direction (SphereTheta.rotation d) : ℂ) /
      SphereTheta.direction d)) = θ
    rw [hd, Circle.coe_mul, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _), Circle.coe_exp,
      Complex.arg_exp_mul_I, toIocMod_toIocMod]
    exact (toIocMod_eq_self two_pi_pos).2 (by simpa using h)
  refine ⟨by rw [EmbeddedSphereGraph.face, hg]; rfl, ?_⟩
  exact sector_notMem_carrier theta d ⟨by norm_num, by norm_num⟩
    ⟨by linarith [h.1], by rw [hg]; linarith [h.1]⟩

/-- **A step along a boundary keeps the face on the left.** In every finite graph the dart that
follows another along a boundary has the same face beside it. -/
theorem face_faceStep_eq [Finite V] [Finite D] (d : D) : G.face (G.faceStep d) = G.face d :=
  G.face_faceStep d

/-- At a vertex with three darts the direction of turning is seen: the face of the theta graph
left of the dart `(true, 0)` is continued by `(false, 1)` and back, and is not the face left of
`(true, 1)`, where turning the other way would lead. -/
theorem faceStep_theta :
    theta.faceStep (true, 0) = (false, 1) ∧ theta.faceStep (false, 1) = (true, 0) ∧
      theta.face (true, 0) ≠ theta.face (true, 1) := by
  refine ⟨by decide, by decide, fun he => ?_⟩
  obtain ⟨h0, hm0⟩ := theta_face (true, 0) (θ := π / 2)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by simp [SphereTheta.direction,
      SphereTheta.rotation, SphereTheta.sign])
  obtain ⟨h1, hm1⟩ := theta_face (true, 1) (θ := π / 2)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by
      show SphereTheta.direction (true, 2) = _
      simp [SphereTheta.direction, SphereTheta.sign, ← Circle.exp_add])
  have hb : ∀ c : Circle, ((1 / 2 : ℝ) : ℂ) * (c : ℂ) ∈ ball (0 : ℂ) 1 := fun c => by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  have hre : ∀ α : ℝ, (((1 / 2 : ℝ) : ℂ) * (Circle.exp α : ℂ)).re = cos α / 2 ∧
      (((1 / 2 : ℝ) : ℂ) * (Circle.exp α : ℂ)).im = sin α / 2 := fun α => by
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    constructor <;> ring
  have e0 : Circle.exp (π / 2 / 2) * SphereTheta.direction (true, 0) =
      Circle.exp (π / 2 / 2) := by simp [SphereTheta.direction]
  have e1 : Circle.exp (π / 2 / 2) * SphereTheta.direction (true, 1) =
      Circle.exp (π / 2 / 2 + π / 2) := by
    simp [SphereTheta.direction, SphereTheta.sign, Circle.exp_add]
  have hpi := pi_pos
  have hq : SphereTheta.chart true (((1 / 2 : ℝ) : ℂ) *
      ((Circle.exp (π / 2 / 2) * SphereTheta.direction (true, 0) :) : ℂ)) ∈ SphereTheta.quarter := by
    rw [SphereTheta.chart_mem_quarter_iff (hb _), e0, (hre _).1, (hre _).2, SphereTheta.sign,
      if_pos rfl, one_mul]
    exact ⟨by linarith [cos_pos_of_mem_Ioo (show π / 2 / 2 ∈ Ioo (-(π / 2)) (π / 2) from
        ⟨by linarith, by linarith⟩)],
      by linarith [sin_pos_of_pos_of_lt_pi (show 0 < π / 2 / 2 by linarith) (by linarith)]⟩
  have hsub : theta.face (true, 1) ⊆ SphereTheta.quarter := by
    rw [← he, h0]
    exact SphereTheta.connectedComponentIn_subset_quarter hm0 hq
  have hmem := hsub (h1 ▸ mem_connectedComponentIn hm1)
  rw [SphereTheta.chart_mem_quarter_iff (hb _), e1, (hre _).1, cos_add_pi_div_two] at hmem
  linarith [hmem.1,
    sin_pos_of_pos_of_lt_pi (show 0 < π / 2 / 2 by linarith) (by linarith)]

end Surface.EmbeddedSphereGraphExamples

end
