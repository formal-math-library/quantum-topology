/-
Examples and tests for movie presentations of surfaces in space times an interval.
-/
import Canon.Models.FurtherTheorems.RoundSaddle
import Canon.Topology.Knot.Khovanov.Cobordism

/-!
# Movie presentations: examples

A circle that slides through the plane as the time passes sweeps out an annulus.  It has a movie
without moves, of the single frame of the round unknot, and so has the annulus of a circle at rest.
The disc that a circle leaves behind when it is born has a movie with one move.  A surface with a
point before the time `0` or after the time `1` has no movie.

A Morse move changes the number of circles by one, whether or not the diagrams have crossings, and
leaves the directions outside its disc as they are.  One saddle cuts the round circle into two.
-/

noncomputable section

namespace AdditionalLemmas.MoviePresentation

open Set Khovanov
open QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth

/-- The annulus of a round circle at rest. -/
def tube : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {p | p.1.2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1.1.1 ^ 2 + p.1.1.2 ^ 2 = 1}

theorem levelSet_tube {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : levelSet tube s = unitCircle := by
  ext x
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hs, h.1⟩⟩

/-- The direction of the time. -/
def timeVec : ((ℝ × ℝ) × ℝ) × ℝ := (0, 1)

theorem rotVec_mem_span_tube {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ tube) :
    rotVec p ∈ Submodule.span ℝ (tangentConeAt ℝ tube p) := by
  have h : HasDerivAt (rotation p) (((p.1.1.1 * -Real.sin 0 - p.1.1.2 * Real.cos 0,
      p.1.1.1 * Real.cos 0 + p.1.1.2 * -Real.sin 0), 0), 0) 0 :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (HasDerivAt.prodMk
      (((Real.hasDerivAt_cos 0).const_mul _).sub ((Real.hasDerivAt_sin 0).const_mul _))
      (((Real.hasDerivAt_sin 0).const_mul _).add ((Real.hasDerivAt_cos 0).const_mul _)))
        (hasDerivAt_const _ _)) (hasDerivAt_const _ _)
  have e : rotVec p = (((p.1.1.1 * -Real.sin 0 - p.1.1.2 * Real.cos 0,
      p.1.1.1 * Real.cos 0 + p.1.1.2 * -Real.sin 0), 0), 0) := by
    simp [rotVec]
  have hT : MapsTo (rotation p) univ tube := fun θ _ =>
    ⟨hp.1, hp.2.1, by
      simp only [rotation]; rw [← hp.2.2]; nlinarith [Real.sin_sq_add_cos_sq θ]⟩
  rw [e]
  exact mem_span_of_curve h hT (y := 1) (by simp only [tangentConeAt_univ, mem_univ])
    one_ne_zero (by simp [rotation])

theorem timeVec_mem_span_tube {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ tube) :
    timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ tube p) := by
  have hd : HasDerivAt (vertical p) timeVec p.2 :=
    (hasDerivAt_const _ p.1).prodMk (hasDerivAt_id _)
  have hT : MapsTo (vertical p) (Icc 0 1) tube := fun s hs => ⟨hp.1, hs, hp.2.2⟩
  rcases eq_or_lt_of_le hp.2.1.2 with h | h
  · exact mem_span_of_curve hd hT (mem_tangentConeAt_Icc_left hp.2.1) (by rw [h]; norm_num) rfl
  · exact mem_span_of_curve hd hT (mem_tangentConeAt_Icc_right hp.2.1) (by linarith) rfl

/-- The equation of the cylinder over the unit circle. -/
def circleEq (q : ((ℝ × ℝ) × ℝ) × ℝ) : ℝ := q.1.1.1 * q.1.1.1 + q.1.1.2 * q.1.1.2 - 1

/-- Its derivative. -/
def circleEq' (x : ((ℝ × ℝ) × ℝ) × ℝ) : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
  (2 * x.1.1.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))) +
    (2 * x.1.1.2) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ)))

theorem circleEq'_apply (x v : ((ℝ × ℝ) × ℝ) × ℝ) :
    circleEq' x v = 2 * x.1.1.1 * v.1.1.1 + 2 * x.1.1.2 * v.1.1.2 := by
  simp [circleEq']

theorem hasFDerivAt_circleEq (x : ((ℝ × ℝ) × ℝ) × ℝ) :
    HasFDerivAt circleEq (circleEq' x) x := by
  let X : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))
  let Y : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ _ ℝ))
  refine ((((X.hasFDerivAt (x := x)).mul X.hasFDerivAt).add
    ((Y.hasFDerivAt (x := x)).mul Y.hasFDerivAt)).sub_const 1).congr_fderiv ?_
  ext <;> simp [circleEq', X, Y] <;> ring

theorem tangent_tube {p w : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ tube)
    (hw : w ∈ tangentConeAt ℝ tube p) :
    w.1.2 = 0 ∧ p.1.1.1 * w.1.1.1 + p.1.1.2 * w.1.1.2 = 0 := by
  let Z : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  constructor
  · have := fderiv_eq_zero_of_const (Z.hasFDerivAt (x := p)).hasFDerivWithinAt
      (fun q hq => by simp [Z, hq.1, hp.1]) hw
    simpa [Z] using this
  · have := fderiv_eq_zero_of_const (hasFDerivAt_circleEq p).hasFDerivWithinAt
      (fun q hq => by simp only [circleEq]; linear_combination hq.2.2 - hp.2.2) hw
    rw [circleEq'_apply] at this
    linarith

/-- The annulus at rest, oriented by the direction of the circle followed by that of the time. -/
def tubeOrientation : SurfaceOrientation tube where
  toFun p := wedge (rotVec p.1) timeVec
  continuous_toFun := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [wedge, rotVec, timeVec] <;> fun_prop
  exists_frame p := by
    refine ⟨rotVec p.1, timeVec, le_antisymm ?_ ?_, rfl, ?_⟩
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      exacts [rotVec_mem_span_tube p.2, timeVec_mem_span_tube p.2]
    · rw [Submodule.span_le]
      intro w hw
      obtain ⟨hz, hc⟩ := tangent_tube p.2 hw
      have h1 := p.2.2.2
      refine Submodule.mem_span_pair.2
        ⟨p.1.1.1.1 * w.1.1.2 - p.1.1.1.2 * w.1.1.1, w.2, ?_⟩
      ext <;> simp only [rotVec, timeVec, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, add_zero,
        zero_add, hz]
      · linear_combination w.1.1.1 * h1 - p.1.1.1.1 * hc
      · linear_combination w.1.1.2 * h1 - p.1.1.1.2 * hc
    · have h1 := p.2.2.2
      simp [wedge, rotVec, timeVec, Fin.sum_univ_four]
      linear_combination 2 * h1
  locally_graph p := by
    have h1 := p.2.2.2
    have hn : circleEq' p.1 (((p.1.1.1.1, p.1.1.1.2), 0), 0) ≠ 0 := by
      rw [circleEq'_apply]
      simp only
      nlinarith
    have hc : Continuous fun x => circleEq' x (((p.1.1.1.1, p.1.1.1.2), 0), 0) := by
      simp only [circleEq'_apply]
      fun_prop
    filter_upwards [eventually_eq_of_sub_eq_smul hasFDerivAt_circleEq hc
      (fun q (hq : q ∈ tube) => by simp only [circleEq]; linear_combination hq.2.2) p hn]
      with q hq h
    have h0 := h 0; have h2 := h 1; have h3 := h 3
    simp [wedge, rotVec, timeVec, Fin.sum_univ_four] at h0 h2 h3
    have ht : q.1.1.2 - q.2.1.2 = 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · rcases h2 with h2 | h2
        · exact h2
        · rw [h0, h2] at h1
          norm_num at h1
    refine hq (p.1.1.1.1 * (q.1.1.1.1.1 - q.2.1.1.1.1) + p.1.1.1.2 * (q.1.1.1.1.2 - q.2.1.1.1.2)) ?_
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;>
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -(q.1.1.1.1.1 - q.2.1.1.1.1) * h1 - p.1.1.1.2 * h3
    · linear_combination -(q.1.1.1.1.2 - q.2.1.1.1.2) * h1 + p.1.1.1.1 * h3
    · rw [q.1.2.1, q.2.2.1]; ring
    · rw [ht, mul_zero]

/-- The slide of space in the first direction with velocity `v`. -/
def slide (v t : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
  Homeomorph.addRight ((t * v, 0), 0)

theorem slide_apply (v t : ℝ) (y : (ℝ × ℝ) × ℝ) :
    slide v t y = ((y.1.1 + t * v, y.1.2), y.2) := by
  simp [slide, Prod.ext_iff]

theorem slide_symm_apply (v t : ℝ) (y : (ℝ × ℝ) × ℝ) :
    (slide v t).symm y = ((y.1.1 - t * v, y.1.2), y.2) := by
  rw [Homeomorph.symm_apply_eq, slide_apply]
  simp

/-- The annulus of a circle that slides with velocity `v` is a circle at rest, carried by the slide. -/
def slidingMotion (v : ℝ) : PlaneMotion {p : ((ℝ × ℝ) × ℝ) × ℝ |
    p.1.2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1.1.1 - p.2 * v) ^ 2 + p.1.1.2 ^ 2 = 1} where
  still := tube
  motion := slide v
  motion_zero := by ext y <;> simp [slide_apply]
  contDiff_motion := by simp only [slide_apply]; fun_prop
  contDiff_motion_symm := by simp only [slide_symm_apply]; fun_prop
  motion_vertical t y y' := by
    constructor <;> simp [slide_apply, Prod.ext_iff]
  mem_still_iff p := by simp [tube, slide_apply]

/-- It has a movie without moves. -/
def slidingMovie (v : ℝ) : MoviePresentation {p : ((ℝ × ℝ) × ℝ) × ℝ |
    p.1.2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1.1.1 - p.2 * v) ^ 2 + p.1.1.2 ^ 2 = 1} := by
  refine' {
    slidingMotion v with
    k := 0
    time := ![0, 1]
    strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp
    time_zero := rfl
    time_last := rfl
    frame := fun _ => roundUnknot
    index := fun j => j.elim0
    disc := fun j => j.elim0
    move := fun j => j.elim0
    subset := fun _ hp => hp.2.1
    width := 1 / 8
    width_pos := by norm_num
    lt_time := fun j => by fin_cases j; simp; norm_num
    isotopy := fun _ _ => Homeomorph.refl _
    continuous_isotopy := fun _ => continuous_snd
    isotopy_eq_refl := fun _ _ _ => rfl
    levelSet_eq := fun j s hs _ _ => by
      fin_cases j
      exact ((levelSet_tube (by simpa using hs)).trans roundUnknot_link.symm).trans
        (image_id _).symm
    orientation := tubeOrientation
    orientation_frame := fun _ i u s hp _ => by
      refine ⟨1 / (2 * Real.pi), by positivity, ?_⟩
      have hd : deriv (roundUnknot.toFun i) u =
          ((-Real.sin (2 * Real.pi * u) * (2 * Real.pi), Real.cos (2 * Real.pi * u) * (2 * Real.pi)),
            0) := (hasDerivAt_roundFun u).deriv
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      show wedge (rotVec (roundFun u, s)) timeVec = _
      simp only [hd]
      funext b b'
      fin_cases b <;> fin_cases b' <;> simp [wedge, rotVec, timeVec, roundFun] <;> field_simp
    .. }
  exact fun j => j.elim0

/-- A circle that slides as the time passes has a movie. -/
theorem nonempty_moviePresentation_slidingCircle :
    Nonempty (MoviePresentation {p : ((ℝ × ℝ) × ℝ) × ℝ |
      p.1.2 = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1.1.1 - p.2) ^ 2 + p.1.1.2 ^ 2 = 1}) :=
  ⟨by simpa using slidingMovie 1⟩

/-- So has a circle at rest. -/
theorem nonempty_moviePresentation_tube : Nonempty (MoviePresentation tube) :=
  ⟨by simpa [tube] using slidingMovie 0⟩

variable {S : Set (((ℝ × ℝ) × ℝ) × ℝ)}

/-- A surface with a movie lies over the unit interval. -/
theorem snd_mem_Icc (M : MoviePresentation S) {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ S) :
    p.2 ∈ Icc (0 : ℝ) 1 :=
  M.subset (a := ((M.motion p.2).symm p.1, p.2)) ((M.mem_still_iff _).2 (by simpa using hp))

theorem isEmpty_moviePresentation_univ : IsEmpty (MoviePresentation univ) :=
  ⟨fun M => absurd (snd_mem_Icc M (mem_univ (0, 2))).2 (by norm_num)⟩

/-- The first diagram of a movie is that of the first level. -/
theorem levelSet_zero (M : MoviePresentation S) : levelSet S 0 = (M.frame 0).link := by
  have hw := M.width_pos
  have h1 := M.lt_time 0
  have h0 : M.time (Fin.castSucc 0) = 0 := M.time_zero
  have h := M.levelSet_eq 0 0 ⟨h0.le, by linarith⟩ (fun h => absurd rfl h) fun _ => by linarith
  rw [M.isotopy_eq_refl 0 0 (Or.inl (by linarith))] at h
  rw [← (h.trans (image_id _))]
  ext x
  simpa [M.motion_zero, levelSet] using (M.mem_still_iff (x, 0)).symm

/-- A birth adds one circle. -/
theorem numComponents_birth : ∀ (D D' : PlaneDiagram) (K : Set (ℝ × ℝ)),
    D.IsMorseMove 0 K D' → D'.n = D.n + 1 :=
  fun _ _ _ h => h.n_eq_of_birth

/-- A saddle joins two circles or cuts one, so that no saddle leads from two circles to two. -/
theorem numComponents_saddle : ∀ (D D' : PlaneDiagram) (K : Set (ℝ × ℝ)),
    D.IsMorseMove 1 K D' → D'.n = D.n + 1 ∨ D.n = D'.n + 1 :=
  fun _ _ _ h => h.n_eq_of_saddle

/-- A death takes one circle away. -/
theorem numComponents_death : ∀ (D D' : PlaneDiagram) (K : Set (ℝ × ℝ)),
    D.IsMorseMove 2 K D' → D.n = D'.n + 1 :=
  fun _ _ _ h => h.n_eq_of_death

/-- A step of a movie that attaches a handle changes the number of circles by one. -/
theorem numComponents_elementaryMove (h : Fin 3) {D D' : PlaneDiagram} {K : Set (ℝ × ℝ)}
    (H : PlaneDiagram.IsElementaryMove (some h) K D D') : D'.n = D.n + 1 ∨ D.n = D'.n + 1 := by
  fin_cases h
  exacts [Or.inl (numComponents_birth _ _ _ H), numComponents_saddle _ _ _ H,
    Or.inr (numComponents_death _ _ _ H)]

/-- Outside its disc a Morse move does not turn a strand round. -/
theorem sameDirectionAt_of_isMorseMove : ∀ (h : Fin 3) (D D' : PlaneDiagram) (K : Set (ℝ × ℝ)),
    D.IsMorseMove h K D' → ∀ x : (ℝ × ℝ) × ℝ, x.1 ∉ interior K → D.SameDirectionAt D' x :=
  fun _ _ _ _ h _ hx => (h.off hx).2

/-- One saddle cuts the round circle into two circles. -/
theorem exists_saddle_roundUnknot : ∃ (D : PlaneDiagram) (K : Set (ℝ × ℝ)), D.n = 2 ∧
    D.crossings = ∅ ∧ PlaneDiagram.IsElementaryMove (some 1) K roundUnknot D :=
  ⟨RoundSaddle.twoCircles, RoundSaddle.band, rfl, RoundSaddle.twoCircles_crossings,
    RoundSaddle.isMorseMove⟩

/-- The arcs of a saddle start and end on the link. -/
theorem hasTwoArcsIn_mem_link : ∀ (D : PlaneDiagram) (K : Set (ℝ × ℝ))
    (p q : Fin 2 → (ℝ × ℝ) × ℝ), D.HasTwoArcsIn K p q → ∀ k, p k ∈ D.link ∧ q k ∈ D.link := by
  rintro D K p q ⟨-, c, a, b, -, h⟩ k
  exact ⟨mem_iUnion.2 ⟨c k, a k, (h k).2.1⟩, mem_iUnion.2 ⟨c k, b k, (h k).2.2⟩⟩

/-- A link runs in the same direction as itself. -/
theorem sameDirectionAt_self : ∀ (D : PlaneDiagram) (x : (ℝ × ℝ) × ℝ), D.SameDirectionAt D x := by
  intro D x i j s t hs ht
  obtain ⟨rfl, k, rfl⟩ := D.eq i j s t (hs.trans ht.symm)
  have hp : Function.Periodic (fun t => (D.toFun i t).1) 1 :=
    fun t => congrArg Prod.fst (D.periodic i t)
  have hd : Function.Periodic (deriv fun t => (D.toFun i t).1) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext hp)
  exact ⟨1, one_pos, by simpa [PlaneDiagram.velocity] using hd.int_mul k s⟩

/-- A handle of index `0` ends as the round circle. -/
theorem levelSet_standardHandle_zero : ∀ t w : ℝ, 0 < w →
    levelSet (standardHandle 0 t w) (t + w) = {x | x.2 = 0 ∧ x.1.1 ^ 2 + x.1.2 ^ 2 = 1} := by
  intro t w hw
  ext x
  simp only [levelSet, standardHandle, mem_ofPred_eq, mem_Icc]
  norm_num [hw.ne']
  exact fun _ => ⟨fun h => h.2.2, fun h => ⟨by linarith, by linarith, h⟩⟩

/-- A standard handle lies over the disc of radius `2`. -/
theorem standardHandle_subset : ∀ (h : Fin 3) (t w : ℝ),
    standardHandle h t w ⊆ {p | p.1.1.1 ^ 2 + p.1.1.2 ^ 2 < 4} :=
  fun _ _ _ _ hp => hp.2.1

/-- An orientation of a surface vanishes nowhere. -/
theorem orientation_ne_zero : ∀ (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (o : SurfaceOrientation S) (p : S),
    o.toFun p ≠ 0 := by
  intro S o p h
  obtain ⟨-, -, -, -, h2⟩ := o.exists_frame p
  simp [h] at h2

/-- Nothing of a surface over the times from `0` on lies below a negative time. -/
theorem sliceBelow_eq_empty : ∀ (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (t : ℝ), S ⊆ {p | 0 ≤ p.2} → t < 0 →
    sliceBelow S t = ∅ :=
  fun _ _ hS ht => eq_empty_of_forall_notMem fun _ hp =>
    (lt_of_le_of_lt (show _ ≤ _ from hp.2) ht).not_ge (hS hp.1)

/-- While the link is away from its frame no crossing appears: points of space over different points
of the plane stay over different ones. -/
theorem injOn_fst_isotopy : ∀ (S : Set (((ℝ × ℝ) × ℝ) × ℝ)) (M : MoviePresentation S)
    (j : Fin (M.k + 1)) (t : ℝ) (A : Set ((ℝ × ℝ) × ℝ)), InjOn Prod.fst A →
    InjOn Prod.fst (M.isotopy j t '' A) := by
  rintro S M j t A hA _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
  rw [hA hy hy' ((M.isotopy_vertical j t y y').1.1 h)]

end AdditionalLemmas.MoviePresentation

end
