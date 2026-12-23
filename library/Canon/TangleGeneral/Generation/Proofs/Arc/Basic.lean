import Canon.Lemmas.Tangle.Higher.Squash

/-!
# Arcs with one extremum in a gap

An arc over the extended simplex lies in chosen gaps between the intervals.  Its height leaves
the height of its extremum towards one edge of the last span as `v² / (1 + v²)`, and its other
coordinates are any smooth functions of the parameter `v`, squashed into their gaps, which take
different values at `v` and `-v` and have nonzero derivative at `0`.  So the points with one
extremum in a gap, nondegenerate, are parametrised by data without bounds.

## Main definitions

* `TangleGeneral.Generation.IsSmoothCurves`: smooth families of curves over an extended simplex.
* `TangleGeneral.Generation.gapPoint`, `TangleGeneral.Generation.profile`: coordinates in a gap
  and the profile of the height.
* `TangleGeneral.Generation.Arc`: the data, and `Arc.coord`, `Arc.velocity`: their curves.

## Main results

* `TangleGeneral.Generation.Arc.coord_injective`, `Arc.velocity_ne_zero`: the curves are embedded.
-/

open HigherBord HigherTangle Set Function
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

section Curves

variable {l : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family of curves over an extended simplex is smooth when it extends to a smooth map of the
vector space around it. -/
def IsSmoothCurves (f : ExtSimplex l → ℝ → F) : Prop :=
  ∃ G : (Fin (l + 1) → ℝ) × ℝ → F, ContDiff ℝ ∞ G ∧ ∀ s v, G (s.1, v) = f s v

/-- The curves of a smooth family are smooth. -/
theorem IsSmoothCurves.contDiff {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f)
    (s : ExtSimplex l) : ContDiff ℝ ∞ (f s) := by
  obtain ⟨G, hG, h⟩ := hf
  rw [show f s = fun v => G (s.1, v) from funext fun v => (h s v).symm]
  fun_prop

/-- A smooth family of curves is continuous. -/
theorem IsSmoothCurves.continuous {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f) :
    Continuous fun p : ExtSimplex l × ℝ => f p.1 p.2 := by
  obtain ⟨G, hG, h⟩ := hf
  exact (hG.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).congr fun p => h p.1 p.2

/-- The velocities of a smooth family of curves are a smooth family. -/
theorem IsSmoothCurves.deriv {f : ExtSimplex l → ℝ → F} (hf : IsSmoothCurves f) :
    IsSmoothCurves fun s => deriv (f s) := by
  obtain ⟨G, hG, h⟩ := hf
  refine ⟨fun q => fderiv ℝ G q (0, 1), (hG.fderiv_right le_rfl).clm_apply contDiff_const,
    fun s v => ?_⟩
  have hc : HasDerivAt (fun w : ℝ => ((s.1, w) : (Fin (l + 1) → ℝ) × ℝ)) (0, 1) v :=
    (hasDerivAt_const v s.1).prodMk (hasDerivAt_id v)
  have hd := (hG.differentiable (by simp) (s.1, v)).hasFDerivAt.comp_hasDerivAt v hc
  change fderiv ℝ G (s.1, v) (0, 1) = _root_.deriv (f s) v
  rw [show f s = fun w => G (s.1, w) from funext fun w => (h s w).symm]
  exact hd.deriv.symm

end Curves

/-- The derivative of the squashing vanishes nowhere. -/
theorem deriv_squash_ne_zero (u : ℝ) : deriv squash u ≠ 0 := by
  intro h0
  have hu : squash u ^ 2 < 1 := squash_sq_lt_one u
  have hd : HasDerivAt squash 0 u :=
    h0 ▸ (contDiff_squash.differentiable (by simp) u).hasDerivAt
  have hU : {w : ℝ | w ^ 2 < 1} ∈ 𝓝 (squash u) :=
    (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hu
  have h1 := (((contDiffOn_unsquash.contDiffAt hU).differentiableAt (by simp)).hasDerivAt.comp u
    hd).unique ((hasDerivAt_id u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall unsquash_squash))
  simp at h1

/-- The point of the open interval from `a` to `b` with squashed coordinate `y`. -/
def gapPoint (a b y : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * squash y

/-- The point lies in the interval. -/
theorem gapPoint_mem {a b : ℝ} (h : a < b) (y : ℝ) : gapPoint a b y ∈ Ioo a b := by
  have h₁ : |squash y| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (squash_sq_lt_one y)
  rw [abs_lt] at h₁
  unfold gapPoint
  constructor <;> nlinarith

/-- The coordinate is determined by the point. -/
theorem gapPoint_injective {a b : ℝ} (h : a < b) : Injective (gapPoint a b) := fun y z e => by
  have hs : squash y = squash z := by
    have h₂ : (b - a) / 2 * squash y = (b - a) / 2 * squash z := by
      unfold gapPoint at e
      linarith
    exact mul_left_cancel₀ (by linarith) h₂
  rw [← unsquash_squash y, hs, unsquash_squash]

/-- The derivative of the point in the coordinate. -/
theorem hasDerivAt_gapPoint (a b y : ℝ) :
    HasDerivAt (gapPoint a b) ((b - a) / 2 * deriv squash y) y :=
  (((contDiff_squash.differentiable (by simp) y).hasDerivAt).const_mul _).const_add _

/-- The profile of the height of an arc. -/
def profile (v : ℝ) : ℝ :=
  v ^ 2 / (1 + v ^ 2)

/-- The profile lies in `[0, 1)`. -/
theorem profile_mem (v : ℝ) : profile v ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg v) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

/-- The profile determines the square of the parameter. -/
theorem sq_eq_of_profile_eq {v w : ℝ} (h : profile v = profile w) : v ^ 2 = w ^ 2 := by
  rw [profile, profile, div_eq_div_iff (by positivity) (by positivity)] at h
  linarith

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun v => by positivity

/-- The derivative of the profile. -/
theorem hasDerivAt_profile (v : ℝ) : HasDerivAt profile (2 * v / (1 + v ^ 2) ^ 2) v := by
  have h := (hasDerivAt_pow 2 v).div ((hasDerivAt_pow 2 v).const_add 1)
    (by positivity : (1 : ℝ) + v ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  push_cast
  ring

/-- **An arc with one extremum in a gap**, over the extended simplex, for intervals in the
directions of `ℝ^(k+1)`: a height in the last gap, a smooth family of curves in squashed
coordinates of the other gaps, distinct at opposite parameters and moving at the extremum.  The
height runs towards the upper edge for `up = true` and towards the lower one otherwise. -/
structure Arc {k : ℕ} (K : Fin (k + 1) → ℕ) (c : ∀ i, Fin (K i)) (up : Bool) (l : ℕ) where
  /-- The intervals. -/
  I : ∀ i, IntSimplex (K i) l
  /-- The gaps are open. -/
  gap_lt : ∀ i s, (I i).b (c i).castSucc s < (I i).a (c i).succ s
  /-- The squashed coordinate of the height of the extremum. -/
  height : ExtSimplex l → ℝ
  /-- The height is smooth. -/
  smooth_height : ExtSimplex.IsSmooth height
  /-- The squashed coordinates along the arcs. -/
  pos : ExtSimplex l → ℝ → Fin k → ℝ
  /-- They are smooth. -/
  smooth_pos : IsSmoothCurves pos
  /-- Opposite parameters have different coordinates. -/
  pos_ne : ∀ s v, v ≠ 0 → pos s v ≠ pos s (-v)
  /-- The coordinates move at the extremum. -/
  deriv_pos_ne : ∀ s, deriv (pos s) 0 ≠ 0

namespace Arc

variable {k l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool} (A : Arc K c up l)

/-- The height of the extremum. -/
def centre (s : ExtSimplex l) : ℝ :=
  gapPoint ((A.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
    ((A.I (Fin.last k)).a (c (Fin.last k)).succ s) (A.height s)

/-- The edge of the last span towards which the arc runs. -/
def edge (s : ExtSimplex l) : ℝ :=
  if up then (A.I (Fin.last k)).b (Fin.last _) s else (A.I (Fin.last k)).a 0 s

/-- The coordinates of the point of an arc. -/
def coord (s : ExtSimplex l) (v : ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ)
    (fun i => gapPoint ((A.I i.castSucc).b (c i.castSucc).castSucc s)
      ((A.I i.castSucc).a (c i.castSucc).succ s) (A.pos s v i))
    (A.centre s + (A.edge s - A.centre s) * profile v)

/-- The coordinates in the first directions. -/
theorem coord_castSucc (s : ExtSimplex l) (v : ℝ) (i : Fin k) :
    A.coord s v i.castSucc = gapPoint ((A.I i.castSucc).b (c i.castSucc).castSucc s)
      ((A.I i.castSucc).a (c i.castSucc).succ s) (A.pos s v i) := by
  simp [coord]

/-- The height along an arc. -/
theorem coord_last (s : ExtSimplex l) (v : ℝ) :
    A.coord s v (Fin.last k) = A.centre s + (A.edge s - A.centre s) * profile v := by
  simp [coord]

/-- A gap is inside the span. -/
theorem gap_subset_span (i : Fin (k + 1)) (s : ExtSimplex l) :
    Icc ((A.I i).b (c i).castSucc s) ((A.I i).a (c i).succ s) ⊆
      Ioo ((A.I i).a 0 s) ((A.I i).b (Fin.last _) s) := fun _ h =>
  ⟨lt_of_lt_of_le (((A.I i).a_mono 0 _ (Fin.zero_le _) s).trans_lt ((A.I i).lt _ s)) h.1,
    lt_of_le_of_lt h.2 (((A.I i).lt _ s).trans_le ((A.I i).b_mono _ _ (Fin.le_last _) s))⟩

/-- A point of a gap is in none of the intervals. -/
theorem notMem_interval_of_mem_gap {i : Fin (k + 1)} {s : ExtSimplex l} {x : ℝ}
    (h : x ∈ Ioo ((A.I i).b (c i).castSucc s) ((A.I i).a (c i).succ s))
    (j : Fin (K i + 1)) : x ∉ Icc ((A.I i).a j s) ((A.I i).b j s) := fun hx => by
  rcases le_or_gt j (c i).castSucc with hj | hj
  · exact not_lt.2 (hx.2.trans ((A.I i).b_mono _ _ hj s)) h.1
  · exact not_lt.2 (((A.I i).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hj) s).trans hx.1) h.2

/-- The extremum is in the last gap. -/
theorem centre_mem (s : ExtSimplex l) :
    A.centre s ∈ Ioo ((A.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
      ((A.I (Fin.last k)).a (c (Fin.last k)).succ s) :=
  gapPoint_mem (A.gap_lt _ s) _

/-- The extremum is not on the edge. -/
theorem edge_ne_centre (s : ExtSimplex l) : A.edge s ≠ A.centre s := by
  have h := A.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (A.centre_mem s))
  unfold edge
  split
  exacts [h.2.ne', h.1.ne]

/-- The coordinates in the first directions are in their gaps. -/
theorem coord_castSucc_mem (s : ExtSimplex l) (v : ℝ) (i : Fin k) :
    A.coord s v i.castSucc ∈ Ioo ((A.I i.castSucc).b (c i.castSucc).castSucc s)
      ((A.I i.castSucc).a (c i.castSucc).succ s) := by
  rw [A.coord_castSucc]
  exact gapPoint_mem (A.gap_lt _ s) _

/-- The height stays in the last span. -/
theorem coord_last_mem (s : ExtSimplex l) (v : ℝ) :
    A.coord s v (Fin.last k) ∈
      Ioo ((A.I (Fin.last k)).a 0 s) ((A.I (Fin.last k)).b (Fin.last _) s) := by
  obtain ⟨hc₁, hc₂⟩ := A.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (A.centre_mem s))
  obtain ⟨hp₁, hp₂⟩ := profile_mem v
  rw [A.coord_last]
  unfold edge
  cases up <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> nlinarith [mul_nonneg hp₁ (sub_nonneg.2 hp₂.le)]

/-- The arcs lie in the boxes of the intervals. -/
theorem coord_mem_box (s : ExtSimplex l) (v : ℝ) : ((A.coord s v, s) : _ × _) ∈ boxFamily A.I := by
  intro i
  induction i using Fin.lastCases with
  | last => exact A.coord_last_mem s v
  | cast i => exact A.gap_subset_span _ s (Ioo_subset_Icc_self (A.coord_castSucc_mem s v i))

/-- **The arcs are injective.** -/
theorem coord_injective (s : ExtSimplex l) : Injective (A.coord s) := by
  intro v w h
  have hlast : profile v = profile w := by
    have := congrFun h (Fin.last k)
    rw [A.coord_last, A.coord_last, add_right_inj] at this
    exact mul_left_cancel₀ (sub_ne_zero.2 (A.edge_ne_centre s)) this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_profile_eq hlast) with e | e
  · exact e
  · by_contra hne
    have hw : w ≠ 0 := by
      rintro rfl
      exact hne (by simpa using e)
    refine A.pos_ne s w hw (funext fun i => gapPoint_injective (A.gap_lt i.castSucc s) ?_)
    rw [← A.coord_castSucc, ← A.coord_castSucc, ← e]
    exact (congrFun h i.castSucc).symm

/-- The extension to the vector space of a smooth function on the extended simplex, as curves. -/
theorem isSmoothCurves_of_isSmooth {f : ExtSimplex l → ℝ}
    (hf : ExtSimplex.IsSmooth f) : IsSmoothCurves fun s (_ : ℝ) => f s := by
  obtain ⟨G, hG, h⟩ := hf
  exact ⟨fun q => G q.1, hG.comp contDiff_fst, fun s _ => h s⟩

/-- **The arcs form a smooth family.** -/
theorem smooth_coord : IsSmoothCurves A.coord := by
  have hcomb : ∀ {F : ExtSimplex l → ℝ → ℝ} {a b : ExtSimplex l → ℝ}, IsSmoothCurves F →
      ExtSimplex.IsSmooth a → ExtSimplex.IsSmooth b →
      IsSmoothCurves fun s v => gapPoint (a s) (b s) (F s v) := by
    rintro F a b ⟨G, hG, hG'⟩ ⟨P, hP, hP'⟩ ⟨Q, hQ, hQ'⟩
    refine ⟨fun q => gapPoint (P q.1) (Q q.1) (G q),
      (((hP.comp contDiff_fst).add (hQ.comp contDiff_fst)).div_const 2).add
        ((((hQ.comp contDiff_fst).sub (hP.comp contDiff_fst)).div_const 2).mul
          (contDiff_squash.comp hG)), fun s v => by simp only [hG', hP', hQ']⟩
  obtain ⟨C, hC, hC'⟩ : IsSmoothCurves fun s (_ : ℝ) => A.centre s :=
    hcomb (isSmoothCurves_of_isSmooth A.smooth_height) ((A.I _).smooth_b _) ((A.I _).smooth_a _)
  obtain ⟨E, hE, hE'⟩ : IsSmoothCurves fun s (_ : ℝ) => A.edge s := by
    unfold edge
    split
    exacts [isSmoothCurves_of_isSmooth ((A.I _).smooth_b _),
      isSmoothCurves_of_isSmooth ((A.I _).smooth_a _)]
  have hP : ∀ i, IsSmoothCurves fun s v => A.pos s v i := fun i => by
    obtain ⟨G, hG, hG'⟩ := A.smooth_pos
    exact ⟨fun q => G q i, (contDiff_apply ℝ ℝ i).comp hG, fun s v => congrFun (hG' s v) i⟩
  choose G hG hG' using fun i : Fin k =>
    hcomb (hP i) ((A.I i.castSucc).smooth_b (c i.castSucc).castSucc)
      ((A.I i.castSucc).smooth_a (c i.castSucc).succ)
  refine ⟨fun q => Fin.snoc (α := fun _ => ℝ) (fun i => G i q)
    (C q + (E q - C q) * profile q.2), contDiff_pi.2 fun j => ?_, fun s v => funext fun j => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact hC.add ((hE.sub hC).mul (contDiff_profile.comp contDiff_snd))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact hG i
  · induction j using Fin.lastCases with
    | last => simp [coord, hC', hE']
    | cast i => simp [coord, hG']

/-- The velocity along an arc. -/
def velocity (s : ExtSimplex l) (v : ℝ) : Fin (k + 1) → ℝ :=
  deriv (A.coord s) v

/-- The velocity in the coordinates. -/
theorem hasDerivAt_coord (s : ExtSimplex l) (v : ℝ) :
    HasDerivAt (A.coord s) (A.velocity s v) v :=
  ((A.smooth_coord.contDiff s).differentiable (by simp) v).hasDerivAt

/-- The vertical velocity. -/
theorem velocity_last (s : ExtSimplex l) (v : ℝ) :
    A.velocity s v (Fin.last k) = (A.edge s - A.centre s) * (2 * v / (1 + v ^ 2) ^ 2) := by
  refine (hasDerivAt_pi.1 (A.hasDerivAt_coord s v) (Fin.last k)).unique ?_
  simp only [A.coord_last]
  exact ((hasDerivAt_profile v).const_mul _).const_add _

/-- The velocity in the first directions. -/
theorem velocity_castSucc (s : ExtSimplex l) (v : ℝ) (i : Fin k) :
    A.velocity s v i.castSucc = ((A.I i.castSucc).a (c i.castSucc).succ s -
      (A.I i.castSucc).b (c i.castSucc).castSucc s) / 2 * deriv squash (A.pos s v i) *
        deriv (A.pos s) v i := by
  refine (hasDerivAt_pi.1 (A.hasDerivAt_coord s v) i.castSucc).unique ?_
  simp only [A.coord_castSucc]
  exact (hasDerivAt_gapPoint _ _ _).comp v
    (hasDerivAt_pi.1 ((A.smooth_pos.contDiff s).differentiable (by simp) v).hasDerivAt i)

/-- The height is critical at the extremum alone. -/
theorem velocity_last_eq_zero_iff (s : ExtSimplex l) (v : ℝ) :
    A.velocity s v (Fin.last k) = 0 ↔ v = 0 := by
  rw [A.velocity_last, mul_eq_zero, or_iff_right (sub_ne_zero.2 (A.edge_ne_centre s)),
    div_eq_zero_iff, or_iff_left (by positivity)]
  exact mul_eq_zero_iff_left two_ne_zero

/-- **The velocity vanishes nowhere.** -/
theorem velocity_ne_zero (s : ExtSimplex l) (v : ℝ) : A.velocity s v ≠ 0 := by
  intro h
  obtain rfl := (A.velocity_last_eq_zero_iff s v).1 (congrFun h _)
  refine A.deriv_pos_ne s (funext fun i => ?_)
  have := congrFun h i.castSucc
  rw [A.velocity_castSucc] at this
  refine (mul_eq_zero.1 this).resolve_left (mul_ne_zero ?_ (deriv_squash_ne_zero _))
  exact (div_pos (sub_pos.2 (A.gap_lt _ s)) two_pos).ne'

end Arc

end TangleGeneral.Generation
