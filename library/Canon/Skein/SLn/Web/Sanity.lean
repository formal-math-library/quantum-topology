/-
Tests for framed webs in a thickened surface.
-/
import Canon.Skein.SLn.Web
import Canon.Lemmas.SLnSkein.WebCurve
import Canon.Lemmas.SLnSkein.Deformation
import Canon.Lemmas.SLnSkein.EdgeFramingSign
import Canon.Lemmas.SLnSkein.FramingSign
import Canon.Lemmas.SLnSkein.IntervalCurve
import Canon.Lemmas.SLnSkein.LineCircle
import Canon.Lemmas.SLnSkein.OppositeEdges
import Canon.Lemmas.SLnSkein.PlaneArcs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for framed `n`-webs and their isotopy

In the thickened half-plane `{x ≥ 0} × ℝ`:

* real webs: an arc with two ends on the wall, a circle and, for every `n`, `n` edges from a
  source to the wall, with their oriented framed points, vertices and end points;
* general laws: a stated web is a web with a map from its end points to the states; a closed web
  does not meet the walls; at a vertex of any web there are `n`
  half-edges with one framing and different directions modulo it; the point between an edge going
  in and one going out is no vertex;
* vertices: two half-edges may leave in opposite directions and the framing may be tilted;
* what fails: two ends of one wall at the same height, a framing along the curve or downwards at
  an end, a source with fewer edges than `n`, edges of a vertex in the same direction seen along
  the framing, a vertex with edges going in and out, a line or a circle through a vertex in place of
  a circle, a framing that jumps at the ends;
* isotopy: moving a web up gives an isotopic web; the framing of a circle or an edge cannot jump;
  isotopic webs have the same states at their end points; the empty web is isotopic only to itself.
-/

noncomputable section

namespace Skein.SLnWebSanity

open WebPicture Set Real Bundle
open scoped Manifold ContDiff

/-- The model of the thickened half-plane. -/
abbrev J₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
    (ModelProd (EuclideanHalfSpace 2) ℝ) :=
  ModelWithCorners.prod (𝓡∂ 2) 𝓘(ℝ, ℝ)
/-- The thickened half-plane. -/
abbrev M₃ : Type :=
  EuclideanHalfSpace 2 × ℝ

/-- The arc over `x = t - t²`, `y = t` at the height `c + r t`. -/
def arc (r c : ℝ) : ℝ → TangentBundle J₃ M₃ :=
  halfCurve (fun t => t - t ^ 2) (fun t => t) fun t => c + r * t

theorem arc_proj (r c t : ℝ) : (arc r c t).proj = (halfPoint (t - t ^ 2) t, c + r * t) := rfl

theorem arc_x_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t - t ^ 2 := by
  nlinarith [ht.1, ht.2]

theorem curveVelocity_arc (r c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (arc r c) (Icc 0 1) t : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((!₂[1 - 2 * t, 1] : EuclideanSpace ℝ (Fin 2)), r) := by
  refine curveVelocity_halfCurve ((uniqueDiffOn_Icc zero_lt_one) t ht) ht ?_ ?_ ?_
    fun u hu => arc_x_nonneg hu
  · exact ((hasDerivAt_id' t).fun_sub (by simpa using hasDerivAt_pow 2 t)).hasDerivWithinAt
  · exact hasDerivWithinAt_id t _
  · simpa using (((hasDerivAt_id' t).const_mul r).const_add c).hasDerivWithinAt

theorem point_eq_iff {a b a' b' h h' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    ((halfPoint a b, h) : M₃) = (halfPoint a' b', h') ↔ a = a' ∧ b = b' ∧ h = h' := by
  refine ⟨fun e => ?_, fun ⟨e₁, e₂, e₃⟩ => by rw [e₁, e₂, e₃]⟩
  have e' := congrArg (fun p : M₃ => p.1.1) e
  simp only [coe_halfPoint ha, coe_halfPoint ha'] at e'
  exact ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e',
    by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e', congrArg Prod.snd e⟩

theorem isPreconnected_boundary :
    IsPreconnected ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  have h : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = range fun b => halfPoint 0 b := by
    ext p
    rw [mem_boundary_halfPlane]
    refine ⟨fun h => ⟨p.1 1, Subtype.ext ?_⟩, ?_⟩
    · rw [coe_halfPoint le_rfl]
      ext i
      fin_cases i <;> simp [h]
    · rintro ⟨b, rfl⟩
      rw [coe_halfPoint le_rfl]
      simp
  rw [h]
  have hc : Continuous fun b : ℝ => (!₂[0, b] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  exact isPreconnected_range ((𝓡∂ 2).continuous_symm.comp hc)

theorem halfPoint_mem_interior {a : ℝ} (ha : 0 < a) (b : ℝ) :
    halfPoint a b ∈ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  rw [mem_interior_halfPlane, coe_halfPoint ha.le]
  simpa using ha

theorem halfPoint_mem_boundary (b : ℝ) :
    halfPoint 0 b ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_halfPlane, coe_halfPoint le_rfl]
  simp

theorem notMem_interior_of_boundary {p : EuclideanHalfSpace 2}
    (h : p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    p ∉ (𝓡∂ 2).interior (EuclideanHalfSpace 2) := by
  rw [← ModelWithCorners.compl_interior] at h
  exact h

/-- A framing is independent of a velocity with non-zero horizontal part. -/
theorem independent_vertical {v : EuclideanSpace ℝ (Fin 2) × ℝ} (hv : v.1 ≠ 0) :
    LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h₁ := congrArg Prod.fst hab
  simp [smul_eq_zero, hv] at h₁
  subst h₁
  simpa using congrArg Prod.snd hab

/-! ### Oriented framed points -/

/-- The unit velocity of the line, with any multiple of the framing, is a framed point of it. -/
theorem framedPoints_line :
    (⟨0, (1 : ℝ), (0 : ℝ)⟩ : TangentPair 𝓘(ℝ, ℝ) ℝ) ∈
      framedPoints (J := 𝓘(ℝ, ℝ)) (M := ℝ) (fun t => ⟨t, (0 : ℝ)⟩) univ := by
  have hv : curveVelocity (J := 𝓘(ℝ, ℝ)) (M := ℝ) (fun t => ⟨t, (0 : ℝ)⟩) univ 0 = (1 : ℝ) := by
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) univ 0 (1 : ℝ) = _
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_fun_id uniqueDiffWithinAt_univ]
    rfl
  refine ⟨0, trivial, 1, 1, 0, one_pos, one_pos, ?_⟩
  rw [hv]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (one_smul ℝ (1 : ℝ)).symm (by
    change (0 : ℝ) = (1 : ℝ) • (0 : ℝ) + (0 : ℝ) • (1 : ℝ)
    simp)))

/-! ### An arc with two ends on the wall -/

theorem isWebParam_arc (n : ℕ) {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) (fun _ : Fin 1 => arc r c) := by
  have hb : ∀ x : Fin 1 × Bool,
      (endFrame (fun _ : Fin 1 => arc r c) x).proj =
        (halfPoint 0 (endTime x.2), c + r * endTime x.2) := by
    rintro ⟨j, b⟩
    cases b <;> simp [endFrame, endTime, arc_proj]
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => Or.inl ?_, fun x _ => ?_,
    fun x y _ _ _ h => ?_, fun x hx => ?_⟩
  · exact contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop) fun t => arc_x_nonneg
  · exact continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
  · have := curveVelocity_arc r c ht
    change LinearIndependent ℝ ![(curveVelocity (arc r c) (Icc 0 1) t :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
    rw [this]
    exact independent_vertical fun h => by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  · exact halfPoint_mem_interior (by nlinarith [ht.1, ht.2]) _
  · rw [arc_proj, arc_proj, point_eq_iff (arc_x_nonneg ht) (arc_x_nonneg ht')] at h
    exact ⟨Subsingleton.elim _ _, h.2.1⟩
  · exact ⟨1, one_pos, rfl⟩
  · rw [hb, hb] at h
    simp only [add_right_inj, mul_right_inj' hr] at h
    obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    cases b <;> cases b' <;> simp_all [endTime, Subsingleton.elim i i']
  · rw [hb] at hx
    exact absurd hx (notMem_interior_of_boundary (halfPoint_mem_boundary _))

/-- The arc with the state `s` at its lower end and `s'` at its higher end. -/
def arcWeb (n : ℕ) (c : ℝ) (s s' : Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => arc 1 c)
  vertices := webVertices (fun _ : Fin 1 => arc 1 c)
  states := webStates (fun _ : Fin 1 => arc 1 c) fun _ b => bif b then s' else s
  exists_param := ⟨_, _, _, _, _, isWebParam_arc n one_ne_zero c, rfl, rfl, rfl⟩

/-- The arc has no vertex. -/
theorem vertices_arcWeb (n : ℕ) (c : ℝ) (s s' : Fin n) : (arcWeb n c s s').vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨hp, ⟨j, b⟩, rfl⟩
  refine notMem_interior_of_boundary (halfPoint_mem_boundary (endTime b)) ?_
  cases b <;> simpa [endFrame, endTime, arc_proj] using hp

/-- The tail carries the first state, the head the second. -/
theorem states_arcWeb (n : ℕ) (c : ℝ) (s s' : Fin n) :
    (halfPoint 0 0, c) ∈ (arcWeb n c s s').states s ∧
      (halfPoint 0 1, c + 1) ∈ (arcWeb n c s s').states s' ∧
      ∀ k, k ≠ s → (halfPoint 0 0, c) ∉ (arcWeb n c s s').states k := by
  refine ⟨⟨halfPoint_mem_boundary 0, (0, false), by simp [endFrame, endTime, arc_proj], rfl⟩,
    ⟨halfPoint_mem_boundary 1, (0, true), by simp [endFrame, endTime, arc_proj], rfl⟩, ?_⟩
  rintro k hk ⟨-, ⟨j, b⟩, hx, hs⟩
  cases b
  · exact hk hs.symm
  · simp [endFrame, endTime, arc_proj] at hx

/-- The oriented framed points: the framing may be changed by a multiple of the velocity, the
direction cannot be turned round and the framing cannot point down. -/
theorem frames_arcWeb (n : ℕ) (s s' : Fin n) :
    let v : EuclideanSpace ℝ (Fin 2) × ℝ := ((!₂[1, 1] : EuclideanSpace ℝ (Fin 2)), 1)
    let up : EuclideanSpace ℝ (Fin 2) × ℝ := (0, 1)
    (⟨(halfPoint 0 0, 0), v, up + (7 : ℝ) • v⟩ : TangentPair J₃ M₃) ∈ (arcWeb n 0 s s').frames ∧
      (⟨(halfPoint 0 0, 0), -v, up⟩ : TangentPair J₃ M₃) ∉ (arcWeb n 0 s s').frames ∧
      (⟨(halfPoint 0 0, 0), v, -up⟩ : TangentPair J₃ M₃) ∉ (arcWeb n 0 s s').frames := by
  intro v up
  have key : ∀ w f, (⟨(halfPoint 0 0, 0), w, f⟩ : TangentPair J₃ M₃) ∈ (arcWeb n 0 s s').frames ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ w = a • v ∧ f = b • up + c • v := fun w f => by
    have hv' : (curveVelocity (arc 1 0) (Icc 0 1) 0 : EuclideanSpace ℝ (Fin 2) × ℝ) = v := by
      rw [curveVelocity_arc 1 0 (t := 0) ⟨le_rfl, zero_le_one⟩]
      simp only [v, mul_zero, sub_zero]
      rfl
    constructor
    · rintro (h | h)
      · obtain ⟨i, -⟩ := mem_iUnion.1 h
        exact i.elim0
      · obtain ⟨j, t, ht, a, b, c, ha, hb, h⟩ := mem_iUnion.1 h
        have h₁ := congrArg Sigma.fst h
        simp only [arc_proj, point_eq_iff le_rfl (arc_x_nonneg ht)] at h₁
        obtain rfl : t = 0 := h₁.2.1.symm
        refine ⟨a, b, c, ha, hb, ?_⟩
        simp only [Sigma.mk.injEq] at h
        obtain ⟨h₂, h₃⟩ := Prod.mk.inj (eq_of_heq h.2)
        refine ⟨h₂.trans ?_, h₃.trans ?_⟩
        · exact congrArg (a • ·) hv'
        · exact congrArg₂ (· + ·) rfl (congrArg (c • ·) hv')
    · rintro ⟨a, b, c, ha, hb, rfl, rfl⟩
      refine Or.inr (mem_iUnion.2 ⟨0, 0, ⟨le_rfl, zero_le_one⟩, a, b, c, ha, hb, ?_⟩)
      have e : (arc 1 0 0).proj = (halfPoint 0 0, 0) := by norm_num [arc_proj]
      exact Sigma.ext e.symm (heq_of_eq (Prod.ext (congrArg (a • ·) hv'.symm)
        (congrArg (fun w => b • up + c • w) hv'.symm)))
  refine ⟨(key _ _).2 ⟨1, 1, 7, one_pos, one_pos, (one_smul ℝ v).symm,
    congrArg (· + (7 : ℝ) • v) (one_smul ℝ up).symm⟩, ?_, ?_⟩
  · refine mt (key _ _).1 ?_
    rintro ⟨a, b, c, ha, -, h, -⟩
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) h
    simp [v] at this
    linarith
  · refine mt (key _ _).1 ?_
    rintro ⟨a, b, c, -, hb, -, h⟩
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1) h
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2) h
    simp [v, up] at h₁ h₂
    linarith

/-! ### A closed web -/

/-- A horizontal circle with centre `(2, 0)`. -/
def circleCurve : ℝ → TangentBundle J₃ M₃ :=
  halfCurve (fun t => 2 + cos (2 * π * t)) (fun t => sin (2 * π * t)) fun _ => 0

theorem circle_x_pos (t : ℝ) : (0 : ℝ) < 2 + cos (2 * π * t) := by
  linarith [neg_one_le_cos (2 * π * t)]

theorem isWebParam_circle (n : ℕ) :
    IsWebParam n (fun _ : Fin 1 => circleCurve) (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) := by
  refine ⟨fun i => ⟨⟨?_, ?_, fun t _ => ?_⟩, fun t => ?_, fun t => ?_⟩, fun j => j.elim0,
    fun i i' t t' h => ⟨Subsingleton.elim _ _, ?_⟩, fun i j => j.elim0, fun j => j.elim0,
    fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0⟩
  · exact contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
      fun t _ => (circle_x_pos t).le
  · exact continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
  · have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    have h := curveVelocity_halfCurve (s := univ) (h := fun _ => (0 : ℝ)) uniqueDiffWithinAt_univ
      (mem_univ t) (hl.cos.const_add 2).hasDerivWithinAt hl.sin.hasDerivWithinAt
      (hasDerivWithinAt_const t univ 0) fun u _ => (circle_x_pos u).le
    change LinearIndependent ℝ ![(curveVelocity circleCurve univ t :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
    rw [circleCurve, h]
    refine independent_vertical fun h0 => ?_
    have h₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
    have h₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
    simp [pi_ne_zero] at h₁ h₂
    nlinarith [sin_sq_add_cos_sq (2 * π * t)]
  · refine congrArg (fun p : M₃ =>
      (⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ : TangentBundle J₃ M₃)) ?_
    have e : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [e, cos_add_two_pi, sin_add_two_pi]
  · exact halfPoint_mem_interior (circle_x_pos t) _
  · obtain ⟨h₁, h₂, -⟩ := (point_eq_iff (circle_x_pos t).le (circle_x_pos t').le).1 h
    have he : Real.Angle.toReal (2 * π * t' : ℝ) = Real.Angle.toReal (2 * π * t : ℝ) :=
      congrArg _ (Real.Angle.cos_sin_inj (add_left_cancel h₁).symm h₂.symm)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.toReal_inj.1 he)
    refine ⟨k, ?_⟩
    have : 2 * π * (t' - t) = 2 * π * k := by linear_combination hk
    have := mul_left_cancel₀ (by positivity) this
    linarith

/-- The circle, a web for every `n`. -/
def circleWeb (n : ℕ) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (fun _ : Fin 1 => circleCurve) (Fin.elim0 : Fin 0 → _)
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, Fin.elim0, isWebParam_circle n, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- The circle is closed, the empty web is closed, the arc is not. -/
theorem isClosed_examples (n : ℕ) (c : ℝ) (s s' : Fin n) :
    (circleWeb n).IsClosed ∧ (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).IsClosed ∧
      ¬ (arcWeb n c s s').IsClosed :=
  ⟨fun _ => rfl, fun _ => rfl, fun h =>
    (eq_empty_iff_forall_notMem.1 (h s)) _ (states_arcWeb n c s s').1⟩

/-- Over any surface and for every `n`, a web is closed just when it does not meet the walls: it
has no end points, and the ends of its edges are the vertices in the interior. -/
theorem isClosed_iff_carrier_interior {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {n : ℕ} (W : FramedWeb I S n) :
    W.IsClosed ↔ ∀ p ∈ W.carrier, p.1 ∈ I.interior S := by
  obtain ⟨nC, nE, c, e, s, hP, hF, -, hS⟩ := W.exists_param
  constructor
  · rintro hW p ⟨x, hx, rfl⟩
    rw [hF] at hx
    rcases hx with hx | hx
    · obtain ⟨i, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
      exact (hP.1 i).2.2 t
    · obtain ⟨j, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
      refine (I.isInteriorPoint_or_isBoundaryPoint (e j t).proj.1).resolve_right fun hb => ?_
      have hend : ∃ y : Fin nE × Bool, (endFrame e y).proj = (e j t).proj := by
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · exact ⟨(j, false), by rw [← h0]; rfl⟩
        rcases eq_or_lt_of_le ht.2 with h1 | h1
        · exact ⟨(j, true), by rw [h1]; rfl⟩
        exact absurd hb (I.isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 ((hP.2.1 j).2 t ⟨h0, h1⟩))
      obtain ⟨y, hy⟩ := hend
      have hmem : (e j t).proj ∈ W.states (s y.1 y.2) := hS ▸ ⟨hb, y, hy, rfl⟩
      exact eq_empty_iff_forall_notMem.1 (hW _) _ hmem
  · intro hW k
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    rw [hS] at hp
    obtain ⟨hb, y, rfl, -⟩ := hp
    have ht : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
    have hp : (endFrame e y).proj ∈ W.carrier := by
      rw [FramedWeb.carrier, hF]
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨y.1, _, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hW _ hp) hb

/-- **A stated web is an `n`-web with a state.**  The states of a web are a map from its end
points, its points over the boundary, to `Fin n`: every such point has exactly one state and no
other point has any.  Every map from the end points to `Fin n` is the state of a web with the same
oriented framed points and vertices. -/
theorem states_eq_map {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {n : ℕ} (W : FramedWeb I S n) :
    (∀ p ∈ W.carrier, p.1 ∈ I.boundary S → ∃! k, p ∈ W.states k) ∧
      (∀ k, ∀ p ∈ W.states k, p ∈ W.carrier ∧ p.1 ∈ I.boundary S) ∧
      ∀ s : S × ℝ → Fin n, ∃ W' : FramedWeb I S n, W'.frames = W.frames ∧
        W'.vertices = W.vertices ∧
        ∀ k, W'.states k = {p | p ∈ W.carrier ∧ p.1 ∈ I.boundary S ∧ s p = k} := by
  obtain ⟨nC, nE, c, e, s₀, hP, hF, hV, hS⟩ := W.exists_param
  have hend : ∀ p ∈ W.carrier, p.1 ∈ I.boundary S → ∃ y, (endFrame e y).proj = p := by
    rintro p ⟨x, hx, rfl⟩ hb
    rw [hF] at hx
    rcases hx with hx | hx
    · obtain ⟨i, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
      exact absurd hb ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hP.1 i).2.2 t))
    · obtain ⟨j, t, ht, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · exact ⟨(j, false), by rw [← h0]; rfl⟩
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · exact ⟨(j, true), by rw [h1]; rfl⟩
      exact absurd hb
        ((I.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hP.2.1 j).2 t ⟨h0, h1⟩))
  have hcar : ∀ y, (endFrame e y).proj ∈ W.carrier := fun y => by
    have ht : endTime y.2 ∈ Icc (0 : ℝ) 1 := by cases y.2 <;> simp [endTime]
    rw [FramedWeb.carrier, hF]
    exact ⟨_, Or.inr (mem_iUnion.2 ⟨y.1, _, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩
  refine ⟨fun p hp hb => ?_, fun k p hp => ?_, fun s => ?_⟩
  · obtain ⟨y, rfl⟩ := hend p hp hb
    refine ⟨s₀ y.1 y.2, hS ▸ ⟨hb, y, rfl, rfl⟩, fun k hk => ?_⟩
    rw [hS] at hk
    obtain ⟨-, x, hx, rfl⟩ := hk
    rw [hP.2.2.2.2.2.2.1 x y (by rw [hx]; exact hb) hb (by rw [hx]) (by rw [hx])]
  · rw [hS] at hp
    obtain ⟨hb, y, rfl, -⟩ := hp
    exact ⟨hcar y, hb⟩
  · refine ⟨⟨W.frames, W.vertices, webStates e fun j b => s (endFrame e (j, b)).proj,
      ⟨nC, nE, c, e, _, hP, hF, hV, rfl⟩⟩, rfl, rfl, fun k => ?_⟩
    ext p
    constructor
    · rintro ⟨hb, y, rfl, hy⟩
      exact ⟨hcar y, hb, hy⟩
    · rintro ⟨hp, hb, rfl⟩
      obtain ⟨y, rfl⟩ := hend p hp hb
      exact ⟨hb, y, rfl, rfl⟩

/-- The circle is not the empty web. -/
theorem circleWeb_ne_empty (n : ℕ) : circleWeb n ≠ ∅ := fun h =>
  (eq_empty_iff_forall_notMem.1 (congrArg FramedWeb.frames h)) _
    (Or.inl (mem_iUnion.2 ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩))

/-- The unit circle of the plane at the height `0`, framed upwards. -/
def planeCircle : ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ) :=
  fun t => ⟨(Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I), 0), ((0 : ℂ), (1 : ℝ))⟩

/-- Two circles with the same points make no web: the circles of a web are embedded and disjoint. -/
theorem not_isWebParam_sameCircles (n : ℕ) :
    ¬ IsWebParam n (fun _ : Fin 2 => planeCircle)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :=
  fun h => absurd (h.2.2.1 0 1 0 0 rfl).1 zero_ne_one

/-- A line that never returns is no circle of a web. -/
theorem not_isWebParam_line (n : ℕ) :
    ¬ IsWebParam n (fun _ : Fin 1 => planeArc 0 1 0 0)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ)) :=
  fun h => by simpa [planeArc] using congrArg (fun p => p.proj.1) ((h.1 0).2.1 0)

/-- Two edges from the point `0` of the plane to the point `1` make no web with the unit circle,
which passes through their common end `1`. -/
theorem not_isWebParam_circleThrough :
    ¬ IsWebParam 2 (fun _ : Fin 1 => planeCircle)
      ![planeArc 0 1 Complex.I 0, planeArc 0 1 (-Complex.I) 0] := fun h =>
  h.2.2.2.1 0 0 0 1 ⟨zero_le_one, le_rfl⟩ (by simp [planeArc, planeCircle])

/-- A circle with the leftmost point `(1/4, 1/2)` at the height `1/2`: there it meets the arc. -/
def meetingCircle : ℝ → TangentBundle J₃ M₃ :=
  halfCurve (fun t => 5 / 4 - cos (2 * π * t)) (fun t => 1 / 2 + sin (2 * π * t)) fun _ => 1 / 2

/-- A circle that meets an edge makes no web with it. -/
theorem not_isWebParam_meeting (n : ℕ) :
    ¬ IsWebParam n (fun _ : Fin 1 => meetingCircle) (fun _ : Fin 1 => arc 1 0) := fun h =>
  h.2.2.2.1 0 0 0 (1 / 2) ⟨by norm_num, by norm_num⟩ (by
    norm_num [arc_proj, meetingCircle, halfCurve])

/-! ### A vertex -/

/-- The slope of the `i`-th of `n` edges at the vertex. -/
abbrev slope (n : ℕ) (i : Fin n) : ℝ := (i : ℝ) + 1

/-- The edge from the vertex `(1, 0)` to the wall with the slope `r`. -/
def spoke (r : ℝ) : ℝ → TangentBundle J₃ M₃ :=
  halfCurve (fun t => 1 - t) (fun t => r * t) fun t => r * t

theorem curveVelocity_spoke (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (spoke r) (Icc 0 1) t : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((!₂[-1, r] : EuclideanSpace ℝ (Fin 2)), r) := by
  refine curveVelocity_halfCurve ((uniqueDiffOn_Icc zero_lt_one) t ht) ht ?_ ?_ ?_
    fun u hu => sub_nonneg.2 hu.2
  · exact ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
  · simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt
  · simpa using ((hasDerivAt_id' t).const_mul r).hasDerivWithinAt

theorem endFrame_spoke_eq_iff {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r)
    (x y : Fin k × Bool) :
    (endFrame (fun i => spoke (r i)) y).proj = (endFrame (fun i => spoke (r i)) x).proj ↔
      y = x ∨ (x.2 = false ∧ y.2 = false) := by
  obtain ⟨i, b⟩ := x
  obtain ⟨j, b'⟩ := y
  have h01 : ∀ u v : ℝ, halfPoint 0 u ≠ halfPoint 1 v := fun u v h =>
    zero_ne_one ((point_eq_iff (h := 0) (h' := 0) le_rfl zero_le_one).1 (by rw [h])).1
  have h00 : ∀ u v : ℝ, halfPoint 0 u = halfPoint 0 v ↔ u = v := fun u v =>
    ⟨fun h => ((point_eq_iff (h := 0) (h' := 0) le_rfl le_rfl).1 (by rw [h])).2.1,
      fun h => by rw [h]⟩
  cases b <;> cases b' <;>
    simp [endFrame, endTime, spoke, halfCurve, h01, (h01 _ _).symm, h00, hr.eq_iff]

/-- A source with `k` edges to the wall is a `k`-web when the edges leave in `k` directions. -/
theorem isWebParam_spokes (k : ℕ) :
    IsWebParam k (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) fun i => spoke (slope k i) := by
  have hinj : Function.Injective (slope k) := fun i j h => Fin.ext (by simpa [slope] using h)
  refine ⟨fun i => i.elim0, fun j => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => ?_, fun x _ => ⟨1, one_pos, rfl⟩,
    fun x y hx hy _ h => ?_, fun x hx => ?_⟩
  · exact contMDiffOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
      fun t ht => sub_nonneg.2 ht.2
  · exact continuousOn_halfCurve (by fun_prop) (by fun_prop) (by fun_prop)
  · change LinearIndependent ℝ ![(curveVelocity (spoke (slope k j)) (Icc 0 1) t :
      EuclideanSpace ℝ (Fin 2) × ℝ), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))]
    rw [curveVelocity_spoke _ ht]
    exact independent_vertical fun h => by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  · exact halfPoint_mem_interior (sub_pos.2 ht.2) _
  · obtain ⟨h₁, h₂, -⟩ := (point_eq_iff (sub_nonneg.2 ht.2) (sub_nonneg.2 ht'.2)).1 h
    obtain rfl : t = t' := by linarith
    rcases eq_or_ne t 0 with rfl | h0
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl, halfPoint_mem_interior (by norm_num) _⟩
    · exact Or.inl ⟨hinj (mul_right_cancel₀ h0 h₂), rfl⟩
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    cases b
    · exact absurd (halfPoint_mem_interior (by norm_num [endTime]) _)
        fun h' => notMem_interior_of_boundary hx h'
    · cases b'
      · exact absurd (halfPoint_mem_interior (by norm_num [endTime]) _)
          fun h' => notMem_interior_of_boundary hy h'
      · simp [endFrame, endTime, spoke, halfCurve, hinj.eq_iff] at h
        simp [h]
  · obtain ⟨i, b⟩ := x
    cases b
    · refine ⟨?_, fun y hy => ?_⟩
      · have : {y : Fin k × Bool | (endFrame (fun i => spoke (slope k i)) y).proj =
            (endFrame (fun i => spoke (slope k i)) (i, false)).proj} =
            (fun j => (j, false)) '' univ := by
          ext ⟨j, b⟩
          rw [mem_ofPred_eq, endFrame_spoke_eq_iff _ hinj]
          cases b <;> simp
        rw [this, ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
        simp
      · obtain ⟨j, b'⟩ := y
        rcases (endFrame_spoke_eq_iff _ hinj _ _).1 hy with h | ⟨-, h⟩
        · exact ⟨by rw [h], by rw [h], Or.inl h⟩
        · obtain rfl : b' = false := h
          refine ⟨rfl, ?_, or_iff_not_imp_left.2 fun hne a c _ e => ?_⟩
          · exact congrArg (fun p : M₃ =>
              (⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ : TangentBundle J₃ M₃)) hy
          · have hw : ∀ l : Fin k, endVelocity (fun i => spoke (slope k i)) (l, false) =
                ((!₂[-1, slope k l] : EuclideanSpace ℝ (Fin 2)), slope k l) :=
              fun l => curveVelocity_spoke _ (left_mem_Icc.2 zero_le_one)
            have hf : endFraming (fun i => spoke (slope k i)) (i, false) =
                ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := rfl
            rw [hw, hw, hf] at e
            have e' := congrArg Prod.fst e
            simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at e'
            have e₁ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) e'
            have e₂ := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) e'
            simp at e₁ e₂
            subst e₁
            exact hne (Prod.ext (hinj (by simpa using e₂)) rfl)
    · refine absurd hx (notMem_interior_of_boundary ?_)
      simpa [endFrame, endTime, spoke, halfCurve] using halfPoint_mem_boundary (slope k i)

/-- The source with `n` edges to the wall, all ends in the state `s`. -/
def spokesWeb (n : ℕ) (s : Fin n) : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun i => spoke (slope n i)
  vertices := webVertices fun i => spoke (slope n i)
  states := webStates (fun i => spoke (slope n i)) fun _ _ => s
  exists_param := ⟨_, _, _, _, _, isWebParam_spokes n, rfl, rfl, rfl⟩

/-- Its only vertex is the source. -/
theorem vertices_spokesWeb (n : ℕ) (s : Fin n) :
    (spokesWeb n s).vertices = {(halfPoint 1 0, 0)} := by
  ext p
  constructor
  · rintro ⟨hp, ⟨i, b⟩, rfl⟩
    cases b
    · simp [endFrame, endTime, spoke, halfCurve]
    · refine absurd hp (notMem_interior_of_boundary ?_)
      simpa [endFrame, endTime, spoke, halfCurve] using halfPoint_mem_boundary (slope n i)
  · rintro rfl
    exact ⟨halfPoint_mem_interior one_pos 0, (s, false), by
      simp [endFrame, endTime, spoke, halfCurve]⟩

/-! ### Two walls -/

/-- End points on different walls may have the same height. -/
theorem isWebParam_across (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 →
      ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      fun _ : Fin 1 => acrossCurve := by
  have hbd : ∀ x : Fin 1 × Bool, (endFrame (fun _ : Fin 1 => acrossCurve) x).proj.1 ∈
      (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := fun ⟨j, b⟩ => by
    cases b <;> simp [endFrame, endTime, acrossCurve_ends, boundary_Icc]
  refine ⟨fun i => i.elim0, fun j => ⟨⟨contMDiffOn_acrossCurve, continuousOn_acrossCurve,
    fun t ht => independent_acrossCurve ht⟩, fun t ht => acrossCurve_mem_interior ht⟩,
    fun i => i.elim0, fun i => i.elim0,
    fun j j' t ht t' ht' h => Or.inl ⟨Subsingleton.elim _ _, acrossCurve_injective ht ht' h⟩,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y _ _ hcc _ => ?_,
    fun x hx => absurd (hbd x) (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])⟩
  obtain ⟨i, b⟩ := x
  obtain ⟨i', b'⟩ := y
  obtain rfl := Subsingleton.elim i i'
  cases b <;> cases b' <;> simp only [endFrame, endTime, acrossCurve_ends] at hcc
  · rfl
  · exact absurd hcc connectedComponentIn_boundary_Icc_ne
  · exact absurd hcc connectedComponentIn_boundary_Icc_ne.symm
  · rfl

/-- The segment across, framed upwards at its ends and downwards between them. -/
def flippedCurve : ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  fun t => ⟨(acrossCurve t).proj,
    ((0 : EuclideanSpace ℝ (Fin 1)), if 0 < t ∧ t < 1 then (-1 : ℝ) else 1)⟩

/-- The framing of an edge is continuous up to its ends: it cannot jump upwards there. -/
theorem not_isWebParam_flipped (n : ℕ) :
    ¬ IsWebParam n (Fin.elim0 : Fin 0 →
      ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      fun _ : Fin 1 => flippedCurve := fun h => by
  have hf : ContinuousOn (fun t : ℝ => if 0 < t ∧ t < 1 then (-1 : ℝ) else 1) (Icc 0 1) :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn
          ((contMDiff_equivTangentBundleProd (n := ∞) (I := 𝓡∂ 1) (M := Icc (0 : ℝ) 1)
            (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).continuous.comp_continuousOn (h.2.1 0).1.2.1)))
  obtain ⟨t, -, ht⟩ := isPreconnected_Icc.intermediate_value (a := 1 / 2) (b := 0)
    (by norm_num) (by norm_num) hf (show (0 : ℝ) ∈ _ by norm_num)
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- The segment across has no vertex. -/
theorem vertices_across :
    webVertices (fun _ : Fin 1 => acrossCurve) = (∅ : Set (Icc (0 : ℝ) 1 × ℝ)) := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, ⟨j, b⟩, hx⟩ => ?_
  rw [← compl_compl ((𝓡∂ 1).interior (Icc (0 : ℝ) 1)), ModelWithCorners.compl_interior,
    boundary_Icc] at hp
  cases b <;> simp [endFrame, endTime, acrossCurve_ends] at hx <;> simp [← hx] at hp

/-- The segment across, as a web with the state `s` at both ends. -/
def acrossWeb (n : ℕ) (s : Fin n) : FramedWeb (𝓡∂ 1) (Icc (0 : ℝ) 1) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => acrossCurve)
  vertices := webVertices (fun _ : Fin 1 => acrossCurve)
  states := webStates (fun _ : Fin 1 => acrossCurve) fun _ _ => s
  exists_param := ⟨_, _, _, _, _, isWebParam_across n, rfl, rfl, rfl⟩

/-- A web with an end point is not closed, although another state does not occur in it. -/
theorem not_isClosed_across : ¬ (acrossWeb 2 0).IsClosed := fun h =>
  (eq_empty_iff_forall_notMem.1 (h 0)) ((⊥ : Icc (0 : ℝ) 1), (0 : ℝ))
    ⟨by simp [boundary_Icc], (0, false), by simp [endFrame, endTime, acrossCurve_ends], rfl⟩

/-- The segment with the state `0` is not isotopic to the one with the state `1`. -/
theorem not_isotopic_across : ¬ (acrossWeb 2 0).Isotopic (acrossWeb 2 1) := fun h => by
  have hb : _root_.IsClosed ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) := by
    rw [boundary_Icc]
    exact (toFinite _).isClosed
  have he : (acrossWeb 2 0).states 1 = ∅ :=
    eq_empty_iff_forall_notMem.2 fun p ⟨_, _, _, hs⟩ => zero_ne_one (α := Fin 2) hs
  exact (eq_empty_iff_forall_notMem.1
    ((FramedWeb.Isotopic.states_eq_empty_iff le_rfl hb h 1).1 he)) ((⊥ : Icc (0 : ℝ) 1), (0 : ℝ))
    ⟨by simp [boundary_Icc], (0, false), by simp [endFrame, endTime, acrossCurve_ends], rfl⟩

/-! ### Segments in the plane -/

/-- The segment `t ↦ (t, 0)` in `ℝ × ℝ` with the constant framing `f`. -/
def segment₀ (f : ℝ × ℝ) : ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  fun t => ⟨(t, 0), f⟩

/-- A segment with its ends in the interior is no `2`-web: its ends would be vertices. -/
theorem not_isWebParam_segment :
    ¬ IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ))
      fun _ : Fin 1 => segment₀ (0, 1) := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  have h := (h8 (0, false) BoundarylessManifold.isInteriorPoint).1
  have hset : {y : Fin 1 × Bool | (endFrame (fun _ : Fin 1 => segment₀ (0, 1)) y).proj =
      (endFrame (fun _ : Fin 1 => segment₀ (0, 1)) (0, false)).proj} =
      {((0 : Fin 1), false)} := by
    ext ⟨j, b⟩
    obtain rfl := Subsingleton.elim (0 : Fin 1) j
    cases b <;> simp [endFrame, endTime, segment₀]
  rw [hset, ncard_singleton] at h
  omega

/-- A segment framed along itself is no `1`-web. -/
theorem not_isWebParam_tangent :
    ¬ IsWebParam 1
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ))
      fun _ : Fin 1 => segment₀ (1, 0) := by
  rintro ⟨-, h2, -⟩
  have h := (h2 0).1.2.2 0 ⟨le_rfl, zero_le_one⟩
  let v : ℝ × ℝ := curveVelocity (segment₀ (1, 0)) (Icc 0 1) 0
  have hv : v = ((1 : ℝ), (0 : ℝ)) := by
    change mfderivWithin 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
      (fun t : ℝ => (t, (0 : ℝ))) (Icc 0 1) 0 (1 : ℝ) = _
    have hd := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (0 : ℝ))).hasMFDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    have he := hd.mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt
    exact congrArg (fun L => L (1 : ℝ)) he
  have h' : LinearIndependent ℝ ![v, ((1 : ℝ), (0 : ℝ))] := h
  rw [hv] at h'
  exact one_ne_zero (LinearIndependent.pair_iff.1 h' 1 (-1) (by simp)).1

/-! ### What fails -/

/-- Two ends on one wall must not have the same height. -/
theorem not_isWebParam_level (n : ℕ) :
    ¬ IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃) fun _ : Fin 1 => arc 0 0 := by
  rintro ⟨-, -, -, -, -, -, h7, -⟩
  have hb : ∀ b, (endFrame (fun _ : Fin 1 => arc 0 0) ((0 : Fin 1), b)).proj.1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun b => by
    cases b <;> simpa [endFrame, endTime, arc_proj] using halfPoint_mem_boundary _
  have hc : ∀ p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2),
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p =
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) :=
    fun p hp => isPreconnected_boundary.connectedComponentIn hp
  have := h7 (0, false) (0, true) (hb _) (hb _) (by rw [hc _ (hb _), hc _ (hb _)])
    (by simp [endFrame, endTime, arc_proj])
  simp at this

/-- The framing must not be along the curve. -/
theorem not_isWebParam_vertical (n : ℕ) :
    ¬ IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃)
      fun _ : Fin 1 => halfCurve (fun _ => 1) (fun _ => 0) fun t => t := by
  rintro ⟨-, h2, -⟩
  have h := (h2 0).1.2.2 0 ⟨le_rfl, zero_le_one⟩
  have hv := curveVelocity_halfCurve (x := fun _ => (1 : ℝ)) (y := fun _ => (0 : ℝ))
    (h := fun t => t) ((uniqueDiffOn_Icc zero_lt_one) (0 : ℝ) ⟨le_rfl, zero_le_one⟩)
    ⟨le_rfl, zero_le_one⟩ (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_const _ _ _)
    (hasDerivWithinAt_id _ _) fun _ _ => zero_le_one
  have h' : LinearIndependent ℝ ![((!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)),
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))] := by
    rw [← hv]
    exact h
  refine absurd (LinearIndependent.pair_iff.1 h' 1 (-1) ?_).1 one_ne_zero
  ext i
  · fin_cases i <;> simp
  · simp

/-- The framing points up at an end, not down. -/
theorem not_isWebParam_down (n : ℕ) :
    ¬ IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃)
      fun _ : Fin 1 => fun t => ⟨(arc 1 0 t).proj,
        ((0 : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))⟩ := by
  rintro ⟨-, -, -, -, -, h6, -, -⟩
  obtain ⟨c, hc, h⟩ := h6 (0, false) (by
    simpa [endFrame, endTime, arc_proj] using halfPoint_mem_boundary 0)
  simp [endFraming, endFrame] at h
  linarith

/-- A source with `k` edges is no `n`-web for `n ≠ k`. -/
theorem not_isWebParam_count {n k : ℕ} (hk : 0 < k) (h : n ≠ k) :
    ¬ IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃)
      fun i => spoke (slope k i) := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  obtain ⟨-, -, -, -, -, -, -, g8⟩ := isWebParam_spokes k
  have hx : (endFrame (fun i => spoke (slope k i)) ((⟨0, hk⟩ : Fin k), false)).proj.1 ∈
      (𝓡∂ 2).interior (EuclideanHalfSpace 2) := halfPoint_mem_interior (by norm_num [endTime]) _
  exact h ((h8 _ hx).1.symm.trans (g8 _ hx).1)

/-- Two edges that leave a vertex in the same direction seen along the framing make no web. -/
theorem not_isWebParam_same_direction :
    ¬ IsWebParam 2 (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃)
      fun i : Fin 2 => halfCurve (fun t => 1 - t) (fun _ => 0) fun t => slope 2 i * t := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  have hx := (h8 (0, false) (halfPoint_mem_interior (by norm_num [endTime]) _)).2 (1, false)
    (by simp [endFrame, endTime, halfCurve])
  have hv : ∀ r : ℝ, (curveVelocity (halfCurve (fun t => 1 - t) (fun _ => 0) fun t => r * t)
      (Icc 0 1) 0 : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)), r) := fun r =>
    curveVelocity_halfCurve ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩)
      ⟨le_rfl, zero_le_one⟩ ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt
      (hasDerivWithinAt_const _ _ _)
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul r).hasDerivWithinAt)
      fun u hu => sub_nonneg.2 hu.2
  refine (hx.2.2.resolve_left (by simp)) 1 1 one_pos ?_
  simp only [endVelocity, endTime, hv, endFraming, endFrame, halfCurve]
  ext i
  · fin_cases i <;> simp
  · simp [slope]

/-- A vertex with an edge going in and one going out is no vertex of a web. -/
theorem not_isWebParam_through :
    ¬ IsWebParam 2 (Fin.elim0 : Fin 0 → ℝ → TangentBundle J₃ M₃)
      (Fin.cons (halfCurve (fun t => t) (fun t => 1 - t) fun t => 1 - t)
        fun _ : Fin 1 => spoke 2) := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  have h := (h8 (0, true) (by
    simpa [endFrame, endTime, halfCurve] using halfPoint_mem_interior one_pos 0)).2 (1, false)
      (by
        change (spoke 2 0).proj = _
        simp [endFrame, endTime, spoke, halfCurve])
  exact absurd h.1 (by simp)

/-- Every web over every surface has at each vertex `n` half-edges with one framing `f`, transversal
to their directions, no two of which agree up to a positive factor and a multiple of `f`; every
oriented framed point over the vertex belongs to one of them. -/
theorem vertex_halfEdges {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {n : ℕ} (W : FramedWeb I S n) {p : S × ℝ} (hp : p ∈ W.vertices) :
    ∃ (f : E × ℝ) (D : Fin n → E × ℝ),
      (∀ i, LinearIndependent ℝ ![D i, f] ∧
        (⟨p, D i, f⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames) ∧
      (∀ i j, i ≠ j → ∀ a r : ℝ, 0 < a → D i ≠ a • D j + r • f) ∧
      ∀ z ∈ W.frames, z.1 = p → ∃ i, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        (z.2.1 : E × ℝ) = a • D i ∧ (z.2.2 : E × ℝ) = b • f + c • D i := by
  obtain ⟨nC, nE, c, e, s, hP, hF, hV, -⟩ := W.exists_param
  rw [hV] at hp
  obtain ⟨hp, x, rfl⟩ := hp
  obtain ⟨h₁, h₂, -, h₄, h₅, -, -, h₈⟩ := hP
  obtain ⟨hn, hv⟩ := h₈ x hp
  let T : Set (Fin nE × Bool) := {y | (endFrame e y).proj = (endFrame e x).proj}
  let σ : Fin n ≃ T := ((Finite.equivFinOfCardEq (show Nat.card T = n from hn))).symm
  have ht : ∀ y : Fin nE × Bool, endTime y.2 ∈ Icc (0 : ℝ) 1 := fun y => by
    cases y.2 <;> simp [endTime]
  have hfr : ∀ i, endFraming e (σ i).1 = endFraming e x := fun i =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      (hv _ (σ i).2).2.1
  refine ⟨endFraming e x, fun i => endVelocity e (σ i).1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hfr i]
    exact (h₂ (σ i).1.1).1.2.2 _ (ht _)
  · rw [hF]
    refine Or.inr (mem_iUnion.2 ⟨(σ i).1.1, _, ht (σ i).1, 1, 1, 0, one_pos, one_pos,
      Sigma.ext (σ i).2.symm ?_⟩)
    have key : ∀ v f g : E × ℝ, g = f →
        ((v, f) : (E × ℝ) × E × ℝ) = ((1 : ℝ) • v, (1 : ℝ) • g + (0 : ℝ) • v) :=
      fun v f g h => by simp [h]
    exact heq_of_eq (key (endVelocity e (σ i).1) _ (endFraming e (σ i).1) (hfr i))
  · intro i j hij a r ha h
    obtain ⟨-, hj⟩ := h₈ (σ j).1 (by rw [(σ j).2]; exact hp)
    refine ((hj (σ i).1 ((σ i).2.trans (σ j).2.symm)).2.2.resolve_left
      fun h' => hij (σ.injective (Subtype.ext h'))) a r ha ?_
    rwa [hfr j]
  · rintro z hz hzp
    rw [hF] at hz
    rcases hz with hz | hz
    · obtain ⟨l, t, -, a, b, d, -, -, rfl⟩ := mem_iUnion.1 hz
      exact absurd hzp (h₄ l x.1 t _ (ht x))
    · obtain ⟨j, t, hj, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hz
      have : ∃ y : T, y.1.1 = j ∧ endTime y.1.2 = t := by
        rcases h₅ j x.1 t hj (endTime x.2) (ht x) hzp with ⟨rfl, rfl⟩ | ⟨h0, -, -⟩
        · exact ⟨⟨x, rfl⟩, rfl, rfl⟩
        · rcases h0 with rfl | rfl
          exacts [⟨⟨(j, false), hzp⟩, rfl, rfl⟩, ⟨⟨(j, true), hzp⟩, rfl, rfl⟩]
      obtain ⟨y, rfl, rfl⟩ := this
      refine ⟨σ.symm y, a, b, d, ha, hb, ?_, ?_⟩
      · change _ = a • endVelocity e (σ (σ.symm y)).1
        rw [σ.apply_symm_apply]
        rfl
      · change _ = b • endFraming e x + d • endVelocity e (σ (σ.symm y)).1
        rw [σ.apply_symm_apply, ← show endFraming e y.1 = endFraming e x from
          congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
            (hv _ y.2).2.1]
        rfl

/-- Two edges from one point of the plane to another, one above the other, that leave each of their
ends in one direction seen along the framing: no cyclic order, so no web. -/
theorem not_isWebParam_lens :
    ¬ IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ))
      fun i : Fin 2 => planeArc 0 1 0 ((i : ℝ) + 1) := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  have h := (h8 (0, false) BoundarylessManifold.isInteriorPoint).2 (1, false)
    (by simp [endFrame, endTime, planeArc])
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (h.2.2.resolve_left (by simp)) 1 1 one_pos ?_
  refine (planeArc_deriv (0 : ℂ) 1 0 _ ht).trans
    (Eq.trans ?_ (congrArg (fun v : ℂ × ℝ => (1 : ℝ) • v + (1 : ℝ) • ((0 : ℂ), (1 : ℝ)))
      (planeArc_deriv (0 : ℂ) 1 0 _ ht).symm))
  simp
  norm_num
  rfl

/-- Half-edges at a vertex may be opposite, and the framing there need not be vertical: two edges
from the point `0` of the plane to the point `1`, framed by `(1, 1)`, that leave `0` in opposite
directions make a `2`-web. -/
theorem isWebParam_oppositeArcs :
    IsWebParam 2
        (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ))
        oppositeArcs ∧
      endVelocity oppositeArcs (1, false) = -endVelocity oppositeArcs (0, false) ∧
      endFraming oppositeArcs (0, false) = ((1 : ℂ), (1 : ℝ)) := by
  refine ⟨WebPicture.isWebParam_oppositeArcs, ?_, by rw [endFraming, endFrame_oppositeArcs]⟩
  rw [endVelocity_oppositeArcs, endVelocity_oppositeArcs]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> norm_num [endTime]

/-- Edges are embedded and meet at their ends only: two edges from one point of the plane to
another that cross between them are no web. -/
theorem not_isWebParam_crossing :
    ¬ IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ))
      ![planeArc 0 1 Complex.I 0, planeArc 0 1 ((8 / 3 : ℝ) + Complex.I) 0] := by
  rintro ⟨-, -, -, -, h5, -⟩
  rcases h5 0 1 (3 / 4) ⟨by norm_num, by norm_num⟩ (1 / 4) ⟨by norm_num, by norm_num⟩
    (Prod.ext (Complex.ext (by norm_num [planeArc]) (by norm_num [planeArc]))
      (by norm_num [planeArc])) with ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases h with h | h <;> norm_num at h

/-- A loop through two points of the plane in two edges, the one going where the other comes
from: its points are no vertices, so it is no web. -/
theorem not_isWebParam_loop :
    ¬ IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)) (ℂ × ℝ))
      ![planeArc 0 1 Complex.I 0, planeArc 1 (-1) (-Complex.I) 0] := by
  rintro ⟨-, -, -, -, -, -, -, h8⟩
  exact absurd ((h8 (0, true) BoundarylessManifold.isInteriorPoint).2 (1, false)
    (by simp [endFrame, endTime, planeArc])).1 (by simp)

/-- The velocity at an end, read in the first coordinate, is the derivative of that coordinate. -/
theorem hasDerivWithinAt_coord {F : ℝ → TangentBundle J₃ M₃} {t : ℝ}
    (hF : IsFramedCurve F (Icc 0 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => (F u).proj.1.1 0)
      ((curveVelocity F (Icc 0 1) t : EuclideanSpace ℝ (Fin 2) × ℝ).1 0) (Icc 0 1) t := by
  have h := ((hF.1.mdifferentiableOn (by simp)) t ht).hasMFDerivWithinAt.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend] at h
  simp only [mfld_simps] at h
  exact (((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
    |>.comp_hasFDerivWithinAt t h).hasDerivWithinAt

/-- The two edges through a point, the first coming from the wall and the second going to it. -/
def throughEdges : Fin 2 → ℝ → TangentBundle J₃ M₃ :=
  Fin.cons (halfCurve (fun t => t) (fun t => 1 - t) fun t => 1 - t) fun _ : Fin 1 => spoke 2

/-- Sinks and sources only: the point between an edge going in and an edge going out is no vertex
of any web with these oriented framed points, however parametrised. -/
theorem notMem_vertices_through (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2)
    (hW : W.frames = webFrames (Fin.elim0 : Fin 0 → _) throughEdges) :
    (halfPoint 1 0, (0 : ℝ)) ∉ W.vertices := fun hp => by
  obtain ⟨nC, nE, c, e, s, hP, hF, hV, -⟩ := W.exists_param
  have hA : ∀ t ∈ Icc (0 : ℝ) 1,
      (curveVelocity (halfCurve (fun t => t) (fun t => 1 - t) fun t => 1 - t) (Icc 0 1) t :
        EuclideanSpace ℝ (Fin 2) × ℝ) = ((!₂[1, -1] : EuclideanSpace ℝ (Fin 2)), -1) := fun t ht =>
    curveVelocity_halfCurve ((uniqueDiffOn_Icc zero_lt_one) t ht) ht
      (hasDerivAt_id' t).hasDerivWithinAt ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
      ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt fun u hu => hu.1
  have hz : ∀ z ∈ W.frames, z.1.1.1 0 ≤ 1 ∧ ∃ a : ℝ, 0 < a ∧
      ((z.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) =
          a • ((!₂[1, -1] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ)) ∨
        (z.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ) =
          a • ((!₂[-1, 2] : EuclideanSpace ℝ (Fin 2)), (2 : ℝ))) := fun z hz => by
    rw [hW] at hz
    rcases hz with hz | hz
    · exact (mem_iUnion.1 hz).choose.elim0
    obtain ⟨i, t, ht, a, b, d, ha, -, rfl⟩ := mem_iUnion.1 hz
    fin_cases i
    · refine ⟨?_, a, ha, Or.inl (congrArg (a • ·) (hA t ht))⟩
      show (halfPoint t (1 - t)).1 0 ≤ 1
      rw [coe_halfPoint ht.1]
      simpa using ht.2
    · refine ⟨?_, a, ha, Or.inr (congrArg (a • ·) (curveVelocity_spoke 2 ht))⟩
      show (halfPoint (1 - t) (2 * t)).1 0 ≤ 1
      rw [coe_halfPoint (sub_nonneg.2 ht.2)]
      simpa using ht.1
  obtain ⟨hint, x, hx⟩ := hV ▸ hp
  obtain ⟨-, h₂, -, -, -, -, -, h₈⟩ := hP
  obtain ⟨hn, hv⟩ := h₈ x (hx ▸ hint)
  obtain ⟨y, hy, hne⟩ := exists_ne_of_one_lt_ncard (hn ▸ one_lt_two) x
  obtain ⟨hyb, -, hdir⟩ := hv y hy
  have htb : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hclass : ∀ z : Fin nE × Bool, (endFrame e z).proj = (halfPoint 1 0, 0) →
      ∃ a : ℝ, 0 < a ∧ endVelocity e z =
        a • (bif z.2 then ((!₂[1, -1] : EuclideanSpace ℝ (Fin 2)), (-1 : ℝ))
          else ((!₂[-1, 2] : EuclideanSpace ℝ (Fin 2)), (2 : ℝ))) := fun z hzp => by
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (⟨(e z.1 u).proj,
        (1 : ℝ) • curveVelocity (e z.1) (Icc 0 1) u,
        (1 : ℝ) • (e z.1 u).2 + (0 : ℝ) • curveVelocity (e z.1) (Icc 0 1) u⟩ :
          TangentPair J₃ M₃) ∈ W.frames := fun u hu =>
      hF ▸ Or.inr (mem_iUnion.2 ⟨z.1, u, hu, 1, 1, 0, one_pos, one_pos, rfl⟩)
    have hd := hasDerivWithinAt_coord (h₂ z.1).1 (htb z.2)
    have hle : ∀ u ∈ Icc (0 : ℝ) 1,
        (e z.1 u).proj.1.1 0 ≤ (e z.1 (endTime z.2)).proj.1.1 0 := fun u hu => by
      refine (hz _ (hmem u hu)).1.trans_eq ?_
      change (1 : ℝ) = (endFrame e z).proj.1.1 0
      rw [hzp, coe_halfPoint zero_le_one]
      simp
    obtain ⟨-, a, ha, ha'⟩ := hz _ (hmem _ (htb z.2))
    have hmax : IsLocalMaxOn (fun u => (e z.1 u).proj.1.1 0) (Icc 0 1) (endTime z.2) :=
      Filter.eventually_of_mem self_mem_nhdsWithin hle
    have hsign : (endVelocity e z).1 0 * (if z.2 then -1 else 1) ≤ 0 := by
      have hu : (if z.2 then (-1 : ℝ) else 1) ∈ posTangentConeAt (Icc (0 : ℝ) 1) (endTime z.2) :=
        mem_posTangentConeAt_of_segment_subset (by
          obtain ⟨j, b⟩ := z
          cases b <;> simp [endTime, segment_eq_uIcc])
      have := hmax.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hu
      simpa [mul_comm, endVelocity] using this
    refine ⟨a, ha, ?_⟩
    obtain ⟨j, b⟩ := z
    change (1 : ℝ) • endVelocity e (j, b) = _ ∨ (1 : ℝ) • endVelocity e (j, b) = _ at ha'
    rw [one_smul] at ha'
    rcases ha' with h | h <;> cases b <;> rw [h] at hsign ⊢ <;> simp at hsign ⊢ <;> linarith
  obtain ⟨a, ha, hxa⟩ := hclass x hx
  obtain ⟨a', ha', hya⟩ := hclass y (hy.trans hx)
  refine (hdir.resolve_left hne) (a' / a) 0 (div_pos ha' ha) ?_
  rw [hya, hxa, hyb, zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ ha.ne']

/-! ### Isotopy -/

/-- Moving the arc up gives an isotopic web. -/
theorem isotopic_arcWeb (n : ℕ) (c : ℝ) (s s' : Fin n) :
    (arcWeb n 0 s s').Isotopic (arcWeb n c s s') := by
  refine Relation.EqvGen.rel _ _ ⟨0, 1, fun _ => Fin.elim0, fun u _ => arc 1 (c * u),
    fun _ b => bif b then s' else s, fun i => i.elim0, fun j => ⟨?_, ?_⟩,
    fun u _ => isWebParam_arc n one_ne_zero _, ?_⟩
  · refine ContMDiffOn.prodMk ?_ ?_
    · have h₁ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => halfPoint (t - t ^ 2) t) (Icc 0 1) :=
        contMDiff_fst.comp_contMDiffOn (contMDiffOn_halfCurve (x := fun t => t - t ^ 2)
          (y := fun t => t) (h := fun t => t) (s := Icc (0 : ℝ) 1) (by fun_prop) (by fun_prop)
          (by fun_prop) fun t => arc_x_nonneg)
      exact h₁.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    · exact (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => c * p.1 + 1 * p.2).contMDiff.contMDiffOn
  · intro p _
    rw [FiberBundle.continuousWithinAt_totalSpace]
    refine ⟨ContinuousWithinAt.prodMk ?_ (by fun_prop), ?_⟩
    · have hc : Continuous fun q : ℝ × ℝ =>
          (!₂[q.2 - q.2 ^ 2, q.2] : EuclideanSpace ℝ (Fin 2)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
      exact ((𝓡∂ 2).continuous_symm.comp hc).continuousWithinAt
    · exact (continuousWithinAt_const (b := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))).congr
        (fun q _ => trivialization_halfPlane _ _) (trivialization_halfPlane _ _)
  · simp only [mul_zero, mul_one]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0 })

theorem isClosed_boundary_halfPlane :
    _root_.IsClosed ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) := by
  rw [show (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {p | p.1 0 = 0} from
    Set.ext mem_boundary_halfPlane]
  exact isClosed_eq ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
    continuous_const

/-- States are kept: the arc with the states `0, 0` is not isotopic to the one with `1, 1`. -/
theorem not_isotopic_of_states :
    ¬ (arcWeb 2 0 0 0).Isotopic (arcWeb 2 0 1 1) := fun h => by
  have h0 := (states_arcWeb 2 0 1 1).1
  have he : (arcWeb 2 0 0 0).states 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨-, ⟨j, b⟩, -, hs⟩
    cases b <;> exact absurd hs (zero_ne_one (α := Fin 2))
  exact (eq_empty_iff_forall_notMem.1
    ((FramedWeb.Isotopic.states_eq_empty_iff le_rfl isClosed_boundary_halfPlane h 1).1 he)) _ h0

/-- The arc whose head is below its tail, with the state `0` at the tail and `1` at the head. -/
def loweredArcWeb : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => arc (-1) 0)
  vertices := webVertices (fun _ : Fin 1 => arc (-1) 0)
  states := webStates (fun _ : Fin 1 => arc (-1) 0) fun _ b => bif b then 1 else 0
  exists_param := ⟨_, _, _, _, _, isWebParam_arc 2 (by norm_num) 0, rfl, rfl, rfl⟩

/-- An isotopy keeps the height order on a wall. -/
theorem not_isotopic_of_height : ¬ (arcWeb 2 0 0 1).Isotopic loweredArcWeb := fun h => by
  have hbelow : (arcWeb 2 0 0 1).StatesBelow 0 1 := by
    rintro p ⟨-, ⟨i, b⟩, rfl, hi⟩ q ⟨-, ⟨j, b'⟩, rfl, hj⟩ -
    cases b <;> cases b' <;> simp [endFrame, endTime, arc_proj] at hi hj ⊢
  have hcc : ∀ p q, p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      q ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) →
      connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) p =
        connectedComponentIn ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) q := fun p q hp hq => by
    rw [isPreconnected_boundary.connectedComponentIn hp,
      isPreconnected_boundary.connectedComponentIn hq]
  have := (FramedWeb.Isotopic.statesBelow_iff le_rfl isClosed_boundary_halfPlane h
    (by decide : (0 : Fin 2) ≠ 1)).1 hbelow (halfPoint 0 0, 0)
    ⟨halfPoint_mem_boundary 0, (0, false), by simp [endFrame, endTime, arc_proj], rfl⟩
    (halfPoint 0 1, -1)
    ⟨halfPoint_mem_boundary 1, (0, true), by simp [endFrame, endTime, arc_proj], rfl⟩
    (hcc _ _ (halfPoint_mem_boundary 0) (halfPoint_mem_boundary 1))
  linarith [show (0 : ℝ) < -1 from this]

/-- The empty web is isotopic only to itself, so the circle is not isotopic to it. -/
theorem empty_isotopic_iff (n : ℕ) (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) :
    ((∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n).Isotopic W ↔ W = ∅) ∧
      ¬ (circleWeb n).Isotopic ∅ :=
  ⟨⟨fun h => h.eq_empty_iff.1 rfl, fun h => h ▸ Relation.EqvGen.refl _⟩,
    fun h => circleWeb_ne_empty n (h.eq_empty_iff.2 rfl)⟩

/-- The radially framed circle is a web of the thickened line. -/
theorem isWebParam_lineCircle (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    IsWebParam n (fun _ : Fin 1 => lineCircle r)
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle lineModel (ℝ × ℝ)) := by
  refine ⟨fun _ => ⟨⟨(lineCircle_smooth r).1.contMDiffOn, (lineCircle_smooth r).2.continuousOn,
      fun t _ => ?_⟩, lineCircle_periodic r, fun t => BoundarylessManifold.isInteriorPoint⟩,
    fun j => j.elim0, fun i i' t t' h => ⟨Subsingleton.elim _ _, lineCircle_injective r h⟩,
    fun i j => j.elim0, fun j => j.elim0, fun x => x.1.elim0, fun x => x.1.elim0,
    fun x => x.1.elim0⟩
  have hv : (curveVelocity (lineCircle r) univ t : ℝ × ℝ) =
      (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) := by
    simp only [curveVelocity, mfderivWithin_univ]
    exact lineCircle_deriv r t
  change LinearIndependent ℝ ![(curveVelocity (lineCircle r) univ t : ℝ × ℝ),
    (r * cos (2 * π * t), r * sin (2 * π * t))]
  rw [hv]
  exact lineCircle_independent hr t

/-- The circle of the thickened line with the framing `r` times the outward radius. -/
def lineCircleWeb (n : ℕ) (r : ℝ) (hr : r ≠ 0) : FramedWeb 𝓘(ℝ, ℝ) ℝ n where
  frames := webFrames (fun _ : Fin 1 => lineCircle r)
    (Fin.elim0 : Fin 0 → ℝ → TangentBundle lineModel (ℝ × ℝ))
  vertices := ∅
  states := fun _ => ∅
  exists_param := ⟨_, _, _, _, fun j => j.elim0, isWebParam_lineCircle n hr, rfl,
    (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm,
    funext fun _ => (eq_empty_iff_forall_notMem.2 fun _ hp => hp.2.choose.1.elim0).symm⟩

/-- An isotopy moves the framing continuously: the circle framed inwards is not isotopic to the same
circle framed outwards. -/
theorem not_isotopic_framing (n : ℕ) :
    ¬ (lineCircleWeb n (-1) (neg_ne_zero.2 one_ne_zero)).Isotopic
      (lineCircleWeb n 1 one_ne_zero) := fun h => by
  have hv : ∀ r : ℝ, (curveVelocity (lineCircle r) univ 0 : ℝ × ℝ) =
      (-(2 * π) * sin (2 * π * 0), 2 * π * cos (2 * π * 0)) := fun r => by
    simp only [curveVelocity, mfderivWithin_univ]
    exact lineCircle_deriv r 0
  have hin : (lineCircleWeb n (-1) (neg_ne_zero.2 one_ne_zero)).IsLeftFramed := by
    refine ⟨rfl, fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨_, t, -, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hx
      have hvt : (curveVelocity (lineCircle (-1)) univ t : ℝ × ℝ) =
          (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) := by
        simp only [curveVelocity, mfderivWithin_univ]
        exact lineCircle_deriv _ t
      have key : ∀ v : ℝ × ℝ, v = (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) →
          0 < (a • v).1 * (b • ((-1) * cos (2 * π * t), (-1) * sin (2 * π * t)) + d • v).2 -
            (a • v).2 * (b • ((-1) * cos (2 * π * t), (-1) * sin (2 * π * t)) + d • v).1 := by
        rintro v rfl
        have hp := mul_pos (mul_pos ha hb) (mul_pos two_pos pi_pos)
        have hsc := sin_sq_add_cos_sq (2 * π * t)
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        linear_combination hp - a * b * (2 * π) * hsc
      exact key _ hvt
    · exact (mem_iUnion.1 hx).choose.elim0
  have h₀ := (((FramedWeb.Isotopic.isLeftFramed_iff h).1 hin).2 _
    (Or.inl (mem_iUnion.2 ⟨0, 0, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩)))
  have key : ∀ v : ℝ × ℝ, v = (-(2 * π) * sin (2 * π * 0), 2 * π * cos (2 * π * 0)) →
      ¬ 0 < ((1 : ℝ) • v).1 *
          ((1 : ℝ) • ((1 : ℝ) * cos (2 * π * 0), (1 : ℝ) * sin (2 * π * 0)) + (0 : ℝ) • v).2 -
        ((1 : ℝ) • v).2 *
          ((1 : ℝ) • ((1 : ℝ) * cos (2 * π * 0), (1 : ℝ) * sin (2 * π * 0)) + (0 : ℝ) • v).1 := by
    rintro v rfl
    simp [pi_pos.le]
  exact key _ (hv 1) h₀

/-- An isotopy moves the framings of edges continuously as well: the segment of the thickened line
framed upwards is not isotopic to the same segment framed downwards. -/
theorem not_isotopic_edgeFraming :
    ¬ (lineSegmentWeb one_ne_zero).Isotopic (lineSegmentWeb (neg_ne_zero.2 one_ne_zero)) :=
  not_isotopic_lineSegmentWeb

/-- In the thickened line an isotopy keeps the side of the curves on which the framing lies. -/
theorem forall_frames_pos_iff {n : ℕ} {W W' : FramedWeb 𝓘(ℝ, ℝ) ℝ n} (h : W.Isotopic W') :
    (∀ x ∈ W.frames, 0 < pairDet x) ↔ ∀ x ∈ W'.frames, 0 < pairDet x :=
  h.isLeftEverywhere_iff

end Skein.SLnWebSanity

end
