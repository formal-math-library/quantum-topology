/-
Tests for framed curves at one time and on a set of times.
-/
import Canon.Published2.FramedCurve.Band
import Canon.Export.Skein.NormalField
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Tests for framed curves

* On an open set of times the condition is the pointwise one; on the whole line it is the
  library's `Export.IsNormalField`; it is local, and it passes from the times of a closed interval
  to the interval.
* In a vector space: the curve and the field are smooth, and the velocity and the vector are
  independent.
* The circle with a vertical framing, twisted or not, is framed; a half circle is a framed arc; a
  tangent framing, a constant curve, a cusp and a corner are not framed, each at the time in
  question only; a corner at an end of an interval does no harm.
-/

namespace Published2.FramedCurveSanity

open scoped Manifold ContDiff Topology
open Set Real Published2.FramedCurve

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ν ν' : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ}

/-- On an open set of times a framed curve is one that is framed at each of them. -/
theorem isFramedOn_iff_of_isOpen (hs : IsOpen s) :
    IsFramedOn I ν s ↔ ∀ t ∈ s, IsFramedAt I ν t := by
  have h : ∀ t ∈ s, mfderivWithin 𝓘(ℝ) I (fun r ↦ (ν r).proj) s t =
      mfderiv 𝓘(ℝ) I (fun r ↦ (ν r).proj) t := fun t ht ↦ mfderivWithin_of_isOpen hs ht
  constructor
  · rintro ⟨h1, h2⟩ t ht
    refine ⟨h1.contMDiffAt (hs.mem_nhds ht), ?_⟩
    rw [← h t ht]
    exact h2 t ht
  · intro h1
    refine ⟨fun t ht ↦ (h1 t ht).1.contMDiffWithinAt, fun t ht ↦ ?_⟩
    rw [h t ht]
    exact (h1 t ht).2

/-- On the whole line. -/
theorem isFramedOn_univ_iff : IsFramedOn I ν univ ↔ ∀ t, IsFramedAt I ν t := by
  simp [isFramedOn_iff_of_isOpen isOpen_univ]

/-- **The library's normal fields** along a curve are the curves of tangent vectors over it that
are framed at every time. -/
theorem isNormalField_iff {c : ℝ → M} :
    Export.IsNormalField I c ν ↔ (∀ t, (ν t).proj = c t) ∧ ∀ t, IsFramedAt I ν t := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain rfl : (fun t ↦ (ν t).proj) = c := funext h2
    exact ⟨fun _ ↦ rfl, fun t ↦ ⟨h1 t, h3 t⟩⟩
  · rintro ⟨h1, h2⟩
    obtain rfl : (fun t ↦ (ν t).proj) = c := funext h1
    exact ⟨fun t ↦ (h2 t).1, fun _ ↦ rfl, fun t ↦ (h2 t).2⟩

/-- The condition at the time `t` depends on the curve near `t` only. -/
theorem IsFramedAt.congr (h : IsFramedAt I ν t) (e : ν' =ᶠ[𝓝 t] ν) : IsFramedAt I ν' t := by
  refine ⟨h.1.congr_of_eventuallyEq e, ?_⟩
  have h1 : (fun r ↦ (ν' r).proj) =ᶠ[𝓝 t] fun r ↦ (ν r).proj :=
    e.mono fun r hr ↦ congrArg Bundle.TotalSpace.proj hr
  have h2 : ((ν' t).2 : E) = (ν t).2 := by rw [e.self_of_nhds]
  have h3 : (mfderiv 𝓘(ℝ) I (fun r ↦ (ν' r).proj) t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ) I (fun r ↦ (ν r).proj) t (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1.mfderiv_eq
  rw [h2, h3]
  exact h.2

/-- A framed curve is smooth at the time in question, and immersed there. -/
theorem IsFramedAt.immersed (h : IsFramedAt I ν t) :
    ContMDiffAt 𝓘(ℝ) I ∞ (fun r ↦ (ν r).proj) t ∧
      (mfderiv 𝓘(ℝ) I (fun r ↦ (ν r).proj) t (1 : ℝ) : E) ≠ 0 ∧ ((ν t).2 : E) ≠ 0 :=
  ⟨(Bundle.contMDiff_proj (TangentSpace I)).contMDiffAt.comp t h.1, h.2.ne_zero 0, h.2.ne_zero 1⟩

/-- A curve that is framed at all times of a closed interval is framed on the interval. -/
theorem isFramedOn_Icc {a b : ℝ} (hab : a < b) (h : ∀ t ∈ Icc a b, IsFramedAt I ν t) :
    IsFramedOn I ν (Icc a b) := by
  refine ⟨fun t ht ↦ (h t ht).1.contMDiffWithinAt, fun t ht ↦ ?_⟩
  rw [mfderivWithin_eq_mfderiv
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hab t ht))
    ((IsFramedAt.immersed (h t ht)).1.mdifferentiableAt (by simp))]
  exact (h t ht).2

end General

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c v : ℝ → V} {s : Set ℝ} {t : ℝ}

/-- The curve `c` in a vector space with the vector `v t` at the point `c t`. -/
def field (c v : ℝ → V) (t : ℝ) : TangentBundle 𝓘(ℝ, V) V := ⟨c t, v t⟩

/-- **In a vector space**, at one time. -/
theorem isFramedAt_field_iff :
    IsFramedAt 𝓘(ℝ, V) (field c v) t ↔
      ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ v t ∧ LinearIndependent ℝ ![deriv c t, v t] := by
  have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, V).tangent ∞ (field c v) t ↔
      ContDiffAt ℝ ∞ c t ∧ ContDiffAt ℝ ∞ v t := by
    rw [Bundle.contMDiffAt_totalSpace]
    simp only [field, TangentSpace, trivializationAt_model_space_apply, contMDiffAt_iff_contDiffAt]
  have hd : (mfderiv 𝓘(ℝ) 𝓘(ℝ, V) c t (1 : ℝ) : V) = deriv c t := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [IsFramedAt, h, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [← hd]; rfl

/-- **In a vector space**, on a set of times. -/
theorem isFramedOn_field_iff :
    IsFramedOn 𝓘(ℝ, V) (field c v) s ↔ ContDiffOn ℝ ∞ c s ∧ ContDiffOn ℝ ∞ v s ∧
      ∀ t ∈ s, LinearIndependent ℝ ![derivWithin c s t, v t] := by
  have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, V).tangent ∞ (field c v) s ↔
      ContDiffOn ℝ ∞ c s ∧ ContDiffOn ℝ ∞ v s := by
    simp only [ContMDiffOn, ContDiffOn, ← forall₂_and]
    refine forall₂_congr fun t _ ↦ ?_
    rw [Bundle.contMDiffWithinAt_totalSpace]
    simp only [field, TangentSpace, trivializationAt_model_space_apply,
      contMDiffWithinAt_iff_contDiffWithinAt]
  have hd : ∀ t, (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, V) c s t (1 : ℝ) : V) = derivWithin c s t := fun t ↦ by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [IsFramedOn, h, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ by
    rw [← hd]; rfl

end VectorSpace

section Examples

/-- The plane curve `(f, g)` in the horizontal plane of three-space, with the vertical vector at
each of its points. -/
noncomputable def vertical (f g : ℝ → ℝ) : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  field (fun t ↦ (f t, g t, 0)) fun _ ↦ (0, 0, 1)

/-- The velocity of a plane curve in three-space. -/
theorem hasDerivAt_plane {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) :
    HasDerivAt (fun r ↦ ((f r, g r, 0) : ℝ × ℝ × ℝ)) (a, b, 0) t :=
  HasDerivAt.prodMk hf (HasDerivAt.prodMk hg (hasDerivAt_const t 0))

/-- A horizontal vector and the vertical one are independent when the first is not zero. -/
theorem linearIndependent_vertical {a b : ℝ} :
    LinearIndependent ℝ ![((a, b, 0) : ℝ × ℝ × ℝ), (0, 0, 1)] ↔ (a, b) ≠ (0, 0) := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact one_ne_zero (h 1 0 (by simp)).1
  · intro h x y hxy
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk_eq_zero, mul_eq_zero] at hxy
    refine ⟨?_, hxy.2.2⟩
    by_contra hx
    exact h (Prod.ext (hxy.1.resolve_left hx) (hxy.2.1.resolve_left hx))

/-- A plane curve with the vertical framing is framed exactly where it is smooth and immersed. -/
theorem isFramedAt_vertical {f g : ℝ → ℝ} {t : ℝ} : IsFramedAt 𝓘(ℝ, ℝ × ℝ × ℝ) (vertical f g) t ↔
    ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t ∧ (deriv f t, deriv g t) ≠ (0, 0) := by
  have h : ContDiffAt ℝ ∞ (fun r ↦ (f r, g r, (0 : ℝ))) t ↔
      ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t :=
    ⟨fun h ↦ ⟨h.fst, h.snd.fst⟩, fun h ↦ h.1.prodMk (h.2.prodMk contDiffAt_const)⟩
  rw [vertical, isFramedAt_field_iff, h, and_assoc]
  refine and_congr_right fun hf ↦ and_congr_right fun hg ↦ ?_
  rw [(hasDerivAt_plane (hf.differentiableAt (by simp)).hasDerivAt
    (hg.differentiableAt (by simp)).hasDerivAt).deriv, linearIndependent_vertical]
  exact and_iff_right contDiffAt_const

/-- **The circle** with the vertical framing is framed at every time. -/
theorem isFramedAt_circle (t : ℝ) : IsFramedAt 𝓘(ℝ, ℝ × ℝ × ℝ) (vertical cos sin) t := by
  refine isFramedAt_vertical.2 ⟨contDiff_cos.contDiffAt, contDiff_sin.contDiffAt, fun h ↦ ?_⟩
  have h1 := (Prod.mk.inj h).1
  have h2 := (Prod.mk.inj h).2
  simp only [Real.deriv_cos, Real.deriv_sin, neg_eq_zero] at h1 h2
  simpa [h1, h2] using sin_sq_add_cos_sq t

/-- **A half circle** is a framed arc. -/
theorem isFramedOn_halfCircle :
    IsFramedOn 𝓘(ℝ, ℝ × ℝ × ℝ) (vertical cos sin) (Icc 0 π) :=
  isFramedOn_Icc pi_pos fun t _ ↦ isFramedAt_circle t

/-- The circle whose framing turns `k` times around it. -/
noncomputable def twisted (k : ℕ) : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  field (fun t ↦ (cos t, sin t, 0)) fun t ↦
    (sin (k * t) * cos t, sin (k * t) * sin t, cos (k * t))

/-- **Twisted framings** of the circle are framings too. -/
theorem isFramedAt_twisted (k : ℕ) (t : ℝ) : IsFramedAt 𝓘(ℝ, ℝ × ℝ × ℝ) (twisted k) t := by
  refine isFramedAt_field_iff.2 ⟨ContDiff.contDiffAt (by fun_prop), ContDiff.contDiffAt
    (by fun_prop), ?_⟩
  rw [(hasDerivAt_plane (hasDerivAt_cos t) (hasDerivAt_sin t)).deriv, LinearIndependent.pair_iff]
  intro a b h
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have ha : a = 0 := by
    linear_combination (-sin t) * h1 + cos t * h2 - a * sin_sq_add_cos_sq t
  have hb : b * sin (k * t) = 0 := by
    linear_combination cos t * h1 + sin t * h2 - b * sin (k * t) * sin_sq_add_cos_sq t
  refine ⟨ha, ?_⟩
  linear_combination sin (k * t) * hb + cos (k * t) * h3 - b * sin_sq_add_cos_sq (k * t)

/-- The velocity, or any multiple of it, frames no curve. -/
theorem not_isFramedAt_tangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ → V)
    (a : ℝ → ℝ) (t : ℝ) : ¬ IsFramedAt 𝓘(ℝ, V) (field c fun r ↦ a r • deriv c r) t := fun h ↦ by
  simpa using LinearIndependent.pair_iff.1 (isFramedAt_field_iff.1 h).2.2 (a t) (-1) (by simp)

/-- **A cusp** is framed everywhere except at the cusp. -/
theorem isFramedAt_cusp {t : ℝ} :
    IsFramedAt 𝓘(ℝ, ℝ × ℝ × ℝ) (vertical (fun t ↦ t ^ 2) fun t ↦ t ^ 3) t ↔ t ≠ 0 := by
  rw [isFramedAt_vertical]
  refine ⟨fun h h0 ↦ h.2.2 (by simp [h0]), fun h ↦ ⟨ContDiff.contDiffAt (by fun_prop),
    ContDiff.contDiffAt (by fun_prop), fun h0 ↦ h ?_⟩⟩
  simpa using (Prod.mk.inj h0).1

/-- **A corner** is framed everywhere except at the corner. -/
theorem isFramedAt_corner {t : ℝ} :
    IsFramedAt 𝓘(ℝ, ℝ × ℝ × ℝ) (vertical id fun t ↦ |t|) t ↔ t ≠ 0 := by
  rw [isFramedAt_vertical]
  constructor
  · rintro ⟨-, h, -⟩ rfl
    exact not_differentiableAt_abs_zero (h.differentiableAt (by simp))
  · exact fun h ↦ ⟨contDiff_id.contDiffAt, contDiffAt_abs h, by simp⟩

/-- The line is not framed by its own velocity. -/
theorem line_tangent :
    ¬ IsFramedAt 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (fun r ↦ ⟨(r, 0), (1 : ℝ), (0 : ℝ)⟩) 0 := fun h ↦ by
  have h1 := (isFramedAt_field_iff (c := fun r : ℝ ↦ (r, (0 : ℝ))) (v := fun _ ↦ (1, 0))).1 h
  have h2 : deriv (fun r : ℝ ↦ (r, (0 : ℝ))) 0 = (1, 0) :=
    (HasDerivAt.prodMk (hasDerivAt_id' 0) (hasDerivAt_const 0 0)).deriv
  rw [h2] at h1
  simpa using LinearIndependent.pair_iff.1 h1.2.2 1 (-1) (by simp)

/-- The line is not framed, at the time `0`, by a vector that jumps there from one side of the line
to the other. -/
theorem line_jump :
    ¬ IsFramedAt 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ)
      (fun r ↦ ⟨(r, 0), (0 : ℝ), if r < 0 then (-1 : ℝ) else 1⟩) 0 := fun h ↦ by
  have h1 := (isFramedAt_field_iff (c := fun r : ℝ ↦ (r, (0 : ℝ)))
    (v := fun r ↦ (0, if r < 0 then (-1 : ℝ) else 1))).1 h
  have h2 : Filter.Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 (if (0 : ℝ) < 0 then -1 else 1)) :=
    (h1.2.1.snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ if_pos hx)
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at h3

/-- A vector whose length has a corner at the time `0` does not frame the line there, although it
varies continuously. -/
theorem line_corner :
    ¬ IsFramedAt 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (fun r ↦ ⟨(r, 0), (0 : ℝ), 1 + |r|⟩) 0 := fun h ↦ by
  have h1 := (isFramedAt_field_iff (c := fun r : ℝ ↦ (r, (0 : ℝ)))
    (v := fun r ↦ (0, 1 + |r|))).1 h
  have h2 := (h1.2.1.snd.differentiableAt (by simp)).const_add (-1)
  simp only [neg_add_cancel_left] at h2
  exact not_differentiableAt_abs_zero h2

/-- The graph of the absolute value, framed upwards, is a framed arc on `[0, 1]`, although it has a
corner at the time `0`. -/
theorem corner_at_end :
    IsFramedOn 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (fun r ↦ ⟨(r, |r|), (0 : ℝ), (1 : ℝ)⟩) (Icc 0 1) := by
  have e : EqOn (fun t : ℝ ↦ (t, |t|)) (fun t ↦ (t, t)) (Icc 0 1) :=
    fun t ht ↦ by simp [abs_of_nonneg ht.1]
  refine (isFramedOn_field_iff (c := fun r : ℝ ↦ (r, |r|)) (v := fun _ ↦ (0, 1))).2
    ⟨(ContDiff.contDiffOn (by fun_prop)).congr e, contDiffOn_const, fun t ht ↦ ?_⟩
  rw [derivWithin_congr e (e ht), (HasDerivAt.prodMk (hasDerivAt_id' t)
    (hasDerivAt_id' t)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht),
    LinearIndependent.pair_iff]
  intro a b hab
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
    Prod.mk_eq_zero] at hab
  exact ⟨hab.1, by simpa [hab.1] using hab.2⟩

/-- On an interval around its corner that graph is no framed arc. -/
theorem corner_inside :
    ¬ IsFramedOn 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (fun r ↦ ⟨(r, |r|), (0 : ℝ), (1 : ℝ)⟩)
      (Icc (-1) 1) := fun h ↦ by
  have h1 := ((isFramedOn_field_iff (c := fun r : ℝ ↦ (r, |r|)) (v := fun _ ↦ (0, 1))).1
    h).1.contDiffAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
  exact not_differentiableAt_abs_zero (h1.snd.differentiableAt (by simp))

/-- No curve is framed on a single time, where it has no velocity. -/
theorem not_isFramedOn_singleton {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c v : ℝ → V) (t : ℝ) : ¬ IsFramedOn 𝓘(ℝ, V) (field c v) {t} := fun h ↦
  ((isFramedOn_field_iff.1 h).2.2 t rfl).ne_zero 0
    (derivWithin_zero_of_not_accPt fun h0 ↦ by
      obtain ⟨y, hy, hyt⟩ := accPt_iff_nhds.1 h0 univ Filter.univ_mem
      exact hyt hy.2)

end Examples

end Published2.FramedCurveSanity
