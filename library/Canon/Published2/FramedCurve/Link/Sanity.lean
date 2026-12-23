/-
Tests for framed links over a set of parameters.
-/
import Canon.Knot.Framed
import Canon.Published2.FramedCurve.Band.Sanity
import Canon.Published2.FramedCurve.Link
import Canon.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tests for framed links over a set of parameters

* Over all parameters, in a vector space, these are the library's framed links `Knot.FramedLink`; in
  any manifold, the middle lines of the bands of a `Skein.FramedLink` are an example.
* The condition passes to smaller sets; over an interval of times of one curve, shorter than the
  period, it describes an embedded framed arc.
* A figure eight with vertical framing is a framed link away from its double point, but not over all
  parameters; two copies of a circle are no framed link, and neither is a circle framed by its
  velocity.
-/

namespace Published2.FramedCurveLinkSanity

open scoped Manifold ContDiff
open Set Real Published2.FramedCurve Published2.FramedCurveSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} {T : ℝ} {ν : ι → ℝ → TangentBundle I M} {K K' : Set (ι × ℝ)}

/-- The condition passes to smaller sets of parameters. -/
theorem mono (h : IsFramedLinkOn I T ν K') (hK : K ⊆ K') : IsFramedLinkOn I T ν K :=
  ⟨h.1, fun p hp ↦ h.2.1 p (hK hp), fun p hp q hq ↦ h.2.2 p (hK hp) q (hK hq)⟩

/-- Over no parameters only the period counts. -/
theorem isFramedLinkOn_empty_iff : IsFramedLinkOn I T ν ∅ ↔ ∀ i, Function.Periodic (ν i) T := by
  simp [IsFramedLinkOn]

/-- **Framed lines.** For the period `0` the curves need not be closed: over all parameters the
condition describes framed lines that are embedded and disjoint. -/
theorem isFramedLinkOn_zero_univ_iff : IsFramedLinkOn I 0 ν univ ↔
    (∀ i t, IsFramedAt I (ν i) t) ∧ Function.Injective fun p : ι × ℝ ↦ (ν p.1 p.2).proj := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun i t ↦ h2 (i, t) trivial, fun p q hpq ↦ ?_⟩
    obtain ⟨h4, k, hk⟩ := h3 p trivial q trivial hpq
    exact Prod.ext h4 (by linarith)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i t ↦ by rw [add_zero], fun p _ ↦ h1 p.1 p.2, fun p _ q _ hpq ↦ ?_⟩
    obtain rfl := h2 hpq
    exact ⟨rfl, 0, by simp⟩

/-- **Framed arcs.** Over an interval of times of one curve, shorter than the period, the condition
says that the curve is framed there and runs through different points at different times. -/
theorem isFramedLinkOn_arc_iff {i : ι} {a b : ℝ} (hab : b - a < T) :
    IsFramedLinkOn I T ν ({i} ×ˢ Icc a b) ↔ (∀ i, Function.Periodic (ν i) T) ∧
      (∀ t ∈ Icc a b, IsFramedAt I (ν i) t) ∧ InjOn (fun t ↦ (ν i t).proj) (Icc a b) := by
  refine and_congr_right fun _ ↦ and_congr ⟨fun h t ht ↦ h (i, t) ⟨rfl, ht⟩, ?_⟩ ⟨?_, ?_⟩
  · rintro h ⟨j, t⟩ ⟨rfl, ht⟩
    exact h t ht
  · intro h s hs t ht hst
    obtain ⟨-, k, hk⟩ := h (i, s) ⟨rfl, hs⟩ (i, t) ⟨rfl, ht⟩ hst
    have h1 : |(k : ℝ) * T| < T := by
      rw [← hk, abs_lt]
      constructor <;> simp only <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hT : 0 < T := (abs_nonneg _).trans_lt h1
    rw [abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT, ← Int.cast_abs] at h1
    have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [h2] at hk
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  · rintro h ⟨j, s⟩ ⟨rfl, hs⟩ ⟨j', t⟩ ⟨rfl, ht⟩ hst
    exact ⟨rfl, 0, by simpa [sub_eq_zero] using (h hs ht hst).symm⟩

/-- The middle line of a strip, with the unit vector across the strip. -/
private theorem isFramedAt_line (t : ℝ) :
    IsFramedAt 𝓘(ℝ, ℝ × ℝ) (field (fun t : ℝ ↦ (t, (0 : ℝ))) fun _ ↦ (0, 1)) t := by
  refine isFramedAt_field_iff.2 ⟨ContDiff.contDiffAt (by fun_prop), contDiffAt_const, ?_⟩
  rw [(HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ))).deriv,
    LinearIndependent.pair_iff]
  simp

/-- **The library's bands.** The middle lines of the bands of a framed link, with the derivatives
across the bands, are a framed link of period `1` over all parameters. -/
theorem isFramedLinkOn_band {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : Skein.IsBandFamily I b) :
    IsFramedLinkOn I 1
      (fun i t ↦ ⟨b i (t, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) ((0, 1) : ℝ × ℝ)⟩) univ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hb
  refine ⟨fun i t ↦ ?_, ?_, ?_⟩
  · let τ : ℝ × ℝ → ℝ × ℝ := fun p ↦ p + (1, 0)
    have hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ := contMDiff_iff_contDiff.2 (by fun_prop)
    have h := tangentMap_comp_at (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
      (g := b i) (f := τ) (⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      ((h1 i).mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp))
    have e : b i ∘ τ = b i := funext fun p ↦ by
      change b i (p.1 + 1, p.2 + 0) = b i (p.1, p.2)
      rw [add_zero, h2]
    rw [e] at h
    have h' : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) τ
        (⟨(t, 0), ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
          ⟨(t + 1, 0), ((0, 1) : ℝ × ℝ)⟩ := by
      have h1 : fderiv ℝ τ (t, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        simp [τ, fderiv_add_const]
      rw [tangentMap, mfderiv_eq_fderiv, h1]
      exact Bundle.TotalSpace.ext (by simp [τ]) HEq.rfl
    rw [h'] at h
    exact h.symm
  · rintro ⟨i, t⟩ -
    refine ⟨((h1 i).contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp t
      (isFramedAt_line t).1, ?_⟩
    have h0 : LinearIndependent ℝ ![((1, 0) : ℝ × ℝ), (0, 1)] :=
      LinearIndependent.pair_iff.2 (by simp)
    have h := h0.map' (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0)).toLinearMap
      (LinearMap.ker_eq_bot.2 (h3 i t 0 (by simp)))
    have hd : (mfderiv 𝓘(ℝ) I (fun r ↦ b i (r, 0)) t (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) ((1, 0) : ℝ × ℝ) := by
      have hj := HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ))
      have hc := mfderiv_comp_apply t (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) (g := b i)
        (f := fun r : ℝ ↦ (r, (0 : ℝ))) ((h1 i).mdifferentiableAt (by simp))
        hj.differentiableAt.mdifferentiableAt (1 : ℝ)
      have e : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ ↦ (r, (0 : ℝ))) t (1 : ℝ) : ℝ × ℝ) =
          (1, 0) := by
        rw [mfderiv_eq_fderiv]
        exact hj.deriv
      rw [e] at hc
      exact hc
    have e : (fun k ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) (![((1, 0) : ℝ × ℝ), (0, 1)] k) :
        Fin 2 → E) = ![(mfderiv 𝓘(ℝ) I (fun r ↦ b i (r, 0)) t (1 : ℝ) : E),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (t, 0) ((0, 1) : ℝ × ℝ)] := by
      rw [hd]
      funext k
      fin_cases k <;> rfl
    exact e ▸ h
  · rintro ⟨i, s⟩ - ⟨j, t⟩ - hst
    obtain ⟨hij, -, k, hk⟩ := h4 i j s 0 t 0 (by simp) (by simp) hst
    exact ⟨hij, k, by simp [hk]⟩

end General

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The framed points of a curve at two times are equal when their points and vectors are. -/
private theorem field_congr {c v : ℝ → V} {s t : ℝ} (hc : c s = c t) (hv : v s = v t) :
    field c v s = field c v t :=
  Bundle.TotalSpace.ext hc (heq_of_eq hv)

/-- **The library's framed links** are the closed curves of period `2π` in a vector space, with
vectors along them, that are framed links over all parameters. -/
theorem isFramedLinkOn_univ_iff {c v : Fin n → ℝ → V} :
    IsFramedLinkOn 𝓘(ℝ, V) (M := V) (2 * π) (fun i t ↦ ⟨c i t, v i t⟩) univ ↔
      ∃ L : Knot.FramedLink V n, L.toFun = c ∧ L.framing = v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h (i : Fin n) (t : ℝ) := isFramedAt_field_iff.1 (h2 (i, t) trivial)
    refine ⟨{ toFun := c
              contMDiff' := fun i ↦ (contDiff_iff_contDiffAt.2 fun t ↦ (h i t).1).contMDiff
              periodic' := fun i t ↦ congrArg Bundle.TotalSpace.proj (h1 i t)
              mfderiv_ne_zero' := fun i t h0 ↦ (h i t).2.2.ne_zero 0 ?_
              injective' := fun i j s t hst ↦ ?_
              framing := v
              contDiff_framing' := fun i ↦ contDiff_iff_contDiffAt.2 fun t ↦ (h i t).2.1
              periodic_framing' := fun i t ↦ ?_
              not_tangent' := fun i t a ha ↦ ?_ }, rfl, rfl⟩
    · rw [mfderiv_eq_fderiv] at h0
      exact congrArg (fun l : ℝ →L[ℝ] V ↦ l 1) h0
    · obtain ⟨hij, k, hk⟩ := h3 (i, s) trivial (j, t) trivial hst
      exact ⟨hij, -k, by push_cast; linarith⟩
    · have := congrArg (fun x : TangentBundle 𝓘(ℝ, V) V ↦ (x.2 : V)) (h1 i t)
      exact this
    · simpa using LinearIndependent.pair_iff.1 (h i t).2.2 a (-1) (by simp [ha])
  · rintro ⟨L, rfl, rfl⟩
    refine ⟨fun i t ↦ ?_, ?_, ?_⟩
    · exact field_congr (L.periodic' i t) (L.periodic_framing' i t)
    · rintro ⟨i, t⟩ -
      refine isFramedAt_field_iff.2 ⟨(L.contMDiff' i).contDiff.contDiffAt,
        (L.contDiff_framing' i).contDiffAt, ?_⟩
      have h0 : deriv (L.toFun i) t ≠ 0 := fun h0 ↦ L.mfderiv_ne_zero' i t (by
        rw [mfderiv_eq_fderiv]
        exact ContinuousLinearMap.ext_ring h0)
      exact (LinearIndependent.pair_iff' h0).2 fun a ha ↦ L.not_tangent' i t a ha.symm
    · rintro ⟨i, s⟩ - ⟨j, t⟩ - hst
      obtain ⟨hij, k, hk⟩ := L.injective' i j s t hst
      exact ⟨hij, -k, by push_cast; linarith⟩

end VectorSpace

section Examples

/-- **A figure eight** in the horizontal plane, with vertical framing, is a framed link away from
its double point. -/
theorem isFramedLinkOn_eight :
    IsFramedLinkOn 𝓘(ℝ, ℝ × ℝ × ℝ) (M := ℝ × ℝ × ℝ) (2 * π)
      (fun (_ : Unit) t ↦ ⟨(sin t, sin (2 * t), 0), (0 : ℝ), (0 : ℝ), (1 : ℝ)⟩)
      {p | sin p.2 ≠ 0} := by
  refine ⟨fun _ t ↦ ?_, fun p _ ↦ isFramedAt_vertical.2 ⟨contDiff_sin.contDiffAt,
    ContDiff.contDiffAt (by fun_prop), fun h ↦ ?_⟩, fun p hp q _ hpq ↦ ⟨rfl, ?_⟩⟩
  · have h : sin (2 * (t + 2 * π)) = sin (2 * t) := by
      rw [show 2 * (t + 2 * π) = 2 * t + 2 * π + 2 * π by ring, sin_add_two_pi, sin_add_two_pi]
    refine field_congr (c := fun t ↦ (sin t, sin (2 * t), (0 : ℝ))) (v := fun _ ↦ (0, 0, 1)) ?_ rfl
    simp only [sin_add_two_pi, h]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : HasDerivAt (fun t ↦ sin (2 * t)) (cos (2 * p.2) * 2) p.2 := by
      simpa using ((hasDerivAt_id' p.2).const_mul 2).sin
    rw [h3.deriv, cos_two_mul] at h2
    rw [Real.deriv_sin] at h1
    norm_num [h1] at h2
  · have h1 : sin p.2 = sin q.2 := congrArg Prod.fst hpq
    have h2 : sin (2 * p.2) = sin (2 * q.2) := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hpq
    have h3 : cos p.2 = cos q.2 := by
      rw [sin_two_mul, sin_two_mul, ← h1] at h2
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hp) h2
    obtain ⟨k, hk⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj h3.symm h1.symm)
    exact ⟨k, by rw [hk, mul_comm]⟩

/-- Over all parameters the figure eight is no framed link. -/
theorem not_isFramedLinkOn_eight :
    ¬ IsFramedLinkOn 𝓘(ℝ, ℝ × ℝ × ℝ) (M := ℝ × ℝ × ℝ) (2 * π)
      (fun (_ : Unit) t ↦ ⟨(sin t, sin (2 * t), 0), (0 : ℝ), (0 : ℝ), (1 : ℝ)⟩) univ := by
  intro h
  obtain ⟨-, k, hk⟩ := h.2.2 ((), 0) trivial ((), π) trivial (by simp)
  have h1 : (1 : ℝ) = k * 2 := mul_right_cancel₀ pi_ne_zero (by linarith)
  have h2 : (1 : ℤ) = k * 2 := by exact_mod_cast h1
  omega

/-- **Two copies of one circle** are no framed link. -/
theorem not_isFramedLinkOn_twoCopies :
    ¬ IsFramedLinkOn 𝓘(ℝ, ℝ × ℝ × ℝ) (M := ℝ × ℝ × ℝ) (2 * π)
      (fun (_ : Fin 2) t ↦ ⟨(cos t, sin t, 0), (0 : ℝ), (0 : ℝ), (1 : ℝ)⟩) univ :=
  fun h ↦ zero_ne_one (h.2.2 (0, 0) trivial (1, 0) trivial rfl).1

/-- **A circle framed by its velocity** is no framed link. -/
theorem not_isFramedLinkOn_velocity :
    ¬ IsFramedLinkOn 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (2 * π)
      (fun (_ : Unit) t ↦ ⟨(cos t, sin t), -sin t, cos t⟩) univ := by
  intro h
  have h1 := (isFramedAt_field_iff (c := fun t ↦ (cos t, sin t))
    (v := fun t ↦ (-sin t, cos t))).1 (h.2.1 ((), 0) trivial)
  have h2 := (HasDerivAt.prodMk (hasDerivAt_cos 0) (hasDerivAt_sin 0)).deriv
  rw [h2] at h1
  simpa using LinearIndependent.pair_iff.1 h1.2.2 1 (-1) (by simp)

end Examples

end Published2.FramedCurveLinkSanity
