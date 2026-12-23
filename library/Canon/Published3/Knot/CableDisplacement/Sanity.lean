/-
Tests for the cables of a framed knot.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Links2.RadialCircle
import Canon.Lemmas.Links3.Knot.CableRing
import Canon.Topology.Knot.Kontsevich.Cabling

/-!
# Tests for the cables of a framed knot

* A framed knot has a `(p, q)`-cable for all coprime integers `p ≠ 0` and `q`, one up to isotopy.
  The `(1, 0)`-cable is the knot itself, and the `(-1, 0)`-cable is its inverse.
* The `(2, 3)`-cable of a plane circle, framed by its outward normal, is the right trefoil.
* The curve of a cable is the one by which `FramedTangle.IsKnotCable` is defined.
-/

noncomputable section

namespace Published3.CableDisplacementSanity

open Knot Real
open scoped Manifold ContDiff Matrix

variable {K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {p q : ℤ}

/-- A framed knot has a `(p, q)`-cable for all coprime integers `p ≠ 0` and `q`. -/
theorem exists_isFramedCable (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (hp : p ≠ 0)
    (hpq : IsCoprime p q) : ∃ C, IsFramedCable K p q C := by
  obtain ⟨ε, hε, h⟩ := Links.ThinRing.exists_link (Links.CableRing.cableRing K hp hpq)
  have : Nonempty (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) := ⟨unknot⟩
  choose! F hF using h
  exact ⟨F ε, hp, hpq, ε, F, hε, rfl, fun δ hδ θ =>
    (congrFun (hF δ hδ) θ).trans (Links.CableRing.ringCurve_cableRing K hp hpq δ θ)⟩

/-- There is no cable without laps. -/
theorem not_isFramedCable_zero (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (q : ℤ) :
    ¬ ∃ C, IsFramedCable K 0 q C :=
  fun ⟨_, h⟩ => h.1 rfl

/-- If the curves at all distances between those of two knots are knots, then the two are
isotopic. -/
theorem isotopicB_of_forall {a b : ℝ}
    {A B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hA : ∀ θ, A 0 θ = K.toFun 0 (p * θ) + a • turnedFraming K (q * θ) (p * θ))
    (hB : ∀ θ, B 0 θ = K.toFun 0 (p * θ) + b • turnedFraming K (q * θ) (p * θ))
    (h : ∀ δ ∈ Set.uIcc a b,
      ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ θ, C 0 θ = K.toFun 0 (p * θ) + δ • turnedFraming K (q * θ) (p * θ)) :
    A.IsotopicB B := by
  have h' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        C 0 = fun θ : ℝ => K.toFun 0 (p * θ) + (a + u * (b - a)) •
          turnedFraming K (q * θ) (p * θ) := by
    obtain ⟨C, hC⟩ := h (a + u * (b - a)) (by
      have := (convex_uIcc a b).add_smul_sub_mem Set.left_mem_uIcc Set.right_mem_uIcc hu
      simpa using this)
    exact ⟨C, funext hC⟩
  refine Link.isotopic_of_curveFamily A B (fun u _ θ => K.toFun 0 (p * θ) + (a + u * (b - a)) •
    turnedFraming K (q * θ) (p * θ)) (fun _ => ?_) (fun u hu _ => ?_) (fun u hu _ t => ?_)
    (fun u hu i j s t hst => ?_) (fun i t => ?_) fun i t => ?_
  · have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => K.toFun 0 (p * x.2) :=
      (K.toLink.contDiff 0).comp (contDiff_const.mul contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => turnedFraming K (q * x.2) (p * x.2) :=
      (Links.TurnedFraming.contDiff_turnedFraming K).comp contDiff_snd
    exact h1.add ((contDiff_const.add (contDiff_fst.mul contDiff_const)).smul h2)
  · obtain ⟨C, hC⟩ := h' u hu
    exact hC ▸ C.periodic 0
  · obtain ⟨C, hC⟩ := h' u hu
    exact hC ▸ C.deriv_ne_zero 0 t
  · obtain ⟨C, hC⟩ := h' u hu
    exact ⟨Subsingleton.elim i j, (C.injective (i := 0) (j := 0) (hC ▸ hst)).2⟩
  · rw [Subsingleton.elim i 0, hA, zero_mul, add_zero]
  · rw [Subsingleton.elim i 0, hB, one_mul, add_sub_cancel]

/-- The cable does not depend on the distance, up to isotopy. -/
theorem isotopicB_of_isFramedCable {C C'} (h : IsFramedCable K p q C)
    (h' : IsFramedCable K p q C') : C.IsotopicB C' := by
  obtain ⟨-, -, ε, F, hε, rfl, hF⟩ := h
  obtain ⟨-, -, ε', F', hε', rfl, hF'⟩ := h'
  refine isotopicB_of_forall (hF ε ⟨hε, le_rfl⟩) (hF' ε' ⟨hε', le_rfl⟩) fun δ hδ => ?_
  have h0 : 0 < δ := (lt_min hε hε').trans_le hδ.1
  rcases le_max_iff.1 hδ.2 with h1 | h1
  · exact ⟨F δ, hF δ ⟨h0, h1⟩⟩
  · exact ⟨F' δ, hF' δ ⟨h0, h1⟩⟩

/-- The cable with one lap, in either direction, and without turns is isotopic to the knot run
through in this direction. -/
theorem isotopicB_of_isFramedCable_zero {C A} (h : IsFramedCable K p 0 C)
    (hA : ∀ θ, A 0 θ = K.toFun 0 (p * θ)) : C.IsotopicB A := by
  obtain ⟨-, -, ε, F, hε, rfl, hF⟩ := h
  refine isotopicB_of_forall (b := 0) (hF ε ⟨hε, le_rfl⟩) (fun θ => ?_) fun δ hδ => ?_
  · rw [hA, zero_smul, add_zero]
  · rw [Set.uIcc_of_ge hε.le] at hδ
    rcases hδ.1.eq_or_lt with rfl | h0
    · exact ⟨A, fun θ => by rw [hA, zero_smul, add_zero]⟩
    · exact ⟨F δ, hF δ ⟨h0, hδ.2⟩⟩

/-- The `(1, 0)`-cable is the knot itself. -/
theorem isotopicB_self {C} (h : IsFramedCable K 1 0 C) : C.IsotopicB K.toLink :=
  isotopicB_of_isFramedCable_zero h fun θ => by rw [Int.cast_one, one_mul]

/-- The `(-1, 0)`-cable is the inverse of the knot. -/
theorem isotopicB_reverse {C} (h : IsFramedCable K (-1) 0 C) : C.IsotopicB K.toLink.reverse :=
  isotopicB_of_isFramedCable_zero h fun θ => by rw [Int.cast_neg, Int.cast_one, neg_one_mul]; rfl

/-- The curve of a cable is the cable curve by which `FramedTangle.IsKnotCable` is defined, for the
part `μ` of the framing orthogonal to the knot and this part `ν` after a quarter turn. -/
theorem eq_cableCurve (hpq : IsCoprime p q) {γ μ ν : Circle → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t, γ (Circle.exp t) = K.toFun 0 t)
    (hμ : ∀ t, μ (Circle.exp t) = turnedFraming K 0 t)
    (hν : ∀ t, ν (Circle.exp t) = turnedFraming K (π / 2) t) (ε θ : ℝ) :
    K.toFun 0 (p * θ) + ε • turnedFraming K (q * θ) (p * θ) = cableCurve γ μ ν ε p q 0 θ := by
  have h (α t : ℝ) : turnedFraming K α t =
      cos α • turnedFraming K 0 t + sin α • turnedFraming K (π / 2) t := by
    simp [turnedFraming]
  rw [h, ← hγ, ← hμ, ← hν]
  simp [cableCurve, cableFrame, Int.isCoprime_iff_gcd_eq_one.mp hpq]

/-- A framing that is normal to the knot is turned in the plane orthogonal to the knot. -/
theorem turnedFraming_of_inner_eq_zero {t : ℝ}
    (h : inner ℝ (deriv (K.toFun 0) t) (K.framing 0 t) = 0) (α : ℝ) :
    turnedFraming K α t = cos α • K.framing 0 t + sin α • ‖deriv (K.toFun 0) t‖⁻¹ •
      WithLp.toLp 2 ((deriv (K.toFun 0) t).ofLp ⨯₃ (K.framing 0 t).ofLp) := by
  have h1 : (ℝ ∙ deriv (K.toFun 0) t)ᗮ.starProjection (K.framing 0 t) = K.framing 0 t :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)
  rw [turnedFraming]
  simp only [h1]

/-- The outward normal of the plane circle turns downwards at first. -/
theorem turnedFraming_circle (hK : K.toFun 0 = fun t => !₂[2 * cos t, 2 * sin t, 0])
    (hv : K.framing 0 = fun t => !₂[cos t, sin t, 0]) (α t : ℝ) :
    turnedFraming K α t = !₂[cos α * cos t, cos α * sin t, -sin α] := by
  have hd : deriv (K.toFun 0) t = !₂[-(2 * sin t), 2 * cos t, 0] := by
    ext i
    rw [deriv_euclidean_apply (((K.toLink.contDiff 0).differentiable (by simp)) t), hK]
    fin_cases i
    · simp
    · simp
    · simp
  have hn : ‖deriv (K.toFun 0) t‖ = 2 := by
    rw [hd, EuclideanSpace.norm_eq, sqrt_eq_iff_mul_self_eq_of_pos two_pos]
    simp [Fin.sum_univ_three]
    linear_combination -4 * sin_sq_add_cos_sq t
  rw [turnedFraming_of_inner_eq_zero, hn, hd, hv]
  · ext i
    fin_cases i
    · simp [cross_apply]
    · simp [cross_apply]
    · simp [cross_apply]
      linear_combination -sin α * sin_sq_add_cos_sq t
  · rw [hd, hv]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring

/-- The curve that turns three times about the circle of radius 2, at the distance `δ`, while it
runs through it twice is a knot for all distances up to 1. -/
theorem exists_torusKnot {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, ∀ θ, C 0 θ =
      !₂[(2 + δ * cos (3 * θ)) * cos (2 * θ), (2 + δ * cos (3 * θ)) * sin (2 * θ),
        -(δ * sin (3 * θ))] := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ => !₂[(2 + δ * cos (3 * θ)) * cos (2 * θ),
    (2 + δ * cos (3 * θ)) * sin (2 * θ), -(δ * sin (3 * θ))] with hγ
  have hpos (θ : ℝ) : 0 < 2 + δ * cos (3 * θ) := by
    have := mul_le_mul_of_nonneg_left (neg_one_le_cos (3 * θ)) hδ.1.le
    linarith [hδ.2]
  have hs : ContDiff ℝ ∞ γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [hγ] <;> fun_prop
  refine ⟨Link.ofContDiff (fun _ => γ) (fun _ => hs) (fun _ θ => ?_) (fun _ θ h => ?_)
    (fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩), fun θ => rfl⟩
  · have h2 : 2 * (θ + 2 * π) = 2 * θ + (2 : ℤ) * (2 * π) := by push_cast; ring
    have h3 : 3 * (θ + 2 * π) = 3 * θ + (3 : ℤ) * (2 * π) := by push_cast; ring
    simp only [hγ, h2, h3, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · have hd := hs.differentiable (by simp) θ
    have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
    have h3 : HasDerivAt (fun x : ℝ => 3 * x) 3 θ := by simpa using (hasDerivAt_id θ).const_mul 3
    have ha := (h3.cos.const_mul δ).const_add 2
    have e0 : deriv γ θ 0 = _ := (deriv_euclidean_apply hd 0).trans (ha.mul h2.cos).deriv
    have e1 : deriv γ θ 1 = _ := (deriv_euclidean_apply hd 1).trans (ha.mul h2.sin).deriv
    rw [h, PiLp.zero_apply] at e0 e1
    refine (hpos θ).ne' ?_
    linear_combination (-cos (2 * θ) / 2) * e1 + sin (2 * θ) / 2 * e0 -
      (2 + δ * cos (3 * θ)) * sin_sq_add_cos_sq (2 * θ)
  · have e0 : (2 + δ * cos (3 * s)) * cos (2 * s) = (2 + δ * cos (3 * t)) * cos (2 * t) :=
      congrArg (fun x => x 0) h
    have e1 : (2 + δ * cos (3 * s)) * sin (2 * s) = (2 + δ * cos (3 * t)) * sin (2 * t) :=
      congrArg (fun x => x 1) h
    have e2 : -(δ * sin (3 * s)) = -(δ * sin (3 * t)) := congrArg (fun x => x 2) h
    have ha : 2 + δ * cos (3 * s) = 2 + δ * cos (3 * t) := by
      rw [← sq_eq_sq₀ (hpos s).le (hpos t).le]
      linear_combination ((2 + δ * cos (3 * s)) * cos (2 * s) +
        (2 + δ * cos (3 * t)) * cos (2 * t)) * e0 + ((2 + δ * cos (3 * s)) * sin (2 * s) +
          (2 + δ * cos (3 * t)) * sin (2 * t)) * e1 -
            (2 + δ * cos (3 * s)) ^ 2 * sin_sq_add_cos_sq (2 * s) +
              (2 + δ * cos (3 * t)) ^ 2 * sin_sq_add_cos_sq (2 * t)
    rw [ha] at e0 e1
    have h2 := Real.Angle.cos_sin_inj (mul_left_cancel₀ (hpos t).ne' e0)
      (mul_left_cancel₀ (hpos t).ne' e1)
    have h3 := Real.Angle.cos_sin_inj (mul_left_cancel₀ hδ.1.ne' (add_left_cancel ha))
      (mul_left_cancel₀ hδ.1.ne' (neg_injective e2))
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h3
    refine ⟨n - m, ?_⟩
    push_cast
    linear_combination hn - hm

/-- **The right trefoil** is the `(2, 3)`-cable of a plane circle framed by its outward normal.  The
left trefoil turns about the circle in the other direction. -/
theorem exists_isFramedCable_rightTrefoil : ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
    K.toFun 0 = (fun t => !₂[2 * cos t, 2 * sin t, 0]) ∧
      K.framing 0 = (fun t => !₂[cos t, sin t, 0]) ∧
        IsFramedCable K 2 3 rightTrefoil ∧ ¬ IsFramedCable K 2 3 leftTrefoil := by
  let K := Published2.Links.radialCircle 2 1 two_ne_zero one_ne_zero
  have hK : K.toFun 0 = fun t => !₂[2 * cos t, 2 * sin t, 0] := funext fun t => by
    ext i
    change 2 * !₂[cos t, sin t, 0] i = _
    fin_cases i <;> simp
  have hv : K.framing 0 = fun t => !₂[cos t, sin t, 0] := funext fun t => one_smul _ _
  refine ⟨K, hK, hv, ?_, ?_⟩
  · have : Nonempty (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) := ⟨unknot⟩
    choose! F hF using fun δ => exists_torusKnot (δ := δ)
    refine ⟨two_ne_zero, ⟨-1, 1, rfl⟩, 1, F, one_pos, Link.ext fun i θ => ?_, fun δ hδ θ => ?_⟩
    · rw [Subsingleton.elim i 0, hF 1 ⟨one_pos, le_rfl⟩, one_mul, one_mul]
      rfl
    · rw [hF δ hδ, turnedFraming_circle hK hv, hK]
      ext i
      fin_cases i <;> simp <;> ring
  · rintro ⟨-, -, ε, F, hε, h, hF⟩
    have h1 := hF ε ⟨hε, le_rfl⟩ (π / 6)
    rw [h, turnedFraming_circle hK hv, hK] at h1
    have h2 : sin (3 * (π / 6)) = 0 + ε * -sin ((3 : ℤ) * (π / 6)) := congrArg (fun x => x 2) h1
    rw [Int.cast_ofNat, show 3 * (π / 6) = π / 2 by ring, sin_pi_div_two] at h2
    linarith

end Published3.CableDisplacementSanity

end
