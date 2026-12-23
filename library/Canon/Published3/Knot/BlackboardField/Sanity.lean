/-
Tests for the field of the blackboard framing.
-/
import Canon.Published3.Knot.BlackboardField
import Canon.Diagram.Blackboard
import Canon.Knot.BlackboardFraming
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.SelfCrossings
import Canon.Lemmas.Knot.PlaneFraming

/-!
# Tests for the field of the blackboard framing

On the round circle the field points to the centre.  Over every plane diagram it is the field of a
framed link that carries the blackboard framing of the diagram, and for the diagram of the curl its
self-linking number is the writhe `1`.  The blackboard framings of a knot in the horizontal plane are
the multiples of the field.
-/

namespace Published3.BlackboardFieldSanity

open scoped Manifold ContDiff
open Knot

/-- On the plane circle `(cos t, sin t, 0)`, which is run through anticlockwise, the field points to
the centre. -/
theorem blackboardField_unknot (t : ℝ) :
    blackboardField (unknot 0) t = !₂[-Real.cos t, -Real.sin t, 0] := by
  show !₂[-(deriv (unknot 0) t 1), deriv (unknot 0) t 0, 0] = _
  rw [Diagram.deriv_unknot]
  simp

/-- The field is parallel to the plane of the drawing and perpendicular to the curve. -/
theorem blackboardField_horizontal_perp (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    blackboardField γ t 2 = 0 ∧ inner ℝ (blackboardField γ t) (deriv γ t) = 0 :=
  ⟨rfl, Diagram.inner_leftNormal_self _⟩

/-- The field lies on the left of the drawn curve: the projected velocity and the projected field
form a positive pair wherever the velocity is not vertical. -/
theorem planeDet_blackboardField_pos {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : deriv γ t 0 ≠ 0 ∨ deriv γ t 1 ≠ 0) :
    0 < deriv γ t 0 * blackboardField γ t 1 - deriv γ t 1 * blackboardField γ t 0 := by
  show 0 < deriv γ t 0 * deriv γ t 0 - deriv γ t 1 * -(deriv γ t 1)
  rcases h with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv γ t 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (deriv γ t 0)]

/-- The field vanishes exactly where the velocity is vertical or zero. -/
theorem blackboardField_eq_zero_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    blackboardField γ t = 0 ↔ deriv γ t 0 = 0 ∧ deriv γ t 1 = 0 := by
  constructor
  · intro h
    have h0 : -(deriv γ t 1) = 0 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : deriv γ t 0 = 0 := congrFun (congrArg WithLp.ofLp h) 1
    exact ⟨h1, neg_eq_zero.1 h0⟩
  · rintro ⟨h0, h1⟩
    show !₂[-(deriv γ t 1), deriv γ t 0, 0] = 0
    rw [h0, h1]
    ext j
    fin_cases j <;> simp

/-- **The field is the blackboard framing.**  Over every plane diagram a link becomes a framed link
with this field, and the framing is the blackboard framing of the diagram. -/
theorem exists_isBlackboardProjectionOf {n : ℕ} {D : Diagram.PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n, K.toLink = L ∧
      (∀ i, K.framing i = blackboardField (L i)) ∧ D.IsBlackboardProjectionOf K :=
  ⟨Diagram.horizontalFramed L h.deriv_horizontal, rfl, fun _ => rfl, h,
    fun i _ => blackboardField_horizontal_perp (L i) _⟩

/-- The framing of a framed knot is a blackboard framing with respect to the horizontal plane exactly
when its vectors are multiples of the field. -/
theorem isBlackboardIn_horizontalPlane_iff (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    K.IsBlackboardIn (horizontalPlane 0) ↔
      ∀ t, ∃ c : ℝ, K.framing 0 t = c • blackboardField (K.toFun 0) t := by
  constructor
  · intro h t
    obtain ⟨h1, h2, h3⟩ := h.2 t
    rw [mem_orthogonal_direction_horizontalPlane, not_exists] at h1
    rw [inner_eq_three] at h2
    rw [mem_direction_horizontalPlane] at h3
    set v := deriv (K.toFun 0) t with hv
    set w := K.framing 0 t with hw
    have h0 : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
      intro h0
      have hx : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hy : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      refine h1 (v 2) ?_
      ext i
      fin_cases i <;> simp [hx, hy]
    refine ⟨(w 1 * v 0 - w 0 * v 1) / (v 0 ^ 2 + v 1 ^ 2), ?_⟩
    rw [h3, zero_mul, add_zero] at h2
    ext i
    fin_cases i
    · simp [blackboardField, ← hv]
      field_simp
      linear_combination v 0 * h2
    · simp [blackboardField, ← hv]
      field_simp
      linear_combination v 1 * h2
    · simp [blackboardField, h3]
  · intro h
    refine ⟨finrank_direction_horizontalPlane 0, fun t => ?_⟩
    obtain ⟨c, hc⟩ := h t
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_orthogonal_direction_horizontalPlane]
      rintro ⟨b, hb⟩
      refine K.framing_ne_zero 0 t ?_
      rw [hc, blackboardField_eq_zero_iff.2 ⟨by rw [hb]; simp, by rw [hb]; simp⟩, smul_zero]
    · rw [hc, inner_smul_left, (blackboardField_horizontal_perp _ t).2, mul_zero]
    · rw [mem_direction_horizontalPlane, hc]
      simp [blackboardField]

/-- **The curl has the framing `1`.**  For all small `ε > 0` the Gauss linking integral of the curl
with its push-off by `ε` along the field is `4π`: the self-linking number of the blackboard framing
is the writhe of the diagram. -/
theorem linkingIntegral_curl_blackboardField :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      linkingIntegral (curl 0) (fun t => curl 0 t + ε • blackboardField (curl 0) t) =
        4 * Real.pi := by
  obtain ⟨K, hK, hf, hD, hb⟩ := exists_isBlackboardProjectionOf
    Diagram.curlDiagram_isProjectionOf_curl
  obtain ⟨ε₀, hε₀, h⟩ := hD.exists_pos_linkingIntegral_pushoff hb
  refine ⟨ε₀, hε₀, fun ε h1 h2 => ?_⟩
  have h3 := h ε h1 h2
  rw [writhe_curlDiagram] at h3
  have e1 : K.toFun 0 = curl 0 := by rw [hK]
  have e2 : K.pushoff 0 ε = fun t => curl 0 t + ε • blackboardField (curl 0) t := by
    funext t
    show K.toFun 0 t + ε • K.framing 0 t = _
    rw [e1, hf]
  rw [e1, e2] at h3
  simpa using h3

end Published3.BlackboardFieldSanity
