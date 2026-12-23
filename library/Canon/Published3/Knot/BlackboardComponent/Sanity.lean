/-
Tests for `Canon.Published3.Knot.BlackboardComponent`: the blackboard framing of one component.
-/
import Canon.Published3.Knot.BlackboardComponent
import Canon.Diagram.Blackboard
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PlaneFraming

/-!
# Tests for the blackboard framing of one component

* A framed link with the constant vertical field is blackboard framed at every component, and so
  is a framed link whose field is parallel to the plane of projection and perpendicular to it.
* If every component is blackboard framed, the framed link is isotopic to the same link with the
  constant vertical field.
* The self-linking number of a blackboard framed component is the signed number of the
  self-crossings of its picture.
* After `k i` full twists about the component `i`, a blackboard framed link is blackboard framed at
  the component `i` exactly when `k i = 0`.
-/

noncomputable section

namespace Published3.BlackboardComponentTest

open scoped Manifold ContDiff InnerProductSpace

variable {n : ℕ}

/-- A framed link with the constant vertical field is blackboard framed at every component. -/
theorem isBlackboardAt_of_isBlackboard {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBlackboard) (i : Fin n) : IsBlackboardAt L i :=
  ⟨fun _ => L.framing i, (L.contDiff_framing i).comp contDiff_snd, fun _ => L.periodic_framing i,
    fun _ => L.not_tangent i, rfl, funext (h i)⟩

/-- A blackboard framed component has no vertical tangent line. -/
theorem vertical_ne_smul_of_isBlackboardAt {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {i : Fin n} (h : IsBlackboardAt L i) (t c : ℝ) :
    (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ c • deriv (L.toFun i) t := by
  obtain ⟨G, -, -, hn, -, h1⟩ := h
  have := hn 1 t c
  rwa [h1] at this

/-- Two fields along a component that no real affine combination makes tangent are homotopic: if
the vertical field is such a partner of the field of `L`, the component is blackboard framed. -/
theorem isBlackboardAt_of_segment {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (h : ∀ u t c : ℝ, (1 - u) • L.framing i t + u • EuclideanSpace.single 2 1 ≠
      c • deriv (L.toFun i) t) : IsBlackboardAt L i := by
  refine ⟨fun u t => (1 - u) • L.framing i t + u • EuclideanSpace.single 2 1, ?_, fun u t => ?_, h,
    by simp, by simp⟩
  · exact ((contDiff_const.sub contDiff_fst).smul ((L.contDiff_framing i).comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const)
  · simp only [L.periodic_framing i t]

/-- A component with no vertical tangent line is blackboard framed if its field is parallel to the
plane of projection and perpendicular to the component. -/
theorem isBlackboardAt_of_horizontal {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (hv : ∀ t c : ℝ, (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (L.toFun i) t)
    (h : ∀ t, L.framing i t 2 = 0 ∧ ⟪L.framing i t, deriv (L.toFun i) t⟫_ℝ = 0) :
    IsBlackboardAt L i := by
  refine isBlackboardAt_of_segment fun u t c hc => ?_
  have h1 := congrArg (fun w => ⟪L.framing i t, w⟫_ℝ) hc
  simp only [inner_add_right, inner_smul_right, Knot.inner_right_single_two, (h t).1, (h t).2,
    mul_zero, add_zero] at h1
  have hu : 1 - u = 0 := (mul_eq_zero.1 h1).resolve_right fun h0 =>
    L.framing_ne_zero i t (inner_self_eq_zero.1 h0)
  rw [hu, zero_smul, zero_add, show u = 1 by linarith, one_smul] at hc
  exact hv t c hc

/-- A framed link whose picture is a plane diagram with its blackboard framing is blackboard framed
at every component. -/
theorem isBlackboardAt_of_isBlackboardProjectionOf {D : Diagram.PlaneDiagram n}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h : D.IsBlackboardProjectionOf L)
    (i : Fin n) : IsBlackboardAt L i :=
  isBlackboardAt_of_horizontal (fun t c => h.1.vertical_ne_smul_deriv i t c) (h.2 i)

/-- The framed link `L` with its field along the component `i` replaced by the vertical field. -/
def raised (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (h : ∀ t c : ℝ, (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠
      c • deriv (L.toFun i) t) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.FramedLink.withFraming L.toLink
    (fun j => if j = i then fun _ => EuclideanSpace.single 2 1 else L.framing j)
    (fun j => by
      split_ifs
      exacts [contDiff_const, L.contDiff_framing j])
    (fun j => by
      split_ifs
      exacts [fun _ => rfl, L.periodic_framing j])
    (fun j t c => by
      split_ifs with hj
      · rw [hj]
        exact h t c
      · exact L.not_tangent j t c)

/-- Replacing the field of a blackboard framed component by the vertical field gives an isotopic
framed link. -/
theorem isotopicB_raised {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (h : IsBlackboardAt L i) :
    L.IsotopicB (raised L i (vertical_ne_smul_of_isBlackboardAt h)) := by
  obtain ⟨G, hG, hp, hn, h0, h1⟩ := h
  refine Knot.FramedLink.isotopic_of_framing_family L _ (fun _ _ => rfl)
    (fun u j => if j = i then G u else L.framing j) (fun j => ?_) (fun u _ j => ?_)
    (fun u _ j t c => ?_) (fun j t => ?_) fun j t => ?_
  · by_cases hj : j = i
    · simp only [if_pos hj]
      exact hG
    · simp only [if_neg hj]
      exact (L.contDiff_framing j).comp contDiff_snd
  · split_ifs
    exacts [hp u, L.periodic_framing j]
  · split_ifs with hj
    · rw [hj]
      exact hn u t c
    · exact L.not_tangent j t c
  · split_ifs with hj
    · rw [hj, h0]
    · rfl
  · dsimp only [raised, Knot.FramedLink.withFraming]
    split_ifs with hj
    · rw [h1]
    · rfl

/-- **The self-linking number of a blackboard framed component is its writhe.**  For small `ε > 0`
the Gauss linking integral of the component and of its push-off by `ε` along the field is `4π`
times the signed number of the self-crossings of its picture. -/
theorem exists_pos_linkingIntegral_pushoff {D : Diagram.PlaneDiagram n}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L.toLink) {i : Fin n}
    (h : IsBlackboardAt L i) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (L.toFun i) (L.pushoff i ε) =
        4 * Real.pi * ((∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p : ℤ) : ℝ) := by
  obtain ⟨ε₁, hε₁, heq⟩ := (isotopicB_raised h).exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨u₀, hu₀, hv⟩ := hD.exists_pos_linkingIntegral_self_add_vertical i
  refine ⟨min ε₁ (u₀ / 2), lt_min hε₁ (half_pos hu₀), fun ε hε hε' => ?_⟩
  rw [heq ε hε (hε'.trans (min_le_left _ _)) i,
    ← hv ε hε (lt_of_le_of_lt (hε'.trans (min_le_right _ _)) (half_lt_self hu₀))]
  congr 1
  funext t
  simp only [Knot.FramedLink.pushoff, raised, Knot.FramedLink.withFraming, if_true]
  rfl

/-- **The framings of a component that are blackboard framings.**  Let `L` carry the blackboard
framing, and let its field be turned by `k i` full twists about each component `i`.  Then the
component `i` is blackboard framed exactly when `k i = 0`, whatever the other components do. -/
theorem isBlackboardAt_twist_iff {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsBlackboard) (k : Fin n → ℤ) (i : Fin n) : IsBlackboardAt (L.twist k) i ↔ k i = 0 := by
  constructor
  · intro hk
    obtain ⟨ε₁, hε₁, h1⟩ := (isotopicB_raised hk).exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₂, hε₂, h2⟩ := L.exists_pos_forall_linkingIntegral_pushoff_twist k
    have e1 := h1 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_left _ _) i
    have e2 := h2 (min ε₁ ε₂) (lt_min hε₁ hε₂) (min_le_right _ _) i
    have e3 : (raised (L.twist k) i (vertical_ne_smul_of_isBlackboardAt hk)).pushoff i
        (min ε₁ ε₂) = L.pushoff i (min ε₁ ε₂) := by
      funext t
      simp only [Knot.FramedLink.pushoff, raised, Knot.FramedLink.withFraming, if_true, h i t]
      rfl
    rw [e3] at e1
    have e4 : Knot.linkingIntegral (L.toFun i) ((L.twist k).pushoff i (min ε₁ ε₂)) =
        Knot.linkingIntegral (L.toFun i) (L.pushoff i (min ε₁ ε₂)) := e1
    rw [e4] at e2
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have e5 : 4 * Real.pi * (k i : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 e5).resolve_left hpi
  · intro hk
    refine isBlackboardAt_of_segment fun u t c hc => ?_
    have hT := L.deriv_toFun_ne_zero i t
    have e1 : (L.twist k).framing i t =
        Knot.normalPart (deriv (L.toFun i) t) (EuclideanSpace.single 2 1) := by
      rw [Knot.FramedLink.twist_framing]
      simp only [Knot.FramedLink.turnedField, hk, Int.cast_zero, zero_mul, Knot.normalRot_zero,
        h i t]
    have e2 : deriv ((L.twist k).toFun i) t = deriv (L.toFun i) t := rfl
    rw [e1, e2, Knot.normalPart] at hc
    refine h.not_tangent i t (c + (1 - u) *
      (⟪(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)), deriv (L.toFun i) t⟫_ℝ /
        ⟪deriv (L.toFun i) t, deriv (L.toFun i) t⟫_ℝ)) ?_
    rw [add_smul, ← hc, mul_smul]
    module

/-- The round plane circle with the vertical field is blackboard framed, and so is the circle with
its radial field. -/
theorem isBlackboardAt_circle :
    IsBlackboardAt Knot.verticalCircle 0 ∧ IsBlackboardAt Knot.radialCircle 0 := by
  refine ⟨isBlackboardAt_of_isBlackboard (fun _ _ => rfl) 0,
    isBlackboardAt_of_horizontal (fun t c => Knot.single_ne_smul_deriv_unknotCurve t c) fun t => ?_⟩
  have hd : deriv (Knot.radialCircle.toFun 0) t = !₂[-Real.sin t, Real.cos t, 0] :=
    Knot.deriv_unknot_toFun t
  have hv : Knot.radialCircle.framing 0 t = !₂[Real.cos t, Real.sin t, 0] := rfl
  rw [hd, hv, Knot.inner_eq_three]
  constructor
  · simp
  · simp
    ring

/-- The round plane circle with a field that turns once around it is not blackboard framed. -/
theorem not_isBlackboardAt_twistedUnknot : ¬ IsBlackboardAt Knot.twistedUnknot 0 := by
  intro h
  have e : ∀ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (_ : K.toLink = Knot.unknot)
      (hK : IsBlackboardAt K 0), K.IsotopicB Knot.verticalCircle := fun K hL hK => by
    refine (isotopicB_raised hK).trans (Knot.FramedLink.IsotopicB.of_eq
      (Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_))
    · exact congrArg (fun L : Knot.Link _ _ 1 => L.toFun i t) hL
    · rw [Subsingleton.elim i 0]
      simp only [raised, Knot.FramedLink.withFraming, if_true]
      rfl
  refine Knot.not_isotopic_twistedUnknot_of_flat Knot.radialCircle (fun t => ?_)
    (fun t => ?_) ((e _ rfl h).trans (e _ rfl isBlackboardAt_circle.2).symm)
  · show Knot.unknotCurve t 2 = 0
    simp [Knot.unknotCurve]
  · show Knot.unknotCurve t 2 = 0
    simp [Knot.unknotCurve]

end Published3.BlackboardComponentTest

end
