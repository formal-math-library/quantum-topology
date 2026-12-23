import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleIndex
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.HoledDisc

/-!
# Discs with round holes as bordisms

A disc with round holes, with the orientation opposite to that of the plane and its boundary
circles divided into incoming and outgoing ones, is a bordism of circle powers. Incoming holes
and the outgoing outer circle run counter-clockwise, the others clockwise.
-/

open scoped Manifold Topology ContDiff
open Function Set Complex

noncomputable section

namespace Canon.Manifold.HoledDisc

open TQFT

variable {n p q : ℕ} (D : HoledDisc n)

/-- The direction in which a boundary circle is run: `true` for counter-clockwise. -/
def runs : Option (Fin n) → Bool → Bool
  | some _, incoming => incoming
  | none, incoming => !incoming

/-- The identity or the inversion of the circle. -/
def turn : Bool → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle
  | true => Diffeomorph.refl _ _ _
  | false =>
    { toEquiv := Equiv.inv Circle
      contMDiff_toFun := (contMDiff_inv (𝓡 1) ∞ : ContMDiff (𝓡 1) (𝓡 1) ∞ fun u : Circle => u⁻¹)
      contMDiff_invFun := (contMDiff_inv (𝓡 1) ∞ : ContMDiff (𝓡 1) (𝓡 1) ∞ fun u : Circle => u⁻¹) }

/-- The inversion run. -/
theorem turn_false (u : Circle) : turn false u = u⁻¹ :=
  rfl

variable (c : Fin p → Option (Fin n)) (d : Fin q → Option (Fin n))

/-- The boundary circle and angle of a point of the incoming and outgoing circles. -/
def boundaryPoint :
    (circlePower p).manifold.carrier ⊕ (circlePower q).manifold.carrier →
      Option (Fin n) × Circle :=
  Sum.elim (fun x =>
      (c (circleIndex p x), turn (runs (c (circleIndex p x)) true) (circleAngle p x)))
    fun y => (d (circleIndex q y), turn (runs (d (circleIndex q y)) false) (circleAngle q y))

/-- The incoming and outgoing circles as the boundary of the domain. -/
def boundary (h : Bijective (Sum.elim c d)) :
    Boundary n ((circlePower p).manifold.carrier ⊕ (circlePower q).manifold.carrier) where
  index x := (boundaryPoint c d x).1
  angle x := (boundaryPoint c d x).2
  isLocallyConstant_index := fun S => isOpen_sum_iff.2
    ⟨((isLocallyConstant_circleIndex p).comp c) S, ((isLocallyConstant_circleIndex q).comp d) S⟩
  isLocalDiffeomorph_angle := by
    rintro (x | x)
    · refine (isLocalDiffeomorph_inl x).of_comp_right ?_
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((isLocalDiffeomorph_circleAngle p x).comp _ _
          ((turn (runs (c (circleIndex p x)) true)).isLocalDiffeomorph _)) ?_
      filter_upwards [((isLocallyConstant_circleIndex p).isOpen_fiber _).mem_nhds
        (rfl : circleIndex p x = circleIndex p x)] with y hy
      show turn (runs (c (circleIndex p y)) true) _ = _
      rw [show circleIndex p y = circleIndex p x from hy]
      rfl
    · refine (isLocalDiffeomorph_inr x).of_comp_right ?_
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
        ((isLocalDiffeomorph_circleAngle q x).comp _ _
          ((turn (runs (d (circleIndex q x)) false)).isLocalDiffeomorph _)) ?_
      filter_upwards [((isLocallyConstant_circleIndex q).isOpen_fiber _).mem_nhds
        (rfl : circleIndex q x = circleIndex q x)] with y hy
      show turn (runs (d (circleIndex q y)) false) _ = _
      rw [show circleIndex q y = circleIndex q x from hy]
      rfl
  bijective := by
    refine ⟨fun x y hxy => ?_, fun ⟨e, u⟩ => ?_⟩
    · simp only [Prod.mk.injEq] at hxy
      rcases x with x | x <;> rcases y with y | y <;>
        simp only [boundaryPoint, Sum.elim_inl, Sum.elim_inr] at hxy
      · have hi : circleIndex p x = circleIndex p y :=
          Sum.inl_injective
              (h.1 (a₁ := Sum.inl (circleIndex p x)) (a₂ := Sum.inl (circleIndex p y)) hxy.1)
        have ha := hxy.2
        rw [← hi] at ha
        exact congrArg Sum.inl
          ((bijective_circleIndex_angle p).1 (Prod.ext hi ((turn _).injective ha)))
      · exact absurd (h.1 (a₁ := Sum.inl (circleIndex p x)) (a₂ := Sum.inr (circleIndex q y)) hxy.1)
          Sum.inl_ne_inr
      · exact absurd (h.1 (a₁ := Sum.inr (circleIndex q x)) (a₂ := Sum.inl (circleIndex p y)) hxy.1)
          Sum.inr_ne_inl
      · have hi : circleIndex q x = circleIndex q y :=
          Sum.inr_injective
              (h.1 (a₁ := Sum.inr (circleIndex q x)) (a₂ := Sum.inr (circleIndex q y)) hxy.1)
        have ha := hxy.2
        rw [← hi] at ha
        exact congrArg Sum.inr
          ((bijective_circleIndex_angle q).1 (Prod.ext hi ((turn _).injective ha)))
    · obtain ⟨i | j, hi⟩ := h.2 e
      · refine ⟨Sum.inl (circlePowerIncl _ i ((turn (runs e true)).symm u)), ?_⟩
        simp only [Sum.elim_inl] at hi
        simp [boundaryPoint, circleIndex_incl, circleAngle_incl, hi]
      · refine ⟨Sum.inr (circlePowerIncl _ j ((turn (runs e false)).symm u)), ?_⟩
        simp only [Sum.elim_inr] at hi
        simp [boundaryPoint, circleIndex_incl, circleAngle_incl, hi]

/-- An end collar run the incoming way reverses the plane, the outgoing way preserves it. -/
theorem isOrientationPreserving_endCollar (e : Option (Fin n)) (incoming : Bool) :
    IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real)
      (if incoming then -planeOrientation else planeOrientation)
      (D.endCollar e ∘ Prod.map (turn (runs e incoming)) id) := by
  have hloc := (fun x => (((turn (runs e incoming)).isLocalDiffeomorph x.1).prodMap
      ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph x.2)).comp _ _
        (D.isLocalDiffeomorph_endCollar e _) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (D.endCollar e ∘ Prod.map (turn (runs e incoming)) id))
  obtain ⟨a, c, σ, s, hσ, hs, hsign, he⟩ : ∃ (a : ℂ) (c σ s : ℝ), (σ = 1 ∨ σ = -1) ∧
      (s = 1 ∨ s = -1) ∧ s * σ = (if incoming then (1 : ℝ) else -1) ∧
      ∀ θ t : ℝ, D.endCollar e (turn (runs e incoming) (Circle.exp θ), t) =
        a + (Real.exp (c + σ * collarProfile t) : ℂ) * Circle.exp (s * θ) := by
    rcases e with _ | i <;> cases incoming
    · exact ⟨0, Real.log D.outer, -1, 1, .inr rfl, .inl rfl, by simp,
        fun θ t => by simp [endCollar, polarCollar, turn, runs]⟩
    · exact ⟨0, Real.log D.outer, -1, -1, .inr rfl, .inr rfl, by simp,
        fun θ t => by simp [endCollar, polarCollar, turn_false, runs, Circle.exp_neg]⟩
    · exact ⟨D.centre i, Real.log D.radius, 1, -1, .inl rfl, .inr rfl, by simp,
        fun θ t => by simp [endCollar, polarCollar, turn_false, runs, Circle.exp_neg]⟩
    · exact ⟨D.centre i, Real.log D.radius, 1, 1, .inl rfl, .inl rfl, by simp,
        fun θ t => by simp [endCollar, polarCollar, turn, runs]⟩
  have hexp : HasDerivAt (fun θ : ℝ => (Circle.exp (s * θ) : ℂ)) (s * I) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul s).ofReal_comp).mul_const I).cexp
    simpa [Circle.coe_exp] using this
  have hrad : HasDerivAt (fun t : ℝ => (Real.exp (c + σ * collarProfile t) : ℂ))
      ((Real.exp c * σ : ℝ) : ℂ) 0 := by
    have := ((((PantsDomain.hasDerivAt_collarProfile_zero).const_mul σ).const_add
        c).exp).ofReal_comp
    simpa [collarProfile_zero] using this
  have hd : HasFDerivAt (fun x : ℝ × ℝ =>
      (D.endCollar e ∘ Prod.map (turn (runs e incoming)) id) (Circle.exp x.1, x.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Real.exp c : ℂ) * (s * I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((Real.exp c * σ : ℝ) : ℂ)) (0, 0) := by
    have h₁ := hexp.hasFDerivAt.comp ((0 : ℝ), (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h₂ := hrad.hasFDerivAt.comp ((0 : ℝ), (0 : ℝ)) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine (((h₂.mul h₁).const_add a).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun x => he x.1 x.2)
    ext <;> simp [collarProfile_zero]
  have hJ : planeJacobian ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((Real.exp c : ℂ) * (s * I)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((Real.exp c * σ : ℝ) : ℂ)) =
      -(Real.exp c * Real.exp c * (s * σ)) := by
    simp [planeJacobian, -Complex.ofReal_exp]
    ring
  have hc := mul_pos (Real.exp_pos c) (Real.exp_pos c)
  cases incoming with
  | true =>
    exact isOrientationReversing_of_planeJacobian_neg hloc hd (by rw [hJ, hsign]; simp [hc])
  | false =>
    exact isOrientationPreserving_of_planeJacobian_pos hloc hd (by rw [hJ, hsign]; simp [hc])

variable (h : Bijective (Sum.elim c d))

/-- The collar of the incoming circles. -/
def inEnd : (circlePower p).manifold.Collar → (D.domain (boundary c d h)).Surface :=
  (D.domain (boundary c d h)).collar ∘ Prod.map Sum.inl id

/-- The collar of the outgoing circles. -/
def outEnd : (circlePower q).manifold.Collar → (D.domain (boundary c d h)).Surface :=
  (D.domain (boundary c d h)).collar ∘ Prod.map Sum.inr id

/-- The collar of the incoming circles is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inEnd :
    IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ (D.inEnd c d h) := fun x =>
  ((isLocalDiffeomorph_inl x.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph x.2)).comp _ _
    ((D.domain (boundary c d h)).isLocalDiffeomorph_collar _)

/-- The collar of the outgoing circles is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outEnd :
    IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ (D.outEnd c d h) := fun x =>
  ((isLocalDiffeomorph_inr x.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph x.2)).comp _ _
    ((D.domain (boundary c d h)).isLocalDiffeomorph_collar _)

/-- The disc with holes as a bordism from the incoming to the outgoing circles. -/
def bordism : Bordism (circlePower p).manifold (circlePower q).manifold where
  carrier := (D.domain (boundary c d h)).Surface
  orientation := -(D.domain (boundary c d h)).orientation
  inCollar := D.inEnd c d h
  outCollar := D.outEnd c d h
  isOpenEmbedding_inCollar := (D.domain (boundary c d h)).isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id)
  isOpenEmbedding_outCollar := (D.domain (boundary c d h)).isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inr.prodMap Topology.IsOpenEmbedding.id)
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_inEnd c d h
  isLocalDiffeomorph_outCollar := D.isLocalDiffeomorph_outEnd c d h
  isOrientationPreserving_inCollar := by
    refine isOrientationPreserving_circlePower_prod
      ((D.isLocalDiffeomorph_inEnd c d h).mdifferentiable (by simp)) fun i => ?_
    refine (D.domain (boundary c d h)).isOrientationPreserving_collar_comp
      (ι := Sum.inl ∘ circlePowerIncl _ i)
      (fun u => (isLocalDiffeomorph_circlePowerIncl _ i u).comp _ _ (isLocalDiffeomorph_inl _))
      (isOrientationPreserving_neg_neg_iff.2
        (D.domain (boundary c d h)).isOrientationPreserving_val) ?_
    have := D.isOrientationPreserving_endCollar (c i) true
    rw [if_pos rfl] at this
    convert this using 1
    funext ⟨u, t⟩
    simp [domain, PlanarDomain.collarMap, collarMap, boundary, boundaryPoint, circleIndex_incl,
        circleAngle_incl]
  isOrientationReversing_outCollar := by
    rw [IsOrientationReversing, neg_neg]
    refine isOrientationPreserving_circlePower_prod
      ((D.isLocalDiffeomorph_outEnd c d h).mdifferentiable (by simp)) fun i => ?_
    refine (D.domain (boundary c d h)).isOrientationPreserving_collar_comp
      (ι := Sum.inr ∘ circlePowerIncl _ i)
      (fun u => (isLocalDiffeomorph_circlePowerIncl _ i u).comp _ _ (isLocalDiffeomorph_inr _))
      (D.domain (boundary c d h)).isOrientationPreserving_val ?_
    have := D.isOrientationPreserving_endCollar (d i) false
    rw [if_neg Bool.false_ne_true] at this
    convert this using 1
    funext ⟨u, t⟩
    simp [domain, PlanarDomain.collarMap, collarMap, boundary, boundaryPoint, circleIndex_incl,
        circleAngle_incl]
  disjoint_collars := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl (congrArg Prod.fst
      ((D.domain (boundary c d h)).isOpenEmbedding_collar.injective hy))
  boundary_eq := by
    rw [(D.domain (boundary c d h)).boundary_eq]
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x | y, t⟩, ht, rfl⟩
      · exact .inl ⟨(x, t), ht, rfl⟩
      · exact .inr ⟨(y, t), ht, rfl⟩
    · rintro (⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩)
      · exact ⟨(Sum.inl x, t), ht, rfl⟩
      · exact ⟨(Sum.inr y, t), ht, rfl⟩

end Canon.Manifold.HoledDisc
