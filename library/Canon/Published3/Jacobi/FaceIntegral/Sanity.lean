/-
Tests for the integral over a face of the configurations of points on a moving knot and in space.
-/
import Canon.Published3.Jacobi.EdgeFormProduct.Sanity
import Canon.Published3.Jacobi.FaceIntegral
import Canon.Published3.Jacobi.PrincipalFace.Sanity
import Canon.Published3.Jacobi.TangentAreaForm.Sanity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Tests for `Canon.Published3.Jacobi.FaceIntegral`

* for the vectors between the points of configurations the form is the integrand of the
  configuration space integral of a knot;
* the vectors from colliding vertices to another vertex are equal;
* when the two ends of a chord run together, the form is that of the area swept out by the tangent
  directions, and it is zero for a knot at rest;
* for helices whose tangent directions cover the sphere once the integral is `2`;
* of four points on the knot, the second one comes after the first where these collide.
-/

noncomputable section

namespace Published3.FaceIntegralSanity

open Filter Topology Jacobi Jacobi.Diagram Manifold MeasureTheory TangentAreaFormSanity

variable {t s : ℕ}

/-- Property: where the vectors are the differences of points of the vertices, the form is the
product of the area forms at these points. -/
theorem edgeVectorForm_eq {D : Diagram (Fin t) (Fin s)} {c : (Fin s → ℝ) × (Fin t → Space)}
    {x : HalfEdge (Fin t) (Fin s) → (Fin s → ℝ) × (Fin t → Space) → Space}
    {p : Fin t ⊕ Fin s → Space} {w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space}
    (hp : ∀ h ∈ D.edgeTails, p (vertexOf (D.pair h)) - p (vertexOf h) = x h c)
    (hw : ∀ a, ∀ h ∈ D.edgeTails, w a (vertexOf (D.pair h)) - w a (vertexOf h) =
      lineDeriv ℝ (x h) c (coordinateBasis a)) :
    edgeVectorForm D x c = edgeFormProduct D p w := by
  rw [edgeVectorForm, edgeFormProduct, directionFormValue]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun h hh => ?_
  rw [← hp h hh, ← hw _ h hh, ← hw _ h hh]

theorem knotCoordinateVector_eq (γ : ℝ → Space) (c : (Fin s → ℝ) × (Fin t → Space))
    (a : HalfEdge (Fin t) (Fin s)) (v : Fin t ⊕ Fin s) : knotCoordinateVector γ c a v =
      Sum.elim (coordinateBasis a).2 (fun m => (coordinateBasis a).1 m • deriv γ (c.1 m)) v := by
  rcases a with ⟨j, k⟩ | l <;> rcases v with i | m <;>
    simp [knotCoordinateVector, coordinateBasis, Pi.single_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- Property: for the vectors between the points of configurations it is the form that is
integrated over the configuration space of a knot. -/
theorem edgeVectorForm_knotPosition (D : Diagram (Fin t) (Fin s)) {γ : ℝ → Space}
    (hγ : Differentiable ℝ γ) (c : (Fin s → ℝ) × (Fin t → Space)) :
    edgeVectorForm D
      (fun h c => knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)) c =
      D.knotConfigurationDensity D.edgeTails γ c := by
  refine edgeVectorForm_eq (fun _ _ => rfl) fun a h _ => ?_
  have key : ∀ v, HasDerivAt (fun r : ℝ => knotPosition γ (c + r • coordinateBasis a) v)
      (knotCoordinateVector γ c a v) 0 := by
    intro v
    rw [knotCoordinateVector_eq]
    rcases v with i | m
    · exact (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((coordinateBasis a).2 i)).const_add (c.2 i) : HasDerivAt
          (fun r : ℝ => c.2 i + r • (coordinateBasis a).2 i) ((coordinateBasis a).2 i) 0)
    · have h1 : HasDerivAt (fun r : ℝ => c.1 m + r • (coordinateBasis a).1 m)
          ((coordinateBasis a).1 m) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((coordinateBasis a).1 m)).const_add (c.1 m)
      refine HasDerivAt.scomp (h := fun r : ℝ => c.1 m + r • (coordinateBasis a).1 m) 0 ?_ h1
      simpa using (hγ (c.1 m)).hasDerivAt
  exact ((key _).sub (key _)).deriv.symm

/-- Property: the configurations near a point of the face are those for which the screen is the limit
of the relative positions. -/
theorem expand_eq (F : KnotFace t s) : F.expand = KnotFaceSanity.expand F := rfl

/-- Property: seen from a vertex that does not collide, the colliding vertices are at one place. -/
theorem edgeVector_eq_of_mem {F : KnotFace t s} {v v' w : Fin t ⊕ Fin s} (hv : v ∈ F.colliding)
    (hv' : v' ∈ F.colliding) (hw : w ∉ F.colliding) (γ : ℝ → Space)
    (c : (Fin s → ℝ) × (Fin t → Space)) : F.edgeVector γ c v w = F.edgeVector γ c v' w := by
  rw [KnotFace.edgeVector, KnotFace.edgeVector, if_neg fun h => hw h.2, if_neg fun h => hw h.2,
    KnotFace.collapsed, KnotFace.collapsed, KnotFace.collapsed, if_pos hv, if_pos hv']

/-- Value: the first two of four points on a line collide at `1`, and the third is at `3`.  The
vector from the second to the third has the length `2`. -/
theorem edgeVector_line : (KnotFace.legPair 0 (by norm_num) (0 : Fin 4)).edgeVector
    (fun u => EuclideanSpace.single 0 u) (![1, 5, 3, 7], ![]) (Sum.inr 1) (Sum.inr 2) =
      EuclideanSpace.single 0 2 := by
  have h : EuclideanSpace.single (0 : Fin 3) (3 : ℝ) - EuclideanSpace.single 0 1 =
      EuclideanSpace.single 0 2 := by
    ext i
    fin_cases i <;> norm_num
  exact h

/-- Value: coordinates whose part in the screen has the norm `exp (-1)` stand for the time `1`. -/
theorem time_exp : (KnotFace.legPair 0 le_rfl (0 : Fin 2)).time (![0, Real.exp (-1)], ![]) = 1 := by
  have h : (KnotFace.legPair 0 le_rfl (0 : Fin 2)).colliding.erase
      (KnotFace.legPair 0 le_rfl (0 : Fin 2)).anchor = {Sum.inr 1} := by decide
  rw [KnotFace.time, h, Finset.sum_singleton]
  change -Real.log (Real.sqrt (Real.exp (-1) ^ 2)) = 1
  rw [Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp, neg_neg]

/-- Value: so do the coordinates of this norm of a free point that meets the knot. -/
theorem time_free : (KnotFace.legVertex (0 : Fin 1) (0 : Fin 1)).time
    (![0], ![EuclideanSpace.single 0 (Real.exp (-1))]) = 1 := by
  have h : (KnotFace.legVertex (0 : Fin 1) (0 : Fin 1)).colliding.erase
      (KnotFace.legVertex (0 : Fin 1) (0 : Fin 1)).anchor = {Sum.inl 0} := by decide
  rw [KnotFace.time, h, Finset.sum_singleton]
  change -Real.log (Real.sqrt (‖EuclideanSpace.single (0 : Fin 3) (Real.exp (-1))‖ ^ 2)) = 1
  rw [Real.sqrt_sq (norm_nonneg _), PiLp.norm_single, Real.norm_of_nonneg
    (Real.exp_pos _).le, Real.log_exp, neg_neg]

/-- The face on which the two ends of a single chord collide. -/
abbrev chordFace : KnotFace 0 2 := KnotFace.legPair 0 le_rfl 0

variable {c : (Fin 2 → ℝ) × (Fin 0 → Space)}

theorem time_chordFace : chordFace.time c = -Real.log |c.1 1| := by
  have h : chordFace.colliding.erase chordFace.anchor = {Sum.inr 1} := by decide
  rw [KnotFace.time, h, Finset.sum_singleton]
  exact congrArg (fun r => -Real.log r) (Real.sqrt_sq_eq_abs _)

theorem edgeVector_chordFace (γ : ℝ → Space) :
    chordFace.edgeVector γ c (Sum.inr 0) (Sum.inr 1) = c.1 1 • deriv γ (c.1 0) := by
  have h1 : chordFace.screen γ c (Sum.inr 1) = c.1 1 • deriv γ (c.1 0) :=
    KnotFaceSanity.screen_of_ne ⟨by decide, by decide⟩
  have h0 : chordFace.screen γ c (Sum.inr 0) = 0 := KnotFaceSanity.screen_of_eq fun h => h.2 rfl
  rw [KnotFace.edgeVector, if_pos ⟨by decide, by decide⟩, h1, h0, sub_zero]

/-- Value: for one chord the form is the area form at its vector, on the derivatives of the vector
by the two parameters. -/
theorem edgeVectorForm_singleChord
    (x : HalfEdge (Fin 0) (Fin 2) → (Fin 2 → ℝ) × (Fin 0 → Space) → Space) :
    edgeVectorForm singleChord x c = solidAngleForm (x (Sum.inr 0) c)
      ![lineDeriv ℝ (x (Sum.inr 0)) c (Pi.single 0 1, 0),
        lineDeriv ℝ (x (Sum.inr 0)) c (Pi.single 1 1, 0)] := by
  have h : ∀ h ∈ singleChord.edgeTails, h = Sum.inr 0 := by decide
  rw [edgeVectorForm_eq (p := Sum.elim (fun _ => 0) ![0, x (Sum.inr 0) c])
    (w := fun a => Sum.elim (fun _ => 0) ![0, lineDeriv ℝ (x (Sum.inr 0)) c (coordinateBasis a)]),
    EdgeFormProductSanity.edgeFormProduct_singleChord]
  · simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rfl
  · intro a ha
    rw [h a ha]
    exact sub_zero _
  · intro b a ha
    rw [h a ha]
    exact sub_zero _

/-- Value: the direction of `(1, x, y)` at the origin, with one unit of area out of `4π`. -/
theorem edgeVectorForm_plane : edgeVectorForm singleChord (fun _ c => !₂[1, c.1 0, c.1 1])
    (![0, 0], ![]) = (4 * Real.pi)⁻¹ := by
  have h0 : lineDeriv ℝ (fun c : (Fin 2 → ℝ) × (Fin 0 → Space) => (!₂[1, c.1 0, c.1 1] : Space))
      (![0, 0], ![]) (Pi.single 0 1, 0) = !₂[0, 1, 0] := by
    refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_vec (hasDerivAt_const _ 1)
      (hasDerivAt_id 0) (hasDerivAt_const _ 0)) (.of_forall fun r => ?_)).deriv
    simp [Matrix.vecHead, Matrix.vecTail]
  have h1 : lineDeriv ℝ (fun c : (Fin 2 → ℝ) × (Fin 0 → Space) => (!₂[1, c.1 0, c.1 1] : Space))
      (![0, 0], ![]) (Pi.single 1 1, 0) = !₂[0, 0, 1] := by
    refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_vec (hasDerivAt_const _ 1)
      (hasDerivAt_const _ 0) (hasDerivAt_id 0)) (.of_forall fun r => ?_)).deriv
    simp [Matrix.vecHead, Matrix.vecTail]
  rw [edgeVectorForm_singleChord, h0, h1, SolidAngle.apply_eq_det, Matrix.det_fin_three]
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem solidAngleForm_dilated {x : ℝ} (hx : x ≠ 0) (G U T : Space) :
    solidAngleForm (x • G) ![x • U, G - T] = -(|x|⁻¹ * solidAngleForm G ![U, T]) := by
  have h : (|x| ^ 3)⁻¹ * x ^ 2 = |x|⁻¹ := by
    rw [← sq_abs]
    field_simp [abs_ne_zero.2 hx]
  rw [SolidAngle.apply_eq_det, SolidAngle.apply_eq_det, Matrix.det_fin_three, Matrix.det_fin_three,
    norm_smul, Real.norm_eq_abs, mul_pow, ← h, mul_inv, mul_inv (_ * _) (‖G‖ ^ 3), mul_inv]
  simp
  ring

/-- The integrand for a single chord whose ends collide. -/
abbrev chordForm (γ : ℝ → ℝ → Space) (c : (Fin 2 → ℝ) × (Fin 0 → Space)) : ℝ :=
  edgeVectorForm singleChord (fun h c => chordFace.edgeVector (γ (chordFace.time c)) c
    (vertexOf h) (vertexOf (singleChord.pair h))) c

/-- Value: when the ends of a chord run together, the form is that of the area swept out by the
tangent directions, divided by the norm of the coordinate in the screen. -/
theorem chordForm_eq {γ : ℝ → ℝ → Space} (hc : c.1 1 ≠ 0)
    (hγ : DifferentiableAt ℝ (fun τ => deriv (γ τ) (c.1 0)) (-Real.log |c.1 1|))
    (hγ' : DifferentiableAt ℝ (deriv (γ (-Real.log |c.1 1|))) (c.1 0)) :
    chordForm γ c = -(|c.1 1|⁻¹ * tangentAreaForm γ (-Real.log |c.1 1|) (c.1 0)) := by
  have hX : (fun c => chordFace.edgeVector (γ (chordFace.time c)) c
      (vertexOf (Sum.inr 0)) (vertexOf (singleChord.pair (Sum.inr 0)))) =
      fun c => c.1 1 • deriv (γ (-Real.log |c.1 1|)) (c.1 0) := funext fun c => by
    rw [time_chordFace]
    exact edgeVector_chordFace _
  rw [chordForm, edgeVectorForm_singleChord, hX, tangentAreaForm]
  set τ := -Real.log |c.1 1| with hτ
  have h0 : lineDeriv ℝ (fun c : (Fin 2 → ℝ) × (Fin 0 → Space) =>
      c.1 1 • deriv (γ (-Real.log |c.1 1|)) (c.1 0)) c (Pi.single 0 1, 0) =
      c.1 1 • deriv (deriv (γ τ)) (c.1 0) := by
    refine HasLineDerivAt.lineDeriv ?_
    have h1 : HasDerivAt (deriv (γ τ)) (deriv (deriv (γ τ)) (c.1 0)) (c.1 0 + 0) := by
      rw [add_zero]
      exact hγ'.hasDerivAt
    refine ((h1.comp_const_add (c.1 0) 0).const_smul (c.1 1)).congr_of_eventuallyEq
      (.of_forall fun r => ?_)
    simp [hτ]
  have h1 : lineDeriv ℝ (fun c : (Fin 2 → ℝ) × (Fin 0 → Space) =>
      c.1 1 • deriv (γ (-Real.log |c.1 1|)) (c.1 0)) c (Pi.single 1 1, 0) =
      deriv (γ τ) (c.1 0) - deriv (fun σ => deriv (γ σ) (c.1 0)) τ := by
    refine HasLineDerivAt.lineDeriv ?_
    have h2 : HasDerivAt (fun r : ℝ => c.1 1 + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    have h3 : HasDerivAt (fun r : ℝ => -Real.log |c.1 1 + r|) (-(c.1 1)⁻¹) 0 := by
      simp only [Real.log_abs]
      have := (h2.log (by rwa [add_zero])).fun_neg
      rwa [add_zero, one_div] at this
    have h4 : HasDerivAt (fun r : ℝ => deriv (γ (-Real.log |c.1 1 + r|)) (c.1 0))
        (-(c.1 1)⁻¹ • deriv (fun σ => deriv (γ σ) (c.1 0)) τ) 0 := by
      refine HasDerivAt.scomp (h := fun r : ℝ => -Real.log |c.1 1 + r|)
        (g₁ := fun σ => deriv (γ σ) (c.1 0)) 0 ?_ h3
      rw [add_zero]
      exact hγ.hasDerivAt
    have h5 := h2.fun_smul h4
    rw [add_zero, one_smul, smul_smul, mul_neg, mul_inv_cancel₀ hc, neg_smul, one_smul,
      neg_add_eq_sub] at h5
    refine h5.congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp
  rw [h0, h1, show chordFace.edgeVector (γ (chordFace.time c)) c (vertexOf (Sum.inr 0))
    (vertexOf (singleChord.pair (Sum.inr 0))) = c.1 1 • deriv (γ τ) (c.1 0) from congrFun hX c,
    solidAngleForm_dilated hc]

/-- Value: at the time `0` the tangent vectors of the parabolas sweep out one unit of area, out of
`4π`, and the boundary of the configurations is oriented against it. -/
theorem chordForm_parabola : chordForm parabola (![0, 1], ![]) = -(4 * Real.pi)⁻¹ := by
  have h1 : -Real.log |(![0, 1] : Fin 2 → ℝ) 1| = 0 := by simp
  rw [chordForm_eq (by simp), h1]
  · simpa using tangentAreaForm_parabola
  · rw [funext fun τ => deriv_parabola τ _]
    exact (hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_id _)).differentiableAt
  · rw [funext (deriv_parabola _)]
    exact (hasDerivAt_vec (hasDerivAt_const _ _) (hasDerivAt_id _)
      (hasDerivAt_const _ _)).differentiableAt

theorem deriv_helix_ne_zero (τ u : ℝ) : deriv (helix τ) u ≠ 0 := fun h => by
  have h1 := congrArg (fun x : Space => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) (deriv_helix τ u ▸ h)
  simp at h1
  nlinarith [Real.sin_sq_add_cos_sq τ, Real.sin_sq_add_cos_sq u]

theorem differentiable_helix (τ : ℝ) : Differentiable ℝ (helix τ) := fun u =>
  differentiableAt_of_deriv_ne_zero (deriv_helix_ne_zero τ u)

theorem mem_domain_helix (hc : c.1 1 ≠ 0) (τ : ℝ) : c ∈ chordFace.domain (helix τ) := by
  refine (PrincipalFaceSanity.mem_domain_legPair _ _).2
    ⟨smul_ne_zero hc (deriv_helix_ne_zero _ _), fun v hv w hw _ => ?_⟩
  have h : ∀ v : Fin 0 ⊕ Fin 2, v ≠ Sum.inr (0 + 1) → v = Sum.inr 0 := by decide
  rw [h v hv, h w hw]

theorem eventually_mem_helix (hc : c.1 1 ≠ 0) (h0 : c.1 0 ∈ Set.Ioo 0 (2 * Real.pi)) (τ : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0,
      chordFace.expand (helix τ) c ε ∈ singleChord.knotConfigurationDomain (helix τ) := by
  have h1 : Tendsto (fun ε : ℝ => c.1 0 + ε * c.1 1) (𝓝[>] 0) (𝓝 (c.1 0)) := by
    have : Tendsto (fun ε : ℝ => c.1 0 + ε * c.1 1) (𝓝 0) (𝓝 (c.1 0 + 0 * c.1 1)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (Ioo_mem_nhds h0.1 h0.2), self_mem_nhdsWithin,
    KnotFaceSanity.eventually_injective (differentiable_helix τ _) (mem_domain_helix hc τ)]
    with ε h2 h3 h4
  have e0 : (chordFace.expand (helix τ) c ε).1 0 = c.1 0 := rfl
  have e1 : (chordFace.expand (helix τ) c ε).1 1 = c.1 0 + ε * c.1 1 := rfl
  refine ⟨fun l => ?_, ?_, h4⟩
  · fin_cases l
    · exact ⟨h0.1.le, h0.2⟩
    · exact ⟨h2.1.le, h2.2⟩
  · rcases lt_or_gt_of_ne hc with h | h
    · refine ⟨[1, 0], ⟨1, rfl⟩, ?_⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, e0, e1]
      simpa using mul_neg_of_pos_of_neg h3 h
    · refine ⟨[0, 1], ⟨0, rfl⟩, ?_⟩
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, e0, e1]
      simpa using mul_pos h3 h

/-- The coordinates in the screen that stand for the times from `0` to `π`. -/
abbrev times : Set ℝ := {x | x ≠ 0 ∧ -Real.log |x| ∈ Set.Icc 0 Real.pi}

/-- The coordinates with a parameter in the open period that stand for these times. -/
abbrev box : Set ((Fin 2 → ℝ) × (Fin 0 → Space)) :=
  {c | c.1 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ c.1 1 ∈ times}

/-- Value: up to a null set the track of this face is this box. -/
theorem track_helix : chordFace.track singleChord helix 0 Real.pi =ᵐ[volume] box := by
  have h0 : ∀ᵐ c : (Fin 2 → ℝ) × (Fin 0 → Space), c.1 0 ≠ 0 :=
    ((Measure.quasiMeasurePreserving_eval (fun _ => volume) 0).comp
      Measure.quasiMeasurePreserving_fst).ae (compl_mem_ae_iff.2 (measure_singleton 0))
  filter_upwards [h0] with c hc
  refine propext ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨ε, hε⟩ := h3.exists
    have h4 := hε.1 0
    refine ⟨⟨lt_of_le_of_ne h4.1 (Ne.symm hc), h4.2⟩, fun h5 => ?_, time_chordFace (c := c) ▸ h1⟩
    exact ((PrincipalFaceSanity.mem_domain_legPair _ _).1 h2).1 (by simp [h5])
  · rwa [time_chordFace]
  · exact mem_domain_helix h2 _
  · exact eventually_mem_helix h2 h1 _

theorem integral_times :
    ∫ x, times.indicator (fun x => |x|⁻¹ * Real.sin (-Real.log |x|)) x = 4 := by
  set K : ℝ → ℝ := (Set.Icc (Real.exp (-Real.pi)) 1).indicator
    fun x => x⁻¹ * Real.sin (-Real.log x) with hK
  have h1 : times.indicator (fun x => |x|⁻¹ * Real.sin (-Real.log |x|)) = fun x => K |x| := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp [hK, Real.exp_pos]
    · have h2 : x ∈ times ↔ |x| ∈ Set.Icc (Real.exp (-Real.pi)) 1 := by
        have h3 := abs_pos.2 hx
        rw [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Icc, neg_nonneg, neg_le,
          ← Real.le_log_iff_exp_le h3, Real.log_nonpos_iff h3.le]
        tauto
      by_cases h3 : |x| ∈ Set.Icc (Real.exp (-Real.pi)) 1
      · rw [Set.indicator_of_mem (h2.2 h3), hK, Set.indicator_of_mem h3]
      · rw [Set.indicator_of_notMem (fun h => h3 (h2.1 h)), hK, Set.indicator_of_notMem h3]
  have h4 : Set.Icc (Real.exp (-Real.pi)) 1 ⊆ Set.Ioi 0 := fun x hx =>
    (Real.exp_pos _).trans_le hx.1
  have h5 : Real.exp (-Real.pi) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 Real.pi_pos.le)
  rw [h1, integral_comp_abs, hK, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.2 h4, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h5,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.cos (Real.log x))]
  · simp
    norm_num
  · intro x hx
    rw [Set.uIcc_of_le h5] at hx
    have := (Real.hasDerivAt_log (h4 hx).ne').cos
    rwa [Real.sin_neg, mul_comm]
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [Set.uIcc_of_le h5] at hx
    have h6 : x ≠ 0 := (h4 hx).ne'
    exact ((continuousAt_id.inv₀ h6).mul
      (Real.continuous_sin.continuousAt.comp (Real.continuousAt_log h6).neg)).continuousWithinAt

theorem integral_mul (f g : ℝ → ℝ) :
    ∫ c : (Fin 2 → ℝ) × (Fin 0 → Space), f (c.1 0) * g (c.1 1) = (∫ x, f x) * ∫ x, g x := by
  have h1 := integral_prod_mul (μ := (volume : Measure (Fin 2 → ℝ)))
    (ν := (volume : Measure (Fin 0 → Space))) (fun x => f (x 0) * g (x 1)) (fun _ => (1 : ℝ))
  have h2 := integral_fin_nat_prod_volume_eq_prod (n := 2) (E := fun _ => ℝ) ![f, g]
  simp only [Fin.prod_univ_two] at h2
  simp only [mul_one] at h1
  refine h1.trans ?_
  rw [integral_const, smul_eq_mul, mul_one]
  have h3 : (volume : Measure (Fin 0 → Space)).real Set.univ = 1 := by
    simp [Measure.real, volume_pi]
  rw [h3, mul_one]
  exact h2

theorem chordForm_helix (hc : c.1 1 ≠ 0) :
    chordForm helix c = (4 * Real.pi)⁻¹ * (|c.1 1|⁻¹ * Real.sin (-Real.log |c.1 1|)) := by
  rw [chordForm_eq hc, tangentAreaForm_helix]
  · ring
  · rw [funext fun τ => deriv_helix τ _]
    exact (hasDerivAt_vec ((Real.hasDerivAt_sin _).mul_const _) ((Real.hasDerivAt_sin _).mul_const _)
      (Real.hasDerivAt_cos _)).differentiableAt
  · rw [funext (deriv_helix _)]
    exact (hasDerivAt_vec ((Real.hasDerivAt_cos _).const_mul _) ((Real.hasDerivAt_sin _).const_mul _)
      (hasDerivAt_const _ _)).differentiableAt

/-- Value: while the tangent directions of a family of helices cover the sphere once, the face on
which the ends of a single chord collide contributes `2`, once for each order of the ends. -/
theorem variation_helix : chordFace.variation singleChord helix 0 Real.pi = 2 := by
  have h1 : MeasurableSet times :=
    (measurableSet_singleton 0).compl.inter
      (measurableSet_Icc.preimage (Real.measurable_log.comp continuous_abs.measurable).neg)
  have h2 : MeasurableSet box :=
    (measurableSet_Ioo.preimage ((measurable_pi_apply 0).comp measurable_fst)).inter
      (h1.preimage ((measurable_pi_apply 1).comp measurable_fst))
  have h3 : ∀ c, box.indicator (chordForm helix) c =
      (Set.Ioo 0 (2 * Real.pi)).indicator (fun _ => (4 * Real.pi)⁻¹) (c.1 0) *
        times.indicator (fun x => |x|⁻¹ * Real.sin (-Real.log |x|)) (c.1 1) := by
    intro c
    by_cases h4 : c.1 0 ∈ Set.Ioo 0 (2 * Real.pi)
    · by_cases h5 : c.1 1 ∈ times
      · rw [Set.indicator_of_mem (show c ∈ box from ⟨h4, h5⟩), Set.indicator_of_mem h4,
          Set.indicator_of_mem h5, chordForm_helix h5.1]
      · rw [Set.indicator_of_notMem fun h : c ∈ box => h5 h.2, Set.indicator_of_notMem h5, mul_zero]
    · rw [Set.indicator_of_notMem fun h : c ∈ box => h4 h.1, Set.indicator_of_notMem h4, zero_mul]
  rw [KnotFace.variation, setIntegral_congr_set track_helix, ← integral_indicator h2]
  refine (integral_congr_ae (.of_forall h3)).trans ?_
  rw [integral_mul, integral_times, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le Real.two_pi_pos.le, smul_eq_mul]
  field_simp
  norm_num

/-- The face on which the first two of four points on the knot collide. -/
abbrev pairFace : KnotFace 0 4 := KnotFace.legPair 0 (by norm_num) 0

theorem time_pairFace {c : (Fin 4 → ℝ) × (Fin 0 → Space)} :
    pairFace.time c = -Real.log |c.1 1| := by
  have h : pairFace.colliding.erase pairFace.anchor = {Sum.inr 1} := by decide
  rw [KnotFace.time, h, Finset.sum_singleton]
  exact congrArg (fun r => -Real.log r) (Real.sqrt_sq_eq_abs _)

/-- Example: of the four points at the parameters `1, 1, 2, 3`, the second comes after the first. -/
theorem mem_track_pairFace :
    (![1, 1, 2, 3], ![]) ∈ pairFace.track EdgeFormProductSanity.twoChords parabola 0 0 := by
  have h0 : ∀ τ, Function.Injective (parabola τ) := fun τ u v h => by
    simpa [parabola] using congrArg (fun x : Space => x 0) h
  have h1 : ∀ τ u, deriv (parabola τ) u ≠ 0 := fun τ u h => by
    simpa using congrFun (congrArg WithLp.ofLp ((deriv_parabola τ u).symm.trans h)) 0
  have h2 : (![1, 1, 2, 3], ![]) ∈ pairFace.domain (parabola 0) := by
    refine (PrincipalFaceSanity.mem_domain_legPair _ _).2
      ⟨smul_ne_zero one_ne_zero (h1 _ _), ?_⟩
    rintro (v | v) hv (w | w) hw h
    · exact v.elim0
    · exact v.elim0
    · exact w.elim0
    · have h3 := h0 0 h
      fin_cases v <;> fin_cases w <;> simp_all
  have h3 : pairFace.time (![1, 1, 2, 3], ![]) = 0 := by
    rw [time_pairFace]
    simp
  refine ⟨by rw [h3]; simp, h3 ▸ h2, ?_⟩
  rw [h3]
  filter_upwards [Ioo_mem_nhdsGT one_pos, KnotFaceSanity.eventually_injective
    (differentiableAt_of_deriv_ne_zero (h1 0 _)) h2] with ε h4 h5
  have e : (pairFace.expand (parabola 0) (![1, 1, 2, 3], ![]) ε).1 = ![1, 1 + ε * 1, 2, 3] := by
    funext l
    fin_cases l <;> rfl
  have h6 : 3 < 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨fun l => ?_, ⟨[0, 1, 2, 3], ⟨0, rfl⟩, ?_⟩, h5⟩
  · rw [e]
    fin_cases l <;> constructor <;> simp <;> linarith [h4.1, h4.2]
  · rw [e]
    simp
    exact ⟨h4.1, ⟨by linarith [h4.2], by linarith [h4.2]⟩, by norm_num⟩

/-- Non-example: a second point that comes before the first is out of order. -/
theorem notMem_track_pairFace (γ : ℝ → ℝ → Space) (a b : ℝ) :
    (![1, -1, 2, 3], ![]) ∉ pairFace.track EdgeFormProductSanity.twoChords γ a b := by
  rintro ⟨-, -, h⟩
  obtain ⟨ε, ⟨-, ⟨r, hr, hr'⟩, -⟩, hε⟩ := (h.and self_mem_nhdsWithin).exists
  have e : (pairFace.expand (γ (pairFace.time (![1, -1, 2, 3], ![]))) (![1, -1, 2, 3], ![]) ε).1 =
      ![1, 1 + ε * -1, 2, 3] := by
    funext l
    fin_cases l <;> rfl
  rw [e] at hr'
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.1 hr.symm
  rw [List.length_finRange] at hn
  have hε : 0 < ε := hε
  interval_cases n <;> simp [List.finRange_succ] at hr' <;> linarith

end Published3.FaceIntegralSanity

end
