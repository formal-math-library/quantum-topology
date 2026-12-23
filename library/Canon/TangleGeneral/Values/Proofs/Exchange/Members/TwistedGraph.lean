import Canon.TangleGeneral.Values.Proofs.Exchange.Members.BentMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.FlippedMember
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.TwistLoop

/-!
# From the twisted member of a height to the member turning the other way

The turning vectors of the member of a height followed by those of the loop, and those of the
member turning the other way, have nonnegative last coordinates, which vanish only along the axis
of space.  So the segments between them vanish nowhere.  Negated they are the vectors of
hypersurfaces of the negated equation, one family from the twisted member to the other one.

## Main definitions

* `TangleGeneral.Values.Hypersurface.ofHeightTwist`: the hypersurfaces of the segments.
* `TangleGeneral.Values.twistEdge`: the edge over the extended segment.

## Main results

* `TangleGeneral.Values.constMark_twistEdge_spatial_zero`: **it starts at the twisted member.**
* `TangleGeneral.Values.twistEdge_spatial_one`: **it ends at the member turning the other way.**
* `TangleGeneral.Values.constMark_twistEdge_mem`: **classes with the member contain it.**
-/

open CategoryTheory Opposite Set Function Module HigherBord HigherTangle
open TangleGeneral.Continuous (constMark markedSub MarkCondition)
open TangleGeneral.Labels (baseMap)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {j n l m : ℕ}

/-- Lines with one span give one plane. -/
theorem addLinePlane_eq_of_span
    {v v' : {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) // v ∈ (fixedPlane j n)ᗮ ∧ v ≠ 0}}
    (h : ℝ ∙ v.1 = ℝ ∙ v'.1) :
    addLinePlane Hypersurface.finrank_normal v = addLinePlane Hypersurface.finrank_normal v' :=
  Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (addLinePlane _ v).2.1
    (addLinePlane _ v').2.1).2 ((toSubmodule_addLinePlane _ v).trans
      ((congrArg (fixedPlane j n ⊔ ·) h).trans (toSubmodule_addLinePlane _ v').symm)))

/-- Along the axis of space the loop starts. -/
theorem twistVector_one :
    twistVector j n 1 = Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1 := by
  simp [twistVector]

/-- The fixed coordinates of the loop vanish. -/
theorem twistVector_fixedAxis (c : ℝ) (a : Fin j) : twistVector j n c (fixedAxis a) = 0 := by
  have h₁ : fixedAxis (n := n + 1) a ≠ Fin.castAdd (n + 1) (Fin.last j) :=
    Fin.ne_of_val_ne (by simp; omega)
  have h₂ : fixedAxis (n := n + 1) a ≠ topAxis j (n + 1) :=
    Fin.ne_of_val_ne (by simp [topAxis]; omega)
  simp [twistVector, h₁, h₂]

/-! ### The vectors -/

section Segment

variable (f : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)

/-- The vectors of the member of a height followed by those of the loop. -/
def doubledLine (p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval) :
    Fin (j + 1 + (n + 1)) → ℝ :=
  bentLine f (fun _ => 1) (p.1, Set.projIcc 0 1 zero_le_one (2 * p.2)) +
    twistVector j n (min 1 (3 - 4 * p.2)) - twistVector j n 1

/-- The vectors of the member turning the other way. -/
def flippedLine (p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval) :
    Fin (j + 1 + (n + 1)) → ℝ :=
  bentLine f (fun _ => 1) p - (2 * (p.2 : ℝ)) • twistVector j n 1

/-- The negated segment between them. -/
def twistLine (u : C(ExtSimplex l, unitInterval))
    (p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval) :
    Fin (j + 1 + (n + 1)) → ℝ :=
  -((1 - (u p.1.2 : ℝ)) • doubledLine f p + (u p.1.2 : ℝ) • flippedLine f p)

/-- The gradient of a negated equation. -/
theorem gradient_neg (g : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (i : Fin (j + 1 + n)) :
    gradient (fun x => -g x) q i = -gradient g q i := by
  simp [gradient, fderiv_fun_neg]

/-- The zeros of a negated equation. -/
theorem isZero_neg_iff {K : Fin (j + 1 + n) → ℕ} {J : ∀ i, IntSimplex (K i) l}
    {g : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l} :
    IsZero J (fun x => -g x) q ↔ IsZero J g q := by
  simp [IsZero]

variable {f} (hf : ContDiff ℝ ∞ f)

include hf

/-- The last coordinates of the vectors of the member. -/
theorem bentLine_one_topAxis (q : (Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) (t : unitInterval) :
    bentLine f (fun _ => 1) (q, t) (topAxis j (n + 1)) = 1 - t := by
  rw [bentLine_topAxis hf]
  simp [heightLine, planeGradient, gradient_heightEqn_topAxis hf,
    castAdd_ne_topAxis.symm, show j ≤ (topAxis j (n + 1) : ℕ) by simp [topAxis]]

/-- The segments vanish nowhere. -/
theorem twistLine_ne_zero (u : C(ExtSimplex l, unitInterval))
    (p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval) : twistLine f u p ≠ 0 := by
  obtain ⟨q, t⟩ := p
  have he : twistVector j n 1 (topAxis j (n + 1)) = 0 := by
    simp [twistVector_one, castAdd_ne_topAxis.symm]
  have hone : ∀ r : unitInterval, r = 1 →
      bentLine f (fun _ => 1) (q, r) = twistVector j n 1 := fun r hr => by
    subst hr
    simp [bentLine, heightLine, twistVector_one]
  intro h
  have h' := neg_eq_zero.1 h
  have htop := congrFun h' (topAxis j (n + 1))
  set c := min 1 (3 - 4 * (t : ℝ)) with hc
  set r := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) with hr
  have hcabs : |c| ≤ 1 := by
    have := t.2.2
    exact abs_le.2 ⟨le_min (by norm_num) (by linarith), min_le_left _ _⟩
  simp only [doubledLine, flippedLine, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, bentLine_one_topAxis hf, he, mul_zero, sub_zero, ← hc, ← hr] at htop
  rw [show twistVector j n c (topAxis j (n + 1)) = 1 - |c| by
    simp [twistVector, castAdd_ne_topAxis.symm]] at htop
  obtain ⟨hu₀, hu₁⟩ := (u q.2).2
  rcases eq_or_ne (u q.2 : ℝ) 0 with e | e
  · rw [e] at htop h'
    have hr1 : r = 1 := Subtype.ext (show (r : ℝ) = 1 by linarith [r.2.2])
    have hc1 : |c| = 1 := by linarith [r.2.2]
    rw [zero_smul, add_zero, sub_zero, one_smul] at h'
    have h'' : twistVector j n c = 0 := by
      have := h'
      simp only [doubledLine, ← hr, ← hc, hone r hr1] at this
      rwa [add_sub_cancel_left] at this
    exact (twistVector_mem (j := j) (n := n) c).2 (by
      rw [h'']
      ext (a | i)
      · exact a.elim0
      · rfl)
  · have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by
      nlinarith [t.2.2, r.2.2, lt_of_le_of_ne hu₀ (Ne.symm e),
        mul_nonneg (sub_nonneg.2 hu₁) (add_nonneg (sub_nonneg.2 r.2.2) (sub_nonneg.2 hcabs))])
    have hne : twistVector j n 1 (Fin.castAdd (n + 1) (Fin.last j)) = 1 := by
      simp [twistVector_one]
    have h₁ := congrFun h' (Fin.castAdd (n + 1) (Fin.last j))
    have hr1 : r = 1 := by
      rw [hr, ht]
      exact Set.projIcc_of_right_le _ (by norm_num)
    have hc1 : c = -1 := by rw [hc, ht]; norm_num
    simp only [doubledLine, flippedLine, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, ← hc, ← hr, hone r hr1, hone t ht, hne, hc1] at h₁
    rw [ht] at h₁
    simp [twistVector] at h₁
    linarith

/-- They are continuous. -/
theorem continuous_twistLine (u : C(ExtSimplex l, unitInterval)) :
    Continuous (twistLine (j := j) f u) := by
  have hb := continuous_bentLine (j := j) f (fun _ : ExtSimplex l => (1 : ℝ)) hf continuous_const
  have hv : Continuous (twistVector j n) := continuous_pi fun i => by
    simp only [twistVector, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have ht : Continuous
      fun p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous fun p : ((Fin (j + 1 + (n + 1)) → ℝ) × ExtSimplex l) × unitInterval =>
      (u p.1.2 : ℝ) :=
    continuous_subtype_val.comp (u.continuous.comp (continuous_snd.comp continuous_fst))
  refine (((continuous_const.sub hu).smul (((hb.comp (continuous_fst.prodMk
    ((continuous_projIcc (h := zero_le_one' ℝ)).comp (continuous_const.mul ht)))).add
      (hv.comp (continuous_const.min (continuous_const.sub (continuous_const.mul ht))))).sub
        continuous_const)).add (hu.smul (hb.sub ?_))).neg
  exact (continuous_const.mul ht).smul continuous_const

variable {K : Fin (j + 1 + (n + 1)) → ℕ} (J : ∀ i, IntSimplex (K i) l)
  (hcut : ∀ x (s : ExtSimplex l), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily J →
    ∀ i t, (J i).a t s ≤ graphPoint j x (f (x, s.1)) i →
      graphPoint j x (f (x, s.1)) i ≤ (J i).b t s →
        ∃ a : Fin (n + 1), horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0)

/-- **The hypersurface of the segment.** -/
def Hypersurface.ofHeightTwist (u : C(ExtSimplex l, unitInterval)) :
    Hypersurface j (n + 1) l K where
  I := J
  eqn x := -heightEqn f x
  contDiff_eqn := (Hypersurface.ofHeight J f hf hcut).contDiff_eqn.neg
  exists_gradient_ne_zero q hq := by
    obtain ⟨a, ha, h⟩ := (Hypersurface.ofHeight J f hf hcut).exists_gradient_ne_zero q
      (isZero_neg_iff.1 hq)
    exact ⟨a, ha, by rw [gradient_neg]; exact neg_ne_zero.2 h⟩
  cut q hq i t ha hb := by
    obtain ⟨a, haj, hai, h⟩ := (Hypersurface.ofHeight J f hf hcut).cut q (isZero_neg_iff.1 hq)
      i t ha hb
    exact ⟨a, haj, hai, by rw [gradient_neg]; exact neg_ne_zero.2 h⟩
  line := twistLine f u
  continuous_line := continuous_twistLine hf u
  line_fixed p a := by
    simp [twistLine, doubledLine, flippedLine, bentLine_fixedAxis, twistVector_fixedAxis]
  line_ne_zero q _ t := twistLine_ne_zero hf u _
  line_zero q _ i hi := by
    rw [gradient_neg]
    simp [twistLine, doubledLine, flippedLine, bentLine, heightLine, planeGradient, hi]
    ring
  line_one q _ := by
    have e : twistVector j n (-1) = -twistVector j n 1 := by
      funext i
      simp [twistVector]
    simp [twistLine, doubledLine, flippedLine, bentLine, heightLine, ← twistVector_one,
      show min (1 : ℝ) (3 - 4) = -1 by norm_num, e,
      Set.projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 by norm_num)]
    module

/-- Its points are those of the graph. -/
theorem Hypersurface.ofHeightTwist_toBord (u : C(ExtSimplex l, unitInterval)) :
    (Hypersurface.ofHeightTwist hf J hcut u).toBord =
      (Hypersurface.ofHeightBent J f hf hcut (fun _ => 1) continuous_const).toBord :=
  PBordSimplex.ext rfl (Set.ext fun _ => isZero_neg_iff)

/-- Along maps of vertices it is that of the heights over the vertices. -/
theorem Hypersurface.toTang_ofHeightTwist_spatial (u : C(ExtSimplex l, unitInterval))
    (φ : Fin (m + 1) → Fin (l + 1)) {J' : ∀ i, IntSimplex (K i) m}
    {f' : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} (hf' : ContDiff ℝ ∞ f') (hcut')
    (u' : C(ExtSimplex m, unitInterval)) (hJ : ∀ i, (J i).spatial φ = J' i)
    (hfφ : ∀ x (s : ExtSimplex m), f (x, (ExtSimplex.map φ s).1) = f' (x, s.1))
    (huφ : ∀ s, u (ExtSimplex.map φ s) = u' s) :
    (Hypersurface.ofHeightTwist hf J hcut u).toTang.spatial φ =
      (Hypersurface.ofHeightTwist (j := j) hf' J' hcut' u').toTang := by
  have hgrad : ∀ x (s : ExtSimplex m),
      planeGradient (heightEqn f) (x, ExtSimplex.map φ s) =
        planeGradient (heightEqn (j := j) f') (x, s) := fun x s => by
    funext i
    rcases lt_or_exists_horizontalAxis i with h | ⟨a, rfl⟩ | rfl
    · simp [planeGradient, show ¬j ≤ (i : ℕ) by omega]
    · have e₁ : HasFDerivAt (fun z => f (z, (ExtSimplex.map φ s).1)) _
          (horizontal j (n + 1) x) :=
        (hf.differentiable (by simp) (horizontal j (n + 1) x,
          (ExtSimplex.map φ s).1)).hasFDerivAt.comp (horizontal j (n + 1) x)
            (hasFDerivAt_prodMk_left (horizontal j (n + 1) x) (ExtSimplex.map φ s).1)
      have e₂ : HasFDerivAt (fun z => f' (z, s.1)) _ (horizontal j (n + 1) x) :=
        (hf'.differentiable (by simp) (horizontal j (n + 1) x, s.1)).hasFDerivAt.comp
          (horizontal j (n + 1) x) (hasFDerivAt_prodMk_left (horizontal j (n + 1) x) s.1)
      have e := congrArg (fun g => fderiv ℝ g (horizontal j (n + 1) x) (Pi.single a 1))
        (funext fun z => hfφ z s)
      simp only [e₁.fderiv, e₂.fderiv] at e
      simp only [planeGradient, if_pos (show j ≤ (horizontalAxis j a : ℕ) by simp [horizontalAxis]),
        gradient_heightEqn_horizontalAxis hf, gradient_heightEqn_horizontalAxis hf']
      exact congrArg Neg.neg (by simpa [heightSlope] using e)
    · simp [planeGradient, gradient_heightEqn_topAxis hf, gradient_heightEqn_topAxis hf']
  refine TangSimplex.ext_framing (PBordSimplex.ext (funext hJ) (Set.ext fun x => ?_))
    fun s w _ _ t => ?_
  · have hbox : (x.2.1, ExtSimplex.map φ x.2.2) ∈ boxFamily J ↔ x.2 ∈ boxFamily J' := by
      rw [← funext hJ]
      exact Iff.rfl
    have heq : -heightEqn (j := j) f (x.2.1, (ExtSimplex.map φ x.2.2).1) =
        -heightEqn f' (x.2.1, x.2.2.1) := by
      simp only [heightEqn, hfφ]
    exact and_congr Iff.rfl (and_congr (Iff.of_eq (congrArg (· = (0 : ℝ)) heq)) hbox)
  · refine congrArg (addLinePlane Hypersurface.finrank_normal) (Subtype.ext ?_)
    refine congrArg₂ (fun (g : Fin (j + 1 + (n + 1)) → ℝ) (c : unitInterval) => planeVector
      (-((1 - (c : ℝ)) • (
          ((1 - ((Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) : unitInterval) : ℝ)) • g +
            ((Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) : unitInterval) : ℝ) •
              Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1 +
            (1 * (((Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) : unitInterval) : ℝ) *
              (1 - ((Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) : unitInterval) : ℝ)))) •
                (Pi.single (topAxis j (n + 1)) 1 - g)) +
          twistVector j n (min 1 (3 - 4 * t)) - twistVector j n 1) +
        (c : ℝ) • (((1 - (t : ℝ)) • g + (t : ℝ) • Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1 +
          (1 * ((t : ℝ) * (1 - t))) • (Pi.single (topAxis j (n + 1)) 1 - g)) -
            (2 * (t : ℝ)) • twistVector j n 1)))) (hgrad _ s) (huφ s)

/-! ### The two ends -/

/-- Reflected, the vectors of the other member are those of the reflected height. -/
theorem axisFlip_flippedLine (x : Fin (j + 1 + (n + 1)) → ℝ) (s : ExtSimplex l) (t : unitInterval) :
    axisFlip j (flippedLine f ((x, s), t)) =
      bentLine (flipHeight f) (fun _ => 1) ((axisFlip j x, s), t) := by
  have hgrad : planeGradient (heightEqn (flipHeight f)) (axisFlip j x, s) =
      axisFlip j (planeGradient (heightEqn f) (x, s)) := by
    funext i
    rw [axisFlip_apply]
    rcases lt_or_exists_horizontalAxis i with h | ⟨a, rfl⟩ | rfl
    · simp [planeGradient, show ¬j ≤ (i : ℕ) by omega]
    · simp only [planeGradient, if_pos (show j ≤ (horizontalAxis j a : ℕ) by simp [horizontalAxis]),
        gradient_heightEqn_horizontalAxis hf,
        gradient_heightEqn_horizontalAxis (contDiff_flipHeight hf), horizontal_axisFlip,
        heightSlope_flipHeight hf, axisFlip_axisFlip]
      rcases eq_or_ne a 0 with rfl | ha
      · simp [horizontalAxis]
      · have : j + (a : ℕ) ≠ j := fun e => ha (Fin.ext (show (a : ℕ) = 0 by omega))
        simp [horizontalAxis, ha]
    · simp only [planeGradient, if_pos (show j ≤ (topAxis j (n + 1) : ℕ) by simp [topAxis]),
        gradient_heightEqn_topAxis hf, gradient_heightEqn_topAxis (contDiff_flipHeight hf)]
      simp [topAxis]
  have hE : axisFlip j (Pi.single (Fin.castAdd (n + 1) (Fin.last j)) (1 : ℝ)) =
      -Pi.single (Fin.castAdd (n + 1) (Fin.last j)) 1 := by
    funext i
    rw [axisFlip_apply]
    rcases eq_or_ne i (Fin.castAdd (n + 1) (Fin.last j)) with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  have hT : axisFlip j (Pi.single (topAxis j (n + 1)) (1 : ℝ)) =
      Pi.single (topAxis j (n + 1)) 1 :=
    axisFlip_single (by simp [topAxis]) 1
  simp only [flippedLine, bentLine, heightLine, hgrad, twistVector_one, map_sub, map_add, map_smul,
    hE, hT, one_mul]
  module

/-- **At weight one it is the member turning the other way.** -/
theorem Hypersurface.toTang_ofHeightTwist_one (u : C(ExtSimplex l, unitInterval))
    (h : ∀ s, u s = 1) :
    (Hypersurface.ofHeightTwist hf J hcut u).toTang =
      (flippedMember j f hf).sheet.tangle (isPlaced_flippedMember hf hcut) := by
  have hcar : ∀ x : Total 0 (j + 1 + (n + 1)) l, IsZero J (fun y => -heightEqn f y) x.2 ↔
      x ∈ (flippedMember j f hf).sheet.carrier J := fun x => by
    refine Iff.trans isZero_neg_iff (Iff.trans ?_
      (flippedMember j f hf).sheet.mem_carrier_iff.symm)
    refine Hypersurface.isZero_ofHeight_iff.trans (and_congr Iff.rfl ⟨fun e => ?_, ?_⟩)
    · refine ⟨planeUnturned n (axisFlip 0 (horizontal j (n + 1) x.2.1)), ?_⟩
      rw [flippedMember_path, planeTurned_planeUnturned, axisFlip_axisFlip]
      exact e
    · rintro ⟨v, e⟩
      rw [flippedMember_path] at e
      have e' : horizontal j (n + 1) x.2.1 = axisFlip 0 (planeTurned n v) := funext fun a => by
        simp [horizontal, e]
      rw [e']
      exact e
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext hcar)) fun s w hw hw' t => ?_
  set S := (flippedMember j f hf).sheet
  set v := S.coord (fun i => w (Sum.inr i), s.1) with hv
  have hpt : (fun i => w (Sum.inr i)) = graphPoint j (axisFlip 0 (planeTurned n v))
      (f (axisFlip 0 (planeTurned n v), s.1)) :=
    hw'.2.trans (flippedMember_path hf v s.1)
  have hL : Injective (S.frame ((v, s), t)) := S.frame_injective _
  set b := twistLine f u (((fun i => w (Sum.inr i)), s), t) with hb
  have hb₀ : planeVector b ≠ 0 := fun e => twistLine_ne_zero hf u _
    (funext fun i => congrArg (fun v => v (Sum.inr i)) e)
  have hbf : planeVector b ∈ (fixedPlane j (n + 1))ᗮ :=
    mem_orthogonal_fixedPlane.2 fun a =>
      (Hypersurface.ofHeightTwist hf J hcut u).line_fixed _ a
  show addLinePlane Hypersurface.finrank_normal ⟨planeVector b, hbf, hb₀⟩ =
    Higher.normalPlaneOf hL
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (addLinePlane _ _).2.1 (Higher.normalPlaneOf hL).2.1).2 ?_)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((addLinePlane (Hypersurface.finrank_normal
    (j := j) (n := n + 1)) ⟨planeVector b, hbf, hb₀⟩).2.2.trans
      (Higher.normalPlaneOf hL).2.2.symm)
  refine (le_of_eq (toSubmodule_addLinePlane _ _)).trans
    ((sup_le ?_ ?_).trans (Higher.toSubmodule_normalPlaneOf hL).ge)
  · refine (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le ?_)
    rintro _ ⟨z, rfl⟩
    refine mem_orthogonal_fixedPlane.2 fun a => ?_
    refine (congrFun (flippedMember_lineAt hf (v, s, t) z) (fixedAxis a)).trans ?_
    rw [axisFlip_apply, if_neg (by simp; omega)]
    exact (graphMember_lineAt_of_ne (flipHeight f) (contDiff_flipHeight hf) v s t z
      (Fin.ne_of_val_ne (by simp [topAxis]; omega))).trans (graphTurn_fixed _ _ _)
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro _ ⟨z, rfl⟩
    have key := inner_bentLine_lineAt (j := j) (flipHeight f) (contDiff_flipHeight hf) v s t
      (fun _ => 1) rfl z
    have e : graphPoint j (planeTurned n v) (flipHeight f (planeTurned n v, s.1)) =
        axisFlip j (fun i => w (Sum.inr i)) := by
      rw [hpt, axisFlip_graphPoint, axisFlip_axisFlip]
      rfl
    rw [e, ← axisFlip_flippedLine hf] at key
    have hb' : b = -flippedLine f (((fun i => w (Sum.inr i)), s), t) := by
      simp [hb, twistLine, h]
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add]
    refine Eq.trans ?_ ((congrArg Neg.neg key).trans neg_zero)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz := congrFun (flippedMember_lineAt hf (v, s, t) z) i
    rw [axisFlip_apply] at hz ⊢
    have hz' : S.frame ((v, s), t) z i = _ := hz
    simp [planeVector, hb', hz']
    split_ifs <;> ring

end Segment

variable {V : Type} [TopologicalSpace V] (μ : V)

/-- Tangles with a mark whose labels are followed by the loop are twisted. -/
theorem constMark_eq_twistMarked {d : (Fin (j + 1 + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {σ σ' : ((Tang 0 (j + 1) (n + 1)).obj d).obj L}
    (e : TangSimplex.toPBordSimplex σ = TangSimplex.toPBordSimplex σ')
    (h : ∀ (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + (n + 1))))
      (s : ExtSimplex L.unop.len) (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre σ'.M s)
      (t : unitInterval), (σ.framing s).toFun ⟨v, hv⟩ t =
        if (t : ℝ) ≤ 1 / 2 then
          (σ'.framing s).toFun ⟨v, hv'⟩ (Set.projIcc 0 1 zero_le_one (2 * t))
        else twistPlane j n (3 - 4 * t)) :
    ((constMark (j + 1) (n + 1) μ).app d).app L σ =
      ((twistMarked j n V).app d).app L (((constMark (j + 1) (n + 1) μ).app d).app L σ') :=
  Labels.LabelledSimplex.ext_label e fun q hq hq' =>
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => h q.1 q.2 hq hq' t))


/-- **At weight zero it is the twisted member.** -/
theorem constMark_toTang_ofHeightTwist_zero {d : (Fin (j + 1 + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {f : (Fin (n + 1) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (J : ∀ i, IntSimplex (d.unop i).len L.unop.len) (hcut)
    (u : C(ExtSimplex L.unop.len, unitInterval)) (h : ∀ s, u s = 0) :
    ((constMark (j + 1) (n + 1) μ).app d).app L
        (Hypersurface.ofHeightTwist (j := j) hf J hcut u).toTang =
      ((twistMarked j n V).app d).app L (((constMark (j + 1) (n + 1) μ).app d).app L
        ((graphMember j f hf).sheet.tangle (isPlaced_graphMember f hf hcut))) := by
  rw [← Hypersurface.toTang_ofHeightBent_one f hf hcut (fun _ => 1) continuous_const fun _ => rfl]
  refine constMark_eq_twistMarked μ (Hypersurface.ofHeightTwist_toBord hf J hcut u)
    fun v s hv hv' t => ?_
  show addLinePlane Hypersurface.finrank_normal
      ((Hypersurface.ofHeightTwist hf J hcut u).turn (⟨(v, s), hv⟩, t)) =
    if (t : ℝ) ≤ 1 / 2 then addLinePlane Hypersurface.finrank_normal
      ((Hypersurface.ofHeightBent J f hf hcut (fun _ => 1) continuous_const).turn
        (⟨(v, s), hv'⟩, Set.projIcc 0 1 zero_le_one (2 * t)))
    else twistPlane j n (3 - 4 * t)
  have hneg : ∀ a : Fin (j + 1 + (n + 1)) → ℝ, ℝ ∙ planeVector (-a) = ℝ ∙ planeVector a :=
    fun a => by
      rw [show planeVector (-a) = -planeVector a by
        ext (i | i)
        · exact i.elim0
        · simp [planeVector], ← neg_one_smul ℝ (planeVector a),
        Submodule.span_singleton_smul_eq isUnit_neg_one]
  split_ifs with ht
  · refine addLinePlane_eq_of_span ((congrArg (fun a => ℝ ∙ planeVector a) ?_).trans (hneg _))
    show twistLine f u (Equation.point v s, t) =
      -bentLine f (fun _ => 1) (Equation.point v s, Set.projIcc 0 1 zero_le_one (2 * t))
    simp [twistLine, Equation.point, h, doubledLine,
      min_eq_left (show (1 : ℝ) ≤ 3 - 4 * t by linarith), twistVector_one]
  · refine addLinePlane_eq_of_span ((congrArg (fun a => ℝ ∙ planeVector a) ?_).trans (hneg _))
    have e : bentLine f (fun _ => 1) (Equation.point v s, (1 : unitInterval)) =
        twistVector j n 1 := by
      simp [bentLine, heightLine, twistVector_one]
    show twistLine f u (Equation.point v s, t) = -twistVector j n (3 - 4 * t)
    have hu0 : (u (Equation.point v s).2 : ℝ) = 0 := by rw [h]; rfl
    have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t) = (1 : unitInterval) :=
      Set.projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 * t by linarith)
    simp only [twistLine, doubledLine, hu0, hp, e,
      min_eq_right (show (3 : ℝ) - 4 * t ≤ 1 by linarith)]
    module

/-! ### The edge -/

/-- The second coordinate of the extended segment, kept in the unit interval. -/
def edgeFraction : C(ExtSimplex 1, unitInterval) :=
  ⟨fun s => Set.projIcc 0 1 zero_le_one (s.1 1),
    continuous_projIcc.comp ((continuous_apply 1).comp continuous_subtype_val)⟩

variable {K : Fin (j + 1 + (n + 1)) → ℕ}
  {f : (Fin (n + 1) → ℝ) × (Fin (0 + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
  (J : ∀ i, IntSimplex (K i) 0)
  (hcut : ∀ x (s : ExtSimplex 0), (graphPoint j x (f (x, s.1)), s) ∈ boxFamily J →
    ∀ i t, (J i).a t s ≤ graphPoint j x (f (x, s.1)) i →
      graphPoint j x (f (x, s.1)) i ≤ (J i).b t s →
        ∃ a : Fin (n + 1), horizontalAxis j a < i ∧ heightSlope f x s.1 a ≠ 0)

/-- The height constant along the segment. -/
def constHeight (f : (Fin (n + 1) → ℝ) × (Fin (0 + 1) → ℝ) → ℝ)
    (q : (Fin (n + 1) → ℝ) × (Fin (1 + 1) → ℝ)) : ℝ :=
  f (q.1, ExtSimplex.pushforward (fun _ => 0) q.2)

/-- It is smooth. -/
theorem contDiff_constHeight (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (constHeight f) :=
  hf.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward _).contDiff.comp contDiff_snd))

include hf hcut in
/-- It has slopes where the height has. -/
theorem exists_slope_constHeight (x : Fin (n + 1) → ℝ) (s : ExtSimplex 1)
    (hx : (graphPoint j x (constHeight f (x, s.1)), s) ∈
      boxFamily fun i => (J i).spatial fun _ : Fin 2 => 0)
    (i : Fin (j + 1 + (n + 1))) (t : Fin (K i + 1))
    (ha : ((J i).spatial fun _ : Fin 2 => 0).a t s ≤ graphPoint j x (constHeight f (x, s.1)) i)
    (hb : graphPoint j x (constHeight f (x, s.1)) i ≤ ((J i).spatial fun _ : Fin 2 => 0).b t s) :
    ∃ a : Fin (n + 1), horizontalAxis j a < i ∧ heightSlope (constHeight f) x s.1 a ≠ 0 := by
  obtain ⟨a, hai, h⟩ := hcut x (ExtSimplex.map (fun _ => 0) s) hx i t ha hb
  refine ⟨a, hai, ?_⟩
  have e : HasFDerivAt (constHeight f) _ (x, s.1) :=
    (hf.differentiable (by simp) (x, ExtSimplex.pushforward (fun _ => 0) s.1)).hasFDerivAt.comp
      (x, s.1) (hasFDerivAt_fst.prodMk
        ((ExtSimplex.pushforward _).hasFDerivAt.comp (x, s.1) hasFDerivAt_snd))
  intro h0
  refine h ?_
  simp [heightSlope, e.fderiv] at h0
  exact h0

/-- **The edge from the twisted member to the member turning the other way.** -/
def twistEdge : TangSimplex 0 (j + 1) (n + 1) K 1 :=
  (Hypersurface.ofHeightTwist (contDiff_constHeight hf) (fun i => (J i).spatial fun _ : Fin 2 => 0)
    (exists_slope_constHeight hf J hcut) edgeFraction).toTang

/-- Selecting intervals of the edge. -/
theorem twistEdge_reindex {K' : Fin (j + 1 + (n + 1)) → ℕ}
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    (twistEdge hf J hcut).reindex g =
      twistEdge hf (fun i => (J i).reindex (g i))
        fun x s hx i t => hcut x s (boxFamily_reindex_subset J g hx) i (g i t) :=
  Hypersurface.reindex_toTang _ _

/-- At a vertex the edge is the hypersurface with that weight. -/
theorem twistEdge_spatial (v : Fin 2) (u : C(ExtSimplex 0, unitInterval))
    (hu : ∀ s, u s = if v = 1 then 1 else 0) :
    (twistEdge hf J hcut).spatial (fun _ : Fin 1 => v) =
      (Hypersurface.ofHeightTwist hf J hcut u).toTang := by
  have hs : ∀ s : ExtSimplex 0,
      ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) (ExtSimplex.map (fun _ : Fin 1 => v) s) = s :=
    fun s => (ExtSimplex.map_comp _ _ s).symm.trans
      ((congrArg (ExtSimplex.map · s) (funext fun i => Subsingleton.elim (α := Fin 1) _ _ :
        (fun _ : Fin 2 => (0 : Fin 1)) ∘ (fun _ : Fin 1 => v) = id)).trans (ExtSimplex.map_id s))
  refine Hypersurface.toTang_ofHeightTwist_spatial _ _ _ _ _ hf hcut u (fun i => ?_)
    (fun x s => congrArg (fun y : ExtSimplex 0 => f (x, y.1)) (hs s)) fun s => ?_
  · exact IntSimplex.ext (funext fun y => funext fun s => congrArg ((J i).a y) (hs s))
      (funext fun y => funext fun s => congrArg ((J i).b y) (hs s))
  · rw [hu]
    have e : (ExtSimplex.map (fun _ : Fin 1 => v) s).1 1 = if v = 1 then 1 else 0 := by
      have h₀ : s.1 0 = 1 := by simpa using s.2
      fin_cases v <;> simp [ExtSimplex.map, ExtSimplex.pushforward, h₀]
    show Set.projIcc 0 1 zero_le_one _ = _
    rw [e]
    split_ifs <;> simp

/-- **It ends at the member turning the other way.** -/
theorem twistEdge_spatial_one :
    (twistEdge hf J hcut).spatial (fun _ : Fin 1 => 1) =
      (flippedMember j f hf).sheet.tangle (isPlaced_flippedMember hf hcut) :=
  (twistEdge_spatial hf J hcut 1 (ContinuousMap.const _ 1) fun _ => rfl).trans
    (Hypersurface.toTang_ofHeightTwist_one hf J hcut _ fun _ => rfl)

/-- **With a mark it starts at the twisted member.** -/
theorem constMark_twistEdge_spatial_zero
    {d : (Fin (j + 1 + (n + 1)) → SimplexCategory)ᵒᵖ}
    (J : ∀ i, IntSimplex (d.unop i).len 0) (hcut) :
    ((constMark (j + 1) (n + 1) μ).app d).app (op (SimplexCategory.mk 0))
        ((twistEdge (j := j) hf J hcut).spatial fun _ : Fin 1 => 0) =
      ((twistMarked j n V).app d).app (op (SimplexCategory.mk 0))
        (((constMark (j + 1) (n + 1) μ).app d).app (op (SimplexCategory.mk 0))
          ((graphMember j f hf).sheet.tangle (isPlaced_graphMember f hf hcut))) := by
  rw [twistEdge_spatial hf J hcut 0 (ContinuousMap.const _ 0) fun _ => rfl]
  exact constMark_toTang_ofHeightTwist_zero (L := op (SimplexCategory.mk 0)) μ hf J hcut
    (ContinuousMap.const _ 0) fun _ => rfl

/-- **A class with the member contains the edge.** -/
theorem constMark_twistEdge_mem {d : (Fin (j + 1 + (n + 1)) → SimplexCategory)ᵒᵖ}
    (J : ∀ i, IntSimplex (d.unop i).len 0) (hcut) (G : MarkCondition (j + 1) (n + 1) V)
    (hm : (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem
      (((constMark (j + 1) (n + 1) μ).app d).app (op (SimplexCategory.mk 0))
        ((graphMember j f hf).sheet.tangle (isPlaced_graphMember f hf hcut)))) :
    (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem
      (((constMark (j + 1) (n + 1) μ).app d).app (op (SimplexCategory.mk 1))
        (twistEdge (j := j) hf J hcut)) := by
  let φ : op (SimplexCategory.mk 0) ⟶ op (SimplexCategory.mk 1) :=
    (SimplexCategory.const (SimplexCategory.mk 1) (SimplexCategory.mk 0) 0).op
  have h₁ : (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem
      (((constMark (j + 1) (n + 1) μ).app d).app _ (((Tang 0 (j + 1) (n + 1)).obj d).map φ
        ((graphMember j f hf).sheet.tangle (isPlaced_graphMember f hf hcut)))) := by
    exact (congrArg (markedSub G (baseMap 0 (j + 1) (n + 1))).Mem (NatTrans.naturality_apply
      ((constMark (j + 1) (n + 1) μ).app d) φ _)).mpr
        (((markedSub G (baseMap 0 (j + 1) (n + 1))).set d).map φ hm)
  refine mem_markedSub_constMark_congr μ ?_ h₁
  rw [← Hypersurface.toTang_ofHeightBent_one f hf hcut (fun _ => 1) continuous_const fun _ => rfl]
  refine (congrArg (PBordSimplex.spatial φ.unop.toOrderHom)
    (Hypersurface.ofHeightTwist_toBord hf J hcut (ContinuousMap.const _ 0))).symm.trans ?_
  exact congrArg TangSimplex.toPBordSimplex (Hypersurface.toTang_ofHeightTwist_spatial hf J hcut
    (ContinuousMap.const _ 0) φ.unop.toOrderHom (contDiff_constHeight hf)
    (exists_slope_constHeight hf J hcut) (ContinuousMap.const _ 0) (fun _ => rfl) (fun _ _ => rfl)
    fun _ => rfl)

end TangleGeneral.Values
