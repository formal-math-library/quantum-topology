import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShapeMatch
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SideShift
import Canon.Other.Proofs.TQFT.Extended.Arcs
import Canon.Other.Proofs.TQFT.Extended.DiffeoCell

/-!
# Slides of the tails of a bordism

A diffeomorphism of bordisms keeping the positions far out moves the two tails of each end by
constants in time. Slides of the tails, each isotopic to the identity, take these constants away:
every sweep is the sweep of a diffeomorphism which is the identity far out.

## Main results

* `TwoCell.exists_exact_diffeo`: the 2-morphism of a diffeomorphism is that of one which is the
  identity far out.
-/

open Set Filter Topology Real CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

/-- A shear of the plane along the second coordinate by less than its slope is a diffeomorphism
of positive Jacobian. -/
theorem exists_shearDiffeo {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ}
    (hb : ∀ x, |g x| ≤ C) (hd : ∀ x, -1 < fderiv ℝ g x (0, 1)) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ x, 0 < planeJacobianDet θ.symm x) ∧ (∀ x, 0 < planeJacobianDet θ x) ∧
      ∀ x, θ x = (x.1, x.2 + g x) := by
  obtain ⟨θ, hθ, hθ', hslope, hθx⟩ := exists_homeomorph_shear hg hb hd
  have hfst : ∀ x, (θ x).1 = x.1 := fun x ↦ by rw [hθx]
  refine ⟨θ, hθ, hθ', fun x ↦ ?_, fun x ↦ ?_, hθx⟩
  · have hsymm : ∀ x, (θ.symm x).1 = x.1 := fun x ↦ by
      conv_rhs => rw [← θ.apply_symm_apply x, hfst]
    have h1 := (hθ'.differentiable (by simp) x).hasFDerivAt.fst
    have h2 : HasFDerivAt (fun z ↦ (θ.symm z).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      simp only [hsymm]
      exact hasFDerivAt_fst
    have h10 : (fderiv ℝ θ.symm x (1, 0)).1 = 1 := DFunLike.congr_fun (h1.unique h2) (1, 0)
    have h01 : (fderiv ℝ θ.symm x (0, 1)).1 = 0 := DFunLike.congr_fun (h1.unique h2) (0, 1)
    simpa [planeJacobianDet, h10, h01] using hslope x
  · have h : HasFDerivAt θ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ g x)) x := by
      rw [show (θ : ℝ × ℝ → ℝ × ℝ) = fun p ↦ (p.1, p.2 + g p) from funext hθx]
      exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hg.differentiable (by simp) x).hasFDerivAt)
    have := hd x
    simp [planeJacobianDet, h.fderiv]
    linarith

/-- A slide of the two tails of the line, growing with the height from nothing to moves by `k` and
`l`. -/
theorem exists_lineSlide (k l T : ℝ) :
    ∃ θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm ∧
      (∀ x, 0 < planeJacobianDet θ.symm x) ∧ (∀ x, 0 < planeJacobianDet θ x) ∧
      (∀ x, (θ x).1 = x.1) ∧
      (∀ x, x.1 ≤ 0 ∨ |x.2| ≤ T → θ x = x) ∧
      (∀ s t, 1 ≤ s → θ (s, t) = (s, (θ (1, t)).2)) ∧
      ∃ T', ∀ s t, (T' ≤ t → θ (s, t) = (s, t + smoothTransition s * k)) ∧
        (t ≤ -T' → θ (s, t) = (s, t + smoothTransition s * l)) := by
  obtain ⟨D, hD⟩ := exists_smoothTransition_deriv_le
  have hD0 : 0 ≤ D := (hD 0).1.trans (hD 0).2
  set W : ℝ := (|k| + |l|) * D + 1
  have hW : 0 < W := by positivity
  set g : ℝ × ℝ → ℝ := fun x ↦ smoothTransition x.1 *
    (k * smoothTransition ((x.2 - T) / W) + l * smoothTransition ((-x.2 - T) / W))
  have hg : ContDiff ℝ ∞ g := (smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).div_const _))).add
        (contDiff_const.mul (smoothTransition.contDiff.comp
          ((contDiff_snd.neg.sub contDiff_const).div_const _))))
  have hb : ∀ x, |g x| ≤ |k| + |l| := fun x ↦ by
    show |_ * _| ≤ _
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) <;>
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)] <;>
      exact mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)
  have hd : ∀ x, -1 < fderiv ℝ g x (0, 1) := by
    rintro ⟨s, t⟩
    have h1 : HasDerivAt (fun t ↦ g (s, t)) (fderiv ℝ g (s, t) (0, 1)) t :=
      (hg.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hst : ∀ u, HasDerivAt smoothTransition (deriv smoothTransition u) u := fun u ↦
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ g (s, t))
        (smoothTransition s * (k * (deriv smoothTransition ((t - T) / W) * (1 / W)) +
          l * (deriv smoothTransition ((-t - T) / W) * (-1 / W)))) t :=
      ((((hst _).comp t (h := fun t ↦ (t - T) / W)
        (((hasDerivAt_id t).sub_const T).div_const W)).const_mul k).add
          (((hst _).comp t (h := fun t ↦ (-t - T) / W)
            (((hasDerivAt_id t).neg.sub_const T).div_const W)).const_mul l)).const_mul
              (smoothTransition s)
    rw [h1.unique h2]
    refine (abs_lt.1 ?_).1
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans_lt
      ((abs_add_le _ _).trans_lt ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_neg, abs_one,
      abs_of_pos hW, abs_of_nonneg (hD _).1, abs_of_nonneg (hD _).1]
    calc |k| * (deriv smoothTransition ((t - T) / W) * (1 / W)) +
          |l| * (deriv smoothTransition ((-t - T) / W) * (1 / W))
        ≤ |k| * (D * (1 / W)) + |l| * (D * (1 / W)) := by
          gcongr
          exacts [(hD _).2, (hD _).2]
      _ = (|k| + |l|) * D / W := by ring
      _ < 1 := (div_lt_one hW).2 (lt_add_one _)
  obtain ⟨θ, hθ, hθ', hdet, hdet', hθx⟩ := exists_shearDiffeo hg hb hd
  have hfst : ∀ x, (θ x).1 = x.1 := fun x ↦ by rw [hθx]
  refine ⟨θ, hθ, hθ', hdet, hdet', hfst, fun x hx ↦ ?_, fun s t hs ↦ ?_,
    |T| + W, fun s t ↦ ?_⟩
  · rw [hθx]
    rcases hx with hx | hx
    · simp [g, smoothTransition.zero_of_nonpos hx]
    · obtain ⟨h₁, h₂⟩ := abs_le.1 hx
      simp [g, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show x.2 - T ≤ 0 by linarith) hW.le),
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show -x.2 - T ≤ 0 by linarith) hW.le)]
  · simp [hθx, g, smoothTransition.one_of_one_le hs]
  · have := le_abs_self T
    have := neg_abs_le T
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp [hθx, g, smoothTransition.one_of_one_le ((one_le_div hW).2
          (show W ≤ t - T by linarith)), smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show -t - T ≤ 0 by linarith) hW.le)]
    · simp [hθx, g, smoothTransition.one_of_one_le ((one_le_div hW).2
          (show W ≤ -t - T by linarith)), smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (show t - T ≤ 0 by linarith) hW.le)]

/-- A diffeomorphism of the line with positive derivative acts on the cylinder on an object by a
signed map. -/
theorem BordismPoints.isSignedMap_lineProd {ε : Type*} [InvolutiveNeg ε] (Z : BordismPoints ε)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, 0 < deriv τ t) :
    SignedSubmanifold.IsSignedMap (Prod.map τ id) Z.toSubmanifold.cylinder
      Z.toSubmanifold.cylinder := by
  refine ⟨fun q hq ↦ ⟨trivial, hq.2⟩, ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn,
    fun q w c hw ↦ ?_⟩
  have hw' := Z.toSubmanifold.cylinder.isTangentFrame hw
  have hd' : HasFDerivWithinAt (Prod.map τ id)
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv τ q.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ BordismAmbient)).prod
          (ContinuousLinearMap.snd ℝ ℝ BordismAmbient))
      Z.toSubmanifold.cylinder.carrier q :=
    ((((hτ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst).prodMk
      hasFDerivAt_snd).hasFDerivWithinAt
  have hzero : ∀ i, (w i).2 = 0 := fun i ↦ Z.eq_zero_of_mem_span_tangentConeAt hw'.1.2
    (HasFDerivWithinAt.mapsTo_span_tangentConeAt hasFDerivAt_snd.hasFDerivWithinAt
      (show MapsTo Prod.snd Z.toSubmanifold.cylinder.carrier Z.toSubmanifold.carrier from
        fun r hr ↦ hr.2) (hw'.2.2 i))
  have himg : fderivWithin ℝ (Prod.map τ id) Z.toSubmanifold.cylinder.carrier q ∘ w =
      frameComb (Matrix.diagonal fun _ : Fin 1 ↦ deriv τ q.1) w := funext fun i ↦ by
    rw [Function.comp_apply, HasFDerivWithinAt.fderivWithin_apply hd' (hw'.2.2 i)]
    fin_cases i
    exact Prod.ext (by simp [frameComb, mul_comm]) (by simp [frameComb, hzero])
  rw [himg]
  exact Z.toSubmanifold.cylinder.hasSign_of_det_pos
    (MooreBordism.hasSign_cylinder_move Z (s := q.1) hw) (by simpa using hd q.1)

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

variable {M N : MooreBordism X Y}

/-- A diffeomorphism keeping positions far out moves each tail by a constant in time. -/
theorem Diffeo.exists_tailShifts (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2) :
    ∃ (R : ℝ) (k l : BordismAmbient → ℝ), ∀ p ∈ M.toSubmanifold.carrier,
      (R < p.1 → φ.toFun p = (p.1 + k p.2, p.2)) ∧
      (p.1 < -R → φ.toFun p = (p.1 + l p.2, p.2)) := by
  obtain ⟨B, -, hBM, -, -, -, hfar⟩ := φ.exists_bounds hfix
  refine ⟨B + 1, fun y ↦ (φ.toFun (B + 1, y)).1 - (B + 1),
    fun y ↦ (φ.toFun (-(B + 1), y)).1 + (B + 1), fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hq : ((B + 1, p.2) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_length_le (show M.length ≤ B + 1 by linarith)).1.2
        ⟨trivial, ((M.mem_iff_of_length_le (show M.length ≤ p.1 by linarith)).1.1 hp).2⟩
    obtain ⟨e1, e2⟩ := (hfar _ hq).1 (by simp)
    have e := e2 (p.1 - (B + 1)) (by linarith)
    rw [show ((B + 1, p.2) : ℝ × BordismAmbient) + (p.1 - (B + 1)) • (1, 0) = p by
      simp] at e
    rw [e]
    exact Prod.ext (by simp; ring) (by simpa using e1)
  · have hB0 : 0 ≤ B := M.length_nonneg.trans hBM
    have hq : ((-(B + 1), p.2) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_neg (show -(B + 1) ≤ 0 by linarith)).1.2
        ⟨trivial, ((M.mem_iff_of_neg (show p.1 ≤ 0 by linarith)).1.1 hp).2⟩
    obtain ⟨e1, e2⟩ := (hfar _ hq).2 (by simp)
    have e := e2 (p.1 + (B + 1)) (by linarith)
    rw [show ((-(B + 1), p.2) : ℝ × BordismAmbient) + (p.1 + (B + 1)) • (1, 0) = p by
      simp [Prod.ext_iff]; ring] at e
    rw [e]
    exact Prod.ext (by simp; ring) (by simpa using e1)

end MooreBordism

namespace TwoBordism

/-- Diffeomorphisms of the plane, one for each position, which are the identity for small times
act on the cylinder on a bordism by a signed map. -/
theorem isSignedMap_tailSlide (N : MooreBordism X Y) {T : ℝ} (hT : N.length ≤ T)
    (θ : BordismAmbient → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (h : ∀ u, ContDiff ℝ ∞ (θ u))
    (h' : ∀ u, ContDiff ℝ ∞ (θ u).symm) (hdet : ∀ u x, 0 < planeJacobianDet (θ u).symm x)
    (hfix : ∀ u x, |x.2| ≤ T + 1 → θ u x = x)
    (hside : ∀ u x, (T < x.2 → T < (θ u x).2) ∧ (x.2 < -T → (θ u x).2 < -T)) :
    IsSignedMap (fun q ↦ planeProd BordismAmbient (θ q.2.2) q) N.toSubmanifold.cylinder
      N.toSubmanifold.cylinder := by
  have hY : AgreeOn {q : SurfaceAmbient | T < q.2.1} N.toSubmanifold.cylinder Y.sheet := by
    refine (AgreeOn.cylinder (U := Ioi T ×ˢ univ) (N := Y.toSubmanifold.cylinder)
      (isOpen_Ioi.prod isOpen_univ) fun p hp ↦ ?_).mono fun q hq ↦ ⟨trivial, hq, trivial⟩
    exact N.mem_iff_of_length_le (hT.trans (le_of_lt hp.1))
  have hX : AgreeOn {q : SurfaceAmbient | q.2.1 < -T} N.toSubmanifold.cylinder X.sheet := by
    refine (AgreeOn.cylinder (U := Iio (-T) ×ˢ univ) (N := X.toSubmanifold.cylinder)
      (isOpen_Iio.prod isOpen_univ) fun p hp ↦ ?_).mono fun q hq ↦ ⟨trivial, hq, trivial⟩
    exact N.mem_iff_of_neg (show p.1 ≤ 0 by linarith [N.length_nonneg, mem_Iio.1 hp.1])
  have hopY : IsOpen {q : SurfaceAmbient | T < q.2.1} :=
    isOpen_lt continuous_const continuous_snd.fst
  have hopX : IsOpen {q : SurfaceAmbient | q.2.1 < -T} :=
    isOpen_lt continuous_snd.fst continuous_const
  refine .of_local (fun q hq ↦ ?_) fun p hp ↦ ?_
  · rcases le_or_gt |q.2.1| T with ht | ht
    · rwa [planeProd_apply, hfix _ (q.1, q.2.1) (show |q.2.1| ≤ T + 1 by linarith)]
    rcases lt_abs.1 ht with ht | ht
    · refine (hY _ ?_).1.2 ?_
      · exact (hside q.2.2 (q.1, q.2.1)).1 ht
      · exact (isSignedMap_sheetSlide Y θ h h' hdet).1.1 ((hY q ht).1.1 hq)
    · refine (hX _ ?_).1.2 ?_
      · exact (hside q.2.2 (q.1, q.2.1)).2 (show q.2.1 < -T by linarith)
      · exact (isSignedMap_sheetSlide X θ h h' hdet).1.1
          ((hX q (show q.2.1 < -T by linarith)).1.1 hq)
  rcases le_or_gt |p.2.1| T with ht | ht
  · refine ⟨_, _, id, isSignedMap_id N.toSubmanifold.cylinder, ?_, fun v c hv ↦ hv⟩
    filter_upwards [(isOpen_lt continuous_snd.fst.abs continuous_const).mem_nhds
      (show |p.2.1| < T + 1 by linarith)] with q hq
    exact ⟨Iff.rfl, fun _ _ ↦ Iff.rfl,
      fun _ ↦ by rw [planeProd_apply, hfix _ (q.1, q.2.1) (le_of_lt hq)]; rfl⟩
  rcases lt_abs.1 ht with ht | ht
  · refine ⟨_, _, _, (isSignedMap_sheetSlide Y θ h h' hdet).1, ?_,
      fun v c hv ↦ ((hY _ ((hside p.2.2 (p.1, p.2.1)).1 ht)).2 v c).2 hv⟩
    filter_upwards [hopY.mem_nhds ht] with q hq
    exact ⟨(hY q hq).1, (hY q hq).2, fun _ ↦ rfl⟩
  · have ht' : p.2.1 < -T := by linarith
    refine ⟨_, _, _, (isSignedMap_sheetSlide X θ h h' hdet).1, ?_,
      fun v c hv ↦ ((hX _ ((hside p.2.2 (p.1, p.2.1)).2 ht')).2 v c).2 hv⟩
    filter_upwards [hopX.mem_nhds ht'] with q hq
    exact ⟨(hX q hq).1, (hX q hq).2, fun _ ↦ rfl⟩

/-- Diffeomorphisms of the line, one for each position, which are the identity for small times act
on a bordism by a signed map. -/
theorem isSignedMap_tailMap (N : MooreBordism X Y) (τ : BordismAmbient → ℝ → ℝ)
    (h : ∀ u, ContDiff ℝ ∞ (τ u)) (hd : ∀ u t, 0 < deriv (τ u) t)
    (hfix : ∀ u t, |t| ≤ N.length + 1 → τ u t = t) :
    IsSignedMap (fun p ↦ (τ p.2 p.1, p.2)) N.toSubmanifold N.toSubmanifold := by
  have hL := N.length_nonneg
  have hmono : ∀ u, StrictMono (τ u) := fun u ↦ strictMono_of_deriv_pos (hd u)
  have hY : AgreeOn (Ioi N.length ×ˢ univ) N.toSubmanifold Y.toSubmanifold.cylinder :=
    fun p hp ↦ N.mem_iff_of_length_le (le_of_lt hp.1)
  have hX : AgreeOn (Iio (0 : ℝ) ×ˢ univ) N.toSubmanifold X.toSubmanifold.cylinder :=
    fun p hp ↦ N.mem_iff_of_neg (le_of_lt hp.1)
  have hup : ∀ u t, N.length < t → N.length < τ u t := fun u t ht ↦ by
    have h1 := hmono u ht
    rwa [hfix u N.length (by rw [abs_of_nonneg hL]; linarith)] at h1
  have hdown : ∀ u t, t < 0 → τ u t < 0 := fun u t ht ↦ by
    have h1 := hmono u ht
    rwa [hfix u 0 (by simp; linarith)] at h1
  refine .of_local (fun p hp ↦ ?_) fun p hp ↦ ?_
  · rcases lt_or_ge N.length p.1 with ht | ht
    · exact (hY (τ p.2 p.1, p.2) ⟨hup _ _ ht, trivial⟩).1.2
        ((Y.isSignedMap_lineProd (h p.2) (hd p.2)).1 ((hY p ⟨ht, trivial⟩).1.1 hp))
    rcases lt_or_ge p.1 0 with ht' | ht'
    · exact (hX (τ p.2 p.1, p.2) ⟨hdown _ _ ht', trivial⟩).1.2
        ((X.isSignedMap_lineProd (h p.2) (hd p.2)).1 ((hX p ⟨ht', trivial⟩).1.1 hp))
    · show (τ p.2 p.1, p.2) ∈ _
      rwa [hfix _ _ (by rw [abs_of_nonneg ht']; linarith)]
  have hnear : ∀ Z : BordismPoints ε, p.2 ∈ Z.toSubmanifold.carrier →
      ∀ᶠ q in 𝓝 p, q.2 ∈ Z.toSubmanifold.carrier → q.2 = p.2 := fun Z hu ↦ by
    have := (Z.finite_carrier.subset (sdiff_subset (t := {p.2}))).isClosed.isOpen_compl.mem_nhds
      (show p.2 ∈ (Z.toSubmanifold.carrier \ {p.2})ᶜ from fun h ↦ h.2 rfl)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds this] with q hq hqZ
    by_contra hne
    exact hq ⟨hqZ, hne⟩
  rcases lt_or_ge N.length p.1 with ht | ht
  · refine ⟨_, _, _, Y.isSignedMap_lineProd (h p.2) (hd p.2), ?_,
      fun v c hv ↦ ((hY (τ p.2 p.1, p.2) ⟨hup _ _ ht, trivial⟩).2 v c).2 hv⟩
    filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds (show p ∈ Ioi N.length ×ˢ univ from
      ⟨ht, trivial⟩), hnear Y ((hY p ⟨ht, trivial⟩).1.1 hp).2] with q hq hu
    exact ⟨(hY q hq).1, (hY q hq).2, fun hqN ↦ by
      show (τ q.2 q.1, q.2) = (τ p.2 q.1, q.2)
      rw [hu ((hY q hq).1.1 hqN).2]⟩
  rcases lt_or_ge p.1 0 with ht' | ht'
  · refine ⟨_, _, _, X.isSignedMap_lineProd (h p.2) (hd p.2), ?_,
      fun v c hv ↦ ((hX (τ p.2 p.1, p.2) ⟨hdown _ _ ht', trivial⟩).2 v c).2 hv⟩
    filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds (show p ∈ Iio (0 : ℝ) ×ˢ univ from
      ⟨ht', trivial⟩), hnear X ((hX p ⟨ht', trivial⟩).1.1 hp).2] with q hq hu
    exact ⟨(hX q hq).1, (hX q hq).2, fun hqN ↦ by
      show (τ q.2 q.1, q.2) = (τ p.2 q.1, q.2)
      rw [hu ((hX q hq).1.1 hqN).2]⟩
  · refine ⟨_, _, id, isSignedMap_id N.toSubmanifold, ?_, fun v c hv ↦ hv⟩
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
      (show |p.1| < N.length + 1 by rw [abs_of_nonneg ht']; linarith)] with q hq
    exact ⟨Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ ↦ by simp [hfix _ _ (le_of_lt hq)]⟩

variable {M N : MooreBordism X Y}

/-- A slide of the tails of a bordism is isotopic to the identity. -/
theorem exists_tailSlide (N : MooreBordism X Y) (k l : BordismAmbient → ℝ) :
    ∃ ψ : N.Diffeo N,
      (∃ R, ∀ p ∈ N.toSubmanifold.carrier,
        (R < p.1 → ψ.toFun p = (p.1 + k p.2, p.2)) ∧
        (p.1 < -R → ψ.toFun p = (p.1 + l p.2, p.2))) ∧
      IsDiffeomorphicAlong (MooreBordism.Diffeo.refl N) ψ (TwoBordism.id N)
        (TwoBordism.id N) := by
  classical
  set ι := X.toSubmanifold.carrier ∪ Y.toSubmanifold.carrier
  have hι : ι.Finite := X.finite_carrier.union Y.finite_carrier
  choose θ hθ hθ' hdet hdet' hfst hfix htop T' hT' using fun u ↦
    exists_lineSlide (if u ∈ ι then k u else 0) (if u ∈ ι then l u else 0) (N.length + 1)
  have hinv : ∀ u x, θ u x = x → (θ u).symm x = x := fun u x e ↦ (θ u).symm_apply_eq.2 e.symm
  have hfst' : ∀ u x, ((θ u).symm x).1 = x.1 := fun u x ↦ by
    conv_rhs => rw [← (θ u).apply_symm_apply x, hfst]
  have hside : ∀ u x, ∀ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e = θ u ∨ e = (θ u).symm) →
      (N.length < x.2 → N.length < (e x).2) ∧ (x.2 < -N.length → (e x).2 < -N.length) := by
    intro u x e he
    have hL := N.length_nonneg
    have hf : ∀ t, |t| ≤ N.length + 1 → (e (x.1, t)).2 = t := fun t ht ↦ by
      have := hfix u (x.1, t) (Or.inr ht)
      rcases he with rfl | rfl
      · rw [this]
      · rw [hinv u _ this]
    have hinj : Function.Injective fun t ↦ (e (x.1, t)).2 := fun t t' htt ↦ by
      refine congrArg Prod.snd (e.injective (Prod.ext ?_ htt : e (x.1, t) = e (x.1, t')))
      rcases he with rfl | rfl <;> simp [hfst, hfst']
    have hmono : StrictMono fun t ↦ (e (x.1, t)).2 := by
      refine ((continuous_snd.comp (e.continuous.comp
        (continuous_const.prodMk continuous_id))).strictMono_of_inj hinj).resolve_right fun h ↦ ?_
      have h' : (e (x.1, 1)).2 < (e (x.1, 0)).2 := h zero_lt_one
      rw [hf 1 (by rw [abs_one]; linarith), hf 0 (by simp; linarith)] at h'
      linarith
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases le_or_gt x.2 (N.length + 1) with hx | hx
      · have := hf x.2 (abs_le.2 ⟨by linarith, hx⟩)
        simp only [Prod.mk.eta] at this
        linarith
      · have h1 : (e (x.1, N.length + 1)).2 < (e x).2 := hmono hx
        rw [hf (N.length + 1) (le_of_eq (abs_of_nonneg (by linarith)))] at h1
        linarith
    · rcases le_or_gt (-(N.length + 1)) x.2 with hx | hx
      · have := hf x.2 (abs_le.2 ⟨hx, by linarith⟩)
        simp only [Prod.mk.eta] at this
        linarith
      · have h1 : (e x).2 < (e (x.1, -(N.length + 1))).2 := hmono hx
        rw [hf (-(N.length + 1)) (le_of_eq (by rw [abs_neg, abs_of_nonneg]; linarith))] at h1
        linarith
  have hf := isSignedMap_tailSlide N le_rfl θ hθ hθ' hdet (fun u x hx ↦ hfix u x (Or.inr hx))
    fun u x ↦ hside u x _ (Or.inl rfl)
  have hg := isSignedMap_tailSlide N le_rfl (fun u ↦ (θ u).symm) hθ' hθ
    (fun u x ↦ by rw [Homeomorph.symm_symm]; exact hdet' u x)
    (fun u x hx ↦ hinv u x (hfix u x (Or.inr hx)))
    fun u x ↦ hside u x _ (Or.inr rfl)
  obtain ⟨P, hP⟩ := (hι.image T').bddAbove
  set F : SurfaceAmbient → SurfaceAmbient := fun q ↦ planeProd BordismAmbient (θ q.2.2) q
  set G : SurfaceAmbient → SurfaceAmbient := fun q ↦ planeProd BordismAmbient (θ q.2.2).symm q
  set f : ℝ × BordismAmbient → ℝ × BordismAmbient := fun p ↦ ((θ p.2 (1, p.1)).2, p.2)
  set g : ℝ × BordismAmbient → ℝ × BordismAmbient := fun p ↦ (((θ p.2).symm (1, p.1)).2, p.2)
  have htop' : ∀ u s t, 1 ≤ s → (θ u).symm (s, t) = (s, ((θ u).symm (1, t)).2) := fun u s t hs ↦ by
    rw [(θ u).symm_apply_eq, htop u s _ hs]
    refine Prod.ext rfl ?_
    have e : θ u (1, ((θ u).symm (1, t)).2) = (1, t) := by
      rw [show ((1 : ℝ), ((θ u).symm (1, t)).2) = (θ u).symm (1, t) from
        Prod.ext (by rw [hfst']) rfl, (θ u).apply_symm_apply]
    simp [e]
  have hP' : ∀ p ∈ N.toSubmanifold.carrier,
      (max P N.length < p.1 → f p = (p.1 + k p.2, p.2)) ∧
      (p.1 < -max P N.length → f p = (p.1 + l p.2, p.2)) := fun p hp ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hu : p.2 ∈ ι := Or.inr ((N.mem_iff_of_length_le
        (show N.length ≤ p.1 by linarith [le_max_right P N.length])).1.1 hp).2
      simp [f, (hT' p.2 1 p.1).1 (by linarith [hP ⟨_, hu, rfl⟩, le_max_left P N.length]), hu]
    · have hu : p.2 ∈ ι := Or.inl ((N.mem_iff_of_neg
        (show p.1 ≤ 0 by linarith [le_max_right P N.length, N.length_nonneg])).1.1 hp).2
      simp [f, (hT' p.2 1 p.1).2 (by linarith [hP ⟨_, hu, rfl⟩, le_max_left P N.length]), hu]
  have hline : ∀ u, ContDiff ℝ ∞ (fun t ↦ (θ u (1, t)).2) ∧
      ContDiff ℝ ∞ (fun t ↦ ((θ u).symm (1, t)).2) := fun u ↦
    ⟨((hθ u).comp (contDiff_const.prodMk contDiff_id)).snd,
      ((hθ' u).comp (contDiff_const.prodMk contDiff_id)).snd⟩
  have hderiv : ∀ (e : ℝ × ℝ → ℝ × ℝ) (s t : ℝ), ContDiff ℝ ∞ e → (∀ x, (e x).1 = x.1) →
      0 < planeJacobianDet e (s, t) → 0 < deriv (fun t ↦ (e (s, t)).2) t := by
    intro e s t he hef hj
    have h1 := (he.differentiable (by simp) (s, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ (e z).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
      simp only [hef]
      exact hasFDerivAt_fst
    have h10 : (fderiv ℝ e (s, t) (1, 0)).1 = 1 := DFunLike.congr_fun (h1.fst.unique h2) (1, 0)
    have h01 : (fderiv ℝ e (s, t) (0, 1)).1 = 0 := DFunLike.congr_fun (h1.fst.unique h2) (0, 1)
    have h3 : HasDerivAt (fun t ↦ (e (s, t)).2) (fderiv ℝ e (s, t) (0, 1)).2 t :=
      h1.snd.comp_hasDerivAt (f := fun t ↦ (s, t)) t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    rw [h3.deriv]
    simpa [planeJacobianDet, h10, h01] using hj
  have hsf := isSignedMap_tailMap N (fun u t ↦ (θ u (1, t)).2) (fun u ↦ (hline u).1)
    (fun u t ↦ hderiv _ _ _ (hθ u) (hfst u) (hdet' u _))
    fun u t ht ↦ by rw [hfix u (1, t) (Or.inr ht)]
  have hsg := isSignedMap_tailMap N (fun u t ↦ ((θ u).symm (1, t)).2) (fun u ↦ (hline u).2)
    (fun u t ↦ hderiv _ _ _ (hθ' u) (hfst' u) (hdet u _))
    fun u t ht ↦ by rw [hinv u _ (hfix u (1, t) (Or.inr ht))]
  have hgf : ∀ p, g (f p) = p := fun p ↦ by
    refine Prod.ext ?_ rfl
    show ((θ p.2).symm (1, (θ p.2 (1, p.1)).2)).2 = p.1
    rw [← htop p.2 1 p.1 le_rfl, Homeomorph.symm_apply_apply]
  have hfg : ∀ p, f (g p) = p := fun p ↦ by
    refine Prod.ext ?_ rfl
    show (θ p.2 (1, ((θ p.2).symm (1, p.1)).2)).2 = p.1
    rw [← htop' p.2 1 p.1 le_rfl, Homeomorph.apply_symm_apply]
  have hshift : ∀ (e : ℝ × BordismAmbient → ℝ × BordismAmbient) (a b : BordismAmbient → ℝ) (Q : ℝ),
      (∀ p ∈ N.toSubmanifold.carrier,
        (Q < p.1 → e p = (p.1 + a p.2, p.2)) ∧ (p.1 < -Q → e p = (p.1 + b p.2, p.2))) →
      IsShiftAtEnds Prod.fst (1, 0) e N.toSubmanifold.carrier := by
    intro e a b Q he R
    obtain ⟨A, hA⟩ := (hι.image fun u ↦ |a u| + |b u|).bddAbove
    refine ⟨max (max Q N.length) (|R| + A), fun p hp ↦ ?_⟩
    have h1 := (le_max_left Q N.length).trans (le_max_left _ (|R| + A))
    have h2 := (le_max_right Q N.length).trans (le_max_left _ (|R| + A))
    have h3 := le_max_right (max Q N.length) (|R| + A)
    have hR := le_abs_self R
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hu : p.2 ∈ Y.toSubmanifold.carrier := ((N.mem_iff_of_length_le
        (show N.length ≤ p.1 by linarith)).1.1 hp).2
      have hAu := hA ⟨p.2, Or.inr hu, rfl⟩
      have e1 := (he p hp).1 (h1.trans_lt ht)
      refine ⟨by rw [e1]; simp only; linarith [neg_abs_le (a p.2), abs_nonneg (b p.2)],
        fun c hc ↦ ?_⟩
      have hpc : p + c • ((1, 0) : ℝ × BordismAmbient) ∈ N.toSubmanifold.carrier :=
        (N.mem_iff_of_length_le (by simp; linarith)).1.2 ⟨trivial, by simpa using hu⟩
      rw [e1, (he _ hpc).1 (by simp; linarith)]
      simp [add_right_comm]
    · have hu : p.2 ∈ X.toSubmanifold.carrier := ((N.mem_iff_of_neg
        (show p.1 ≤ 0 by linarith [N.length_nonneg])).1.1 hp).2
      have hAu := hA ⟨p.2, Or.inl hu, rfl⟩
      have e1 := (he p hp).2 (by linarith)
      refine ⟨by rw [e1]; simp only; linarith [le_abs_self (b p.2), abs_nonneg (a p.2)],
        fun c hc ↦ ?_⟩
      have hpc : p + c • ((1, 0) : ℝ × BordismAmbient) ∈ N.toSubmanifold.carrier :=
        (N.mem_iff_of_neg (by simp; linarith [N.length_nonneg])).1.2 ⟨trivial, by simpa using hu⟩
      rw [e1, (he _ hpc).2 (by simp; linarith)]
      simp [add_right_comm]
  have hplane : ∀ (e : SurfaceAmbient → SurfaceAmbient) (a b : BordismAmbient → ℝ) (Q : ℝ),
      (∀ q ∈ N.toSubmanifold.cylinder.carrier,
        (Q < q.2.1 → e q = q + (0, (smoothTransition q.1 * a q.2.2, 0))) ∧
        (q.2.1 < -Q → e q = q + (0, (smoothTransition q.1 * b q.2.2, 0)))) →
      IsShiftAtEnds (fun q : SurfaceAmbient ↦ q.2.1) (0, (1, 0)) e
        N.toSubmanifold.cylinder.carrier := by
    intro e a b Q he R
    obtain ⟨A, hA⟩ := (hι.image fun u ↦ |a u| + |b u|).bddAbove
    refine ⟨max (max Q N.length) (|R| + A), fun q hq ↦ ?_⟩
    have h1 := (le_max_left Q N.length).trans (le_max_left _ (|R| + A))
    have h2 := (le_max_right Q N.length).trans (le_max_left _ (|R| + A))
    have h3 := le_max_right (max Q N.length) (|R| + A)
    have hR := le_abs_self R
    have hb : ∀ x : ℝ, -|x| ≤ smoothTransition q.1 * x ∧ smoothTransition q.1 * x ≤ |x| :=
      fun x ↦ abs_le.1 (by
        rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _))
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hu : q.2.2 ∈ Y.toSubmanifold.carrier := ((N.mem_iff_of_length_le
        (show N.length ≤ q.2.1 by linarith)).1.1 hq.2).2
      have hAu := hA ⟨q.2.2, Or.inr hu, rfl⟩
      have e1 := (he q hq).1 (h1.trans_lt ht)
      refine ⟨by rw [e1]; simp; linarith [(hb (a q.2.2)).1, abs_nonneg (b q.2.2)], fun c hc ↦ ?_⟩
      have hqc : q + c • ((0, (1, 0)) : SurfaceAmbient) ∈ N.toSubmanifold.cylinder.carrier :=
        ⟨trivial, (N.mem_iff_of_length_le (by simp; linarith)).1.2
          ⟨trivial, by simpa using hu⟩⟩
      rw [e1, (he _ hqc).1 (by simp; linarith)]
      simp [add_right_comm]
    · have hu : q.2.2 ∈ X.toSubmanifold.carrier := ((N.mem_iff_of_neg
        (show q.2.1 ≤ 0 by linarith [N.length_nonneg])).1.1 hq.2).2
      have hAu := hA ⟨q.2.2, Or.inl hu, rfl⟩
      have e1 := (he q hq).2 (by linarith)
      refine ⟨by rw [e1]; simp; linarith [(hb (b q.2.2)).2, abs_nonneg (a q.2.2)], fun c hc ↦ ?_⟩
      have hqc : q + c • ((0, (1, 0)) : SurfaceAmbient) ∈ N.toSubmanifold.cylinder.carrier :=
        ⟨trivial, (N.mem_iff_of_neg (by simp; linarith [N.length_nonneg])).1.2
          ⟨trivial, by simpa using hu⟩⟩
      rw [e1, (he _ hqc).2 (by simp; linarith)]
      simp [add_right_comm]
  obtain ⟨A, hA⟩ := (hι.image fun u ↦ |k u| + |l u|).bddAbove
  set Q := max P N.length + max A 0 + 1
  have hPg : ∀ p ∈ N.toSubmanifold.carrier,
      (Q < p.1 → g p = (p.1 + -k p.2, p.2)) ∧ (p.1 < -Q → g p = (p.1 + -l p.2, p.2)) :=
    fun p hp ↦ by
    have hm := le_max_right P N.length
    have hA0 := le_max_left A 0
    have hA0' := le_max_right A 0
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hu : p.2 ∈ Y.toSubmanifold.carrier := ((N.mem_iff_of_length_le
        (show N.length ≤ p.1 by linarith)).1.1 hp).2
      have hAu := hA ⟨p.2, Or.inr hu, rfl⟩
      have hlt : max P N.length < p.1 + -k p.2 := by
        linarith [le_abs_self (k p.2), abs_nonneg (l p.2)]
      have hq : ((p.1 + -k p.2, p.2) : ℝ × BordismAmbient) ∈ N.toSubmanifold.carrier :=
        (N.mem_iff_of_length_le (show N.length ≤ p.1 + -k p.2 by linarith)).1.2 ⟨trivial, hu⟩
      conv_lhs => rw [show p = f (p.1 + -k p.2, p.2) from by
        rw [(hP' _ hq).1 hlt]; simp]
      rw [hgf]
    · have hu : p.2 ∈ X.toSubmanifold.carrier := ((N.mem_iff_of_neg
        (show p.1 ≤ 0 by linarith [N.length_nonneg])).1.1 hp).2
      have hAu := hA ⟨p.2, Or.inl hu, rfl⟩
      have hlt : p.1 + -l p.2 < -max P N.length := by
        linarith [neg_abs_le (l p.2), abs_nonneg (k p.2)]
      have hq : ((p.1 + -l p.2, p.2) : ℝ × BordismAmbient) ∈ N.toSubmanifold.carrier :=
        (N.mem_iff_of_neg (show p.1 + -l p.2 ≤ 0 by linarith [N.length_nonneg])).1.2 ⟨trivial, hu⟩
      conv_lhs => rw [show p = f (p.1 + -l p.2, p.2) from by
        rw [(hP' _ hq).2 hlt]; simp]
      rw [hgf]
  have hFs : ∀ q ∈ N.toSubmanifold.cylinder.carrier,
      (max P N.length < q.2.1 → F q = q + (0, (smoothTransition q.1 * k q.2.2, 0))) ∧
      (q.2.1 < -max P N.length → F q = q + (0, (smoothTransition q.1 * l q.2.2, 0))) :=
    fun q hq ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hu : q.2.2 ∈ ι := Or.inr ((N.mem_iff_of_length_le
        (show N.length ≤ q.2.1 by linarith [le_max_right P N.length])).1.1 hq.2).2
      simp [F, planeProd_apply, (hT' q.2.2 q.1 q.2.1).1
        (by linarith [hP ⟨_, hu, rfl⟩, le_max_left P N.length]), hu, Prod.ext_iff]
    · have hu : q.2.2 ∈ ι := Or.inl ((N.mem_iff_of_neg
        (show q.2.1 ≤ 0 by linarith [le_max_right P N.length, N.length_nonneg])).1.1 hq.2).2
      simp [F, planeProd_apply, (hT' q.2.2 q.1 q.2.1).2
        (by linarith [hP ⟨_, hu, rfl⟩, le_max_left P N.length]), hu, Prod.ext_iff]
  have hGs : ∀ q ∈ N.toSubmanifold.cylinder.carrier,
      (Q < q.2.1 → G q = q + (0, (smoothTransition q.1 * -k q.2.2, 0))) ∧
      (q.2.1 < -Q → G q = q + (0, (smoothTransition q.1 * -l q.2.2, 0))) := fun q hq ↦ by
    have hm := le_max_right P N.length
    have hA0 := le_max_left A 0
    have hA0' := le_max_right A 0
    have hb : ∀ x : ℝ, -|x| ≤ smoothTransition q.1 * x ∧ smoothTransition q.1 * x ≤ |x| :=
      fun x ↦ abs_le.1 (by
        rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _))
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hu : q.2.2 ∈ Y.toSubmanifold.carrier := ((N.mem_iff_of_length_le
        (show N.length ≤ q.2.1 by linarith)).1.1 hq.2).2
      have hAu := hA ⟨q.2.2, Or.inr hu, rfl⟩
      have hbk := hb (k q.2.2)
      have hlk := abs_nonneg (l q.2.2)
      set r : SurfaceAmbient := q + (0, (smoothTransition q.1 * -k q.2.2, 0))
      have hr1 : r.1 = q.1 ∧ r.2.2 = q.2.2 ∧ r.2.1 = q.2.1 + smoothTransition q.1 * -k q.2.2 := by
        simp [r]
      have hlt : max P N.length < r.2.1 := by rw [hr1.2.2]; linarith
      have hr : r ∈ N.toSubmanifold.cylinder.carrier :=
        ⟨trivial, (N.mem_iff_of_length_le (show N.length ≤ r.2.1 by linarith)).1.2
          ⟨trivial, by simpa [r] using hu⟩⟩
      have e := (hFs r hr).1 hlt
      rw [hr1.1, hr1.2.1] at e
      have e' : F r = q := by rw [e]; simp [r, Prod.ext_iff]
      have e'' : G (F r) = r := by simp [F, G, planeProd_apply]
      rw [e'] at e''
      exact e''
    · have hu : q.2.2 ∈ X.toSubmanifold.carrier := ((N.mem_iff_of_neg
        (show q.2.1 ≤ 0 by linarith [N.length_nonneg])).1.1 hq.2).2
      have hAu := hA ⟨q.2.2, Or.inl hu, rfl⟩
      have hbl := hb (l q.2.2)
      have hlk := abs_nonneg (k q.2.2)
      set r : SurfaceAmbient := q + (0, (smoothTransition q.1 * -l q.2.2, 0))
      have hr1 : r.1 = q.1 ∧ r.2.2 = q.2.2 ∧ r.2.1 = q.2.1 + smoothTransition q.1 * -l q.2.2 := by
        simp [r]
      have hlt : r.2.1 < -max P N.length := by rw [hr1.2.2]; linarith
      have hr : r ∈ N.toSubmanifold.cylinder.carrier :=
        ⟨trivial, (N.mem_iff_of_neg (show r.2.1 ≤ 0 by linarith [N.length_nonneg])).1.2
          ⟨trivial, by simpa [r] using hu⟩⟩
      have e := (hFs r hr).2 hlt
      rw [hr1.1, hr1.2.1] at e
      have e' : F r = q := by rw [e]; simp [r, Prod.ext_iff]
      have e'' : G (F r) = r := by simp [F, G, planeProd_apply]
      rw [e'] at e''
      exact e''
  refine ⟨⟨f, g, hsf, hsg, fun p _ ↦ hgf p, fun p _ ↦ hfg p, hshift f k l _ hP',
    hshift g (fun u ↦ -k u) (fun u ↦ -l u) _ hPg⟩, ⟨_, hP'⟩, F, G, hf, hg,
    fun q _ ↦ by simp [F, G, planeProd_apply],
    fun q _ ↦ by simp [F, G, planeProd_apply], ?_, ?_⟩
  all_goals refine ⟨⟨0, fun q hq ↦ ?_⟩, ⟨1, fun q hq ↦ ?_⟩, ⟨0, fun q hq _ ↦ ?_⟩, fun R ↦ ?_⟩
  · have h0 : q.1 ≤ 0 := le_of_lt hq.2
    simp [F, planeProd_apply, hfix q.2.2 (q.1, q.2.1) (Or.inl h0), Prod.map]
  · simp [F, f, planeProd_apply, htop q.2.2 q.1 q.2.1 (le_of_lt hq.2), Prod.map]
  · simp [F, planeProd_apply, hfst]
  · exact hplane F k l _ hFs R
  · have h0 : q.1 ≤ 0 := le_of_lt hq.2
    simp [G, planeProd_apply, hinv _ _ (hfix q.2.2 (q.1, q.2.1) (Or.inl h0)), Prod.map]
  · simp [G, g, planeProd_apply, htop' q.2.2 q.1 q.2.1 (le_of_lt hq.2), Prod.map]
  · simp [G, planeProd_apply, hfst']
  · exact hplane G (fun u ↦ -k u) (fun u ↦ -l u) _ hGs R

end TwoBordism

namespace TwoCell

variable {M N : MooreBordism X Y}

/-- The 2-morphism of a diffeomorphism is that of a diffeomorphism which is the identity far out. -/
theorem exists_exact_diffeo (φ : M.Diffeo N)
    (hfix : ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2)
    {S : TwoBordism M N}
    (hS : TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ (TwoBordism.id M) S) :
    ∃ φ' : M.Diffeo N, (∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → φ'.toFun p = p) ∧
      TwoBordism.IsDiffeomorphicAlong (MooreBordism.Diffeo.refl M) φ' (TwoBordism.id M) S := by
  obtain ⟨R, k, l, hkl⟩ := φ.exists_tailShifts hfix
  obtain ⟨ψ, ⟨R', hR'⟩, hψ⟩ := TwoBordism.exists_tailSlide N (fun u ↦ -k u) (fun u ↦ -l u)
  obtain ⟨R'', hR''⟩ := φ.shift_toFun R'
  refine ⟨φ.trans ψ, ⟨max R R'', fun p hp ht ↦ ?_⟩, ?_⟩
  · have hm := φ.isSignedMap_toFun.1 hp
    show ψ.toFun (φ.toFun p) = p
    rcases lt_abs.1 ht with h | h
    · rw [(hR' _ hm).1 ((hR'' p hp).1 ((le_max_right _ _).trans_lt h)).1,
        (hkl p hp).1 ((le_max_left _ _).trans_lt h)]
      simp
    · rw [(hR' _ hm).2 ((hR'' p hp).2 (by linarith [le_max_right R R''])).1,
        (hkl p hp).2 (by linarith [le_max_left R R''])]
      simp
  · obtain ⟨U, hU⟩ := TwoBordism.exists_isVertComp S (TwoBordism.id N)
    obtain ⟨V, hV⟩ := TwoBordism.exists_isVertComp (TwoBordism.id M) (TwoBordism.id M)
    have h₂ := ((TwoBordism.isDiffeomorphicAlong_id φ).trans hψ).congr (φ₁ := φ)
      (ψ₁ := φ.trans ψ) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    have e₁ := hV.isEquivalent_of_same (TwoBordism.isVertComp_id_right (TwoBordism.id M))
    have e₂ := hU.isEquivalent_of_same (TwoBordism.isVertComp_id_right S)
    exact ((e₁.isDiffeomorphicAlong.symm.trans (hS.vcomp h₂ hV hU)).trans
      e₂.isDiffeomorphicAlong).congr (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end TwoCell

end Canon
