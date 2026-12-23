import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingWinding
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Turn

/-!
# The half turns of a rotated framing

If a framing is rotated by an angle towards a second vector, on the positive side of the velocity
and the framing, the number of half turns grows by the increase of the angle divided by `π`.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

section Vector

variable [IsManifold J 1 M] {o : ManifoldOrientation J M} (w : TurnForms o) (x : M) {ξ v n u : E'}

namespace TurnForms

/-- The turn vector is additive in the framing. -/
lemma turnVector_add (v n : E') :
    w.turnVector x ξ (v + n) u = w.turnVector x ξ v u + w.turnVector x ξ n u := by
  apply Complex.ext
  · simp only [turnVector, map_add, LinearMap.add_apply, Complex.add_re]
    ring
  · simp only [turnVector, Complex.add_im]
    rw [show ![ξ, u, v + n] = update ![ξ, u, v] 2 (v + n) by funext i; fin_cases i <;> simp,
      (w.vol x).map_update_add,
      show update ![ξ, u, v] 2 v = ![ξ, u, v] from update_eq_self 2 _,
      show update ![ξ, u, v] 2 n = ![ξ, u, n] by funext i; fin_cases i <;> simp]

/-- The turn vector is homogeneous in the framing. -/
lemma turnVector_smul (k : ℝ) (v : E') :
    w.turnVector x ξ (k • v) u = k * w.turnVector x ξ v u := by
  apply Complex.ext
  · simp only [turnVector, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [turnVector, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    rw [show ![ξ, u, k • v] = update ![ξ, u, v] 2 (k • v) by funext i; fin_cases i <;> simp,
      (w.vol x).map_update_smul,
      show update ![ξ, u, v] 2 v = ![ξ, u, v] from update_eq_self 2 _, smul_eq_mul]

/-- The velocity has turn vector zero. -/
lemma turnVector_self : w.turnVector x ξ ξ u = 0 := by
  apply Complex.ext
  · simp [turnVector, w.gram_comm x ξ u, mul_comm]
  · exact (w.vol x).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

/-- The turn vector of the fibre direction is real. -/
lemma turnVector_fibre : w.turnVector x ξ u u =
    ((w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u) / √(w.gram x ξ ξ) : ℝ) := by
  apply Complex.ext
  · simp [turnVector, w.gram_comm x u ξ]
  · exact (w.vol x).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

/-- The side of `n` from `v`, seen in the normal plane, is the sign of the volume. -/
lemma turnVector_cross_pos (hu : LinearIndependent ℝ ![ξ, u]) (h : 0 < w.vol x ![ξ, v, n]) :
    0 < (starRingEnd ℂ (w.turnVector x ξ v u) * w.turnVector x ξ n u).im := by
  have hK : 0 < (w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u) /
      √(w.gram x ξ ξ) :=
    div_pos (w.gram_sq_lt x hu) (Real.sqrt_pos.2 (w.gram_pos x ξ (hu.ne_zero (0 : Fin 2))))
  set K := (w.gram x u u * w.gram x ξ ξ - w.gram x ξ u * w.gram x ξ u) / √(w.gram x ξ ξ) with hKd
  suffices key : (starRingEnd ℂ (w.turnVector x ξ v u) * w.turnVector x ξ n u).im =
      K * w.vol x ![ξ, v, n] by rw [key]; exact mul_pos hK h
  have him : ∀ v, (w.turnVector x ξ v u).im = w.vol x ![ξ, u, v] := fun _ => rfl
  by_cases hv : LinearIndependent ℝ ![ξ, u, v]
  · set b := basisOfLinearIndependentOfCardEqFinrank hv (by simp [w.finrank_eq])
    obtain ⟨α, β, γ, rfl⟩ : ∃ α β γ : ℝ, n = α • ξ + β • u + γ • v :=
      ⟨b.repr n 0, b.repr n 1, b.repr n 2, by
        conv_lhs => rw [← b.sum_repr n]
        simp [b, Fin.sum_univ_three, coe_basisOfLinearIndependentOfCardEqFinrank]⟩
    have hvol : w.vol x ![ξ, v, α • ξ + β • u + γ • v] = -(β * w.vol x ![ξ, u, v]) := by
      rw [show ![ξ, v, α • ξ + β • u + γ • v] =
          update ![ξ, v, u] 2 (α • ξ + β • u + γ • v) by funext i; fin_cases i <;> simp,
        (w.vol x).map_update_add, (w.vol x).map_update_add, (w.vol x).map_update_smul,
        (w.vol x).map_update_smul, (w.vol x).map_update_smul,
        show update ![ξ, v, u] 2 u = ![ξ, v, u] from update_eq_self 2 _,
        (w.vol x).map_eq_zero_of_eq _ (i := 0) (j := 2)
          (show update ![ξ, v, u] 2 ξ 0 = update ![ξ, v, u] 2 ξ 2 by simp) (by decide),
        (w.vol x).map_eq_zero_of_eq _ (i := 1) (j := 2)
          (show update ![ξ, v, u] 2 v 1 = update ![ξ, v, u] 2 v 2 by simp) (by decide),
        show ![ξ, v, u] = ![ξ, u, v] ∘ Equiv.swap 1 2 by funext i; fin_cases i <;>
            simp [Equiv.swap_apply_def],
        (w.vol x).map_swap _ (show (1 : Fin 3) ≠ 2 by decide)]
      simp
    rw [w.turnVector_add x, w.turnVector_add x, w.turnVector_smul x, w.turnVector_smul x,
      w.turnVector_smul x, w.turnVector_self x, w.turnVector_fibre x, hvol, ← hKd]
    simp [him]
    ring
  · have h0 : w.vol x ![ξ, u, v] = 0 := (w.vol x).map_linearDependent _ hv
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, a • ξ + b • u = v := by
      rw [← Submodule.mem_span_pair]
      by_contra hn
      refine hv ?_
      have := linearIndependent_finSnoc.2 ⟨hu, (show v ∉ Submodule.span ℝ (range ![ξ, u]) by
        rwa [Matrix.range_cons_cons_empty])⟩
      rwa [show ![ξ, u, v] = Fin.snoc ![ξ, u] v by funext j; fin_cases j <;> rfl]
    have hvol : w.vol x ![ξ, a • ξ + b • u, n] = b * w.vol x ![ξ, u, n] := by
      rw [show ![ξ, a • ξ + b • u, n] = update ![ξ, u, n] 1 (a • ξ + b • u) by
          funext i; fin_cases i <;> simp,
        (w.vol x).map_update_add, (w.vol x).map_update_smul, (w.vol x).map_update_smul,
        show update ![ξ, u, n] 1 u = ![ξ, u, n] from update_eq_self 1 _,
        (w.vol x).map_eq_zero_of_eq _ (i := 0) (j := 1)
          (show update ![ξ, u, n] 1 ξ 0 = update ![ξ, u, n] 1 ξ 1 by simp) (by decide)]
      simp
    rw [w.turnVector_add x, w.turnVector_smul x, w.turnVector_smul x, w.turnVector_self x,
      w.turnVector_fibre x, hvol, ← hKd]
    simp [him]
    ring

end TurnForms

end Vector

variable [IsManifold J ∞ M] {o : ManifoldOrientation J M} {w : TurnForms o} {p : M → F}
  {P N : ℝ → TangentBundle J M} {θ : ℝ → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (hp : IsLineFibred I J p)
include hp

/-- **Rotated framing.** The turning grows by the increase of the angle over `π`, if the angle is
a multiple of `π` at both ends or all data agree there. -/
theorem framingTurn_rotatedPoint (h : ∀ t ∈ uIcc a b, IsShadowBandAt I p P t)
    (hθ : ContinuousOn θ (uIcc a b))
    (hN : ∀ t ∈ uIcc a b, ContinuousAt N t) (hNP : ∀ t, (N t).proj = (P t).proj)
    (hpos : ∀ t ∈ uIcc a b, 0 < w.vol (P t).proj
      ![modelVec (I := J) (curveVelocity J (fun u => (P u).proj) t), modelVec (I := J) (P t).2,
        modelVec (I := J) (N t).2])
    (hends : (Real.sin (θ a) = 0 ∧ Real.sin (θ b) = 0) ∨
      Real.cos (θ b) = Real.cos (θ a) ∧ Real.sin (θ b) = Real.sin (θ a) ∧
        P b = P a ∧ N b = N a ∧
          modelVec (I := J) (curveVelocity J (fun u => (P u).proj) b) =
            modelVec (I := J) (curveVelocity J (fun u => (P u).proj) a)) :
    framingTurn I w p (fun t => rotatedPoint (P t) (N t) (θ t)) a b =
      framingTurn I w p P a b + (θ b - θ a) / π := by
  set ξ : ℝ → E' := fun t => curveVelocity J (fun u => (P u).proj) t with hξdef
  set v : ℝ → E' := fun t => modelVec (I := J) (P t).2 with hvdef
  set n : ℝ → E' := fun t => modelVec (I := J) (N t).2 with hndef
  set u : ℝ → E' := fun t => verticalVector I J p (P t).proj
  set zv : ℝ → ℂ := fun t => w.turnVector (P t).proj (ξ t) (v t) (u t) with hzv
  set zn : ℝ → ℂ := fun t => w.turnVector (P t).proj (ξ t) (n t) (u t) with hzn
  set r : ℝ → ℂ := fun t => zn t / zv t with hr
  have hz0 : ∀ t ∈ uIcc a b, zv t ≠ 0 := fun t ht =>
    turnVector_verticalVector_ne_zero hp (h t ht).shadow (h t ht).band.independent
  have hu : ∀ t ∈ uIcc a b, LinearIndependent ℝ ![ξ t, u t] := fun t ht => by
    refine LinearIndependent.pair_iff.2 fun c d hcd => ?_
    have h1 := congrArg (differential J I p (P t).proj) hcd
    rw [map_add, map_smul, map_smul, hp.differential_verticalVector, smul_zero, add_zero,
      map_zero] at h1
    obtain rfl := (smul_eq_zero.1 h1).resolve_right (h t ht).shadow
    exact ⟨rfl, (smul_eq_zero.1 (by simpa using hcd)).resolve_right
      (hp.verticalVector_ne_zero (P t).proj)⟩
  have hrim : ∀ t ∈ uIcc a b, 0 < (r t).im := fun t ht => by
    have hc := w.turnVector_cross_pos (P t).proj (hu t ht) (hpos t ht)
    have e : r t = starRingEnd ℂ (zv t) * zn t / (Complex.normSq (zv t) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, hr,
        mul_div_mul_left _ _ (by simpa using hz0 t ht)]
    rw [e, Complex.div_ofReal_im]
    exact div_pos hc (Complex.normSq_pos.2 (hz0 t ht))
  have hrc : ContinuousOn r (uIcc a b) := fun t ht => by
    have hsm : ContMDiffAt 𝓘(ℝ) J ∞ (fun u => (P u).proj) t :=
      ((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp _
        (h t ht).band.smooth
    have hvel : ContinuousAt (fun t => velocityPoint J (fun q => (P q.2).proj) (0, t)) t :=
      (continuousAt_velocityPoint (g := fun q : ℝ × ℝ => (P q.2).proj) (q₀ := (0, t))
        (ContMDiffAt.comp (g := fun u => (P u).proj) (f := Prod.snd) ((0, t) : ℝ × ℝ) hsm
          contDiff_snd.contMDiff.contMDiffAt)).comp
          (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
    obtain ⟨k, hk, hkQ⟩ := exists_continuousAt_smul_turnVector (w := w)
      (P := fun t => velocityPoint J (fun q => (P q.2).proj) (0, t)) hp hvel (h t ht).shadow
    have h1 := hkQ P (h t ht).band.smooth.continuousAt fun _ => rfl
    have h2 := hkQ N (hN t ht) hNP
    refine ((h2.div h1 (mul_ne_zero (Complex.ofReal_ne_zero.2 hk.self_of_nhds)
      (hz0 t ht))).congr ?_).continuousWithinAt
    filter_upwards [hk] with s hs
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hs)
  set g : ℝ × ℝ → ℂ := fun q => (Real.cos (θ q.2) : ℂ) +
    Real.sin (θ q.2) * ((1 - q.1 : ℝ) * r q.2 + (q.1 : ℝ) * Complex.I) with hg
  have hg0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ uIcc a b, g q ≠ 0 := fun q hq e => by
    have him := congrArg Complex.im e
    simp [hg] at him
    have hne : 0 < (1 - q.1) * (r q.2).im + q.1 := by
      rcases hq.1.1.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hrim _ hq.2
      · nlinarith [mul_nonneg (sub_nonneg.2 hq.1.2) (hrim _ hq.2).le]
    have hs : Real.sin (θ q.2) = 0 := him.resolve_right hne.ne'
    have hre := congrArg Complex.re e
    simp [hg, hs, -Complex.ofReal_cos, -Complex.ofReal_sin] at hre
    simpa [hs, hre] using Real.sin_sq_add_cos_sq (θ q.2)
  have hGc : ContinuousOn (fun q => doubledAngle (g q)) (Icc (0 : ℝ) 1 ×ˢ uIcc a b) :=
      fun q hq => by
    have hm : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ uIcc a b) (uIcc a b) := fun q hq => hq.2
    have hθ' := (hθ.comp continuousOn_snd hm)
    have hc : ContinuousOn g (Icc (0 : ℝ) 1 ×ˢ uIcc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_cos.comp_continuousOn hθ')).add
        ((Complex.continuous_ofReal.comp_continuousOn
            (Real.continuous_sin.comp_continuousOn hθ')).mul
          (((Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_const.sub continuousOn_fst)).mul (hrc.comp continuousOn_snd hm)).add
            ((Complex.continuous_ofReal.comp_continuousOn continuousOn_fst).mul
                continuousOn_const)))
    have hca : ContinuousWithinAt (fun q => (doubledAngle (g q) : ℂ))
        (Icc (0 : ℝ) 1 ×ˢ uIcc a b) q := by
      have hgq : ContinuousWithinAt g (Icc (0 : ℝ) 1 ×ˢ uIcc a b) q := hc q hq
      refine ((ContinuousWithinAt.div hgq
          (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
        hgq.norm) (by simpa using hg0 q hq)).pow 2).congr
          (fun r hr => coe_doubledAngle (hg0 r hr)) (coe_doubledAngle (hg0 q hq))
    exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 hca
  have hends' : ∀ s ∈ Icc (0 : ℝ) 1, doubledAngle (g (s, b)) = doubledAngle (g (s, a)) := by
    intro s _
    rcases hends with ⟨h1, h2⟩ | ⟨hc, hs, hP, hn, hξ⟩
    · simp only [hg, h1, h2, Complex.ofReal_zero, zero_mul, add_zero, doubledAngle_ofReal]
    · have hzb : r b = r a := by
        have h1 : v b = v a := congrArg (fun q : TangentBundle J M => modelVec (I := J) q.2) hP
        have h2 : n b = n a := congrArg (fun q : TangentBundle J M => modelVec (I := J) q.2) hn
        have h3 : ξ b = ξ a := hξ
        simp only [hr, hzv, hzn, u]
        rw [h1, h2, h3, hP]
      simp only [hg, hc, hs, hzb]
  have key : framingTurn I w p (fun t => rotatedPoint (P t) (N t) (θ t)) a b =
      angleChange (fun t => bandTurn I w p P t * doubledAngle (g (0, t))) a b := by
    refine angleChange_congr fun t ht => ?_
    have hmul : w.turnVector (P t).proj (ξ t)
        (Real.cos (θ t) • v t + Real.sin (θ t) • n t) (u t) = zv t * g (0, t) := by
      rw [w.turnVector_add (P t).proj, w.turnVector_smul (P t).proj,
        w.turnVector_smul (P t).proj]
      simp only [hg, hr, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
        add_zero]
      field_simp [hz0 t ht]
      rfl
    show doubledAngle (w.turnVector (P t).proj (ξ t)
      (Real.cos (θ t) • v t + Real.sin (θ t) • n t) (u t)) = doubledAngle (zv t) * _
    rw [hmul, doubledAngle_mul (hz0 t ht) (hg0 _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩)]
  have hG0 : ContinuousOn (fun t => doubledAngle (g (0, t))) (uIcc a b) :=
    hGc.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun t ht =>
      ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  rw [key, angleChange_mul (continuousOn_bandTurn hp h) hG0,
    angleChange_of_homotopy hGc fun s hs => by
      rw [hends' s hs, hends' 0 ⟨le_rfl, zero_le_one⟩, div_self', div_self']]
  congr 1
  rw [angleChange_eq (θ := fun t => 2 * θ t) (continuousOn_const.mul hθ) fun t _ => by
    rw [← doubledAngle_cos_add_sin]; simp [hg]]
  field_simp

end Canon.Skein
