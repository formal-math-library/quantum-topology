import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingWinding
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Angle
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family

/-!
# Turning the framing along a tangle with immersed shadow

A tangle with immersed shadow is isotopic, along the same curves, to each framing that turns in
the plane of the vertical vector and a transverse horizontal field by a smooth angle with the same
numbers of turns as its own.
-/

noncomputable section

open Set Filter Bundle Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- The point with the vertical vector of length `c`, turned by `θ` towards the horizontal
vector `u`. -/
def turnPoint (z : F × ℝ) (u : EuclideanSpace ℝ (Fin 2)) (c θ : ℝ) : FramedPoint F :=
  ⟨z, ((c * Real.sin θ) • u, c * Real.cos θ)⟩

namespace Tangle

/-- The coordinate of a combination of a vector, the horizontal vector and the vertical one. -/
lemma crossCoord_combination {v : EuclideanSpace ℝ (Fin 2) × ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v.1, u]) (f : EuclideanSpace ℝ (Fin 2) × ℝ) (a b c : ℝ) :
    crossCoord v u (a • f + (1 : ℝ) • (b • (u, (0 : ℝ)) +
        c • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))) =
      (a : ℂ) * crossCoord v u f + (b : ℂ) * Complex.I + c := by
  have hI : crossCoord v u (u, 0) = Complex.I := by
    refine Complex.ext ?_ ?_
    · show spaceVolume finrank_thickening ![v, (u, (0 : ℝ)), (u, 0)] / _ = (0 : ℝ)
      rw [(spaceVolume finrank_thickening).map_eq_zero_of_eq ![v, (u, (0 : ℝ)), (u, 0)]
        (i := 1) (j := 2) rfl (by decide), zero_div]
    · exact div_self (spaceVolume_ne_zero h)
  have h1 : crossCoord v u ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = 1 :=
    frameCoord_second (spaceVolume_ne_zero h)
  simp only [crossCoord] at hI h1 ⊢
  rw [frameCoord_add_smul, frameCoord_add_smul, hI, h1]
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul, mul_one]
  ring

variable {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A tangle with immersed shadow is isotopic to the framings turned by angles with its numbers
of turns, none where it is vertically framed. -/
theorem exists_isIsotopic_turned (hν : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k))
    (hli : ∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t])
    (hper : ∀ i t, ν (.inl i) (t + 1) = ν (.inl i) t) :
    ∃ n : Fin T.numLoops ⊕ Fin T.numArcs → ℤ,
      (∀ k, (∀ t ∈ times k, ∃ a > (0 : ℝ), (T.compPath k t).vector = (0, a)) → n k = 0) ∧
      ∀ Θ : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → ℝ, (∀ k, IsAngle (Θ k) (n k)) →
        (∀ i, ∃ j : ℤ, Θ (.inr i) 0 = j * (2 * π)) → ∀ c > (0 : ℝ), ∀ σ : T.End → ℤˣ,
          ∃ h : IsTangle fun k t => turnPoint (T.compPath k t).proj (ν k t) c (Θ k t),
            (⟨T, σ⟩ : StatedTangle F).IsIsotopic (.ofStrands _ h σ) := by
  classical
  choose L n hL hLz hL1 hLp hL0 using exists_log_crossCoord hν hli hper
  refine ⟨n, fun k hk => ?_, fun Θ hΘ hΘ0 c hc σ => ?_⟩
  · have hI : Icc (0 : ℝ) 1 ⊆ times k := by
      rcases k with i | i
      exacts [subset_univ _, subset_rfl]
    have hdisc : ∀ t : Icc (0 : ℝ) 1, ∃ m : ℤ, (L k t).im = m * (2 * π) := fun t => by
      obtain ⟨a, ha, e⟩ := hk _ (hI t.2)
      have h := hLz k _ (hI t.2)
      rw [e, crossCoord_vertical (hli k _ (hI t.2)), ← Real.exp_log ha, Complex.ofReal_exp,
        Complex.exp_eq_exp_iff_exists_int] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨m, by rw [hm]; simp⟩
    have h := eq_of_forall_mem_two_pi_multiples (f := fun t : Icc (0 : ℝ) 1 => (L k t).im)
      (Complex.continuous_im.comp ((hL k).continuousOn.mono hI).domRestrict) hdisc
      ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
    have h1 := hL1 k
    rw [show (L k 1).im = (L k 0).im from h, left_eq_add] at h1
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne'
  choose j' hj' using fun i => hL0 (.inr i) rfl
  choose j hj using hΘ0
  -- the target logarithm
  let C : Fin T.numLoops ⊕ Fin T.numArcs → ℤ := Sum.elim (fun _ => 0) fun i => j' i - j i
  let M : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → ℂ := fun k t =>
    (Real.log c : ℂ) + ((Θ k t + C k * (2 * π) : ℝ) : ℂ) * Complex.I
  have hM : ∀ k, ContDiff ℝ ∞ (M k) := fun k => contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp ((hΘ k).1.add contDiff_const)).mul contDiff_const)
  have hexpM : ∀ k t, Complex.exp (M k t) =
      ((c * Real.cos (Θ k t) : ℝ) : ℂ) + ((c * Real.sin (Θ k t) : ℝ) : ℂ) * Complex.I :=
    fun k t => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]
    push_cast
    ring
  let z : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → ℂ := fun k t => Complex.exp (L k t)
  let q : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → ℂ := fun k p =>
    Complex.exp ((p.1 : ℂ) * (M k p.2 - L k p.2))
  let w : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → ℂ := fun k p => q k p * z k p.2
  let A : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → ℝ := fun k p => (1 - p.1) * (q k p).re
  let B : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → ℝ := fun k p =>
    (1 - p.1) * ((q k p).im * (z k p.2).re) + p.1 * (w k p).im
  let C' : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → ℝ := fun k p =>
    (1 - p.1) * -((q k p).im * (z k p.2).im) + p.1 * (w k p).re
  let vec : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun k p =>
    A k p • (T.compPath k p.2).vector + (1 : ℝ) • (B k p • (ν k p.2, (0 : ℝ)) +
      C' k p • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
  let G : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × ℝ → FramedPoint F := fun k p =>
    ⟨(T.compPath k p.2).proj, vec k p⟩
  have hcoord : ∀ k p, p.2 ∈ times k →
      crossCoord (T.compVelocity k p.2) (ν k p.2) (vec k p) = w k p := fun k p ht => by
    rw [crossCoord_combination (hli k p.2 ht), ← hLz k p.2 ht]
    apply Complex.ext <;>
      simp only [A, B, C', w, z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hG : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G k)
      (univ ×ˢ times k) := fun k p hp => by
    have hsnd : MapsTo (fun p : ℝ × ℝ => p.2) (univ ×ˢ times k) (times k) := fun p hp => hp.2
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => p.2 := contDiff_snd.contMDiff
    have hg := ((T.contMDiffOn_compCurve k).comp hs.contMDiffOn hsnd) p hp
    have hV := contMDiffWithinAt_vertPoint (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt p hg)
      (contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt p hg)
      (contMDiffWithinAt_const (c := (1 : ℝ)))
    have hLs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => L k p.2) (univ ×ˢ times k) :=
      (hL k).comp contDiff_snd.contDiffOn hsnd
    have hqs : ContDiffOn ℝ ∞ (q k) (univ ×ˢ times k) := Complex.contDiff_exp.comp_contDiffOn
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.mul
        (((hM k).comp contDiff_snd).contDiffOn.sub hLs))
    have hzs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => z k p.2) (univ ×ˢ times k) :=
      Complex.contDiff_exp.comp_contDiffOn hLs
    have hre {f : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ ∞ f (univ ×ˢ times k)) :
        ContDiffOn ℝ ∞ (fun p => (f p).re) (univ ×ˢ times k) :=
      Complex.reCLM.contDiff.comp_contDiffOn h
    have him {f : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ ∞ f (univ ×ˢ times k)) :
        ContDiffOn ℝ ∞ (fun p => (f p).im) (univ ×ˢ times k) :=
      Complex.imCLM.contDiff.comp_contDiffOn h
    have hfst : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.1) (univ ×ˢ times k) := contDiffOn_fst
    refine contMDiffWithinAt_smul_add_smul (((T.contMDiffOn_compPath k).comp hs.contMDiffOn
      hsnd) p hp) (contMDiffWithinAt_smul_add_smul (((hν k).comp hs.contMDiffOn hsnd) p hp) hV
        ?_ ?_) ?_ contMDiffWithinAt_const
    · exact ((((contDiffOn_const.sub hfst).mul ((him hqs).mul (hre hzs))).add
        (hfst.mul (him (hqs.mul hzs)))) p hp).contMDiffWithinAt
    · exact ((((contDiffOn_const.sub hfst).mul ((him hqs).mul (him hzs)).neg).add
        (hfst.mul (hre (hqs.mul hzs)))) p hp).contMDiffWithinAt
    · exact (((contDiffOn_const.sub hfst).mul (hre hqs)) p hp).contMDiffWithinAt
  have hend : ∀ i b s, ∃ l > (0 : ℝ), (G (.inr i) (s, endTime b)).vector = (0, l) := fun i b s => by
    have ht : endTime b ∈ times (.inr i : Fin T.numLoops ⊕ Fin T.numArcs) := endTime_mem b
    obtain ⟨a, ha, e⟩ := T.isTangleBand.vertical i b
    have e' : (T.compPath (.inr i) (endTime b)).vector = ((0 : EuclideanSpace ℝ (Fin 2)), a) := e
    have hza : z (.inr i) (endTime b) = (a : ℂ) := by
      show Complex.exp _ = _
      rw [hLz _ _ ht, e', crossCoord_vertical (hli _ _ ht)]
    have hLim : (L (.inr i) (endTime b)).im = (M (.inr i) (endTime b)).im := by
      cases b
      · simp [endTime, M, C, hj' i, hj i]
        ring
      · have h1 : Θ (.inr i) 1 = Θ (.inr i) 0 + n (.inr i) * (2 * π) := by
          simpa using (hΘ (.inr i)).2 0
        simp [endTime, M, C, hL1, hj' i, h1, hj i]
        ring
    have hq : (q (.inr i) (s, endTime b)).im = 0 := by
      simp [q, Complex.exp_im, Complex.mul_im, hLim]
    have hw : (w (.inr i) (s, endTime b)).im = 0 := by
      simp [w, Complex.mul_im, hq, hza]
    have hqpos : 0 < (q (.inr i) (s, endTime b)).re := by
      simp [q, Complex.exp_re, Complex.mul_im, hLim, Real.exp_pos]
    refine ⟨(q (.inr i) (s, endTime b)).re * a, mul_pos hqpos ha, ?_⟩
    show vec _ _ = _
    simp only [vec, A, B, C', e', hq, hw, hza]
    refine Prod.ext (by simp) ?_
    simp [w, hza, hq]
    ring
  have hT : ∀ s, IsTangle fun k t => G k (s, t) := fun s => by
    refine T.isTangle_strands.of_band (fun k t ht => ?_) (fun i t => ?_)
      (fun k k' t ht t' ht' e => T.isTangle_strands.sameTime_of_proj_eq ht ht' e)
      (fun k t ht => T.isTangle_strands.height_mem ht) (fun k t ht => ?_)
      (fun i b => Filter.EventuallyEq.rfl) fun i b => hend i b s
    · have hGt : ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ (fun u => G k (s, u))
          (times k) t := ContMDiffWithinAt.comp (g := G k) t (hG k (s, t) ⟨trivial, ht⟩)
          ((contDiff_const (c := s)).prodMk
              (contDiff_id (E := ℝ))).contMDiff.contMDiffAt.contMDiffWithinAt
          fun u hu => ⟨trivial, hu⟩
      refine ⟨hGt, _, ((T.contMDiffOn_compCurve k t ht).mdifferentiableWithinAt
        (by simp)).hasMFDerivWithinAt, ?_⟩
      show LinearIndependent ℝ ![T.compVelocity k t, vec k (s, t)]
      refine LinearIndependent.pair_iff.2 fun α β hab => ?_
      have hv0 : T.compVelocity k t ≠ 0 := by
        simpa using (T.linearIndependent_compVelocity k ht).ne_zero 0
      rcases eq_or_ne β 0 with rfl | hβ
      · exact ⟨(smul_eq_zero.1 (by simpa using hab)).resolve_right hv0, rfl⟩
      · exfalso
        have hmul : vec k (s, t) = (-(α / β)) • T.compVelocity k t := by
          have h' : β • vec k (s, t) = -(α • T.compVelocity k t) :=
            eq_neg_of_add_eq_zero_right hab
          rw [← inv_smul_smul₀ hβ (vec k (s, t)), h', smul_neg, smul_smul, neg_smul,
            inv_mul_eq_div]
        have := (frameCoord_eq_zero_iff (spaceVolume_ne_zero (hli k t ht))).2 ⟨_, hmul⟩
        rw [show frameCoord _ _ _ _ _ = crossCoord (T.compVelocity k t) (ν k t) (vec k (s, t))
          from rfl, hcoord k (s, t) ht] at this
        simp [w, q, z, Complex.exp_ne_zero] at this
    · have hp : T.compPath (.inl i) (t + 1) = T.compPath (.inl i) t :=
        T.isTangleBand.loops.periodic i t
      have hMp : M (.inl i) (t + 1) - L (.inl i) (t + 1) = M (.inl i) t - L (.inl i) t := by
        simp only [M, (hΘ (.inl i)).2 t, hLp (.inl i) rfl t]
        push_cast
        ring
      have hz : z (.inl i) (t + 1) = z (.inl i) t := by
        show Complex.exp _ = Complex.exp _
        rw [hLp (.inl i) rfl t, Complex.exp_add,
          show ((((n (.inl i) : ℝ) * (2 * π) : ℝ) : ℂ)) * Complex.I =
            (n (.inl i) : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · show (T.compPath (.inl i) (t + 1)).proj = (T.compPath (.inl i) t).proj
        rw [hp]
      show vec (.inl i) (s, t + 1) = vec (.inl i) (s, t)
      simp only [vec, A, B, C', w, q, hMp, hz, hp, hper]
    · rcases k with i | i
      exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]
  have h₁ : ∀ k, ∀ t ∈ times k,
      turnPoint (T.compPath k t).proj (ν k t) c (Θ k t) = G k (1, t) := fun k t ht => by
    have hw1 : w k (1, t) = Complex.exp (M k t) := by
      simp only [w, q, z, Complex.ofReal_one, one_mul, ← Complex.exp_add, sub_add_cancel]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ((c * Real.sin (Θ k t)) • ν k t, c * Real.cos (Θ k t)) = vec k (1, t)
    simp only [vec, A, B, C', hw1, hexpM]
    simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  have hT₁ : IsTangle fun k t => turnPoint (T.compPath k t).proj (ν k t) c (Θ k t) := by
    refine (hT 1).of_band (fun k t ht => ?_) (fun i t => ?_)
      (fun k k' t ht t' ht' e => T.isTangle_strands.sameTime_of_proj_eq ht ht' e)
      (fun k t ht => T.isTangle_strands.height_mem ht) (fun k t ht => ?_)
      (fun i b => Filter.EventuallyEq.rfl) fun i b => ?_
    · have hb : IsBandWithinAt (fun u => G k (1, u)) (times k) t := by
        rcases k with i | i
        exacts [(StatedTangle.ofStrands _ (hT 1) σ).toTangle.isBandWithinAt_loop i t,
          (StatedTangle.ofStrands _ (hT 1) σ).toTangle.isBandWithinAt_arc i ht]
      obtain ⟨hs, v, hv, hi⟩ := hb
      refine ⟨hs.congr (fun u hu => h₁ k u hu) (h₁ k t ht), v, hv, ?_⟩
      show LinearIndependent ℝ ![v 1, (turnPoint (T.compPath k t).proj (ν k t) c (Θ k t)).vector]
      rw [h₁ k t ht]
      exact hi
    · rw [h₁ (.inl i) _ trivial, h₁ (.inl i) _ trivial]
      exact (hT 1).loops.periodic i t
    · rcases k with i | i
      exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]
    · rw [h₁ _ _ (endTime_mem b)]
      exact hend i b 1
  refine ⟨hT₁, (StatedTangle.isIsotopic_ofStrands ⟨T, σ⟩ G hG hT fun k t ht => ?_).trans _ _ _
    (.rel _ _ ((StatedTangle.isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun)
      (hT 1) hT₁ h₁ fun e => e.elim).isotopyStep))⟩
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show vec k (0, t) = (T.compPath k t).vector
  simp [vec, A, B, C', q, w]

end Tangle

end Canon.Skein

end
