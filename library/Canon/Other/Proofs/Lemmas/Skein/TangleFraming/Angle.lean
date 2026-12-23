import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Field

/-!
# The angle of a framing against the vertical

Against the vertical vector and a horizontal field transverse to the shadow, the framing of a
component has a plane coordinate without zeros. Its smooth logarithm grows by a whole number of
turns over a period of a loop, or from one end of an arc to the other.
-/

noncomputable section

open Set Filter Bundle Module
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The coordinate of a vector against the vertical vector and the horizontal vector `u`, across
the velocity `v`. -/
def crossCoord (v : EuclideanSpace ℝ (Fin 2) × ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) × ℝ) : ℂ :=
  frameCoord finrank_thickening v ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) (u, 0) f

/-- A vertical vector has a real coordinate, its length. -/
lemma crossCoord_vertical {v : EuclideanSpace ℝ (Fin 2) × ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v.1, u]) (c : ℝ) :
    crossCoord v u ((0 : EuclideanSpace ℝ (Fin 2)), c) = c := by
  have hl := frameCoord_add_smul finrank_thickening v
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) (u, 0) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) c 0
  rw [frameCoord_second (spaceVolume_ne_zero h), zero_smul, zero_smul, add_zero, add_zero,
    Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Complex.real_smul, mul_one] at hl
  exact hl

/-- A vector off the velocity has a coordinate other than zero. -/
lemma crossCoord_ne_zero {v f : EuclideanSpace ℝ (Fin 2) × ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v.1, u]) (hf : LinearIndependent ℝ ![v, f]) :
    crossCoord v u f ≠ 0 := fun h0 => by
  obtain ⟨α, hα⟩ := (frameCoord_eq_zero_iff (spaceVolume_ne_zero h)).1 h0
  obtain ⟨-, h1⟩ := LinearIndependent.pair_iff.1 hf α (-1) (by rw [hα]; module)
  norm_num at h1

variable {T : Tangle F} {ν : Fin T.numLoops ⊕ Fin T.numArcs → ℝ → EuclideanSpace ℝ (Fin 2)}
  (hν : ∀ k, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
    (fun t => (⟨(T.compPath k t).proj, (ν k t, (0 : ℝ))⟩ : FramedPoint F)) (times k))
  (hli : ∀ k, ∀ t ∈ times k, LinearIndependent ℝ ![(T.compVelocity k t).1, ν k t])
  (hper : ∀ i t, ν (.inl i) (t + 1) = ν (.inl i) t)

include hν hli in
/-- The coordinate of the framing is smooth. -/
lemma contDiffOn_crossCoord (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContDiffOn ℝ ∞ (fun t => crossCoord (T.compVelocity k t) (ν k t) (T.compPath k t).vector)
      (times k) := by
  have hg := T.contMDiffOn_compCurve k
  have hV : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
        FramedPoint F)) (times k) :=
    contMDiffOn_vertPoint (contMDiff_fst.comp_contMDiffOn hg)
      (contMDiff_snd.comp_contMDiffOn hg) contMDiffOn_const
  exact contMDiffOn_iff_contDiffOn.1 fun t ht => contMDiffWithinAt_frameCoord
    (T.contMDiffOn_compVelocity k t ht) (hV t ht) (hν k t ht) (T.contMDiffOn_compPath k t ht)
    (spaceVolume_ne_zero (hli k t ht))

include hν hli hper in
/-- The coordinate of the framing has a smooth logarithm, whose imaginary part is a multiple of
`2π` at the ends of arcs and grows by `n` turns. -/
theorem exists_log_crossCoord (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ∃ (L : ℝ → ℂ) (n : ℤ), ContDiffOn ℝ ∞ L (times k) ∧
      (∀ t ∈ times k, Complex.exp (L t) =
        crossCoord (T.compVelocity k t) (ν k t) (T.compPath k t).vector) ∧
      (L 1).im = (L 0).im + n * (2 * π) ∧
      (k.isLeft → ∀ t, L (t + 1) = L t + (((n : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I) ∧
      (k.isRight → ∃ j : ℤ, (L 0).im = j * (2 * π)) := by
  set z : ℝ → ℂ := fun t => crossCoord (T.compVelocity k t) (ν k t) (T.compPath k t).vector
  have hzs : ContDiffOn ℝ ∞ z (times k) := contDiffOn_crossCoord hν hli k
  have hz : ∀ t ∈ times k, z t ≠ 0 := fun t ht =>
    crossCoord_ne_zero (hli k t ht) (T.linearIndependent_compVelocity k ht)
  obtain ⟨c, hc, hct, hcid⟩ : ∃ c : ℝ → ℝ, Continuous c ∧ (∀ t, c t ∈ times k) ∧
      ∀ t ∈ times k, c t = t := by
    rcases k with i | i
    · exact ⟨id, continuous_id, fun _ => trivial, fun _ _ => rfl⟩
    · exact ⟨_, continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ)),
        fun t => (projIcc 0 1 zero_le_one t).2, fun t ht =>
          congrArg Subtype.val (projIcc_of_mem zero_le_one ht)⟩
  have hzc : Continuous fun t => z (c t) := hzs.continuousOn.comp_continuous hc hct
  let g : ℝ → Circle := fun t => ⟨z (c t) / (‖z (c t)‖ : ℂ),
    mem_sphere_zero_iff_norm.2 (by simp [hz _ (hct t)])⟩
  obtain ⟨θ, hθ, hl⟩ := exists_continuous_circleExp_lift (g := g) (Continuous.subtype_mk
    (hzc.div (Complex.continuous_ofReal.comp hzc.norm) fun t => by simp [hz _ (hct t)]) _)
  set L : ℝ → ℂ := fun t => (Real.log ‖z (c t)‖ : ℂ) + θ t * Complex.I
  have hLe : ∀ t, Complex.exp (L t) = z (c t) := fun t => by
    have hn : (‖z (c t)‖ : ℂ) ≠ 0 := by simp [hz _ (hct t)]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (hz _ (hct t))),
      ← Circle.coe_exp, hl]
    exact mul_div_cancel₀ _ hn
  have hLc : Continuous L :=
    (Complex.continuous_ofReal.comp (hzc.norm.log fun t => by simp [hz _ (hct t)])).add
      ((Complex.continuous_ofReal.comp hθ).mul continuous_const)
  have hLz : ∀ t ∈ times k, Complex.exp (L t) = z t := fun t ht => by rw [hLe, hcid t ht]
  have him : ∀ t, (L t).im = θ t := fun t => by simp [L]
  rcases k with i | i
  · have hz1 : ∀ t, z (c (t + 1)) = z (c t) := fun t => by
      rw [hcid _ trivial, hcid _ trivial]
      show crossCoord _ _ _ = crossCoord _ _ _
      have hb : T.compPath (.inl i) (t + 1) = T.compPath (.inl i) t :=
        T.isTangleBand.loops.periodic i t
      have hv : T.compVelocity (.inl i) (t + 1) = T.compVelocity (.inl i) t := by
        simp only [compVelocity, show times (Sum.inl i : Fin T.numLoops ⊕ Fin T.numArcs) = univ
          from rfl, mfderivWithin_univ]
        have h := curveVelocity_add_intCast (contMDiffOn_univ.1
          (T.contMDiffOn_compCurve (.inl i)))
          (fun u => congrArg Bundle.TotalSpace.proj (T.isTangleBand.loops.periodic i u)) t 1
        rwa [Int.cast_one] at h
      rw [hv, hb, hper]
    have hgp : ∀ t, g (t + 1) = g t := fun t => Subtype.ext (by simp only [g, hz1])
    have hdiff : ∀ t, ∃ n : ℤ, θ (t + 1) - θ t = n * (2 * π) := fun t => by
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hl (t + 1)).trans ((hgp t).trans (hl t).symm))
      exact ⟨n, by linarith⟩
    obtain ⟨n, hn⟩ := hdiff 0
    have hwind : ∀ t, θ (t + 1) = θ t + n * (2 * π) := fun t => by
      have he := eq_of_forall_mem_two_pi_multiples (f := fun t => θ (t + 1) - θ t) (by fun_prop)
        hdiff t 0
      linarith
    refine ⟨L, n, contDiffOn_of_exp_eq hLc.continuousOn hzs hLz, hLz, ?_, fun _ t => ?_,
      fun h => by simp at h⟩
    · rw [him, him, show (1 : ℝ) = 0 + 1 by norm_num, hwind 0]
    · simp only [L, hz1, hwind]
      push_cast
      ring
  · have hend : ∀ b, ∃ j : ℤ, θ (endTime b) = j * (2 * π) := fun b => by
      have ht : endTime b ∈ times (Sum.inr i : Fin T.numLoops ⊕ Fin T.numArcs) := endTime_mem b
      obtain ⟨a, ha, e⟩ := T.isTangleBand.vertical i b
      have hza : z (c (endTime b)) = (a : ℂ) := by
        rw [hcid _ ht]
        show crossCoord _ _ (T.compPath (.inr i) (endTime b)).vector = _
        rw [show (T.compPath (.inr i) (endTime b)).vector = ((0 : EuclideanSpace ℝ (Fin 2)), a)
          from e]
        exact crossCoord_vertical (hli _ _ ht) a
      have h1 : Real.cos (θ (endTime b)) = 1 := by
        have h2 := congrArg Complex.re (congrArg Subtype.val (hl (endTime b)))
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h2
        simpa [g, hza, abs_of_pos ha, ha.ne'] using h2
      obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 h1
      exact ⟨j, hj.symm⟩
    obtain ⟨j, hj⟩ := hend false
    obtain ⟨j', hj'⟩ := hend true
    refine ⟨L, j' - j, contDiffOn_of_exp_eq hLc.continuousOn hzs hLz, hLz, ?_,
      fun h => by simp at h, fun _ => ⟨j, by rw [him]; exact hj⟩⟩
    rw [him, him, show θ 1 = j' * (2 * π) from hj', show θ 0 = j * (2 * π) from hj]
    push_cast
    ring

end Canon.Skein.Tangle

end
