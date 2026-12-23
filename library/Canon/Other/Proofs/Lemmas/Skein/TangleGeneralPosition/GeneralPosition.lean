import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.ParameterPaths
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.LayeredMap
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.PushFamily
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.ShadowPosition
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Tangles in general position

A stated tangle whose ends lie over distinct points is isotopic, with the same signed ends, to one
whose shadow is immersed and has finitely many double points, all transverse. The tangle is moved
by diffeomorphisms of the surface that depend quadratically on the height and fix a neighbourhood
of the ends. The band is immersed, so where the shadow is singular the height moves, and points
over one point of the surface have different heights; hence almost all coefficients will do.

## Main results

* `Canon.Skein.StatedTangle.exists_isIsotopic_general_position_of_zone`
* `Canon.Skein.StatedTangle.exists_isIsotopic_general_position`
-/

noncomputable section

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

section HeightPath

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value at `h` of the quadratic path with given coefficients. -/
def heightPath (h : ℝ) : V × V × V →L[ℝ] V :=
  ContinuousLinearMap.fst ℝ V (V × V) +
    h • (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    h ^ 2 • (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))

lemma heightPath_apply (h : ℝ) (θ : V × V × V) :
    heightPath h θ = θ.1 + h • θ.2.1 + h ^ 2 • θ.2.2 := rfl

lemma contDiff_heightPath : ContDiff ℝ ∞ (heightPath (V := V)) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_id.pow 2).smul contDiff_const)

lemma surjective_heightPath_velocity {g : ℝ → ℝ} {t d : ℝ} (hg : HasDerivAt g d t) (hd : d ≠ 0) :
    Surjective ((heightPath (V := V) (g t)).prod (deriv (fun u => heightPath (V := V) (g u)) t)) :=
  fun ⟨a, b⟩ => by
  have h := ((hg.smul_const ((ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V)))).const_add (ContinuousLinearMap.fst ℝ V (V × V))).add
      ((hg.pow 2).smul_const ((ContinuousLinearMap.snd ℝ V V).comp
        (ContinuousLinearMap.snd ℝ V (V × V))))
  refine ⟨(a - (g t / d) • b, d⁻¹ • b, 0), Prod.ext ?_ ?_⟩
  · show heightPath (g t) _ = a
    simp only [heightPath_apply, smul_zero, add_zero, smul_smul]
    module
  · show deriv (fun u => heightPath (V := V) (g u)) t _ = b
    rw [HasDerivAt.deriv (f := fun u => heightPath (V := V) (g u)) h]
    simp [smul_smul, hd]

lemma surjective_heightPath_two {x y : ℝ} (h : x ≠ y) :
    Surjective ((heightPath (V := V) x).prod (heightPath y)) := fun ⟨a, b⟩ => by
  have := sub_ne_zero.2 h
  refine ⟨((x - y)⁻¹ • (x • b - y • a), (x - y)⁻¹ • (a - b), 0), Prod.ext ?_ ?_⟩
  · show heightPath x _ = a
    simp only [heightPath_apply]
    match_scalars <;> field_simp <;> ring
  · show heightPath y _ = b
    simp only [heightPath_apply]
    match_scalars <;> field_simp <;> ring

lemma surjective_heightPath_three {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Surjective ((heightPath (V := V) x).prod ((heightPath y).prod (heightPath z))) :=
  fun ⟨a, b, c⟩ => by
  set p := ((x - y) * (x - z))⁻¹
  set q := ((y - x) * (y - z))⁻¹
  set r := ((z - x) * (z - y))⁻¹
  have := sub_ne_zero.2 hxy
  have := sub_ne_zero.2 hxz
  have := sub_ne_zero.2 hyz
  have := sub_ne_zero.2 hxy.symm
  have := sub_ne_zero.2 hxz.symm
  have := sub_ne_zero.2 hyz.symm
  refine ⟨((y * z * p) • a + (x * z * q) • b + (x * y * r) • c,
    -((((y + z) * p) • a + ((x + z) * q) • b + ((x + y) * r) • c)),
    p • a + q • b + r • c), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  all_goals
    simp only [ContinuousLinearMap.prod_apply, heightPath_apply, p, q, r]
    match_scalars <;> field_simp <;> ring

end HeightPath

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Φ : P → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Where a family of diffeomorphisms does not move the point along the velocity of the parameter,
the velocity of a moved curve is the image of that of the curve. -/
lemma mfderivWithin_family_apply
    (hΦ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : P × F => Φ p.1 p.2)
    {v : ℝ → P} {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hv : DifferentiableWithinAt ℝ v s t) (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x s t)
    (h0 : mfderiv 𝓘(ℝ, P) (𝓡∂ 2) (fun u => Φ u (x t)) (v t) (derivWithin v s t) = 0) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => Φ (v u) (x u)) s t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ (v t)) (x t)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x s t (1 : ℝ)) := by
  set G : P × F → F := fun p => Φ p.1 p.2
  have hG : MDifferentiableAt (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) G (v t, x t) :=
    hΦ.mdifferentiableAt (by simp)
  have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs
  have hvm := hv.mdifferentiableWithinAt
  show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (G ∘ fun u => (v u, x u)) s t (1 : ℝ) = _
  rw [mfderiv_comp_mfderivWithin t hG (hvm.prodMk hx) hu, mfderivWithin_prodMk hvm hx hu]
  show mfderiv (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) G (v t, x t)
    (mfderivWithin 𝓘(ℝ) 𝓘(ℝ, P) v s t (1 : ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x s t (1 : ℝ)) = _
  refine (mfderiv_prod_eq_add_apply hG).trans ?_
  refine (congrArg (· + _) ?_).trans (zero_add _)
  refine Eq.trans ?_ h0
  rw [mfderivWithin_eq_fderivWithin]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A moved curve keeps a non-zero velocity where the point is not moved along the velocity of the
parameter. -/
lemma mfderivWithin_family_ne_zero
    (hΦ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : P × F => Φ p.1 p.2)
    {v : ℝ → P} {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hv : DifferentiableWithinAt ℝ v s t) (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x s t)
    (h0 : mfderiv 𝓘(ℝ, P) (𝓡∂ 2) (fun u => Φ u (x t)) (v t) (derivWithin v s t) = 0)
    (hne : (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x s t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => Φ (v u) (x u)) s t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h =>
  hne (((Φ (v t)).mfderivToContinuousLinearEquiv (by simp) (x t)).injective
    (((mfderivWithin_family_apply hΦ hs hv hx h0).symm.trans h).trans (map_zero _).symm))

namespace Tangle

variable (T : Tangle F)

/-- The height of a strand. -/
def strandHeight (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) : ℝ := (T.strands k t).proj.2

lemma contDiffOn_strandHeight (k : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContDiffOn ℝ ∞ (T.strandHeight k) (times k) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (T.contMDiffOn_strandCurve k))

/-- Where the height of a band is stationary its shadow moves. -/
lemma curveVelocity_strandProj_ne_zero {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ Skein.innerTimes k) (h : deriv (T.strandHeight k) t = 0) :
    curveVelocity (𝓡∂ 2) (T.strandProj k) t ≠ 0 := fun h0 => by
  have hh : DifferentiableAt ℝ (T.strandHeight k) t :=
    ((T.contDiffOn_strandHeight k).contDiffAt (mem_of_superset
      ((Skein.isOpen_innerTimes k).mem_nhds ht) (Skein.innerTimes_subset_times k))
        ).differentiableAt (by simp)
  refine (T.isTangle_strands.independent ht).ne_zero 0 ?_
  show curveVelocity thickeningModel (fun u => (T.strandProj k u, T.strandHeight k u)) t = 0
  rw [curveVelocity, mfderiv_prodMk ((T.contMDiffAt_strandProj ht).mdifferentiableAt (by simp))
    hh.mdifferentiableAt]
  refine Prod.ext h0 ?_
  show mfderiv 𝓘(ℝ) 𝓘(ℝ) (T.strandHeight k) t (1 : ℝ) = (0 : ℝ)
  rw [mfderiv_eq_fderiv]
  exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := T.strandHeight k) (x := t)).trans h

/-- Inner times of a tangle lie over the interior. -/
lemma isInteriorPoint_strandProj {k : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ Skein.innerTimes k) : (𝓡∂ 2).IsInteriorPoint (T.strandProj k t) := by
  rcases k with i | i
  exacts [T.isTangleBand.loop_interior i t, T.isTangleBand.arc_interior i t ht]

end Tangle

namespace StatedTangle

variable [T2Space F] [SigmaCompactSpace F]

/-- A stated tangle is brought into general position by an isotopy that keeps the signed ends and
the framed points over an open set about the ends, if over the closure of that set there is no loop
and the shadow is immersed and has no double point. -/
theorem exists_isIsotopic_general_position_of_zone (a : StatedTangle F) {W : Set F}
    (hWo : IsOpen W) (hWends : ∀ p, (a.endPoint p).proj.1 ∈ W)
    (hWloop : ∀ i t, (a.loop i t).proj.1 ∉ closure W)
    (hWimm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (a.arc i t).proj.1 ∈ closure W →
      shadowVelocity (fun u => (a.arc i u).proj.1) t ≠ 0)
    (hWinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a.arc i s).proj.1 ∈ closure W →
      (a.arc i s).proj.1 = (a.arc j t).proj.1 → i = j ∧ s = t) :
    ∃ b : StatedTangle F, a.IsIsotopic b ∧ b.statedEnds = a.statedEnds ∧
      b.toTangle.HasImmersedShadow ∧ b.toTangle.shadowCrossings.Finite ∧
      (∀ x ∈ b.toTangle.shadowCrossings, b.toTangle.IsTransverseAt x) ∧
      ∀ z : FramedPoint F, z.proj.1 ∈ W → (z ∈ b.support ↔ z ∈ a.support) := by
  classical
  obtain ⟨T, state⟩ := a
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  set Z := closure W
  have hK : IsCompact (Prod.fst '' T.image) := T.isCompact_image.image continuous_fst
  obtain ⟨N, Ψ, hΨ, hΨ0, hΨZ, hΨs⟩ := exists_pushFamily (I := 𝓡∂ 2) (by simp) hK
    (isClosed_closure (s := W)) fun x hx hb => by
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
      obtain ⟨p, rfl⟩ := T.exists_endPoint_of_mem_support hy
        (not_not.1 fun h => hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h))
      exact interior_maximal subset_closure hWo (hWends p)
  obtain ⟨O, hOsub, hO, hO0⟩ := mem_nhds_iff.1 hΨs
  set A : Fin T.numLoops ⊕ Fin T.numArcs → ℝ →
      ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ)) →L[ℝ] (Fin N → ℂ) :=
    fun k t => heightPath (T.strandHeight k t)
  set q : Fin T.numLoops ⊕ Fin T.numArcs → ℝ × (Fin N → ℂ) → F :=
    fun k r => Ψ r.2 (T.strandProj k r.1)
  set J : Fin T.numLoops ⊕ Fin T.numArcs → Set ℝ :=
    fun k => Skein.innerTimes k ∩ T.strandProj k ⁻¹' Zᶜ
  have hJo : ∀ k, IsOpen (J k) := fun k =>
    ((T.contMDiffOn_strandProj k).continuousOn.mono
      (Skein.innerTimes_subset_times k)).isOpen_inter_preimage (Skein.isOpen_innerTimes k)
        isClosed_closure.isOpen_compl
  have hsm : ∀ k, J k ⊆ times k := fun k t ht => Skein.innerTimes_subset_times k ht.1
  have hAs : ∀ k, ContDiffOn ℝ ∞ (A k) (J k) := fun k =>
    contDiff_heightPath.comp_contDiffOn ((T.contDiffOn_strandHeight k).mono (hsm k))
  have hqs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × (Fin N → ℂ)) (𝓡∂ 2) ∞ (q k) (J k ×ˢ O) := fun k =>
    hΨ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
      (((T.contMDiffOn_strandProj k).mono (hsm k)).comp contDiff_fst.contMDiff.contMDiffOn
        fun r hr => hr.1))
  have hsub : ∀ k, ∀ t ∈ J k, ∀ v ∈ O,
      Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) (𝓡∂ 2) (fun v => q k (t, v)) v) := fun k t ht v hv =>
    hOsub hv _ ⟨_, (T.mem_image_iff_strands).2 ⟨k, t, hsm k ht, rfl⟩, rfl⟩ ht.2
  -- small coefficients outside the three null sets
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO 0 hO0
  borelize ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ))
  set μ : Measure ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ)) := Measure.addHaar
  obtain ⟨θ, hθ, hgen⟩ := exists_mem_notMem_of_null μ
    (Metric.isOpen_ball (x := (0 : (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ))) (ε := ε / 3))
    ⟨0, Metric.mem_ball_self (by positivity)⟩
    (measure_union_null (null_setOf_singular hJo hO hAs hqs hsub μ (by simp))
      (measure_union_null (null_setOf_tangent hJo hO hAs hqs hsub μ (by simp))
        (null_setOf_threefold hJo hO hAs hqs hsub μ (by simp))))
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and] at hgen
  obtain ⟨hsing, htan, htri⟩ := hgen
  have hpath : ∀ k, ∀ t ∈ J k, IsPathTime A J O θ k t := fun k t ht => by
    refine ⟨ht, hεO (mem_ball_zero_iff.2 ?_)⟩
    have hh := T.isTangle_strands.height_mem (hsm k ht)
    rw [mem_ball_zero_iff] at hθ
    have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
    have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
    have h3 : ‖θ.2.2‖ ≤ ‖θ‖ := (norm_snd_le θ.2).trans (norm_snd_le θ)
    show ‖heightPath (T.strandHeight k t) θ‖ < ε
    rw [heightPath_apply]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_pos (show 0 < T.strandHeight k t from hh.1)]
    have e0 : T.strandHeight k t = (T.strands k t).proj.2 := rfl
    have e1 : T.strandHeight k t ≤ 1 := hh.2.le
    have e2 : T.strandHeight k t ^ 2 ≤ 1 := pow_le_one₀ hh.1.le e1
    nlinarith [mul_le_of_le_one_left (norm_nonneg θ.2.1) e1,
      mul_le_of_le_one_left (norm_nonneg θ.2.2) e2]
  -- the moved tangle
  set ρ : ℝ → Fin N → ℂ := fun h => heightPath h θ
  have hρ : ContDiff ℝ ∞ ρ := contDiff_heightPath.clm_apply contDiff_const
  have hlayer : ∀ p : T.End, IsLayerPoint Ψ ρ (T.endPoint p).proj := fun p =>
    .inr (mem_of_superset (hWo.mem_nhds (hWends p)) fun x hx s => hΨZ s x (subset_closure hx))
  set β := layerTangle hΨ hρ hΨ0 T hlayer
  have hstr : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ),
      (β.strands k t).proj =
        (Ψ (ρ (T.strandHeight k t)) (T.strandProj k t), T.strandHeight k t) := by
    intro k t
    cases k <;> rfl
  have hshadow : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs,
      β.strandProj k = parameterCurve q A θ k := fun k => funext fun t => by
    cases k <;> rfl
  -- points over the end zone stay, others have generic times
  have hfix : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), ∀ s ∈ times k,
      ∀ (l : Fin T.numLoops ⊕ Fin T.numArcs), ∀ t ∈ times l, β.strandProj k s = β.strandProj l t →
        (β.strands k s).proj ≠ (β.strands l t).proj →
          s ∈ J k ∧ T.strandHeight k s ≠ T.strandHeight l t := by
    intro k s hs l t ht he hne
    have he' : Ψ (ρ (T.strandHeight k s)) (T.strandProj k s) =
        Ψ (ρ (T.strandHeight l t)) (T.strandProj l t) := by
      rw [hshadow, hshadow] at he
      exact he
    have hh : T.strandHeight k s ≠ T.strandHeight l t := fun h => by
      rw [h] at he'
      refine hne ((hstr k s).trans (Eq.trans ?_ (hstr l t).symm))
      rw [h, (Ψ _).injective he']
    have hZs : T.strandProj k s ∉ Z := fun hZs => by
      rw [hΨZ _ _ hZs] at he'
      have he'' : T.strandProj k s = T.strandProj l t :=
        (Ψ (ρ (T.strandHeight l t))).injective ((hΨZ _ _ hZs).trans he')
      rcases k with i | i
      · exact hWloop i s hZs
      rcases l with j | j
      · exact hWloop j t (show T.strandProj (.inl j) t ∈ Z from he'' ▸ hZs)
      · obtain ⟨rfl, rfl⟩ := hWinj i j s hs t ht hZs he''
        exact hh rfl
    refine ⟨⟨?_, hZs⟩, hh⟩
    rcases k with i | i
    · trivial
    · refine (Tangle.exists_endTime_eq hs).resolve_right ?_
      rintro ⟨b, rfl⟩
      exact hZs (subset_closure (hWends (i, b)))
  have himm : β.HasImmersedShadow := by
    have hderiv : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), ∀ t ∈ J k,
        curveVelocity (𝓡∂ 2) (parameterCurve q A θ k) t ≠ 0 := fun k t ht h0 => by
      have hh : HasDerivAt (T.strandHeight k) (deriv (T.strandHeight k) t) t :=
        (((T.contDiffOn_strandHeight k).mono (hsm k)).contDiffAt
          ((hJo k).mem_nhds ht)).differentiableAt (by simp) |>.hasDerivAt
      by_cases hd : deriv (T.strandHeight k) t = 0
      · have hv : HasDerivAt (fun u => ρ (T.strandHeight k u)) 0 t := by
          have h := (hρ.differentiable (by simp) (T.strandHeight k t)).hasDerivAt.scomp t hh
          rw [hd, zero_smul] at h
          exact h
        refine mfderivWithin_family_ne_zero (v := fun u => ρ (T.strandHeight k u))
          (x := T.strandProj k) hΨ uniqueDiffWithinAt_univ
          hv.differentiableAt.differentiableWithinAt
          ((T.contMDiffAt_strandProj ht.1).mdifferentiableAt (by simp)).mdifferentiableWithinAt
          ?_ ?_ ?_
        · exact (congrArg _ (hv.hasDerivWithinAt.derivWithin uniqueDiffWithinAt_univ)).trans
            (map_zero _)
        · rw [mfderivWithin_univ]
          exact T.curveVelocity_strandProj_ne_zero ht.1 hd
        · rw [mfderivWithin_univ]
          exact h0
      · exact hsing k t (hpath k t ht) (surjective_heightPath_velocity hh hd) h0
    refine ⟨fun i t => ?_, fun i t ht => ?_⟩
    · show curveVelocity (𝓡∂ 2) (β.strandProj (.inl i)) t ≠ 0
      erw [hshadow (.inl i)]
      exact hderiv (.inl i) t ⟨trivial, hWloop i t⟩
    · show shadowVelocity (β.strandProj (.inr i)) t ≠ 0
      erw [hshadow (.inr i)]
      by_cases hZt : T.strandProj (.inr i) t ∈ Z
      · refine mfderivWithin_family_ne_zero (v := fun u => ρ (T.strandHeight (.inr i) u))
          (x := T.strandProj (.inr i)) hΨ (uniqueDiffOn_Icc zero_lt_one t ht)
          (((hρ.comp_contDiffOn (T.contDiffOn_strandHeight (.inr i))).differentiableOn
              (by simp)) t ht)
          (((T.contMDiffOn_strandProj (.inr i)) t ht).mdifferentiableWithinAt (by simp)) ?_
          (hWimm i t ht hZt)
        rw [show (fun u => Ψ u (T.strandProj (.inr i) t)) = fun _ => T.strandProj (.inr i) t from
          funext fun u => hΨZ u _ hZt, mfderiv_const]
        rfl
      · have hti : t ∈ Ioo (0 : ℝ) 1 := (Tangle.exists_endTime_eq ht).resolve_right fun ⟨b, hb⟩ =>
          hZt (subset_closure (hb ▸ hWends (i, b)))
        rw [shadowVelocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds hti.1 hti.2)]
        exact hderiv (.inr i) t ⟨hti, hZt⟩
  have hind : β.HasIndependentPairs := fun k l s hs t ht hne he => by
    obtain ⟨hJs, hh⟩ := hfix k s hs l t ht he hne
    obtain ⟨hJt, -⟩ := hfix l t ht k s hs he.symm hne.symm
    refine ⟨β.isInteriorPoint_strandProj hJs.1, by_contra fun hli => ?_⟩
    erw [hshadow k, hshadow l] at he hli
    exact htan k l s t (hpath k s hJs) (hpath l t hJt) (surjective_heightPath_two hh) he hli
  refine ⟨⟨β, state⟩, isIsotopic_layerTangle hΨ hρ hΨ0 T hlayer state, ?_, himm,
    Tangle.finite_shadowCrossings himm hind,
    fun x hx => Tangle.isTransverseAt_of_independent hind ?_ hx, ?_⟩
  · refine congrArg range (funext fun p : T.End => Prod.ext ?_ rfl)
    show layerMap Ψ ρ (T.endPoint p).proj = (T.endPoint p).proj
    exact Prod.ext (hΨZ _ _ (subset_closure (hWends p))) rfl
  · intro y hy z hz w hw eyz eyw
    obtain ⟨k, s, hs, rfl⟩ := β.mem_image_iff_strands.1 hy
    obtain ⟨l, t, ht, rfl⟩ := β.mem_image_iff_strands.1 hz
    obtain ⟨m, u, hu, rfl⟩ := β.mem_image_iff_strands.1 hw
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨hJs, h1⟩ := hfix k s hs l t ht eyz hc.1
    obtain ⟨hJt, h2⟩ := hfix l t ht m u hu (eyz.symm.trans eyw) hc.2.2
    obtain ⟨hJu, h3⟩ := hfix m u hu k s hs eyw.symm (Ne.symm hc.2.1)
    change β.strandProj k s = β.strandProj l t at eyz
    change β.strandProj k s = β.strandProj m u at eyw
    erw [hshadow k, hshadow l] at eyz
    erw [hshadow k, hshadow m] at eyw
    exact htri k l m s t u (hpath k s hJs) (hpath l t hJt) (hpath m u hJu)
      (surjective_heightPath_three h1 (Ne.symm h3) h2) eyz eyw
  · intro z hz
    exact mem_support_layerTangle_iff hΨ hρ hΨ0 T hlayer
      (mem_of_superset (hWo.mem_nhds hz) fun x hx s => hΨZ s x (subset_closure hx))

/-- A stated tangle with ends over distinct points is isotopic, with the same signed ends, to one
with immersed shadow and finitely many double points, all transverse. -/
theorem exists_isIsotopic_general_position (a : StatedTangle F)
    (hends : Injective fun p : a.End => (a.endPoint p).proj.1) :
    ∃ b : StatedTangle F, a.IsIsotopic b ∧ b.statedEnds = a.statedEnds ∧
      b.toTangle.HasImmersedShadow ∧ b.toTangle.shadowCrossings.Finite ∧
      ∀ x ∈ b.toTangle.shadowCrossings, b.toTangle.IsTransverseAt x := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨W, hWo, hWends, hWloop, hWimm, hWinj⟩ := a.toTangle.exists_endZone hends
  obtain ⟨b, h1, h2, h3, h4, h5, -⟩ :=
    a.exists_isIsotopic_general_position_of_zone hWo hWends hWloop hWimm hWinj
  exact ⟨b, h1, h2, h3, h4, h5⟩

end StatedTangle

end Canon.Skein

end
