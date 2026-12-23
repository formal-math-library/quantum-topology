import Canon.Other.Proofs.Lemmas.Manifold.FieldTransport
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Family
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Field
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Turning
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FieldAlong
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# An arc with monotone height swept across the surface

If the height of one arc of a vertically framed tangle changes at constant speed, then every
smooth homotopy of its shadow that rests near the ends, stays in the interior between them and
avoids the other components is an isotopy: the curves stay embedded and take along a horizontal
framing, which near the ends is bent up to the vertical one.

## Main results

* `Canon.Skein.StatedTangle.exists_isIsotopic_swept`
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A vertically framed tangle has an immersed shadow. -/
lemma Tangle.IsVertical.hasImmersedShadow {T : Tangle F} (h : T.IsVertical) :
    T.HasImmersedShadow := by
  refine ⟨fun i t => ?_, fun i t ht => ?_⟩
  · obtain ⟨c, hc, hv⟩ := h.loop i t
    have hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (T.loop i u).proj.1) t :=
      (contMDiff_shadow.comp (T.isTangleBand.loops.smooth i) t).mdifferentiableAt (by simp)
    have hz : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun u => (T.loop i u).height) t :=
      (contMDiff_height.comp (T.isTangleBand.loops.smooth i) t).mdifferentiableAt (by simp)
    rw [← curveVelocity_prodMk_fst hx hz]
    exact fst_ne_zero_of_linearIndependent hc.ne'
      (show LinearIndependent ℝ ![_, (0, c)] from hv ▸ T.isTangleBand.loops.independent i t)
  · obtain ⟨c, hc, hv⟩ := h.arc i t ht
    have hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (T.arc i u).proj.1) (Icc 0 1) t :=
      ((contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)) t ht).mdifferentiableWithinAt
        (by simp)
    have hz : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u => (T.arc i u).height) (Icc 0 1) t :=
      ((contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i)) t ht).mdifferentiableWithinAt
        (by simp)
    rw [← arcVelocity_prodMk_fst ht hx hz]
    exact fst_ne_zero_of_linearIndependent hc.ne' (hv ▸ T.isTangleBand.independent i t ht)

/-- A bump that is one near both ends of the unit interval and zero in the middle. -/
private lemma exists_endBump {d : ℝ} (hd : 0 < d) : ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧
    (∀ t, b t ∈ Icc (0 : ℝ) 1) ∧ b 0 = 1 ∧ b 1 = 1 ∧
    ∀ t, d ≤ t → t ≤ 1 - d → b t = 0 := by
  set T := Real.smoothTransition
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff
  refine ⟨fun t => 1 - T (t / d) * T ((1 - t) / d),
    contDiff_const.sub ((hT.comp (contDiff_id.div_const d)).mul
      (hT.comp ((contDiff_const.sub contDiff_id).div_const d))), fun t => ⟨?_, ?_⟩, ?_, ?_,
    fun t h1 h2 => ?_⟩
  · exact sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  · exact sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _))
  · simp [T, Real.smoothTransition.zero_of_nonpos]
  · simp [T, Real.smoothTransition.zero_of_nonpos]
  · have e1 : T (t / d) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd).2 h1)
    have e2 : T ((1 - t) / d) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith))
    simp [e1, e2]

/-- A combination of a vertical vector and a horizontal vector across the shadow is independent of
the velocity. -/
private lemma linearIndependent_bent {v : EuclideanSpace ℝ (Fin 2) × ℝ}
    {ν : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v.1, ν]) {α β : ℝ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) : LinearIndependent ℝ ![v, (α • ν, β)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h a (b * α) (by
    simpa [smul_smul] using congrArg Prod.fst hab)
  refine ⟨ha, (mul_eq_zero.1 hb).elim id fun hα => ?_⟩
  have h2 : b * β = 0 := by simpa [ha] using congrArg Prod.snd hab
  exact (mul_eq_zero.1 h2).resolve_right (hαβ.resolve_left (not_not.2 hα))

/-- A nonzero horizontal vector is independent of a velocity that changes the height. -/
private lemma linearIndependent_horizontal {v : EuclideanSpace ℝ (Fin 2) × ℝ}
    {ν : EuclideanSpace ℝ (Fin 2)} (hv : v.2 ≠ 0) (hν : ν ≠ 0) :
    LinearIndependent ℝ ![v, (ν, (0 : ℝ))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have ha : a = 0 := by
    have h2 : a * v.2 = 0 := by simpa using congrArg Prod.snd hab
    exact (mul_eq_zero.1 h2).resolve_right hv
  have h1 : b • ν = 0 := by simpa [ha] using congrArg Prod.fst hab
  exact ⟨ha, (smul_eq_zero.1 h1).resolve_right hν⟩

variable [T2Space F] [SecondCountableTopology F]

/-- **Sweeping an arc.** An arc of a vertically framed tangle with height at constant speed may be
swept by any smooth homotopy of its shadow that rests near the ends, is inner between them and meets no
other component. -/
theorem StatedTangle.exists_isIsotopic_swept (o : ManifoldOrientation (𝓡∂ 2) F)
    (α : StatedTangle F) (hv : α.toTangle.IsVertical) (i : Fin α.numArcs) {a₀ b₀ : ℝ}
    (hb₀ : b₀ ≠ 0) (hh : ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).height = a₀ + t * b₀)
    {g : ℝ × ℝ → F} (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1))
    (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = (α.arc i t).proj.1)
    {d : ℝ} (hd : 0 < d)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (t < d ∨ 1 - d < t) → g (s, t) = g (0, t))
    (hint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (g (s, t)))
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ j u, g (s, t) ≠ (α.loop j u).proj.1) ∧
        ∀ j, j ≠ i → ∀ u ∈ Icc (0 : ℝ) 1, g (s, t) ≠ (α.arc j u).proj.1) :
    ∃ (γ : ℝ → FramedPoint F) (hT : IsTangle (update α.strands (.inr i) γ)),
      α.IsIsotopic (.ofStrands _ hT α.state) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (γ t).proj = (g (1, t), (α.arc i t).height) := by
  classical
  obtain ⟨ν, hν, hli, -⟩ := hv.hasImmersedShadow.exists_normal o
  let ν' : ℝ → EuclideanSpace ℝ (Fin 2) := ν (.inr i)
  let e : ℝ → TangentBundle (𝓡∂ 2) F := fun t => ⟨(α.arc i t).proj.1, ν' t⟩
  have he : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2).tangent ∞ e (Icc 0 1) :=
    (contMDiff_fst.comp contMDiff_equivTangentBundleProd).comp_contMDiffOn (hν (.inr i))
  obtain ⟨τ, X, hτ, hτ0, hτ1, hτm, hX, hXp, hX0, hXrest⟩ := exists_field_transport hg he
    fun t ht => ⟨(hg0 t ht).symm, (hli (.inr i) t ht).ne_zero 1⟩
  obtain ⟨bump, hbump, hbmem, hb0, hb1, hbmid⟩ := exists_endBump (half_pos hd)
  set S := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  -- the time of the homotopy, the horizontal and the vertical part of the framing
  let x₂ : ℝ → ℝ := fun x => S (2 * x - 1)
  let A : ℝ × ℝ → ℝ := fun p => S (2 * p.1) * (1 - bump p.2)
  let B : ℝ × ℝ → ℝ := fun p =>
    (1 - S (2 * p.1)) * (α.arc i p.2).vector.2 + S (2 * p.1) * bump p.2
  let Γ : ℝ × ℝ → FramedPoint F := fun p =>
    ⟨(g (τ (x₂ p.1), p.2), a₀ + p.2 * b₀),
      ((A p • modelVec (I := 𝓡∂ 2) (X (x₂ p.1, p.2)).2 : EuclideanSpace ℝ (Fin 2)), B p)⟩
  let G : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → FramedPoint F := fun c p =>
    if c = .inr i then Γ p else α.strands c p.2
  set D : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hx₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (x₂ p.1, p.2) :=
    (hS.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
  have hS2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => S (2 * p.1) :=
    hS.comp (contDiff_const.mul contDiff_fst)
  have hA : ContDiff ℝ ∞ A := hS2.mul (contDiff_const.sub (hbump.comp contDiff_snd))
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ B D := by
    refine (((contDiff_const.sub hS2).contMDiff.contMDiffOn).mul ?_).add
      ((hS2.mul (hbump.comp contDiff_snd)).contMDiff.contMDiffOn)
    exact (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth i)).comp
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  have hproj : ∀ p ∈ D, (X (x₂ p.1, p.2)).proj = g (τ (x₂ p.1), p.2) := fun p hp =>
    (hXp (x₂ p.1, p.2) ⟨trivial, hp.2⟩).1
  have hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Γ D := by
    intro p hp
    have hXs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞ (fun q => X (x₂ q.1, q.2)) D p :=
      (hX.comp hx₂.contMDiff.contMDiffOn fun q hq => ⟨trivial, hq.2⟩) p hp
    have h1 := contMDiffWithinAt_combination hXs hXs (fun _ _ => rfl) rfl
      hA.contDiffWithinAt (contDiffWithinAt_const (c := (0 : ℝ)))
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun q => (⟨a₀ + q.2 * b₀, B q⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) D p :=
      Bundle.contMDiffWithinAt_totalSpace.2 ⟨(contDiff_const.add
        (contDiff_snd.mul contDiff_const)).contMDiff.contMDiffAt.contMDiffWithinAt,
        by simpa using hB p hp⟩
    refine ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp_contMDiffWithinAt p (h1.prodMk h2)).congr
      (fun q hq => ?_) ?_
    all_goals refine TotalSpace.ext (Prod.ext (hproj _ ‹_›).symm rfl) (heq_of_eq ?_)
    all_goals exact Prod.ext (by simp; rfl) rfl
  have hΓ0 : ∀ t ∈ Icc (0 : ℝ) 1, Γ (0, t) = α.arc i t := fun t ht => by
    obtain ⟨c, -, hvec⟩ := hv.arc i t ht
    refine TotalSpace.ext (Prod.ext ?_ (hh t ht).symm) (heq_of_eq ?_)
    · show g (τ (x₂ 0), t) = _
      rw [show x₂ 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num), hτ0, hg0 t ht]
    · show (_, B (0, t)) = (α.arc i t).vector
      simp [A, B, S, hvec, Real.smoothTransition.zero_of_nonpos]
  -- near the ends, and before the homotopy starts, the shadow is the old one
  have hold : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (t < d ∨ 1 - d < t) ∨ x₂ x = 0 →
      g (τ (x₂ x), t) = (α.arc i t).proj.1 ∧ X (x₂ x, t) = e t := fun x t ht h => by
    rcases h with h | h
    · exact ⟨(hrest _ (hτm _) t ht h).trans (hg0 t ht),
        hXrest t ht (fun s hs => hrest s hs t ht h) _⟩
    · exact ⟨by rw [h, hτ0, hg0 t ht], by rw [h]; exact hX0 t ht⟩
  have hfirst : ∀ x, S (2 * x) ≠ 1 → x₂ x = 0 := fun x h =>
    Real.smoothTransition.zero_of_nonpos (by
      by_contra hx
      exact h (Real.smoothTransition.one_of_one_le (by linarith [not_le.1 hx])))
  have hT : ∀ x, IsTangle fun c t => G c (x, t) := fun x => by
    refine α.isTangle_strands.of_band (fun c t ht => ?_) (fun j t => ?_)
      (fun c c' t ht t' ht' e' => ?_) (fun c t ht => ?_) (fun c t ht => ?_) (fun j b => ?_)
      fun j b => ?_
    · by_cases hc : c = .inr i
      · subst hc
        have hsm : ContMDiffWithinAt 𝓘(ℝ) thickeningModel.tangent ∞ (fun u => Γ (x, u))
            (Icc 0 1) t := (hΓ (x, t) ⟨trivial, ht⟩).comp t
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt.contMDiffWithinAt
          fun u hu => ⟨trivial, hu⟩
        simp only [G, if_true]
        have hd1 := ((contMDiffAt_fst.comp_contMDiffWithinAt t
          ((Bundle.contMDiff_proj _).contMDiffAt.comp_contMDiffWithinAt t hsm)
          ).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
        have hd2 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => a₀ + u * b₀) (Icc 0 1) t
            (b₀ • ContinuousLinearMap.id ℝ ℝ) := hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
          (((hasFDerivAt_id t).mul_const b₀).const_add a₀).hasFDerivWithinAt
        refine ⟨hsm, _, hd1.prodMk hd2, ?_⟩
        set v := ((mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => g (τ (x₂ x), u)) (Icc 0 1) t).prod
          (b₀ • ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ)
        have hv2 : v.2 ≠ 0 := by
          show b₀ * 1 ≠ 0
          rwa [mul_one]
        show LinearIndependent ℝ ![v,
          ((A (x, t) • modelVec (I := 𝓡∂ 2) (X (x₂ x, t)).2 : EuclideanSpace ℝ (Fin 2)), B (x, t))]
        by_cases hmid : S (2 * x) = 1 ∧ d / 2 ≤ t ∧ t ≤ 1 - d / 2
        · obtain ⟨h1, h2, h3⟩ := hmid
          have eA : A (x, t) = 1 := by simp [A, h1, hbmid t h2 h3]
          have eB : B (x, t) = 0 := by simp [B, h1, hbmid t h2 h3]
          rw [eA, eB, one_smul]
          exact linearIndependent_horizontal hv2 (hXp (x₂ x, t) ⟨trivial, ht⟩).2
        · have hcase : ∀ᶠ u in 𝓝[Icc 0 1] t, (u < d ∨ 1 - d < u) ∨ x₂ x = 0 := by
            rcases not_and_or.1 hmid with h | h
            · exact Eventually.of_forall fun u => .inr (hfirst x h)
            · rcases not_and_or.1 h with h | h
              · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds
                  (show t < d by linarith [not_le.1 h]))] with u hu using .inl (.inl hu)
              · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds
                  (show 1 - d < t by linarith [not_le.1 h]))] with u hu using .inl (.inr hu)
          obtain ⟨-, eX⟩ := hold x t ht (hcase.self_of_nhdsWithin ht)
          have hv1 : v.1 = (α.toTangle.compVelocity (.inr i) t).1 := by
            have hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun u => (α.arc i u).proj.1)
                (Icc 0 1) t :=
              ((contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth i)) t
                ht).mdifferentiableWithinAt (by simp)
            have hz : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u => (α.arc i u).height)
                (Icc 0 1) t :=
              ((contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth i)) t
                ht).mdifferentiableWithinAt (by simp)
            show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => g (τ (x₂ x), u)) (Icc 0 1) t (1 : ℝ) =
              (arcVelocity (fun u => ((α.arc i u).proj.1, (α.arc i u).height)) t).1
            rw [arcVelocity_prodMk_fst ht hx hz, shadowVelocity]
            have heq : (fun u => g (τ (x₂ x), u)) =ᶠ[𝓝[Icc 0 1] t]
                fun u => (α.arc i u).proj.1 := by
              filter_upwards [hcase, self_mem_nhdsWithin] with u hu hu'
              exact (hold x u hu' hu).1
            exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
              (heq.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := 𝓡∂ 2)
                  (hold x t ht (hcase.self_of_nhdsWithin ht)).1)
          obtain ⟨c, hc0, hvec⟩ := hv.arc i t ht
          rw [eX]
          refine linearIndependent_bent (hv1.symm ▸ hli (.inr i) t ht) ?_
          by_contra hzero
          push Not at hzero
          obtain ⟨hzA, hzB⟩ := hzero
          have hm := hbmem t
          have hS0 := Real.smoothTransition.nonneg (2 * x)
          have hS1 := Real.smoothTransition.le_one (2 * x)
          simp only [A, mul_eq_zero] at hzA
          simp only [B, hvec] at hzB
          rcases hzA with e0 | e0
          · simp only [S] at e0 hzB
            rw [e0] at hzB
            linarith
          · simp only [S] at hzB
            rw [show bump t = 1 by linarith, mul_one] at hzB
            rcases hS0.eq_or_lt with h | h
            · rw [← h] at hzB; linarith
            · nlinarith [mul_nonneg (sub_nonneg.2 hS1) hc0.le]
      · simp only [G, if_neg hc]
        rcases c with j | j
        exacts [α.toTangle.isBandWithinAt_loop j t, α.toTangle.isBandWithinAt_arc j ht]
    · simp only [G, reduceCtorEq, if_false]
      exact α.isTangleBand.loops.periodic j t
    · -- an arc of constant speed in height meets itself only at one time
      have hne : ∀ {c : Fin α.numLoops ⊕ Fin α.numArcs} {u t : ℝ}, c ≠ .inr i → u ∈ times c →
          t ∈ Icc (0 : ℝ) 1 → (Γ (x, t)).proj ≠ (α.strands c u).proj := by
        intro c u t hc hu ht e''
        have hav := havoid _ (hτm (x₂ x)) t ht
        rcases c with j | j
        · exact hav.1 j u (congrArg Prod.fst e'')
        · exact hav.2 j (fun h => hc (by rw [h])) u hu (congrArg Prod.fst e'')
      by_cases hc : c = .inr i <;> by_cases hc' : c' = .inr i
      · subst hc hc'
        simp only [G, if_true] at e'
        have e2 : a₀ + t * b₀ = a₀ + t' * b₀ := congrArg Prod.snd e'
        rw [mul_right_cancel₀ hb₀ (add_left_cancel e2)]
        exact SameTime.refl _ _
      · subst hc
        simp only [G, if_true, if_neg hc'] at e'
        exact absurd e' (hne hc' ht' ht)
      · subst hc'
        simp only [G, if_true, if_neg hc] at e'
        exact absurd e'.symm (hne hc ht ht')
      · simp only [G, if_neg hc, if_neg hc'] at e'
        exact α.isTangle_strands.sameTime_of_proj_eq ht ht' e'
    · by_cases hc : c = .inr i
      · subst hc
        simp only [G, if_true]
        show a₀ + t * b₀ ∈ _
        rw [← hh t ht]
        exact α.isTangleBand.arc_height i t ht
      · simp only [G, if_neg hc]
        exact α.isTangle_strands.height_mem ht
    · by_cases hc : c = .inr i
      · subst hc
        simp only [G, if_true]
        exact hint _ (hτm _) t ht
      · simp only [G, if_neg hc]
        rcases c with j | j
        exacts [α.isTangleBand.loop_interior j t, α.isTangleBand.arc_interior j t ht]
    · by_cases hj : j = i
      · subst hj
        have hnear : ∀ᶠ u in 𝓝[Icc 0 1] endTime b, u < d ∨ 1 - d < u := by
          cases b
          · exact Eventually.mono (Eventually.filter_mono nhdsWithin_le_nhds
              (eventually_lt_nhds (show endTime false < d from hd))) fun u hu => .inl hu
          · exact Eventually.mono (Eventually.filter_mono nhdsWithin_le_nhds
              (eventually_gt_nhds (show 1 - d < endTime true from sub_lt_self 1 hd)))
              fun u hu => .inr hu
        filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu'
        simp only [G, if_true]
        exact Prod.ext (hold x u hu' (.inl hu)).1 (hh u hu').symm
      · simp only [G, Sum.inr.injEq, if_neg hj]
        rfl
    · by_cases hj : j = i
      · subst hj
        obtain ⟨c, hc0, hvec⟩ := hv.arc j _ (endTime_mem b)
        have hbe : bump (endTime b) = 1 := by cases b <;> assumption
        refine ⟨(1 - S (2 * x)) * c + S (2 * x), ?_, ?_⟩
        · rcases (Real.smoothTransition.nonneg (2 * x)).eq_or_lt with h | h
          · simp only [S, ← h]; linarith
          · have := Real.smoothTransition.le_one (2 * x)
            nlinarith
        · simp only [G, if_true]
          show ((A (x, endTime b) • _ : EuclideanSpace ℝ (Fin 2)), B (x, endTime b)) = _
          simp [A, B, hbe, hvec]
      · simp only [G, Sum.inr.injEq, if_neg hj]
        exact α.isTangleBand.vertical j b
  have hG : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c) := by
    intro c
    by_cases hc : c = .inr i
    · subst hc
      simp only [G, if_true]
      exact hΓ
    · simp only [G, if_neg hc]
      refine ContMDiffOn.comp (t := times c) ?_ contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
      rcases c with j | j
      exacts [(α.isTangleBand.loops.smooth j).contMDiffOn, α.isTangleBand.smooth j]
  have h1 := StatedTangle.isIsotopic_ofStrands α G hG hT fun c t ht => by
    by_cases hc : c = .inr i
    · subst hc
      simp only [G, if_true]
      exact hΓ0 t ht
    · simp only [G, if_neg hc]
  have hend : (fun c t => G c (1, t)) = update α.strands (.inr i) (fun t => Γ (1, t)) := by
    funext c t
    by_cases hc : c = .inr i
    · subst hc; simp [G]
    · simp [G, hc]
  refine ⟨fun t => Γ (1, t), hend ▸ hT 1, ?_, fun t ht => Prod.ext ?_ (hh t ht).symm⟩
  · convert h1 using 2
    exact hend.symm
  · show g (τ (x₂ 1), t) = g (1, t)
    rw [show x₂ 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), hτ1]

end Canon.Skein

end
