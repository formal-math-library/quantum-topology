import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Theorem
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Generic perturbations that rest on a part of the parameters

Trigonometric perturbations of a framed link are scaled by weights of the parameters. If the
points of weight zero have immersed shadows with at most transversal double points, almost all
perturbations that keep the moved points off those double points have a regular shadow.
-/

noncomputable section

open Set Filter Function MeasureTheory Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Where a weight in `[0, 1]` vanishes, a path scaled by it does not change the velocity. -/
theorem curveVelocity_weighted {q : ℝ × V → F} {t : ℝ}
    (hq : MDifferentiableAt 𝓘(ℝ, ℝ × V) I q (t, 0))
    {ρ : ℝ → ℝ} (hρ : DifferentiableAt ℝ ρ t) (hρ0 : ∀ u, 0 ≤ ρ u) (h : ρ t = 0)
    {v : ℝ → V} (hv : DifferentiableAt ℝ v t) :
    curveVelocity I (fun u => q (u, ρ u • v u)) t = curveVelocity I (fun u => q (u, 0)) t := by
  have hmin : deriv ρ t = 0 := IsLocalMin.deriv_eq_zero
    (Eventually.of_forall fun u => by rw [h]; exact hρ0 u)
  have hρd : HasDerivAt ρ 0 t := hmin ▸ hρ.hasDerivAt
  have hh : HasDerivAt (fun u => ((u, ρ u • v u) : ℝ × V)) ((1 : ℝ), (0 : V)) t :=
    (hasDerivAt_id t).prodMk ((hρd.smul hv.hasDerivAt).congr_deriv (by simp [h]))
  have hk : HasDerivAt (fun u => ((u, 0) : ℝ × V)) ((1 : ℝ), (0 : V)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  show mfderiv 𝓘(ℝ) I (q ∘ fun u => (u, ρ u • v u)) t (1 : ℝ) =
    mfderiv 𝓘(ℝ) I (q ∘ fun u => (u, (0 : V))) t (1 : ℝ)
  rw [mfderiv_comp_of_eq (y := (t, (0 : V))) hq hh.differentiableAt.mdifferentiableAt (by simp [h]),
    mfderiv_comp_of_eq (y := (t, (0 : V))) hq hk.differentiableAt.mdifferentiableAt rfl,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, hh.hasFDerivAt.fderiv, hk.hasFDerivAt.fderiv]
  rw [h, zero_smul]
  rfl

variable [FiniteDimensional ℝ V]

/-- Almost all trigonometric perturbations, scaled by weights, of a framed link that keep the
points of non-zero weight off a set `B` have a regular shadow: where a weight is not zero the
derivative of the shadow along `V` is to be onto, and the points of weight zero are to have
immersed shadows with transversal double points, all in `B`, and no triple points. -/
theorem null_setOf_not_isRegularShadow_weighted_of_doublePoints (hE : Module.finrank ℝ E = 2)
    {p : M → F}
    (hp : ContMDiff J I ∞ p) {n : ℕ} {Q : Fin n → ℝ × V → TangentBundle J M} {U : Set V}
    (hUo : IsOpen U) (h0U : (0 : V) ∈ U) (hUc : Convex ℝ U)
    (hQ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) J.tangent ∞ (Q i) (univ ×ˢ U))
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hρ01 : ∀ i t, ρ i t ∈ Icc (0 : ℝ) 1)
    (hint : ∀ i t, ∀ v ∈ U, I.IsInteriorPoint (p (Q i (t, v)).proj))
    (hsub : ∀ i t, ρ i t ≠ 0 → ∀ v ∈ U,
      Surjective (mfderiv 𝓘(ℝ, V) I (fun v => p (Q i (t, v)).proj) v))
    (himm : ∀ i t, ρ i t = 0 → curveVelocity I (fun u => p (Q i (u, 0)).proj) t ≠ 0)
    {B : Set F}
    (hdouble : ∀ i j s t, ρ i s = 0 → ρ j t = 0 → p (Q i (s, 0)).proj = p (Q j (t, 0)).proj →
      (Q i (s, 0)).proj ≠ (Q j (t, 0)).proj → p (Q i (s, 0)).proj ∈ B ∧
        LinearIndependent ℝ (M := E) ![curveVelocity I (fun u => p (Q i (u, 0)).proj) s,
          curveVelocity I (fun u => p (Q j (u, 0)).proj) t])
    (hno : ∀ i j k r s t, ρ i r = 0 → ρ j s = 0 → ρ k t = 0 →
      p (Q i (r, 0)).proj = p (Q j (s, 0)).proj → p (Q i (r, 0)).proj = p (Q k (t, 0)).proj →
      (Q i (r, 0)).proj = (Q j (s, 0)).proj ∨ (Q i (r, 0)).proj = (Q k (t, 0)).proj ∨
        (Q j (s, 0)).proj = (Q k (t, 0)).proj)
    [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)]
    (μ : Measure (Fin n → Fin 3 → V)) [μ.IsAddHaarMeasure] :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧
      (∀ i t, ρ i t ≠ 0 → p (Q i (t, ρ i t • trigPath (θ i) t)).proj ∉ B) ∧
      ∃ h : IsFramedLinkBand fun i t => Q i (t, ρ i t • trigPath (θ i) t),
        ¬(⟨n, fun i t => Q i (t, ρ i t • trigPath (θ i) t), h⟩ : FramedLink J M).IsRegularShadow
          I p} = 0 := by
  have hscale : ∀ i t, ∀ v ∈ U, ρ i t • v ∈ U := fun i t v hv =>
    hUc.smul_mem_of_zero_mem h0U hv (hρ01 i t)
  have hq₀ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (fun r => p (Q i r).proj) (univ ×ˢ U) := fun i =>
    hp.comp_contMDiffOn ((Bundle.contMDiff_proj (IB := J)
      (TangentSpace J : M → Type _)).comp_contMDiffOn (hQ i))
  let q : Fin n → ℝ × V → F := fun i r => p (Q i (r.1, ρ i r.1 • r.2)).proj
  have hq : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (q i) (univ ×ˢ U) := fun i =>
    (hq₀ i).comp (contDiff_fst.prodMk (((hρ i).comp contDiff_fst).smul
      contDiff_snd)).contMDiff.contMDiffOn fun r hr => ⟨trivial, hscale i r.1 _ hr.2⟩
  refine measure_mono_null (fun θ ⟨hU, hB, hb, hreg⟩ => ?_)
    (measure_union_null (null_setOf_curveVelocity_eq_zero (q := q) hUo hq μ hE)
      (measure_union_null (null_setOf_tangency (q := q) hUo hq μ hE)
        (null_setOf_triple (q := q) hUo hq μ hE)))
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and] at hc
  have hg1 := hc.1 hU
  have hg2 := hc.2.1 hU
  have hg3 := hc.2.2 hU
  have hmoved : ∀ i t, ρ i t ≠ 0 → IsMovedAt I q θ i t := by
    intro i t hne
    set v := trigPath (θ i) t
    have hw : ρ i t • v ∈ U := hscale i t v (hU i t)
    have hg : MDifferentiableAt 𝓘(ℝ, V) I (fun u => p (Q i (t, u)).proj) (ρ i t • v) :=
      ((((hq₀ i).contMDiffAt ((isOpen_univ.prod hUo).mem_nhds
        (⟨trivial, hw⟩ : (t, ρ i t • v) ∈ univ ×ˢ U)))).comp _
          (contDiff_prodMk_right t).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hd : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun u => ρ i t • u) v
        (ρ i t • ContinuousLinearMap.id ℝ V) :=
      ((hasFDerivAt_id v).const_smul (ρ i t)).hasMFDerivAt
    have hcomp := hg.hasMFDerivAt.comp v hd
    show Surjective (mfderiv 𝓘(ℝ, V) I (fun u => p (Q i (t, ρ i t • u)).proj) v)
    erw [hcomp.mfderiv]
    exact (hsub i t hne _ hw).comp fun y => ⟨(ρ i t)⁻¹ • y, smul_inv_smul₀ hne y⟩
  have hd : ∀ i j s t, (Q i (s, ρ i s • trigPath (θ i) s)).proj ≠
      (Q j (t, ρ j t • trigPath (θ j) t)).proj → IsDistinctParam (i, s) (j, t) := by
    intro i j s t hne
    by_contra h
    simp only [IsDistinctParam, not_or, not_forall, not_not] at h
    obtain ⟨rfl, k, rfl⟩ := h
    have hper : Function.Periodic (fun t => (Q i (t, ρ i t • trigPath (θ i) t)).proj) 1 :=
      fun t => congrArg TotalSpace.proj (hb.periodic i t)
    exact hne (by simpa using (hper.int_mul k s).symm)
  have hvel : ∀ i t, ρ i t = 0 →
      curveVelocity I (fun u => p (Q i (u, ρ i u • trigPath (θ i) u)).proj) t =
        curveVelocity I (fun u => p (Q i (u, 0)).proj) t := fun i t h =>
    curveVelocity_weighted (((hq₀ i).contMDiffAt ((isOpen_univ.prod hUo).mem_nhds
      (⟨trivial, h0U⟩ : (t, (0 : V)) ∈ univ ×ˢ U))).mdifferentiableAt (by simp))
      ((hρ i).differentiable (by simp) t) (fun u => (hρ01 i u).1) h
      (hasDerivAt_trigPath (θ i) t).differentiableAt
  -- a moved branch misses a double point of resting ones
  have hmiss : ∀ i j k (r s t : ℝ), ρ i r = 0 → ρ j s = 0 → ρ k t ≠ 0 →
      (Q i (r, ρ i r • trigPath (θ i) r)).proj ≠ (Q j (s, ρ j s • trigPath (θ j) s)).proj →
      p (Q i (r, ρ i r • trigPath (θ i) r)).proj = p (Q j (s, ρ j s • trigPath (θ j) s)).proj →
      p (Q i (r, ρ i r • trigPath (θ i) r)).proj = p (Q k (t, ρ k t • trigPath (θ k) t)).proj →
      False := fun i j k r s t hr hs ht hne e e' => by
    refine hB k t ht (e' ▸ ?_)
    simp only [hr, hs, zero_smul] at e hne ⊢
    exact (hdouble i j r s hr hs e hne).1
  refine hreg ⟨fun i t => hint i t _ (hscale i t _ (hU i t)), fun i t => ?_,
    fun i j a b e hne => ?_, fun y hy z hz w hw eyz eyw => ?_⟩
  · by_cases h : ρ i t = 0
    · exact (hvel i t h).trans_ne (himm i t h)
    · exact hg1 i t (hmoved i t h)
  · by_cases ha : ρ i a = 0
    · by_cases hb' : ρ j b = 0
      · simp only [curve, ha, hb', zero_smul] at e hne
        show LinearIndependent ℝ (M := E)
          ![curveVelocity I (fun u => p (Q i (u, ρ i u • trigPath (θ i) u)).proj) a,
            curveVelocity I (fun u => p (Q j (u, ρ j u • trigPath (θ j) u)).proj) b]
        rw [hvel i a ha, hvel j b hb']
        exact (hdouble i j a b ha hb' e hne).2
      · exact LinearIndependent.pair_symm_iff.1
          (by_contra fun hn => hg2 j i b a (hmoved j b hb') (hd j i b a hne.symm) e.symm hn)
    · exact by_contra fun hn => hg2 i j a b (hmoved i a ha) (hd i j a b hne) e hn
  · obtain ⟨i, a, rfl⟩ := mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := mem_image_iff.1 hz
    obtain ⟨k, c, rfl⟩ := mem_image_iff.1 hw
    by_contra hc'
    simp only [not_or] at hc'
    obtain ⟨n1, n2, n3⟩ := hc'
    rcases eq_or_ne (ρ i a) 0 with ha | ha <;> rcases eq_or_ne (ρ j b) 0 with hb' | hb' <;>
      rcases eq_or_ne (ρ k c) 0 with hcc | hcc
    · simp only [curve, ha, hb', hcc, zero_smul] at eyz eyw n1 n2 n3
      rcases hno i j k a b c ha hb' hcc eyz eyw with h | h | h
      exacts [n1 h, n2 h, n3 h]
    · exact hmiss i j k a b c ha hb' hcc n1 eyz eyw
    · exact hmiss i k j a c b ha hcc hb' n2 eyw eyz
    · exact hg3 i j k a b c (hmoved j b hb') (hmoved k c hcc) (hd i j a b n1) (hd i k a c n2)
        (hd j k b c n3) eyz eyw
    · exact hmiss j k i b c a hb' hcc ha n3 (eyz.symm.trans eyw) eyz.symm
    · exact hg3 j i k b a c (hmoved i a ha) (hmoved k c hcc) (hd j i b a (Ne.symm n1))
        (hd j k b c n3) (hd i k a c n2) eyz.symm (eyz.symm.trans eyw)
    · exact hg3 k i j c a b (hmoved i a ha) (hmoved j b hb') (hd k i c a (Ne.symm n2))
        (hd k j c b (Ne.symm n3)) (hd i j a b n1) eyw.symm (eyw.symm.trans eyz)
    · exact hg3 i j k a b c (hmoved j b hb') (hmoved k c hcc) (hd i j a b n1) (hd i k a c n2)
        (hd j k b c n3) eyz eyw

/-- Almost all trigonometric perturbations, scaled by weights, of a framed link have a regular
shadow: where a weight is not zero the derivative of the shadow along `V` is to be onto, and the
points of weight zero are to have immersed shadows without double points. -/
theorem null_setOf_not_isRegularShadow_weighted (hE : Module.finrank ℝ E = 2) {p : M → F}
    (hp : ContMDiff J I ∞ p) {n : ℕ} {Q : Fin n → ℝ × V → TangentBundle J M} {U : Set V}
    (hUo : IsOpen U) (h0U : (0 : V) ∈ U) (hUc : Convex ℝ U)
    (hQ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × V) J.tangent ∞ (Q i) (univ ×ˢ U))
    {ρ : Fin n → ℝ → ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hρ01 : ∀ i t, ρ i t ∈ Icc (0 : ℝ) 1)
    (hint : ∀ i t, ∀ v ∈ U, I.IsInteriorPoint (p (Q i (t, v)).proj))
    (hsub : ∀ i t, ρ i t ≠ 0 → ∀ v ∈ U,
      Surjective (mfderiv 𝓘(ℝ, V) I (fun v => p (Q i (t, v)).proj) v))
    (himm : ∀ i t, ρ i t = 0 → curveVelocity I (fun u => p (Q i (u, 0)).proj) t ≠ 0)
    (hone : ∀ i j s t, ρ i s = 0 → ρ j t = 0 → p (Q i (s, 0)).proj = p (Q j (t, 0)).proj →
      (Q i (s, 0)).proj = (Q j (t, 0)).proj)
    [MeasurableSpace (Fin n → Fin 3 → V)] [BorelSpace (Fin n → Fin 3 → V)]
    (μ : Measure (Fin n → Fin 3 → V)) [μ.IsAddHaarMeasure] :
    μ {θ | (∀ i t, trigPath (θ i) t ∈ U) ∧
      ∃ h : IsFramedLinkBand fun i t => Q i (t, ρ i t • trigPath (θ i) t),
        ¬(⟨n, fun i t => Q i (t, ρ i t • trigPath (θ i) t), h⟩ : FramedLink J M).IsRegularShadow
          I p} = 0 := by
  refine measure_mono_null ?_
    (null_setOf_not_isRegularShadow_weighted_of_doublePoints hE hp hUo h0U hUc hQ hρ hρ01 hint hsub
      himm (B := ∅) (fun i j s t hs ht e hne => absurd (hone i j s t hs ht e) hne)
      (fun i j _ r s _ hr hs _ e _ => .inl (hone i j r s hr hs e)) μ)
  rintro θ ⟨hθ, h⟩
  exact ⟨hθ, fun _ _ _ => Set.notMem_empty _, h⟩

end Canon.FramedLink

end
