import Canon.Other.Proofs.Lemmas.Skein.Positivity.Lifts
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains

/-!
# Curves that run along the places of a diagram

New curves of the shapes of a diagram run, place by place, along the diagram or through points off
it, and are grouped by sources. When different sources have different places and different points
off the diagram, and each source meets itself only where it runs along two different places, the
new curves form a diagram and all of its crossings are crossings of the old one.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.RunsAlong`: at a parameter a path has the point of a place of
  the diagram and a velocity parallel to the one there.

## Main results

* `Canon.MarkedSurface.CurveDiagram.exists_diagram_of_sources`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- At an inner parameter the velocity of a curve is its plain velocity. -/
lemma curveVelocityWithin_eq_plain {A : Bool} (c : ℝ → S.carrier) {t : ℝ}
    (ht : t ∈ innerDomain A) : curveVelocityWithin S A c t = curveVelocityWithin S false c t := by
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain A) t (1 : ℝ) =
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c univ t (1 : ℝ)
  rw [mfderivWithin_univ, mfderivWithin_of_mem_nhds
    (mem_of_superset ((isOpen_innerDomain A).mem_nhds ht) (innerDomain_subset A))]

/-- Paths that agree on an interval have the same velocity there. -/
lemma velocity_eq_of_eqOn {c c' : ℝ → S.carrier} {l r u : ℝ} (hlr : l < r) (hu : u ∈ Icc l r)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c u) (hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c' u)
    (he : EqOn c c' (Icc l r)) :
    curveVelocityWithin S false c u = curveVelocityWithin S false c' u := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc l r) u :=
    (uniqueDiffOn_Icc hlr u hu).uniqueMDiffWithinAt
  have h := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) he (he hu)
  rw [mfderivWithin_eq_mfderiv hU hc, mfderivWithin_eq_mfderiv hU hc'] at h
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c univ u (1 : ℝ) =
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c' univ u (1 : ℝ)
  rw [mfderivWithin_univ, mfderivWithin_univ]
  exact DFunLike.congr_fun h (1 : ℝ)

/-- The velocity of a path read through a change of parameter. -/
lemma velocity_comp_hasDerivAt {c : ℝ → S.carrier} {g : ℝ → ℝ} {d u : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (g u)) (hg : HasDerivAt g d u) :
    curveVelocityWithin S false (c ∘ g) u = d • curveVelocityWithin S false c (g u) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g u (ContinuousLinearMap.toSpanSingleton ℝ d) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg.hasFDerivAt
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c ∘ g) univ u (1 : ℝ) =
    d • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c univ (g u) (1 : ℝ)
  rw [mfderivWithin_univ, mfderivWithin_univ, (hc.hasMFDerivAt.comp u hd).mfderiv]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c (g u) ((1 : ℝ) • d) = _
  rw [one_smul, show d = d • (1 : ℝ) by rw [smul_eq_mul, mul_one]]
  exact (map_smul _ _ _).trans (by rw [smul_eq_mul, mul_one])

namespace CurveDiagram

variable (D : CurveDiagram S)

/-- At the parameter `u` the path `c` has the point of the place `r` of the curve `k` and a
velocity parallel to the one there. -/
def RunsAlong (k : Fin D.numCurves) (r : ℝ) (c : ℝ → S.carrier) (u : ℝ) : Prop :=
  r ∈ innerDomain (D.isArc k) ∧ D.curve k r = c u ∧ ∃ ρ : ℝ, ρ ≠ 0 ∧
    curveVelocityWithin S false c u =
      ρ • curveVelocityWithin S (D.isArc k) (D.curve k) r

variable {D}

/-- A curve is differentiable at its inner parameters. -/
lemma mdifferentiableAt_curve {k : Fin D.numCurves} {r : ℝ} (hr : r ∈ innerDomain (D.isArc k)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.curve k) r :=
  ((D.isTransverse.contMDiffOn k).contMDiffAt
    (mem_of_superset ((isOpen_innerDomain _).mem_nhds hr)
      (innerDomain_subset _))).mdifferentiableAt (by simp)

/-- A path that is a piece of a curve read through a change of parameter runs along it. -/
lemma RunsAlong.of_eqOn {k : Fin D.numCurves} {c : ℝ → S.carrier} {g : ℝ → ℝ} {l r u d : ℝ}
    (hlr : l < r) (hu : u ∈ Icc l r) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c u)
    (hg : HasDerivAt g d u) (hd : d ≠ 0) (hin : g u ∈ innerDomain (D.isArc k))
    (he : EqOn c (D.curve k ∘ g) (Icc l r)) : D.RunsAlong k (g u) c u := by
  have hk := mdifferentiableAt_curve hin
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g u :=
    hg.differentiableAt.mdifferentiableAt
  refine ⟨hin, (he hu).symm, d, hd, ?_⟩
  rw [velocity_eq_of_eqOn hlr hu hc (hk.comp u hg') he, velocity_comp_hasDerivAt hk hg,
    curveVelocityWithin_eq_plain _ hin]

/-- A curve runs along itself. -/
lemma runsAlong_self {k : Fin D.numCurves} {r : ℝ} (hr : r ∈ innerDomain (D.isArc k)) :
    D.RunsAlong k r (D.curve k) r :=
  ⟨hr, rfl, 1, one_ne_zero,
    by rw [one_smul, curveVelocityWithin_eq_plain _ hr]⟩

/-- Running along is kept by a change of parameter. -/
lemma RunsAlong.comp {k : Fin D.numCurves} {c : ℝ → S.carrier} {g : ℝ → ℝ} {r u d : ℝ}
    (h : D.RunsAlong k r c (g u)) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (g u))
    (hg : HasDerivAt g d u) (hd : d ≠ 0) : D.RunsAlong k r (c ∘ g) u := by
  obtain ⟨hin, he, ρ, hρ, hv⟩ := h
  exact ⟨hin, he, d * ρ, mul_ne_zero hd hρ,
    by rw [velocity_comp_hasDerivAt hc hg, hv, smul_smul]⟩

/-- Running along depends only on the path near the parameter. -/
lemma RunsAlong.congr {k : Fin D.numCurves} {c c' : ℝ → S.carrier} {r u : ℝ}
    (h : D.RunsAlong k r c u) (he : c' =ᶠ[𝓝 u] c) : D.RunsAlong k r c' u := by
  obtain ⟨hin, hp, ρ, hρ, hv⟩ := h
  refine ⟨hin, hp.trans he.eq_of_nhds.symm, ρ, hρ, ?_⟩
  rw [← hv]
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c' univ u (1 : ℝ) =
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c univ u (1 : ℝ)
  rw [mfderivWithin_univ, mfderivWithin_univ, he.mfderiv_eq]
  rfl

/-- The place along which a path runs at a parameter is unique. -/
lemma RunsAlong.unique {k l : Fin D.numCurves} {c : ℝ → S.carrier} {r w u : ℝ}
    (h : D.RunsAlong k r c u) (h' : D.RunsAlong l w c u) : k = l ∧ ∃ z : ℤ, w = r + z := by
  obtain ⟨hr, he, ρ, hρ, hv⟩ := h
  obtain ⟨hw, he', σ, hσ, hv'⟩ := h'
  obtain ⟨rfl, z, -, hz⟩ := D.samePlace_of_velocity hr hw (he.trans he'.symm) (r := ρ⁻¹ * σ)
    (by rw [mul_smul, ← hv', hv, inv_smul_smul₀ hρ])
  exact ⟨rfl, z, hz⟩

/-- Two paths along different places at one point cross transversally. -/
lemma RunsAlong.linearIndependent {k l : Fin D.numCurves} {c c' : ℝ → S.carrier} {r w u u' : ℝ}
    (h : D.RunsAlong k r c u) (h' : D.RunsAlong l w c' u') (he : c u = c' u')
    (hne : ¬(k = l ∧ ∃ z : ℤ, w = r + z)) :
    LinearIndependent ℝ ![curveVelocityWithin S false c u,
      curveVelocityWithin S false c' u'] := by
  obtain ⟨hr, e, ρ, hρ, hv⟩ := h
  obtain ⟨hw, e', σ, hσ, hv'⟩ := h'
  have hli := D.isTransverse.2.2.2.2.2.1 k l r hr w hw (e.trans (he.trans e'.symm)) hne
  rw [hv, hv']
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro x y hxy
  rw [smul_smul, smul_smul] at hxy
  obtain ⟨h1, h2⟩ := hli _ _ hxy
  exact ⟨(mul_eq_zero.1 h1).resolve_right hρ, (mul_eq_zero.1 h2).resolve_right hσ⟩

variable (D)

/-- **Curves along the places of a diagram form a diagram without new crossings.** -/
theorem exists_diagram_of_sources {ι : Type*} {c : Fin D.numCurves → ℝ → S.carrier}
    (hper : ∀ i, D.isArc i = false → Function.Periodic (c i) 1)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i) (paramDomain (D.isArc i)))
    (hvel : ∀ i, ∀ t ∈ innerDomain (D.isArc i),
      curveVelocityWithin S false (c i) t ≠ 0)
    (hend : ∀ i, D.isArc i = true → ∀ b, c i =ᶠ[𝓝[Icc 0 1] endParam b] D.curve i)
    (hfree : ∀ i, ∀ t ∈ innerDomain (D.isArc i), c i t ∈ S.freePoints)
    (A : ι → Fin D.numCurves → ℝ → Prop) (C : ι → Set S.carrier)
    (src : Fin D.numCurves → ℝ → ι → Prop)
    (hcases : ∀ i, ∀ t ∈ innerDomain (D.isArc i), ∃ w, src i t w ∧
      ((∃ k r, A w k r ∧ D.RunsAlong k r (c i) t) ∨ (c i t ∈ C w ∧ c i t ∉ D.image)))
    (hsep : ∀ w i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
      src i s w → src j t w → c i s = c j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      ∃ k r l u, A w k r ∧ A w l u ∧ D.RunsAlong k r (c i) s ∧ D.RunsAlong l u (c j) t ∧
        ¬(k = l ∧ ∃ z : ℤ, u = r + z))
    (hA : ∀ w w', w ≠ w' → ∀ k, ∀ r ∈ innerDomain (D.isArc k), ∀ r' ∈ innerDomain (D.isArc k),
      A w k r → A w' k r' → ∀ z : ℤ, r' ≠ r + z)
    (hC : Pairwise fun w w' => Disjoint (C w) (C w')) :
    ∃ hc : IsTransverseMulticurve S D.isArc c,
      (⟨D.numCurves, D.isArc, c, hc⟩ : CurveDiagram S).crossingPoints ⊆
        {x ∈ D.crossingPoints |
          ∃ w k r, A w k r ∧ r ∈ innerDomain (D.isArc k) ∧ D.curve k r = x} := by
  have hpair : ∀ i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
      c i s = c j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      ∃ k r l u, (∃ w, A w k r) ∧ D.RunsAlong k r (c i) s ∧ D.RunsAlong l u (c j) t ∧
        ¬(k = l ∧ ∃ z : ℤ, u = r + z) := by
    intro i j s hs t ht he hne
    obtain ⟨w, hw, h⟩ := hcases i s hs
    obtain ⟨w', hw', h'⟩ := hcases j t ht
    rcases eq_or_ne w w' with rfl | hww
    · obtain ⟨k, r, l, u, h1, -, h3, h4, h5⟩ := hsep w i j s hs t ht hw hw' he hne
      exact ⟨k, r, l, u, ⟨w, h1⟩, h3, h4, h5⟩
    rcases h with ⟨k, r, hkr, hr⟩ | ⟨hC₁, hout⟩ <;> rcases h' with ⟨l, u, hlu, hu⟩ | ⟨hC₂, hout'⟩
    · exact ⟨k, r, l, u, ⟨w, hkr⟩, hr, hu, fun ⟨e, z, hz⟩ => by
        subst e; exact hA w w' hww k r hr.1 u hu.1 hkr hlu z hz⟩
    · exact absurd (he ▸ hr.2.1 ▸ D.apply_mem_image k (innerDomain_subset _ hr.1)) hout'
    · exact absurd (he.symm ▸ hu.2.1 ▸ D.apply_mem_image l (innerDomain_subset _ hu.1)) hout
    · exact absurd (he ▸ hC₁) (fun h => disjoint_left.1 (hC hww) h hC₂)
  have hvel' : ∀ i, ∀ t ∈ innerDomain (D.isArc i),
      curveVelocityWithin S (D.isArc i) (c i) t =
        curveVelocityWithin S false (c i) t :=
    fun i t ht => curveVelocityWithin_eq_plain _ ht
  have hendv : ∀ i, D.isArc i = true → ∀ b, c i (endParam b) = D.curve i (endParam b) ∧
      curveVelocityWithin S true (c i) (endParam b) =
        curveVelocityWithin S true (D.curve i) (endParam b) := fun i hi b => by
    have hb : endParam b ∈ Icc (0 : ℝ) 1 := endParam_mem_paramDomain b
    have e := (hend i hi b).eq_of_nhdsWithin hb
    refine ⟨e, ?_⟩
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) (Icc 0 1) (endParam b) (1 : ℝ) = _
    rw [(hend i hi b).mfderivWithin_eq e]
    rfl
  have hendv' : ∀ i, D.isArc i = true → ∀ b,
      endVelocity S (c i) b = endVelocity S (D.curve i) b := fun i hi b => by
    rw [endVelocity, endVelocity, (hendv i hi b).2]
  obtain ⟨-, -, d₃, d₄, -, -, d₇, d₈⟩ := D.isTransverse
  have hc : IsTransverseMulticurve S D.isArc c := by
    refine ⟨hper, hsm, fun i t ht => ?_, fun i hi b => ?_, fun i t ht => hfree i t ht,
      fun i j s hs t ht he hne => ?_, fun i j k r hr s hs t ht e₁ e₂ => ?_,
      fun i j hi hj a b he hne r hr => ?_⟩
    · rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
      · rw [hvel' i t h]; exact hvel i t h
      · rw [hi, (hendv i hi b).2]
        exact hi ▸ d₃ i _ (hi.symm ▸ endParam_mem_paramDomain b)
    · rw [(hendv i hi b).1, hendv' i hi b]
      exact d₄ i hi b
    · obtain ⟨k, r, l, u, -, h1, h2, h3⟩ := hpair i j s hs t ht he hne
      rw [hvel' i s hs, hvel' j t ht]
      exact h1.linearIndependent h2 he h3
    · by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨hij, hjk, hik⟩ := hcon
      obtain ⟨p, x, q, y, -, hp, hq, hpq⟩ := hpair i j r hr s hs e₁ hij
      obtain ⟨q', y', o, w, -, hq', ho, hqo⟩ := hpair j k s hs t ht e₂ hjk
      obtain ⟨p', x', o', w', -, hp', ho', hpo⟩ := hpair i k r hr t ht (e₁.trans e₂) hik
      obtain ⟨rfl, z₁, rfl⟩ := hp.unique hp'
      obtain ⟨rfl, z₂, rfl⟩ := hq.unique hq'
      obtain ⟨rfl, z₃, rfl⟩ := ho.unique ho'
      rcases d₇ p q o x hp.1 y hq.1 w ho.1 (hp.2.1.trans (e₁.trans hq.2.1.symm))
          (hq.2.1.trans (e₂.trans ho.2.1.symm)) with ⟨h, z, hz⟩ | ⟨h, z, hz⟩ | ⟨h, z, hz⟩
      · exact hpq ⟨h, z, hz⟩
      · exact hqo ⟨h, z - z₂, by rw [hz]; push_cast; ring⟩
      · exact hpo ⟨h, z + z₃ - z₁, by rw [hz]; push_cast; ring⟩
    · rw [hendv' i hi a, hendv' j hj b]
      rw [(hendv i hi a).1, (hendv j hj b).1] at he
      exact d₈ i j hi hj a b he hne r hr
  refine ⟨hc, ?_⟩
  rintro x ⟨i, j, s, hs, t, ht, rfl, he, hne⟩
  obtain ⟨k, r, l, u, ⟨w, hw⟩, h1, h2, h3⟩ := hpair i j s hs t ht he.symm hne
  exact ⟨⟨k, l, r, h1.1, u, h2.1, h1.2.1, h2.2.1.trans he, h3⟩, w, k, r, hw, h1.1, h1.2.1⟩

end CurveDiagram

end Canon.MarkedSurface
