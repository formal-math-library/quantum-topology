import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FlatPosition

/-!
# Straight levels slid onto the core of a band

A flat link that consists near some level of a band of straight strands is isotopic, by a motion
inside the band, to one that is straight at the band.

## Main results

* `Canon.FramedLink.IsFlat.exists_isStraightAt_of_level`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {b : ℝ × ℝ → F}

/-- **Sliding a level.** A flat link whose shadow near some level of a band consists of straight
strands is isotopic to one that is straight at the band and agrees with it outside the band. -/
theorem FramedLink.IsFlat.exists_isStraightAt_of_level [T2Space F] (hL : L.IsFlat)
    (hb : IsAnnularBand I b) {l w : ℝ} (hw : 0 < w) (hlw : |l| + w ≤ 1) {k : ℕ} {y : Fin k → ℝ}
    (h : ∀ t s, |s - l| < w → (b (t, s) ∈ L.shadow ↔ ∃ j, ∃ m : ℤ, t = y j + m)) :
    ∃ L', L.IsIsotopic L' ∧ L'.IsFlat ∧ L'.IsStraightAt b y ∧
      ∀ z ∉ range b, (z ∈ L'.shadow ↔ z ∈ L.shadow) := by
  obtain ⟨hl1, hl2⟩ := abs_le.1 (le_refl |l|)
  obtain ⟨ψ₁, hψ₁, hd₁, hfix₁, he₁⟩ := exists_move_point (p := l) (q := 3)
    (x := l + w / 2) (y := 1) ⟨by linarith, by linarith⟩ ⟨by linarith, by norm_num⟩
  obtain ⟨ψ₂, hψ₂, hd₂, hfix₂, he₂⟩ := exists_move_point (p := -3) (q := l)
    (x := l - w / 2) (y := -1) ⟨by linarith, by linarith⟩ ⟨by norm_num, by linarith⟩
  set ψ : ℝ → ℝ := ψ₂ ∘ ψ₁
  have hψ : ContDiff ℝ ∞ ψ := hψ₂.comp hψ₁
  have hdψ : ∀ u, 0 < deriv ψ u := fun u => by
    rw [((hψ₂.differentiable (by simp) _).hasDerivAt.comp u
      (hψ₁.differentiable (by simp) u).hasDerivAt).deriv]
    exact mul_pos (hd₂ _) (hd₁ u)
  have hfix : ∀ u, 3 < |u| → ψ u = u := fun u hu => by
    show ψ₂ (ψ₁ u) = u
    rcases lt_abs.1 hu with hu | hu <;>
      rw [hfix₁ u (fun h' => by linarith [h'.1, h'.2]),
        hfix₂ u (fun h' => by linarith [h'.1, h'.2])]
  have hup : ψ (l + w / 2) = 1 := by
    show ψ₂ (ψ₁ _) = 1
    rw [he₁, hfix₂ _ fun h' => by linarith [h'.2]]
  have hdown : ψ (l - w / 2) = -1 := by
    show ψ₂ (ψ₁ _) = -1
    rw [hfix₁ _ fun h' => by linarith [h'.1], he₂]
  set θ := Real.smoothTransition
  set g : ℝ → ℝ × ℝ → ℝ × ℝ := fun r q => (q.1, q.2 + θ r * (ψ q.2 - q.2))
  have hg : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => g p.1 p.2 :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hψ.comp (contDiff_snd.comp contDiff_snd)).sub (contDiff_snd.comp contDiff_snd))))
  have hder : ∀ r u, 0 < 1 + θ r * (deriv ψ u - 1) := fun r u => by
    have h0 := Real.smoothTransition.nonneg r
    have h1 := Real.smoothTransition.le_one r
    rcases h0.eq_or_lt with e | e
    · simp [θ, ← e]
    · nlinarith [mul_pos e (hdψ u)]
  have hmono : ∀ r, StrictMono fun u => u + θ r * (ψ u - u) := fun r =>
    strictMono_of_deriv_pos fun u => by
      have h1 : HasDerivAt (fun u => u + θ r * (ψ u - u)) (1 + θ r * (deriv ψ u - 1)) u :=
        (hasDerivAt_id u).add
          (((hψ.differentiable (by simp) u).hasDerivAt.sub (hasDerivAt_id u)).const_mul _)
      rw [h1.deriv]
      exact hder r u
  have hfd : ∀ r q, Injective (fderiv ℝ (g r) q) := fun r q => by
    have h2 : HasFDerivAt (g r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 + θ r * (deriv ψ q.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk (((hasDerivAt_id q.2).add
        (((hψ.differentiable (by simp) q.2).hasDerivAt.sub
          (hasDerivAt_id q.2)).const_mul (θ r))).comp_hasFDerivAt q hasFDerivAt_snd)
    rw [h2.fderiv]
    intro v v' e
    simp [Prod.ext_iff, (hder r q.2).ne'] at e
    exact Prod.ext e.1 e.2
  obtain ⟨L', -, Φ, hiso, hL', hinj, hin, hout, -, hsh⟩ := hL.exists_bandMove hb hg
    (fun r x y => by simp [g]) (fun r p q e => by
      simp only [g, Prod.mk.injEq] at e
      exact Prod.ext e.1 ((hmono r).injective e.2)) hfd
    (fun q => by simp [g, θ, Real.smoothTransition.zero]) (a := 3)
    (fun r q hq => by simp [g, hfix q.2 hq])
  refine ⟨L', hiso, hL', fun t s hs => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, hψu⟩ := intermediate_value_Icc (show l - w / 2 ≤ l + w / 2 by linarith)
      hψ.continuous.continuousOn (show s ∈ Icc (ψ (l - w / 2)) (ψ (l + w / 2)) by
        rw [hup, hdown]; exact abs_le.1 hs)
    have hbu : Φ (b (t, u)) = b (t, s) := by
      rw [hin]
      simp [g, θ, Real.smoothTransition.one, hψu]
    rw [hsh, ← hbu, hinj.mem_set_image]
    exact h t u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · have e : Φ z = z := hout z fun h' => hz (image_subset_range _ _ h')
    rw [hsh]
    conv_lhs => rw [← e]
    exact hinj.mem_set_image

end Canon

end
