import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Mathlib.Algebra.Order.Round

/-!
# Curves inside a link

A smooth regular curve that runs inside a link near a parameter is, near it, a regular change of
parameter of one component.
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (L : FramedLink I M)

/-- The only framed point of a link over a point of a component is the band there. -/
lemma eq_band_of_mem_support {z : TangentBundle I M} (hz : z ∈ L.support)
    {j : Fin L.numComponents} {s : ℝ} (h : z.proj = L.curve j s) : z = L.band j s := by
  obtain ⟨l, w, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨rfl, q, rfl⟩ := L.isFramedLinkBand.injective l j w s h
  simpa using ((L.isFramedLinkBand.periodic l).int_mul q w).symm

variable [T2Space M]

/-- The points of a link that are not close to a given parameter form a closed set. -/
lemma exists_isClosed_remote (j : Fin L.numComponents) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set M, IsClosed F ∧ L.curve j s ∉ F ∧
      ∀ l w, L.curve l w ∉ F → l = j ∧ ∃ k : ℤ, |w + k - s| < δ := by
  refine ⟨(⋃ l ∈ {l | l ≠ j}, range (L.curve l)) ∪ L.curve j '' Icc (s + δ) (s + 1 - δ),
    ((Set.toFinite _).isClosed_biUnion fun l _ => L.isClosed_range_curve l).union
      (isCompact_Icc.image (L.continuous_curve j)).isClosed, ?_, fun l w hw => ?_⟩
  · rintro (h | ⟨w, hw, e⟩)
    · obtain ⟨l, hl, w, e⟩ := mem_iUnion₂.1 h
      exact hl (L.isFramedLinkBand.injective l j w s e).1
    · obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective j j w s e
      have h1 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [hw.1]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hw.2]
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
  · simp only [mem_union, mem_iUnion₂, mem_ofPred_eq, not_or, not_exists] at hw
    obtain ⟨h1, h2⟩ := hw
    have hl : l = j := by
      by_contra hne
      exact h1 l hne (mem_range_self w)
    subst hl
    refine ⟨rfl, -round (w - s), ?_⟩
    by_contra hge
    push Not at hge
    have hr := abs_sub_round (w - s)
    set k := round (w - s)
    push_cast at hge
    obtain ⟨hr1, hr2⟩ := abs_le.1 hr
    rcases le_abs.1 hge with h | h
    · refine h2 ⟨w + (-k : ℤ), ⟨by push_cast; linarith, ?_⟩,
        (L.periodic_curve l).int_mul (-k) w |> fun e => by simpa using e⟩
      push_cast
      by_contra hlt
      linarith [hδ, hlt, hr2]
    · refine h2 ⟨w + (-k + 1 : ℤ), ⟨?_, by push_cast; linarith⟩,
        (L.periodic_curve l).int_mul (-k + 1) w |> fun e => by simpa using e⟩
      push_cast
      linarith

/-- A regular curve inside a link is near each parameter a regular reparametrisation of one
component. -/
theorem exists_local_reparam {c : ℝ → M} {t : ℝ} (hc : ContMDiffAt 𝓘(ℝ) I ∞ c t)
    (hv : curveVelocity I c t ≠ 0) (h : ∀ᶠ x in 𝓝 t, c x ∈ L.image) :
    ∃ (j : Fin L.numComponents) (u : ℝ → ℝ), ContDiffAt ℝ ∞ u t ∧ deriv u t ≠ 0 ∧
      ∀ᶠ x in 𝓝 t, L.curve j (u x) = c x := by
  obtain ⟨j, s, hs⟩ : ∃ j s, L.curve j s = c t := FramedLink.mem_image.1 h.self_of_nhds
  obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse (L.contMDiff_curve j)
    (L.curveVelocity_ne_zero j s)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hleft
  obtain ⟨F, hF, hsF, hnear⟩ := L.exists_isClosed_remote j s hδ
  rw [hs] at hψ hsF
  have heq : ∀ᶠ x in 𝓝 t, L.curve j (ψ (c x)) = c x := by
    filter_upwards [h, hc.continuousAt.eventually_mem (hF.isOpen_compl.mem_nhds hsF)] with x hx hxF
    obtain ⟨l, w, hw⟩ := FramedLink.mem_image.1 hx
    rw [← hw] at hxF
    obtain ⟨rfl, k, hk⟩ := hnear l w hxF
    have e : L.curve l (w + k) = c x :=
      (show L.curve l (w + k) = L.curve l w by
        simpa using (L.periodic_curve l).int_mul k w).trans hw
    rw [← e, hball (by rwa [Real.dist_eq])]
  have hu : ContDiffAt ℝ ∞ (fun x => ψ (c x)) t := contMDiffAt_iff_contDiffAt.1 (hψ.comp t hc)
  refine ⟨j, fun x => ψ (c x), hu, fun h0 => hv ?_, heq⟩
  have hu0 : ψ (c t) = s := by rw [← hs]; exact hleft.self_of_nhds
  have he := curveVelocity_comp (I := I) (γ := L.curve j) (h := fun x => ψ (c x)) (t := t)
    ((L.contMDiff_curve j).mdifferentiableAt (by simp)) (hu.differentiableAt (by simp))
  rw [h0, zero_smul] at he
  have heq' : L.curve j ∘ (fun x => ψ (c x)) =ᶠ[𝓝 t] c := heq
  simp only [curveVelocity] at he ⊢
  rw [heq'.mfderiv_eq] at he
  exact he

end Canon.FramedLink

end
