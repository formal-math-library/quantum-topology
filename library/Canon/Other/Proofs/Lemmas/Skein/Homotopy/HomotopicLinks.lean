import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothedFamily

/-!
# Homotopic links have one class

When the class of a link forgets the framing and does not see a self crossing switched, it only
depends on the free homotopy classes of the components: a homotopy is smoothed and put in general
position.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth closed curves representing one element are joined by a smooth family of closed
curves that rests near the ends of the unit interval. -/
theorem exists_smooth_homotopy {x₀ : M} {g : FundamentalGroup M x₀} {γ₀ γ₁ : ℝ → M}
    (h₀ : LoopRepresents γ₀ g) (h₁ : LoopRepresents γ₁ g) (hp₀ : Periodic γ₀ 1)
    (hp₁ : Periodic γ₁ 1) (hs₀ : ContMDiff 𝓘(ℝ) I ∞ γ₀) (hs₁ : ContMDiff 𝓘(ℝ) I ∞ γ₁) :
    ∃ Φ : ℝ × ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ Φ ∧
      (∀ s, Periodic (fun t => Φ (s, t)) 1) ∧
      (∀ s < (1 / 10 : ℝ), ∀ t, (Φ (s, t)).proj = γ₀ t) ∧
      ∀ s, (9 / 10 : ℝ) < s → ∀ t, (Φ (s, t)).proj = γ₁ t := by
  obtain ⟨K, hKper, hK₀, hK₁⟩ := h₀.exists_homotopy h₁ hp₀ hp₁
  let f : C(ℝ × ℝ, M) := K.comp ⟨fun p => (2 * p.1 - 1 / 2, p.2), by fun_prop⟩
  have hf₀ : ∀ p : ℝ × ℝ, p.1 ≤ 1 / 4 → f p = γ₀ p.2 := fun p hp => hK₀ _ (by linarith) _
  have hf₁ : ∀ p : ℝ × ℝ, 3 / 4 ≤ p.1 → f p = γ₁ p.2 := fun p hp => hK₁ _ (by linarith) _
  obtain ⟨h, hh, hhper, hhf⟩ := exists_smoothed_family (I := I) f
    (fun s t => hKper _ t) fun p hp => by
      rw [mem_Icc, not_and_or, not_le, not_le] at hp
      rcases hp with hp | hp
      · refine ((hs₀.comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto p).eventually
          (eventually_lt_nhds (show p.1 < 1 / 4 by linarith))] with q hq using hf₀ q hq.le
      · refine ((hs₁.comp contDiff_snd.contMDiff) p).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.tendsto p).eventually
          (eventually_gt_nhds (show 3 / 4 < p.1 by linarith))] with q hq using hf₁ q hq.le
  refine ⟨fun p => zeroSection E (TangentSpace I) (h p),
    (Bundle.contMDiff_zeroSection ℝ _).comp hh,
    fun s t => congrArg (zeroSection E (TangentSpace I)) (hhper s t),
    fun s hs t => ?_, fun s hs t => ?_⟩
  · exact (hhf (s, t) fun h' => hs.not_ge h'.1).trans (hf₀ _ (by simp only; linarith))
  · exact (hhf (s, t) fun h' => hs.not_ge h'.2).trans (hf₁ _ (by simp only; linarith))

variable [T2Space M] {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}
  (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → SkeinModule.mk o R A L = SkeinModule.mk o R A L')
  (hcross : ∀ {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ j₀ : Fin n}
      {s₀ t₀ u₀ ε r : ℝ},
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) →
    (∀ i s, Periodic (fun t => Φ i (s, t)) 1) → 0 < ε → 0 < r →
    (∀ i t, curveVelocity I (fun t => (Φ i (s₀, t)).proj) t ≠ 0) →
    (Φ i₀ (s₀, t₀)).proj = (Φ j₀ (s₀, u₀)).proj →
    (∀ s u, |s - s₀| ≤ ε → |u - u₀| < r → (Φ j₀ (s, u)).proj = (Φ j₀ (s₀, u)).proj) →
    IsRegularHit I (Φ i₀) (fun u => (Φ j₀ (s₀, u)).proj) (s₀, t₀, u₀) →
    (i₀ = j₀ → ∀ k : ℤ, u₀ ≠ t₀ + k) →
    (∀ i j s t u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (s = s₀ ∧
        ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
         (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))) →
    ∃ c, c ≠ 0 ∧ |c| ≤ ε ∧ ∀ L L' : FramedLink I M, IsMemberAt Φ (s₀ + c) L →
      IsMemberAt Φ (s₀ - c) L' → SkeinModule.mk o R A L = SkeinModule.mk o R A L')

include hfree hcross in
/-- Links whose components represent the same elements have one class. -/
theorem mk_eq_of_loopRepresents (hE : finrank ℝ E = 3) {x₀ : M} (L L' : FramedLink I M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (g : Fin L.numComponents → FundamentalGroup M x₀)
    (hg : ∀ i, LoopRepresents (L.curve i) (g i))
    (hg' : ∀ i, LoopRepresents (L'.curve (e i)) (g i)) :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  choose Φ hΦ hper h₀ h₁ using fun i => exists_smooth_homotopy (I := I) (hg i) (hg' i)
    (L.periodic_curve i) (L'.periodic_curve (e i)) (L.contMDiff_curve i) (L'.contMDiff_curve (e i))
  have hm₀ : ∀ s < (1 / 10 : ℝ), IsMemberAt Φ s L := fun s hs =>
    ⟨Equiv.refl _, fun i t => (h₀ i s hs t).symm⟩
  have hm₁ : ∀ s, (9 / 10 : ℝ) < s → IsMemberAt Φ s L' := fun s hs =>
    ⟨e.symm, fun i t => by rw [h₁ _ s hs, e.apply_symm_apply]⟩
  obtain ⟨Ψ, hΨ, hΨper, hΨF, -, hgen, -⟩ := exists_general_family hE hΦ hper
    (D := univ ×ˢ (Icc 0 (1 / 12) ∪ Icc (11 / 12) 1) ×ˢ Icc 0 1)
    (isCompact_univ.prod ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc))
    (fun x hx => by
      rcases hx.2.1 with hs | hs
      · exact ((hm₀ x.2.1 (hs.2.trans_lt (by norm_num))).isEmbeddedAt x.1 x.2.2).isGeneralAt
      · exact ((hm₁ x.2.1 (lt_of_lt_of_le (by norm_num) hs.1)).isEmbeddedAt
          x.1 x.2.2).isGeneralAt)
    (D' := ∅) isCompact_empty (s₀ := 0) (fun _ h => h.elim)
    (C := univ ×ˢ Icc (1 / 12) (11 / 12) ×ˢ Icc 0 1)
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    (F := fun _ => Prod.fst ⁻¹' (Iic (1 / 24) ∪ Ici (23 / 24)))
    (fun _ => (isClosed_Iic.union isClosed_Ici).preimage continuous_fst)
    (fun _ _ _ h => h)
    (fun x hx h => by
      rcases h with h | h <;> simp only [mem_Iic, mem_Ici] at h <;>
        linarith [hx.2.1.1, hx.2.1.2])
    (P := fun _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
  have hgen' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsGeneralAt I Ψ (i, s, t) := fun i s hs t => by
    have hu : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have := (hgen (i, s, Int.fract t) (by
      by_cases h : s ∈ Icc (1 / 12 : ℝ) (11 / 12)
      · exact .inr ⟨trivial, h, hu⟩
      · rw [mem_Icc, not_and_or, not_le, not_le] at h
        exact .inl ⟨trivial, h.imp (fun h => ⟨hs.1, h.le⟩) (fun h => ⟨h.le, hs.2⟩), hu⟩)
      ).add_intCast hΨ hΨper ⌊t⌋
    rwa [Int.fract_add_floor] at this
  refine mk_eq_of_general hfree hcross hE hΨ hΨper zero_le_one hgen'
    ((hm₀ 0 (by norm_num)).congr fun i t => congrArg _ (hΨF i (0, t) (.inl ?_)))
    ((hm₁ 1 (by norm_num)).congr fun i t => congrArg _ (hΨF i (1, t) (.inr ?_)))
  · simp
  · norm_num

end Canon.Skein
