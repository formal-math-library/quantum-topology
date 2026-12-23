import Canon.Other.Proofs.Lemmas.Analysis.AnalyticLimit
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianCharacter
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Shadow

/-!
# Shadows of limits

An analytic family of functionals with continuously varying shadows that is not zero near a
parameter gives a non-zero functional with the shadow of that parameter, also where every
functional of the family vanishes.

## Main results

* `Canon.Skein.exists_hasShadowAlong_of_analyticFamily`
* `Canon.Link.continuousAt_abelianCharacter`
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {A : ℂˣ}

/-- An analytic family of functionals with shadows, not vanishing identically near `z`, has as
leading coefficient at `z` a non-zero functional with the shadow at `z`. -/
theorem exists_hasShadowAlong_of_analyticFamily {X : Type*} [TopologicalSpace X] {y₀ : X}
    {f : M → X} {N : ℕ} {z : ℂ} {Φ : ℂ → SkeinModule o ℂ A →ₗ[ℂ] ℂ}
    {χ : ℂ → FundamentalGroup X y₀ → ℂ} (hΦ : ∀ v, AnalyticAt ℂ (fun s => Φ s v) z)
    (hne : ∃ v, ¬∀ᶠ s in 𝓝 z, Φ s v = 0) (hχ : ∀ g, ContinuousAt (fun s => χ s g) z)
    (h : ∀ᶠ s in 𝓝[≠] z, HasShadowAlong f N (χ s) (Φ s)) :
    ∃ ψ : SkeinModule o ℂ A →ₗ[ℂ] ℂ, ψ ≠ 0 ∧ HasShadowAlong f N (χ z) ψ := by
  obtain ⟨ψ, hψ, hrel⟩ := exists_linearMap_of_analyticFamily hΦ hne
    (ι := {p : (FramedLink I M × FramedLink I M) × FundamentalGroup X y₀ //
      Disjoint p.1.1.image p.1.2.image ∧ ∃ hK : p.1.2.numComponents = 1,
        LoopRepresents (f ∘ p.1.2.curve ⟨0, by omega⟩) p.2})
    (a := fun p => SkeinModule.threadBeside o A (Polynomial.Chebyshev.C ℂ (N : ℤ)) p.1.1.1 p.1.1.2
      p.2.1)
    (b := fun p => SkeinModule.mk o ℂ A p.1.1.1) (c := fun p s => -χ s p.1.2)
    (fun p => (hχ p.1.2).neg) fun p => by
      filter_upwards [h] with s hs
      obtain ⟨hd, hK, hg⟩ := p.2
      exact hs p.1.1.1 p.1.1.2 hd hK p.1.2 hg
  exact ⟨ψ, hψ, fun L K hd hK g hg => hrel ⟨((L, K), g), hd, hK, hg⟩⟩

end Canon.Skein

namespace Canon.Link

/-- An abelian character depends continuously on the values at the meridians. -/
theorem continuousAt_abelianCharacter (L : Link) {S : Type*} [TopologicalSpace S] {z : S}
    {t : S → Fin L.numComponents → ℂˣ} (ht : ∀ i, ContinuousAt (fun s => (t s i : ℂ)) z)
    (x : ↥L.complement) (g : FundamentalGroup ↥L.complement x) :
    ContinuousAt (fun s => L.abelianCharacter (t s) x g) z := by
  simp only [abelianCharacter, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have h : ∀ e : Fin L.numComponents → ℤ, ContinuousAt (fun s => ∏ i, (t s i : ℂ) ^ e i) z :=
    fun e => tendsto_finsetProd _ fun i _ =>
      (ht i).zpow₀ (e i) (Or.inl (t z i).ne_zero)
  exact (h _).add
    ((h _).inv₀ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (t z i).ne_zero))

end Canon.Link
