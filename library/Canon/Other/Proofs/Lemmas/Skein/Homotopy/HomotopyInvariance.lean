import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopicLinks
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SelfCrossing

/-!
# The class of a link only depends on homotopy classes

At a parameter equal to its inverse switching a crossing keeps the class, so when in addition the
class forgets the framing it only depends on the free homotopy classes of the components.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {R : Type*}
  [CommRing R] {A : Rˣ}
  (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → SkeinModule.mk o R A L = SkeinModule.mk o R A L')

include hfree in
/-- When the class forgets the framing at `A = A⁻¹`, links whose components represent the same
elements have one class. -/
theorem mk_eq_of_loopRepresents_of_free (hA : (A : R) = ↑A⁻¹) (hE : finrank ℝ E = 3) {x₀ : M}
    (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (g : Fin L.numComponents → FundamentalGroup M x₀)
    (hg : ∀ i, LoopRepresents (L.curve i) (g i))
    (hg' : ∀ i, LoopRepresents (L'.curve (e i)) (g i)) :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' := by
  refine mk_eq_of_loopRepresents hfree ?_ hE L L' e g hg hg'
  intro n Φ i₀ j₀ s₀ t₀ u₀ ε r hΦ hper hε hr himm hhit hstatic hreg hne honly
  obtain ⟨φ, C, δ, c, b, b', bp, bm, hb, hb', hbp, hbm, LA, LB, hφ, hAb, hAb', -, -, -, -, hc, hcε,
    -, -, hp, hm, ip, im, -⟩ :=
    exists_self_crossing hE o hΦ hper hε hr himm hhit hstatic hreg hne honly
  refine ⟨c, hc, hcε, fun N N' hN hN' => ?_⟩
  rw [hN.mk_eq hfree (L' := ⟨n, bp, hbp⟩) ⟨Equiv.refl _, hp⟩,
    hN'.mk_eq hfree (L' := ⟨n, bm, hbm⟩) ⟨Equiv.refl _, hm⟩,
    ← SkeinModule.mk_eq_mk_of_isIsotopic ip, ← SkeinModule.mk_eq_mk_of_isIsotopic im]
  exact mk_eq_of_switched hA hφ hAb hAb'

end Canon.Skein
