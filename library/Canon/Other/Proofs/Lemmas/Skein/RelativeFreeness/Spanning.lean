import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.Descent
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.InnerCircle
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.SpanningContraction

/-!
# Spanning for pinned links

A pinned link that runs in the zero section near the complement of an open set is a pinned step
from one with regular shadow. Its crossings are resolved, the links so obtained are contracted
onto the zero section, and their trivial circles are removed. So a pinned invariant is determined
by its values at pinned links of the zero section without such circles.

## Main results

* `Canon.FramedLink.IsPinnedSkeinInvariant.mem_span`
-/

noncomputable section

open Set Filter Bundle Topology Function Module
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {U : Set F}
  {K : Set (TangentBundle J M)} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V] {g : FramedLink J M → V} {L : FramedLink J M}

/-- **Spanning.** At a pinned link that is flat near the complement of the open set a pinned
invariant is a combination of its values at pinned links of the zero section with regular shadow,
none of whose components bounds a disc in the open set. -/
theorem IsPinnedSkeinInvariant.mem_span (hF : finrank ℝ E = 2)
    (hps : IsIntervalBundleWithZeroSection I J p s) (hint : ∀ y : M, J.IsInteriorPoint y)
    (hU : IsOpen U) (hinj : InjOn p (TotalSpace.proj '' K))
    (himm : ∀ L : FramedLink J M, L.IsPinned p U K → ∀ i t, p (L.curve i t) ∉ U →
      L.shadowVelocity I p i t ≠ 0)
    (hg : IsPinnedSkeinInvariant o p U K A g) (hL : L.IsPinned p U K)
    (hf : L.IsFlatOutside p s U) :
    g L ∈ Submodule.span R (g '' {L₀ | L₀.IsPinned p U K ∧ L₀.IsFlatOutside p s U ∧
      L₀.IsRegularShadow I p ∧ L₀.shadowCrossings p = ∅ ∧
      (∀ i t, L₀.curve i t = s (p (L₀.curve i t))) ∧
      ∀ i (f : Metric.closedBall (0 : ℂ) 1 → F), IsEmbedding f → range f ⊆ U →
        f '' {z | ‖(z : ℂ)‖ = 1} ≠ L₀.shadowRange p i}) := by
  obtain ⟨L₁, h₁, hr⟩ := exists_isPinnedStep_isRegularShadow hF hps hint hU hinj himm o hL
  rw [hg.step _ _ hL h₁]
  refine Submodule.span_le.2 ?_
    (hg.mem_span_of_isRegularShadow hF hps hU (h₁.isPinned hL) (h₁.isFlatOutside hf) hr)
  rintro _ ⟨L₂, ⟨hL₂, hf₂, hr₂, h0⟩, rfl⟩
  obtain ⟨L₃, h₃, hr₃, -, hsec⟩ := exists_isPinnedStep_section hps hU hf₂ hr₂ h0
  rw [hg.step _ _ hL₂ h₃]
  refine Submodule.span_mono ?_
    (hg.mem_span_of_subset_section hF hps hU (h₃.isPinned hL₂) hsec hr₃)
  refine image_mono fun L₀ ⟨hp₀, hr₀, hs₀, hd₀⟩ => ?_
  have him : ∀ y ∈ L₀.image, y = s (p y) := fun y hy => by
    obtain ⟨i, t, rfl⟩ := mem_image_iff.1 hy
    exact hs₀ i t
  exact ⟨hp₀, fun y _ _ => Eventually.of_forall him, hr₀,
    eq_empty_of_forall_notMem fun x ⟨y, hy, z, hz, hne, hyx, hzx⟩ => hne
      ((him y hy).trans ((congrArg s (hyx.trans hzx.symm)).trans (him z hz).symm)), hs₀, hd₀⟩

end Canon.FramedLink

end
