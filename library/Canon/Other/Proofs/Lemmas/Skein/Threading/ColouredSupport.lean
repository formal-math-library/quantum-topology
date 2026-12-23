import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# Coloured threading and framed points

A threaded link only depends on its framed points when components through a common point carry
the same colour.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- Links with the same framed points have the same threaded skein when components through a
common point have the same colour. -/
theorem threadEach_eq_of_support_eq {K K' : FramedLink I M} (h : K.support = K'.support)
    (P : Fin K.numComponents → Polynomial R) (P' : Fin K'.numComponents → Polynomial R)
    (hP : ∀ i j t, K.curve i 0 = K'.curve j t → P i = P' j) :
    threadEach o A K P = threadEach o A K' P' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem⟩ := FramedLink.exists_family_of_support_eq h
  refine (congrArg (threadEach o A K) (funext fun i => ?_)).trans
    (threadEach_eq_of_family e r hΦ hb h0 h1 P')
  obtain ⟨j, hj⟩ := FramedLink.exists_component_of_range_subset (L' := K')
    (γ := fun s => (Φ i (s, 0)).proj)
    (((Bundle.contMDiff_proj (IB := I) (n := ∞) (TangentSpace I : M → Type _)).comp
      (hΦ i)).continuous.comp (by fun_prop))
    (range_subset_iff.2 fun s => mem_image_of_mem _ (hmem i _))
  obtain ⟨t₀, ht₀⟩ := hj ⟨0, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hj ⟨1, rfl⟩
  have he : j = e i :=
    (K'.isFramedLinkBand.injective _ _ t₁ _ (ht₁.trans (congrArg (·.proj) (h1 i 0)))).1
  subst he
  exact hP i _ t₀ ((congrArg (·.proj) (h0 i 0)).symm.trans ht₀.symm)

end Canon.SkeinModule

end
