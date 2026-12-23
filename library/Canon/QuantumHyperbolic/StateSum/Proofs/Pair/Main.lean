/-
Two triangulations of a 3-manifold with a link agree piecewise affinely after an isotopy.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Compatible
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Regular
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.SmoothTubes
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation

/-!
# Triangulations of a 3-manifold with a link

Triangulations of class `C¹` in any smooth structures in which the link is straight are brought
into one smooth structure, in which the link has smooth tubes, by isotopies that keep the link.
There Whitehead's theorem for pairs makes their change piecewise affine.

## Main results

* `SpineCalculus.exists_isC1Triangulation_keeping`
* `SpineCalculus.exists_isotopic_piecewiseAffine`
-/

noncomputable section

open Set Function Geometry Topology
open scoped Manifold ContDiff

namespace SpineCalculus

open Canon QuantumHyperbolic

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A finite triangulation of class `C¹` has a subdivision on the faces of which it is regular. -/
theorem exists_isC1Complex_subdivision {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {f : E → M}
    (hf : IsC1Triangulation 𝔄 K f) (hK : K.faces.Finite) :
    ∃ K₀ : SimplicialComplex ℝ E, IsC1Complex 𝔄 K₀ f ∧ IsSubdivision K₀ K := by
  have := hK.to_subtype
  choose P hPfin hPcov hPreg using fun t : K.faces => hf.regular t t.2
  obtain ⟨K₀, hK₀, hsub, -, hK₀P⟩ :=
    exists_subdivision hK ∅ (finite_iUnion fun t : K.faces => hPfin t)
  have hcont : ContinuousOn f K.space := by
    have hlf : LocallyFinite fun s : K.faces => convexHull ℝ ((s : Finset E) : Set E) :=
      locallyFinite_of_finite _
    refine (hlf.continuousOn_iUnion (fun s => (s : Finset E).finite_toSet.isClosed_convexHull ℝ)
      fun s => hf.continuousOn s s.2).mono fun x hx => ?_
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs⟩
  refine ⟨K₀, ⟨hK₀, hsub.space_eq.symm ▸ hf.bijOn.injOn, hsub.space_eq.symm ▸ hcont,
    fun φ hφ u hu x hx hxφ => ?_⟩, hsub⟩
  obtain ⟨y, hy⟩ := openFace_nonempty (SimplicialComplex.nonempty_of_mem_faces hu)
  obtain ⟨t, ht, hyt⟩ :=
    SimplicialComplex.mem_space_iff.1 (hsub.space_eq ▸ openFace_subset_space hu hy)
  obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hPcov ⟨t, ht⟩ hyt)
  have huv : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (v : Set E) := by
    have h := hK₀P {v} (singleton_subset_iff.2 (mem_iUnion.2 ⟨⟨t, ht⟩, hv⟩)) u hu
      (.inr ⟨y, hy, by simpa using hyv⟩)
    simpa using h
  exact ((hPreg ⟨t, ht⟩ v hv).2.mono fun z hz => huv (subset_convexHull ℝ _ hz)) φ hφ x hx hxφ

/-- An injective map under which the link is a union of edges is cut along the link. -/
theorem isCutAlong_of_edges {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} {f : E → M} (hf : InjOn f K.space) {H : Set (Finset E)}
    (hH : H ⊆ K.faces) {X : Set M} (hX : f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) = X) :
    IsCutAlong K f X := by
  intro x hx hxX
  obtain ⟨y, hy, hyx⟩ := hX.ge hxX
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
  obtain rfl : x = y := hf hx (K.convexHull_subset_space (hH he) hye) hyx.symm
  exact ⟨e, hH he, hye, fun z hz => hX ▸ mem_image_of_mem f (mem_iUnion₂.2 ⟨e, he, hz⟩)⟩

/-- A homeomorphism carrying a straight link onto the cores of smooth tubes is isotopic to one
which does so and carries triangulations of class `C¹` to triangulations of class `C¹`. -/
theorem exists_homeomorph_isC1Triangulation {E M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace N]
    [T2Space N] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] (e : M ≃ₜ N) {L : Set M} (hL : IsStraightLink L) {k : ℕ}
    {σ : Fin k → Circle × ℂ → N} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    (heL : e '' L = ⋃ i, σ i '' {p | p.2 = 0}) {K : SimplicialComplex ℝ E} {f : E → M}
    (hf : IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f) :
    ∃ D : M ≃ₜ N, D '' L = e '' L ∧ IsIsotopicToIdRel ∅ (D.trans e.symm) ∧
      IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ N) K (D ∘ f) := by
  obtain ⟨D, hDL, hD⟩ := exists_diffeomorph_image_of_isStraightLink e hL hσ hσl hd heL
  exact ⟨D.toHomeomorph, hDL, hD, Manifold3.isC1Triangulation_comp_diffeomorph hf D⟩

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- **Into one smooth structure.**  A triangulation of class `C¹` in some smooth structure in
which, after an isotopy, the link is straight, is of class `C¹`, after an isotopy keeping the link,
in a given structure in which the link has smooth tubes. -/
theorem exists_isC1Triangulation_keeping {cs : ChartedSpace E3 M}
    (hcs : @IsManifold ℝ _ E3 _ _ E3 _ (𝓡 3) ∞ M _ cs)
    [cs₀ : ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {k : ℕ}
    {σ : Fin k → Circle × ℂ → M} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    {K : SimplicialComplex ℝ E} {f : E → M} {h : M ≃ₜ M}
    (hh : IsIsotopicToIdRel ∅ h)
    (hstraight : @IsStraightLink M _ cs (h '' ⋃ i, σ i '' {p | p.2 = 0}))
    (hf : IsC1Triangulation (@IsManifold.maximalAtlas ℝ _ E3 _ _ E3 _ (𝓡 3) ∞ M _ cs)
      K (h ∘ f)) :
    ∃ h' : M ≃ₜ M, IsIsotopicToIdRel ∅ h' ∧
      h' '' (⋃ i, σ i '' {p | p.2 = 0}) = (⋃ i, σ i '' {p | p.2 = 0}) ∧
      IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K (h' ∘ f) := by
  set L := ⋃ i, σ i '' {p | p.2 = 0}
  have hback : h.symm '' (h '' L) = L := by simp [← image_comp]
  obtain ⟨D, hDL, hD, hDf⟩ :=
    @exists_homeomorph_isC1Triangulation E M M _ _ _ _ _ _ _ cs hcs cs₀ _ h.symm (h '' L)
      hstraight k σ hσ hσl hd hback K (h ∘ f) hf
  have hD' : IsIsotopicToIdRel ∅ D := by
    convert hD.trans hh.symm using 1
    exact Homeomorph.ext fun x => by simp
  refine ⟨h.trans D, hh.trans hD', ?_, hDf⟩
  show (D ∘ h) '' L = L
  rw [image_comp]
  exact hDL.trans hback

/-- **Pair Hauptvermutung in one smooth structure, with isotopy.**  Two finite triangulations of
class `C¹` of the manifold, in both of which the link with smooth tubes is a union of faces, have
piecewise affine change after an isotopy which keeps the link. -/
theorem exists_isotopic_piecewiseAffine [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {k : ℕ}
    {σ : Fin k → Circle × ℂ → M} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσl : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (σ i))
    (hd : Pairwise fun i j => Disjoint (range (σ i)) (range (σ j)))
    {K : SimplicialComplex ℝ E} {f : E → M} {K' : SimplicialComplex ℝ E'} {g : E' → M}
    (hf : IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K f) (hK : K.faces.Finite)
    (hg : IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K' g) (hK' : K'.faces.Finite)
    {H : Set (Finset E)} (hH : H ⊆ K.faces)
    (hHL : f '' (⋃ e ∈ H, convexHull ℝ (e : Set E)) = ⋃ i, σ i '' {p | p.2 = 0})
    {H' : Set (Finset E')} (hH' : H' ⊆ K'.faces)
    (hHL' : g '' (⋃ e ∈ H', convexHull ℝ (e : Set E')) = ⋃ i, σ i '' {p | p.2 = 0}) :
    ∃ (h : M ≃ₜ M) (τ : E → E'), IsIsotopicToIdRel ∅ h ∧
      h '' (⋃ i, σ i '' {p | p.2 = 0}) = (⋃ i, σ i '' {p | p.2 = 0}) ∧
      IsPiecewiseAffineOn τ K.space ∧ BijOn τ K.space K'.space ∧
      EqOn (g ∘ τ) (h ∘ f) K.space := by
  obtain ⟨K₀, hf₀, hsub⟩ := exists_isC1Complex_subdivision hf hK
  obtain ⟨K₀', hg₀, hsub'⟩ := exists_isC1Complex_subdivision hg hK'
  obtain ⟨h, hh, hhL, hc⟩ :=
    exists_isotopic_compatible_keeping Manifold3.isC1Atlas_maximalAtlas hf₀ hg₀
      (hsub.space_eq.symm ▸ hf.bijOn.image_eq) (hsub'.space_eq.symm ▸ hg.bijOn.image_eq)
      ((isCutAlong_of_edges hf.bijOn.injOn hH hHL).of_exists_face hsub.exists_face)
      ((isCutAlong_of_edges hg.bijOn.injOn hH' hHL').of_exists_face hsub'.exists_face)
      (exists_linearChart_of_tubes hσ hσl hd)
  have hτ : IsPiecewiseAffineOn (fun z => invFunOn g K'.space (h (f z))) K.space := by
    have hc' := hc.mono (t := K.space) fun z hz => ⟨hsub.space_eq ▸ hz, trivial⟩
    rw [hsub'.space_eq] at hc'
    exact hc'
  have hgτ : EqOn (g ∘ fun z => invFunOn g K'.space (h (f z))) (h ∘ f) K.space := fun z _ =>
    invFunOn_eq (hg.bijOn.surjOn (mem_univ (h (f z))))
  refine ⟨h, _, hh, hhL, hτ, ⟨fun z _ => invFunOn_mem (hg.bijOn.surjOn (mem_univ _)),
    fun a ha b hb e => hf.bijOn.injOn ha hb (h.injective ?_), fun y hy => ?_⟩, hgτ⟩
  · exact (hgτ ha).symm.trans ((congrArg g e).trans (hgτ hb))
  · obtain ⟨z, hz, hzy⟩ := hf.bijOn.surjOn (mem_univ (h.symm (g y)))
    refine ⟨z, hz, hg.bijOn.injOn (invFunOn_mem (hg.bijOn.surjOn (mem_univ _))) hy
      ((hgτ hz).trans ?_)⟩
    show h (f z) = g y
    rw [hzy, h.apply_symm_apply]

end SpineCalculus

end
