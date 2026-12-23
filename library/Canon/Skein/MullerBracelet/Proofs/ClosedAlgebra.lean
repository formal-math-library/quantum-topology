/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.RibbonRel
import Canon.Lemmas.Skein.MullerAlgebra

/-!
# The skein algebra of a marked surface without boundary

A surface without boundary has no marked points, and a tangle over it is a framed link of the
thickened surface. So the skein algebra of the surface in the sense of Muller is the Kauffman
bracket skein algebra of the thickened surface.

## Main statement

* `FurtherProofs.MullerBracelet.exists_algHom_bijective_mullerSkein`: the isomorphism, which
  carries the class of a framed link to the class of the tangle with the same points.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MullerBracelet

open _root_.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : _root_.Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (A : Rˣ)

/-- There is an algebra map from the Kauffman bracket skein algebra of the thickened surface to the
skein algebra of the marked surface which carries the class of a framed link to the class of its
tangle. -/
theorem exists_algHom_mullerSkein (hE : Module.finrank ℝ E = 2) :
    ∃ B : SkeinModule (thickenedOrientation o) R A →ₐ[R] MullerSkein o P R A,
      ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        B (SkeinModule.mk (thickenedOrientation o) R A K) =
          MullerSkein.mk o P R A (RibbonCurl.ofLink P Unit K) := by
  obtain ⟨B₀, hB₀⟩ := exists_algHom_skeinModule_tangleSkein P Unit hE o R A
  let π : TangleSkein o P Unit R A →ₗ[R] MullerSkein o P R A :=
    Submodule.mapQ (TangleSkein.relSubmodule o P Unit R A) (mullerSubmodule o P R A) LinearMap.id
      (Submodule.span_mono subset_union_left)
  have hB : ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (π ∘ₗ B₀.toLinearMap) (SkeinModule.mk (thickenedOrientation o) R A K) =
        MullerSkein.mk o P R A (RibbonCurl.ofLink P Unit K) := fun K => congrArg π (hB₀ K)
  refine ⟨AlgHom.ofLinearMap (π ∘ₗ B₀.toLinearMap) ?_ fun x y => ?_, hB⟩
  · rw [SkeinAlgebra.one_def, hB, RibbonCurl.ofLink_empty, MullerSkein.one_def]
  · generalize hf : π ∘ₗ B₀.toLinearMap = f at hB ⊢
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun x => f (x * y) = f x * f y) x (fun L₁ => ?_)
      (fun x x' hx hx' => by rw [add_mul, map_add, hx, hx', map_add, add_mul])
      (fun r x hx => by rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc])
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun y => f (SkeinModule.mk (thickenedOrientation o) R A L₁ * y) =
        f (SkeinModule.mk (thickenedOrientation o) R A L₁) * f y) y (fun L₂ => ?_)
      (fun y y' hy hy' => by rw [mul_add, map_add, hy, hy', map_add, mul_add])
      (fun r y hy => by rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm])
    rw [SkeinAlgebra.mk_mul_mk, hB, hB, hB, RibbonCurl.ofLink_stack, MullerSkein.mk_mul_mk]

/-- **The skein algebra of a marked surface without boundary.** It is the Kauffman bracket skein
algebra of the thickened surface, the class of a framed link going to the class of its tangle. -/
theorem exists_algHom_bijective_mullerSkein [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ B : SkeinModule (thickenedOrientation o) R A →ₐ[R] MullerSkein o P R A, Bijective B ∧
      ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        B (SkeinModule.mk (thickenedOrientation o) R A K) =
          MullerSkein.mk o P R A (RibbonCurl.ofLink P Unit K) := by
  obtain ⟨B, hB⟩ := exists_algHom_mullerSkein o P R A hE
  choose K₀ hK₀ using fun T : MarkedTangle I P => StatedTangle.exists_ofLink_eq Unit T
  have hK₀' : ∀ K, K₀ (RibbonCurl.ofLink P Unit K) = K := fun K =>
    FramedLink.ext (congrArg (fun T => T.1.1) (hK₀ _))
  obtain ⟨G, hG⟩ : ∃ G : MullerSkein o P R A →ₗ[R] SkeinModule (thickenedOrientation o) R A,
      ∀ T, G (MullerSkein.mk o P R A T) = SkeinModule.mk (thickenedOrientation o) R A (K₀ T) := by
    refine MullerSkein.exists_lift o P R A _ (fun T T' h => ?_) (fun Tp TA TB h => ?_)
      (fun T T' h => ?_) fun T T' h => ?_
    · rw [← hK₀ T, ← hK₀ T'] at h
      exact SkeinModule.mk_eq_of_isotopic _ R A (RibbonCurl.bandIsotopic_of_ofLink h).isotopic
    · obtain ⟨φ, hφ, ⟨n, m, c, a, hca, hset, hover, hunder⟩, hp, hA, hB', hA', hB'', -⟩ := h
      have hm := hca.eq_zero_of_boundaryless
      subst hm
      have h' : StatedTangle.IsSkeinTriple o (RibbonCurl.ofLink (I.boundary S) ℤˣ (K₀ Tp))
          (RibbonCurl.ofLink (I.boundary S) ℤˣ (K₀ TA))
          (RibbonCurl.ofLink (I.boundary S) ℤˣ (K₀ TB)) := by
        rw [← hK₀ Tp] at hset hp hA' hB''
        rw [← hK₀ TA] at hA hA'
        rw [← hK₀ TB] at hB' hB''
        exact ⟨φ, hφ, ⟨n, 0, c, a, isTangleParam_of_isBandFamily hca.1.1 a, hset, hover, hunder⟩,
          hp, hA, hB', hA', hB'', rfl, rfl⟩
      obtain ⟨Lp, L0, Li, ht, h1, h2, h3⟩ := h'.exists_isSkeinTriple_of_ofLink hE
      rw [← SkeinModule.mk_eq_of_isotopic _ R A h1, ← SkeinModule.mk_eq_of_isotopic _ R A h2,
        ← SkeinModule.mk_eq_of_isotopic _ R A h3, SkeinModule.mk_skeinTriple _ R A ht]
    · obtain ⟨φ, hφ, hd, hu, -⟩ := h
      rw [← hK₀ T] at hd hu
      rw [← hK₀ T'] at hu
      exact SkeinModule.mk_trivialUnion _ R A ⟨φ, hφ, hd, hu⟩
    · obtain ⟨n, m, c, a, σ, j, D, hca, -⟩ := h
      have hm := hca.eq_zero_of_boundaryless
      subst hm
      exact j.elim0
  refine ⟨B, ⟨LeftInverse.injective (g := G) fun x => ?_, ?_⟩, hB⟩
  · refine LinearMap.congr_fun (f := G ∘ₗ B.toLinearMap) (g := LinearMap.id)
      (SkeinModule.hom_ext _ R A fun K => ?_) x
    exact (congrArg G (hB K)).trans ((hG _).trans (congrArg _ (hK₀' K)))
  · refine (LinearMap.range_eq_top (f := B.toLinearMap)).1 ?_
    rw [eq_top_iff, ← MullerSkein.span_range_mk o P R A, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    exact ⟨SkeinModule.mk (thickenedOrientation o) R A (K₀ T),
      (hB (K₀ T)).trans (congrArg _ (hK₀ T))⟩

end FurtherProofs.MullerBracelet
