/-
Tests for the conjugate of a Riemann surface and for anti-biholomorphic maps.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.Links3.RiemannSurface.Conjugate
import Canon.Published3.RiemannSurface.Conjugate

/-!
# Tests for the conjugate of a Riemann surface

* A function is holomorphic on the conjugate surface exactly when its complex conjugate is
  holomorphic on the surface.
* The velocity of a closed curve, read on the conjugate surface, is the complex conjugate: the
  orientation is reversed.
* The conjugate of the conjugate surface is the surface again.
* Complex conjugation of the plane and the identity map to the conjugate surface are
  anti-biholomorphic; the identity map of a surface is not.
* A homeomorphism is anti-biholomorphic exactly when it is smooth and its differentials are
  injective and anticommute with multiplication by `i`.
* The composite of two anti-biholomorphic maps is biholomorphic.
* The surfaces of conjugate Heegaard diagrams are identified by an anti-biholomorphic map.
-/

namespace Published3.ConjugateSurfaceTest

open scoped Manifold ContDiff

section Conjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Property. A function on the conjugate surface is holomorphic exactly when its complex conjugate
is holomorphic on the surface. -/
theorem mdifferentiable_iff {f : ConjugateSurface S → ℂ} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun p : S => starRingEnd ℂ (f (ConjugateSurface.of S p)) := by
  refine (ConjugateSurface.of S).surjective.forall.trans (forall_congr' fun p => ?_)
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, modelWithCornersSelf_coe, Set.range_id,
    differentiableWithinAt_univ, differentiableWithinAt_univ]
  refine and_congr ?_ ?_
  · rw [← (ConjugateSurface.of S).comp_continuousAt_iff' f p]
    refine ⟨fun h => Complex.continuous_conj.continuousAt.comp h, fun h => ?_⟩
    have h1 := ContinuousAt.comp (g := starRingEnd ℂ)
      (f := fun p => starRingEnd ℂ (f (ConjugateSurface.of S p)))
      Complex.continuous_conj.continuousAt h
    simpa only [Function.comp_def, Complex.conj_conj] using h1
  · have h1 := differentiableAt_conj_conj_iff (𝕜 := ℂ) (x := starRingEnd ℂ (chartAt ℂ p p))
      (f := fun z => starRingEnd ℂ (f (ConjugateSurface.of S ((chartAt ℂ p).symm z))))
    simp only [Function.comp_def, Complex.conj_conj] at h1
    exact h1

/-- Value. The velocity of a closed curve, read on the conjugate surface, is the complex conjugate
of its velocity: a positive frame of the surface is a negative one of the conjugate. -/
theorem velocity_of_comp (c : Circle → S) (s : Circle) :
    HeegaardFloer.velocity (ConjugateSurface.of S ∘ c) s =
      starRingEnd ℂ (HeegaardFloer.velocity c s) :=
  deriv.star

/-- Property. The conjugate of the conjugate surface is the surface again: the identity map is
biholomorphic. -/
theorem conjugate_conjugate [RiemannSurface S] :
    ∃ e : RiemannSurface.Biholomorph S (ConjugateSurface (ConjugateSurface S)),
      ∀ p, e.toEquiv p = ConjugateSurface.of _ (ConjugateSurface.of S p) :=
  have h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (ConjugateSurface.of (ConjugateSurface S) ∘ ConjugateSurface.of S) :=
    ConjugateSurface.mdifferentiable_of_comp_iff.2 ConjugateSurface.isAntiholomorphic_of
  ⟨⟨((ConjugateSurface.of S).trans (ConjugateSurface.of _)).toEquiv, h,
    ConjugateSurface.mdifferentiable_symm_comp_symm⟩, fun _ => rfl⟩

end Conjugate

section AntiBiholomorphic

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] [RiemannSurface S'']

/-- Example. Complex conjugation of the plane is anti-biholomorphic. -/
theorem isAntiBiholomorphic_conj :
    IsAntiBiholomorphic (Complex.conjCLE.toHomeomorph : ℂ ≃ₜ ℂ) := by
  refine isAntiBiholomorphic_iff.2 ⟨Complex.conjCLE.contDiff.contMDiff, fun p v => ?_⟩
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE.toHomeomorph : ℂ ≃ₜ ℂ) p =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := mfderiv_eq_fderiv.trans Complex.conjCLE.fderiv
  rw [h]
  show starRingEnd ℂ (Complex.I * v) = -(Complex.I * starRingEnd ℂ v)
  rw [map_mul, Complex.conj_I, neg_mul]

/-- Example. The identity map from a surface to its conjugate is anti-biholomorphic. -/
theorem isAntiBiholomorphic_of : IsAntiBiholomorphic (ConjugateSurface.of S) :=
  isAntiBiholomorphic_iff.2 ConjugateSurface.isAntiholomorphic_of

/-- Non-example. The identity map of a surface is not anti-biholomorphic. -/
theorem not_isAntiBiholomorphic_refl [Nonempty S] :
    ¬ IsAntiBiholomorphic (Homeomorph.refl S) := fun h => by
  obtain ⟨p⟩ := ‹Nonempty S›
  have h1 := (isAntiBiholomorphic_iff.1 h).2 p 1
  rw [show ⇑(Homeomorph.refl S) = id from rfl, mfderiv_id] at h1
  have h2 : Complex.I * 1 = -(Complex.I * 1) := h1
  rw [mul_one, self_eq_neg] at h2
  exact Complex.I_ne_zero h2

/-- Property. A homeomorphism of Riemann surfaces is anti-biholomorphic exactly when it is smooth
and its differentials are injective and anticommute with multiplication by `i`. -/
theorem isAntiBiholomorphic_iff_differential {h : S ≃ₜ S'} :
    IsAntiBiholomorphic h ↔ HeegaardFloer.IsAntiholomorphic h ∧
      ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) :=
  isAntiBiholomorphic_iff_injective

/-- Property. The composite of two anti-biholomorphic maps is biholomorphic. -/
theorem exists_biholomorph_comp {h : S ≃ₜ S'} {k : S' ≃ₜ S''} (hh : IsAntiBiholomorphic h)
    (hk : IsAntiBiholomorphic k) :
    ∃ e : RiemannSurface.Biholomorph S S'', ∀ p, e.toEquiv p = k (h p) :=
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (k ∘ h) :=
    mdifferentiable_comp (isAntiBiholomorphic_iff.1 hk) (isAntiBiholomorphic_iff.1 hh)
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm ∘ k.symm) :=
    mdifferentiable_comp (ConjugateSurface.mdifferentiable_of_comp_iff.1 hh.2)
      (ConjugateSurface.mdifferentiable_of_comp_iff.1 hk.2)
  ⟨⟨(h.trans k).toEquiv, h1, h2⟩, fun _ => rfl⟩

/-- Property. The surfaces of two conjugate Heegaard diagrams are identified by an
anti-biholomorphic map. -/
theorem isAntiBiholomorphic_of_isConjugateDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D D' : HeegaardFloer.AnalyticDiagram o}
    {h : D.Surface ≃ₜ D'.Surface} (hh : HeegaardFloer.IsConjugateDiagram D D' h) :
    IsAntiBiholomorphic h :=
  isAntiBiholomorphic_iff.2 hh.2.2.2.2.1

end AntiBiholomorphic

end Published3.ConjugateSurfaceTest
