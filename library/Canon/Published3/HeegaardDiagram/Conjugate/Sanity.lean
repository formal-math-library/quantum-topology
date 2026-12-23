import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.Links3.HeegaardDiagram.ConjugateDiagram
import Canon.Published3.HeegaardDiagram.Conjugate

/-!
# Tests for the conjugate of a Heegaard diagram

* The conjugate is a diagram of the same oriented three-manifold.
* The conjugate of the conjugate is the diagram again, up to a diffeomorphism of diagrams.
* The crossings of an `α`-curve with a `β`-curve keep their signs, since both the order of the
  curves and the orientation of the surface change.
* For diagrams in a three-manifold it is the conjugate diagram.
-/

namespace Published3.HeegaardDiagram.ConjugateSanity

open ConjugateSurface FloerAnalysis Set
open scoped Manifold ContDiff ComplexConjugate

/-- Property. The conjugate is a diagram of the same oriented three-manifold. -/
theorem isDiagramOf_conjugate {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} (h : D.IsDiagramOf o) :
    (conjugate D).IsDiagramOf o := by
  obtain ⟨H₁, H₂, ι, h⟩ := h
  exact ⟨H₂, H₁, ι ∘ (of D.Surface).symm, isComplexHeegaardDiagram_of_symm h⟩

/-- Value. The sign of a crossing of an `α`-curve with a `β`-curve is that of the same crossing in
the conjugate diagram. -/
theorem im_velocity_conjugate (D : PointedDiagram) (i j : Fin D.d) (s t : Circle) :
    (conj (HeegaardFloer.velocity ((conjugate D).lower j) t) *
        HeegaardFloer.velocity ((conjugate D).upper i) s).im =
      (conj (HeegaardFloer.velocity (D.lower i) s) * HeegaardFloer.velocity (D.upper j) t).im := by
  have h1 : HeegaardFloer.velocity ((conjugate D).lower j) t =
    conj (HeegaardFloer.velocity (D.upper j) t) := velocity_of_comp _ _
  have h2 : HeegaardFloer.velocity ((conjugate D).upper i) s =
    conj (HeegaardFloer.velocity (D.lower i) s) := velocity_of_comp _ _
  rw [h1, h2, Complex.conj_conj, mul_comm]

/-- Property. The conjugate of the conjugate is the diagram. -/
theorem areDiffeomorphic_conjugate_conjugate (D : PointedDiagram) :
    (conjugate (conjugate D)).AreDiffeomorphic ∅ D ∅ := by
  have h : IsAntiBiholomorphic (of D.Surface).symm :=
    isAntiBiholomorphic_iff.2 ⟨contMDiff_of_symm, fun p v => by
      rw [(hasMFDerivAt_of_symm p).mfderiv]
      show conj (Complex.I * v) = -(Complex.I * conj v)
      rw [map_mul, Complex.conj_I, neg_mul]⟩
  exact ⟨h.diffeomorph, ⟨h.isOrientationPreservingOn_diffeomorph, rfl, rfl,
    (range_comp _ _).symm⟩, image_empty _⟩

/-- Special case. If the diagram `D'` in a three-manifold is the conjugate of `D`, the diagram on
its surface is the conjugate of that on the surface of `D`, up to a diffeomorphism of diagrams. -/
theorem areDiffeomorphic_of_isConjugateDiagram {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D D' : HeegaardFloer.AnalyticDiagram o}
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1) {h : D.Surface ≃ₜ D'.Surface}
    (hh : HeegaardFloer.IsConjugateDiagram D D' h) :
    (conjugate (AnalyticBridge.pointed D hd)).AreDiffeomorphic ∅ (AnalyticBridge.pointed D' hd')
      ∅ := by
  obtain ⟨-, -, -, hi, ha, hl, hu, hw⟩ := hh
  have h' := isAntiBiholomorphic_iff.2 ha
  have key (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (c' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface)
      (hc : (range fun i => range (D'.inclusion ∘ c' i)) =
        range fun i => range (D.inclusion ∘ c i)) :
      (range fun i => range (h ∘ c i)) = range (range ∘ c') := by
    refine (D'.isDiagram.complexStructure.isEmbedding.injective.image_injective).image_injective ?_
    rw [← range_comp, ← range_comp]
    refine Eq.trans (congrArg range (funext fun i => ?_)) (hc.symm.trans
      (congrArg range (funext fun i => range_comp _ _)))
    rw [← hi, Function.comp_apply, ← range_comp, Function.comp_assoc]
  refine ⟨h'.diffeomorph, ⟨h'.isOrientationPreservingOn_diffeomorph, key _ _ hl, key _ _ hu, ?_⟩,
    image_empty _⟩
  rw [← range_comp]
  exact congrArg range (funext fun _ => hw)

end Published3.HeegaardDiagram.ConjugateSanity
