/-
Tests for the image of a Heegaard diagram under a diffeomorphism of its surface.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Published2.DiagramImage.Basic

/-!
# Tests for images of Heegaard diagrams

An orientation-preserving diffeomorphism is one from a diagram to its image, and a diagram with the
same circles and basepoints as the image is diffeomorphic to the first one.  Images under composites
are images of images.  The two kinds of basepoints of a diagram of a link are joined in the same way
in the image.  On the torus the half turn moves the basepoint of the standard diagram.
-/

namespace Published2.DiagramImage.Sanity

open Set FloerAnalysis LinkFloer
open scoped Manifold ContDiff

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- An orientation-preserving diffeomorphism is one from the diagram to its image. -/
theorem isPointedDiffeomorphism_pointedImage (D : PointedDiagram)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (he : IsOrientationPreservingOn e univ) :
    D.IsPointedDiffeomorphism (pointedImage D e) e :=
  ⟨he, rfl, rfl, (range_comp _ _).symm⟩

/-- The image under the identity is the diagram itself. -/
theorem pointedImage_refl (D : PointedDiagram) :
    pointedImage D (Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) = D := rfl

/-- The image of the image is the image under the composite. -/
theorem pointedImage_trans (D : PointedDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) :
    pointedImage (pointedImage D e) f = pointedImage D (e.trans f) := rfl

/-- A link diagram forgets its second basepoints. -/
theorem linkImage_toPointedDiagram (D : LinkDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    (linkImage D e).toPointedDiagram = pointedImage D.toPointedDiagram e := rfl

/-- In the image the same basepoints are joined by arcs of the link. -/
theorem isJoined_linkImage_iff (D : LinkDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (i j : Fin D.k) : (linkImage D e).IsJoined i j ↔ D.IsJoined i j := by
  have key : ∀ c : Fin D.d → Circle → D.Surface, D.w i ∉ ⋃ l, range (c l) →
      (e (D.z j) ∈ connectedComponentIn (⋃ l, range (e ∘ c l))ᶜ (e (D.w i)) ↔
        D.z j ∈ connectedComponentIn (⋃ l, range (c l))ᶜ (D.w i)) := fun c hc => by
    have h := e.toHomeomorph.image_connectedComponentIn (s := (⋃ l, range (c l))ᶜ) hc
    have hA : (⋃ l, range (e ∘ c l))ᶜ = e.toHomeomorph '' (⋃ l, range (c l))ᶜ := by
      simp only [range_comp, ← image_iUnion]
      exact (image_compl_eq e.bijective).symm
    rw [hA]
    exact h ▸ e.injective.mem_set_image
  exact or_congr (key _ fun h => D.w_notMem i (Or.inl h)) (key _ fun h => D.w_notMem i (Or.inr h))

/-- The links of the diagram and of its image have equally many components. -/
theorem card_component_linkImage (D : LinkDiagram) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) :
    Nat.card (linkImage D e).Component = Nat.card D.Component := by
  refine Nat.card_congr (Quot.congr (Equiv.refl (Fin D.k ⊕ Fin D.k)) fun p q => ?_)
  exact exists₂_congr fun i j => and_congr_right fun _ => and_congr_right fun _ =>
    isJoined_linkImage_iff D e i j

open GenusOneDiagrams TorusSymmetries

attribute [local instance] riemannSurface_angleTorus

/-- The half turn of the torus carries the basepoint at the angle `-π / 2` to the one at `π / 2`. -/
theorem pointedImage_halfTurn_w (m : Fin 1) :
    (pointedImage (crossDiagram Real.pi exp_pi_ne_one) halfTurn).w m =
      HeegaardFloer.AngleTorus.mk 1 (Circle.exp (Real.pi / 2)) := by
  refine Prod.ext inv_one ?_
  change (Circle.exp (-(Real.pi / 2)))⁻¹ = Circle.exp (Real.pi / 2)
  rw [Circle.exp_neg, inv_inv]

/-- The reflection of the torus reverses orientation, so it is no diffeomorphism from the diagram to
its image. -/
theorem not_isPointedDiffeomorphism_reflection :
    ¬ (crossDiagram Real.pi exp_pi_ne_one).IsPointedDiffeomorphism
      (pointedImage (crossDiagram Real.pi exp_pi_ne_one) reflection) reflection := fun h => by
  have h1 := lt_of_lt_of_eq (h.1 (HeegaardFloer.AngleTorus.mk 1 1) (mem_univ _))
    (det_mfderiv_reflection _)
  norm_num at h1

end Published2.DiagramImage.Sanity
