import Canon.Surface.TorusDiffeomorph.Statements
import Canon.Lemmas.Port.Knot.CompanionTorus.TorusIsotopy

/-!
# Baer's theorem for the torus: the proof

The torus is the standard surface of genus one, on which Baer's theorem is proved; the smooth
isotopy found there, carried to the torus, moves the identity to the given diffeomorphism.
-/

open scoped Manifold ContDiff

namespace Surface

/-- Baer's theorem for the torus.

Route: Baer's theorem for the surface of genus one, transported to the torus, gives a smooth
isotopy through diffeomorphisms (`Port.exists_smoothIsotopy_of_homotopic_id`). -/
theorem isotopic_refl_of_homotopic_id_proved (φ : Circle × Circle ≃ₜ Circle × Circle)
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ)
    (hφ' : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ φ.symm)
    (h : (φ : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _)) :
    Knot.SmoothAmbientIsotopic ((𝓡 1).prod (𝓡 1)) (id : Circle × Circle → Circle × Circle) φ := by
  obtain ⟨ψ, ⟨hψ, h0, -⟩, h1⟩ := Port.exists_smoothIsotopy_of_homotopic_id φ hφ hφ' h
  exact ⟨inferInstance, inferInstance, ψ, hψ, h0, funext h1⟩

end Surface
