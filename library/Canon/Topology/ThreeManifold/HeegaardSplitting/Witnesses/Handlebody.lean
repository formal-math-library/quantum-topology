import Canon.Topology.ThreeManifold.HeegaardSplitting.Witnesses.SolidTorus
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The two models of the handlebodies of genus zero and one

The library has a second model of the handlebody of genus `g`, `Manifold3.handlebody g`, the
product of a disc with `g` holes and the unit interval. In genus zero both models are closed
balls and in genus one both are solid tori, so they are homeomorphic by homeomorphisms that
carry frontier to frontier.
-/

noncomputable section

open Set Metric

namespace HeegaardSplitting.GenusOne

/-- In genus zero the two models are homeomorphic, frontier going to frontier: both are closed
balls. -/
theorem exists_homeomorph_handlebody_zero :
    ∃ φ : Manifold3.handlebody 0 ≃ₜ standardHandlebody 0,
      ∀ x : Manifold3.handlebody 0, (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 0) ↔
        (φ x : E3) ∈ frontier (standardHandlebody 0) := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_zero
  have h0 : standardHandlebody 0 = closedBall (0 : E3) 1 := by
    ext x; simp [standardHandlebody]
  have hf : frontier (standardHandlebody 0) = sphere (0 : E3) 1 := by
    rw [h0, frontier_closedBall _ one_ne_zero]
  refine ⟨e.trans (Homeomorph.setCongr h0.symm), fun x => ?_⟩
  rw [he x, hf, mem_sphere_zero_iff_norm]
  rfl

/-- In genus one the two models are homeomorphic, frontier going to frontier: both are solid
tori. -/
theorem exists_homeomorph_handlebody_one :
    ∃ φ : Manifold3.handlebody 1 ≃ₜ standardHandlebody 1,
      ∀ x : Manifold3.handlebody 1, (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) ↔
        (φ x : E3) ∈ frontier (standardHandlebody 1) := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_one
  refine ⟨e.trans (((Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr
    (Homeomorph.refl Circle : Circle ≃ₜ sphere (0 : ℂ) 1)).trans solidTorusHomeo), fun x => ?_⟩
  rw [he x]
  exact (solidTorusHomeo_mem_frontier _).symm

/-- In genus at most one the two models are homeomorphic, frontier going to frontier. -/
theorem exists_homeomorph_handlebody {g : ℕ} (hg : g ≤ 1) :
    ∃ φ : Manifold3.handlebody g ≃ₜ standardHandlebody g,
      ∀ x : Manifold3.handlebody g, (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
        (φ x : E3) ∈ frontier (standardHandlebody g) := by
  interval_cases g
  · exact exists_homeomorph_handlebody_zero
  · exact exists_homeomorph_handlebody_one

end HeegaardSplitting.GenusOne
