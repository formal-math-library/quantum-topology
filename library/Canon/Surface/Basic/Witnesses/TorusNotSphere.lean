/-
The torus and the sphere are not homeomorphic: non-examples for surfaces of a given genus.
-/
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The torus is not a sphere

The sphere is simply connected and the torus `Circle × Circle` is not, so the two are not
homeomorphic.  In terms of `Surface.IsOfType`: the torus is not a closed surface of genus zero,
and the sphere is not a closed surface of genus one.
-/

open Topology

namespace Surface

/-- The torus `Circle × Circle` is not simply connected: a homotopy of paths in the torus
projects to a homotopy of paths in the first factor. -/
theorem not_simplyConnectedSpace_torus : ¬ SimplyConnectedSpace (Circle × Circle) := by
  intro h
  refine Circle.not_simplyConnectedSpace (simply_connected_iff_paths_homotopic'.2 ⟨?_, ?_⟩)
  · exact (Prod.fst_surjective (α := Circle) (β := Circle)).pathConnectedSpace continuous_fst
  · intro x y p₁ p₂
    have hincl : Continuous fun a : Circle => ((a, 1) : Circle × Circle) := by fun_prop
    have hq := SimplyConnectedSpace.paths_homotopic (p₁.map hincl) (p₂.map hincl)
    have hr := hq.map (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle))
    have e₁ : (p₁.map hincl).map (continuous_fst (X := Circle) (Y := Circle)) = p₁ := by
      ext t; rfl
    have e₂ : (p₂.map hincl).map (continuous_fst (X := Circle) (Y := Circle)) = p₂ := by
      ext t; rfl
    exact e₁ ▸ e₂ ▸ hr

/-- The standard closed surface of genus zero is the unit sphere of `ℝ³`. -/
theorem standard_zero : standard 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  ext q
  simp only [standard, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    mem_sphere_iff_norm, sub_zero]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  constructor <;> intro h <;> linarith

/-- A closed surface of genus `g` is homeomorphic to the standard one: with no discs and no
points removed, nothing is left out of `Surface.standard g`. -/
theorem IsOfType.nonempty_homeomorph_standard {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) : Nonempty (S ≃ₜ standard g) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)))ᶜ = Set.univ := by
    simp
  exact ⟨e.trans ((Homeomorph.setCongr hset).trans (Homeomorph.Set.univ (standard g)))⟩

/-- The torus is not a closed surface of genus zero. -/
theorem not_isOfType_torus_zero : ¬ IsOfType (Circle × Circle) 0 0 0 := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have hs : SimplyConnectedSpace (standard 0) := by
    rw [standard_zero]
    exact EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact not_simplyConnectedSpace_torus e.toHomotopyEquiv.simplyConnectedSpace

/-- The unit sphere of `ℝ³` is not a closed surface of genus one. -/
theorem not_isOfType_sphere_one :
    ¬ IsOfType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 0 0 := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  have hs : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact not_simplyConnectedSpace_torus
    (torusHomeomorphStandard.trans e.symm).toHomotopyEquiv.simplyConnectedSpace

end Surface
